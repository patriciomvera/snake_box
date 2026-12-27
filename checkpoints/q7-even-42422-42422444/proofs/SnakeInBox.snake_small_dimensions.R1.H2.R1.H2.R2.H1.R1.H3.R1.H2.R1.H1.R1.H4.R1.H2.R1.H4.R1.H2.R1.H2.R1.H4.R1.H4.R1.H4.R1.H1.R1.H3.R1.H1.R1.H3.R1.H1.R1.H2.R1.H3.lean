import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s28759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105558753935371) (lf 57349) (lf 57349)) (node (lf 127005875298467) (lf 864790092957876276) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 7969930263337716285448) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523817079) (lf 936845484885409824) (lf 8523817079) (lf 8523817079))) (node (node (lf 106507) (lf 737308) (lf 106507) (lf 106507)) (node (lf 11216124835161333678096) (lf 1116994970223018042) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843418185) (lf 7969786150348663422988) (lf 62127843418185) (lf 62127843418185)) (node (lf 3522841) (lf 8781478932684030279718) (lf 3522841) (lf 3522841))) (node (node (lf 12013707411) (lf 100067101294636) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 131949851967564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043081) (lf 738671709728833556) (lf 136903762043081) (lf 136903762043081)) (node (lf 3375437) (lf 999900279326097464) (lf 3375437) (lf 3375437))) (node (node (lf 18143888236565) (lf 16107044940) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567408) (lf 8191020976244990836744) (lf 12953567408) (lf 12953567408)) (node (lf 57731273498697) (lf 82470351667222) (lf 57731273498697) (lf 57731273498697)) (lf 105557411463179))) (node (node (node (lf 1138823) (lf 109960491778120) (lf 1138823) (lf 1138823)) (node (lf 837765199746654346) (lf 1026919678201331764) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912455614601) (lf 7231790286609372577804) (lf 114912455614601) (lf 114912455614601)) (node (lf 2039929) (lf 107759119400992) (lf 2039929) (lf 2039929))) (node (node (lf 94567664820362) (lf 1035926877187244060) (lf 94567664820362) (lf 94567664820362)) (node (lf 3557187619) (lf 105561572671552) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 7969876222341210996748) (lf 6107603027) (lf 6107603027)) (node (lf 3260711) (lf 7453340383171314171946) (lf 3260711) (lf 3260711))) (node (node (lf 12080816274) (lf 12080332852) (lf 12080816274) (lf 12080816274)) (node (lf 136902151184565) (lf 1026938369496268886) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967038111) (lf 7305739396888977145876) (lf 14967038111) (lf 14967038111)) (node (lf 3424599) (lf 7969885260326791331908) (lf 3424599) (lf 3424599))) (node (node (lf 6375596055) (lf 14362329174) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 828737101985218568) (lf 15235375299) (lf 15235375299)) (node (lf 1630361895557480490) (lf 7674674279463350894614) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12886040640))) (node (node (node (lf 1409392645) (lf 117657073041494) (lf 1409392645) (lf 1409392645)) (node (lf 792728653582860428) (lf 7379562420672666271798) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13826089098) (lf 6272586616372495335436) (lf 13826089098) (lf 13826089098)) (node (lf 991297) (lf 7010510435711887654948) (lf 991297) (lf 991297))) (node (node (lf 1433739) (lf 105561572507676) (lf 1433739) (lf 1433739)) (node (lf 1387137825643986964) (lf 109959619117128) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 7674521155976508391444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3391797) (lf 882802290967740464) (lf 3391797) (lf 3391797))) (node (node (lf 2214780949) (lf 136351656640566) (lf 2214780949) (lf 2214780949)) (node (lf 104466155389082) (lf 1080989263351119972) (lf 104466155389082) (lf 104466155389082)) (node (lf 1035953273856082082) (lf 7674728321559367811092) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309929) (lf 936859780147445834) (lf 3309929) (lf 3309929))) (node (node (lf 2886000675) (lf 136355548954736) (lf 2886000675) (lf 2886000675)) (node (lf 125357748953220) (lf 7305676339897124077576) (lf 125357748953220) (lf 125357748953220)) (node (lf 131957436235982) (lf 7674755344256643710998) (lf 131957436235982) (lf 131957436235982)) (lf 94567328989228))) (node (node (node (lf 188423) (lf 1117024657037197323) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 1035927976967716918) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 936825693675978764) (lf 6375989323) (lf 6375989323)) (node (lf 3195149) (lf 7969876235535350530084) (lf 3195149) (lf 3195149))) (node (node (lf 5435957257) (lf 136347495596060) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957927) (lf 1080973869248757832) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 828743699054985236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 7453367412465659838520) (lf 3547567) (lf 3547567))) (node (node (lf 3825475593) (lf 131954281152576) (lf 3825475593) (lf 3825475593)) (node (lf 105015911309471) (lf 6789032397843495747592) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273252903) (lf 8191327227616722354196) (lf 57731273252903) (lf 57731273252903)) (lf 3408249)) (node (node (lf 125905692565667) (lf 1116987273641623596) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023109831) (lf 855758702970912776) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507124760752) (lf 936833390257373210) (lf 132507124760752) (lf 132507124760752)) (lf 837769595577647158)))) (node (node (node (node (lf 548869) (lf 105562445267008) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 9150485879449511854132) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745221) (lf 972852293282758664) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523800663) (lf 891813885987192864) (lf 8523800663) (lf 8523800663))) (node (node (lf 1155211) (lf 16107044892) (lf 1155211) (lf 1155211)) (node (lf 106114751766673) (lf 1035930177333149754) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396716465226540187664) (lf 7231952416195958210572) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3293467) (lf 8781505954281794551846) (lf 3293467) (lf 3293467))) (node (node (lf 14161207443) (lf 117659287601196) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1080981565829988436) (lf 1515577) (lf 1515577)) (node (lf 1558297154224275530) (lf 747678908983590932) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244369) (lf 7969876249829001691198) (lf 3244369) (lf 3244369))) (node (node (lf 1279039888305635348) (lf 737364) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4765294659) (lf 6789077433839769534472) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 7969741119849947774998) (lf 66528037642341) (lf 66528037642341)) (lf 9328820252))) (node (node (node (lf 1204363) (lf 125353654517836) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 1116991671688314932) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 7969660049559096819724) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905775325369) (lf 1071965570347876384) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 647185) (lf 98964502642716) (lf 647185) (lf 647185)) (node (lf 12550840499) (lf 105561572720704) (lf 12550840499) (lf 12550840499)) (node (lf 117661905731730) (lf 8191264172823892541452) (lf 117661905731730) (lf 117661905731730)) (node (lf 3260715) (lf 972870984980430890) (lf 3260715) (lf 3260715))) (node (node (lf 1237015) (lf 136351522422836) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 1035945569153761366) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967054545) (lf 8191183112428646236180) (lf 14967054545) (lf 14967054545)) (node (lf 3490139) (lf 8191327254005001420868) (lf 3490139) (lf 3490139))) (node (node (lf 14966579355) (lf 16643981402) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 909801896485847048) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826572574823) (lf 7231979443291280621590) (lf 69826572574823) (lf 69826572574823)) (lf 1138772))) (node (node (node (lf 4630814725) (lf 126450683035659) (lf 4630814725) (lf 4630814725)) (node (lf 96768634421388) (lf 8486367065097252634678) (lf 96768634421388) (lf 96768634421388)) (node (lf 44535388921869) (lf 7305604284502109274124) (lf 44535388921869) (lf 44535388921869)) (node (lf 3227907) (lf 765702103586127908) (lf 3227907) (lf 3227907))) (node (node (lf 1695879) (lf 109957203165212) (lf 1695879) (lf 1695879)) (node (lf 99517816152213) (lf 1117002666804412488) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 6272586620770541846548) (lf 119311441748119) (lf 119311441748119)) (node (lf 3522869) (lf 8781560002974881234992) (lf 3522869) (lf 3522869))) (node (node (lf 2214780937) (lf 12482986042) (lf 2214780937) (lf 2214780937)) (node (lf 35738356244535) (lf 1080990362862747750) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603338648727339044) (lf 7969885233938512265236) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506539) (lf 8781623070961850581072) (lf 3506539) (lf 3506539))) (node (node (lf 15235063971) (lf 6863008545114027376684) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 7010591485112017682440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080995317645164718) (lf 8781587010278994346006) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 819754097556504628))) (node (node (node (lf 1237127) (lf 136348502573176) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 1080963974583681078) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 7969732107153134878732) (lf 7449862223) (lf 7449862223)) (node (lf 3326221) (lf 7453250308979743342630) (lf 3326221) (lf 3326221))) (node (node (lf 9731940489) (lf 117656200593436) (lf 9731940489) (lf 9731940489)) (node (lf 135802505339063) (lf 1080973870188331080) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 909808493555613716) (lf 1777753) (lf 1777753)) (node (lf 3227973) (lf 8781532985775163473976) (lf 3227973) (lf 3227973))) (node (node (lf 10330573028833030750228) (lf 13422461000) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 864796144299262110) (lf 7969624018563054534664) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 127008828350631) (lf 1071938082557460500) (lf 127008828350631) (lf 127008828350631)) (lf 3187075)) (node (node (lf 125905692565637) (lf 1116987273641672748) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489772093574) (lf 7674728314962298044424) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811091) (lf 7010591495007622332442) (lf 811091) (lf 811091)) (lf 100064886997046)))) (node (node (node (node (lf 286739) (lf 1116998270033264704) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 98964502839348) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 5682263784414951669772) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986667575) (lf 1071957873766367264) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 837764092583575580) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 7896107289032050409536) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16174948559) (lf 828739304229896204) (lf 16174948559) (lf 16174948559)) (node (lf 3490077) (lf 936839988938145830) (lf 3490077) (lf 3490077))) (node (node (lf 1220629) (lf 136350985551916) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 8456454228) (lf 8120639543) (lf 8120639543)) (node (lf 52232909938767) (lf 7453250299084138692628) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375445) (lf 891817186803892286) (lf 3375445) (lf 3375445))) (node (node (lf 2214846491) (lf 16643981396) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 7453160220494521352200) (lf 13356277955) (lf 13356277955)) (node (lf 13282160193960349040712) (lf 7231916392896497319958) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 9329000476))) (node (node (node (lf 1597587) (lf 9060728908) (lf 1597587) (lf 1597587)) (node (lf 1351106279510458404) (lf 1116991672091082804) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 972888033719779464) (lf 5682272791614206427148) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16711876792) (lf 1071967769371164704) (lf 16711876792) (lf 16711876792))) (node (node (lf 647215) (lf 1080963973643681820) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 1116998268758081600) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522515988) (lf 1071933684510949388) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3522861) (lf 8781478938181588418608) (lf 3522861) (lf 3522861))) (node (node (lf 100615985488019) (lf 109963377180726) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414164371814629418) (lf 1080981566769725526) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 7453340371076686266388) (lf 6913040483) (lf 6913040483)) (node (lf 3342687) (lf 909835983359918150) (lf 3342687) (lf 3342687))) (node (node (lf 999903581552459926) (lf 136354743648356) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 6272631650169745866760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438324303) (lf 7305793441184017317910) (lf 69826438324303) (lf 69826438324303)) (lf 16107044871))) (node (node (node (lf 13221568645) (lf 136348770959450) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 100064014467126) (lf 4228259887) (lf 4228259887)) (node (lf 1495237412451287052) (lf 747674506507845644) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3449251) (lf 7010591500505180471332) (lf 3449251) (lf 3449251))) (node (node (lf 7600842271574581133446) (lf 109959619084316) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 828761849185206420) (lf 963880279876485192) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441649815) (lf 7305604288900155785236) (lf 119311441649815) (lf 119311441649815)) (node (lf 3359035) (lf 8781623053369664536624) (lf 3359035) (lf 3359035))) (node (node (lf 5972877321) (lf 109964048269376) (lf 5972877321) (lf 5972877321)) (node (lf 69823216705591) (lf 136347898544234) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369781444) (lf 7969903248337021779988) (lf 15369781444) (lf 15369781444)) (lf 3285391)) (node (node (lf 12013887651) (lf 9150422824656682041388) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 7969822176946659196936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856913457) (lf 1071939182069088278) (lf 62129856913457) (lf 62129856913457)) (lf 98961684070411))) (node (node (node (lf 4899020805) (lf 12080021532) (lf 4899020805) (lf 4899020805)) (node (lf 16040452263) (lf 7896071256936496496698) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 747674510937079820) (lf 16040730831) (lf 16040730831)) (node (lf 3260687) (lf 7010591501604692099110) (lf 3260687) (lf 3260687))) (node (node (lf 14026940553) (lf 1080990361923141660) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841255) (lf 1035945568885194828) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401673) (lf 1071938082556870676) (lf 5973401673) (lf 5973401673)) (node (lf 3227975) (lf 8781541992974418231352) (lf 3227975) (lf 3227975))) (node (node (lf 85231410240267290920763402) (lf 126457259802696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356228145) (lf 6124985639985762959368) (lf 35738356228145) (lf 35738356228145)) (node (lf 135805189808295) (lf 7674539171474529533974) (lf 135805189808295) (lf 135805189808295)) (lf 3383707)) (node (node (lf 1026915284114751620) (lf 1116987274044571692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 7453376393276635529224) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 972862188887408666) (lf 2023651) (lf 2023651)) (lf 102263910137914)))) (node (node (node (node (lf 1138821) (lf 963880277192015879) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 1116991671688134708) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614661) (lf 6272559594774731063308) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781975) (lf 104460584468512) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000834017446539126980612) (lf 94566456066076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080969475564863632) (lf 1116998268757835840) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16174948497) (lf 7453340366678639755276) (lf 16174948497) (lf 16174948497)) (node (lf 3195173) (lf 7969786166841337839658) (lf 3195173) (lf 3195173))) (node (node (lf 5704687637) (lf 109963242962996) (lf 5704687637) (lf 5704687637)) (node (lf 8120705081) (lf 8456585300) (lf 8120705081) (lf 8120705081)) (node (lf 12913288357382577569822) (lf 7674638249566820237332) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3490133) (lf 8781587032269226901566) (lf 3490133) (lf 3490133))) (node (node (lf 2080595991) (lf 126458199326806) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 8781325793804024987656) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 8781442895090918227990) (lf 61030076604459) (lf 61030076604459)) (lf 11543863340))) (node (node (node (lf 872488965) (lf 136347495596043) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 8412553067204515938358) (lf 97318390292645) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 7453160222693544607756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1040505) (lf 118754235842592) (lf 1040505) (lf 1040505))) (node (node (lf 1302673) (lf 900825483422728220) (lf 1302673) (lf 1302673)) (node (lf 1482805) (lf 1116998269160849472) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 6272568606372032331796) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260721) (lf 7969849220534656024624) (lf 3260721) (lf 3260721))) (node (node (lf 963857191810515078) (lf 12214550582) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911276699) (lf 136347898544218) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789635) (lf 855765300040679444) (lf 15369789635) (lf 15369789635)) (node (lf 3506533) (lf 8781587036667273412678) (lf 3506533) (lf 3506533))) (node (node (lf 10625612834976808796176) (lf 15436071014) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 109964384813188) (lf 7969741112153366380552) (lf 109964384813188) (lf 109964384813188)) (node (lf 110621361578709332299202606) (lf 882787997316579350) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1032203))) (node (node (node (lf 11074183301) (lf 126452293746699) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 9150548930943806783542) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 855760899175350284) (lf 5436465223) (lf 5436465223)) (node (lf 3227913) (lf 7969849213937586257956) (lf 3227913) (lf 3227913))) (node (node (lf 3288473613) (lf 6040485916) (lf 3288473613) (lf 3288473613)) (node (lf 31339772698647) (lf 9150611991234194735176) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 693635713455046676) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244351) (lf 7969849224932702535736) (lf 3244351) (lf 3244351))) (node (node (lf 5972959253) (lf 12885639232) (lf 5972959253) (lf 5972959253)) (node (lf 106115691405487) (lf 630578716770140168) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369535652) (lf 7969930269934786052116) (lf 15369535652) (lf 15369535652)) (lf 3359091)) (node (node (lf 55528894341157) (lf 9150485875051465343020) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 7305766411889671651336) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507191877809) (lf 855768595756744730) (lf 132507191877809) (lf 132507191877809)) (lf 98962086723595))) (node (node (node (lf 900799099506311300) (lf 13422362652) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446957) (lf 9150485882748046737466) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 7969759128750899150860) (lf 14966972615) (lf 14966972615)) (node (lf 3277079) (lf 7674674288259443916838) (lf 3277079) (lf 3277079))) (node (node (lf 1812111379) (lf 8456585244) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 125351439925324) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901717) (lf 7010501419716539875348) (lf 8120901717) (lf 8120901717)) (node (lf 3408201) (lf 7969930289725995352120) (lf 3408201) (lf 3408201))) (node (node (lf 86871821664394) (lf 688204) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362477601) (lf 7305577260705321746440) (lf 4362477601) (lf 4362477601)) (node (lf 1108012517094375590) (lf 855766396733489174) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 98965375057948)) (node (node (lf 10847144907794593103878) (lf 837768493851426868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 8781541966586139164680) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859763) (lf 909820588183601184) (lf 1859763) (lf 1859763)) (lf 1116994971498381370))))) (node (node (node (node (node (lf 90117) (lf 105559156588555) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 900818886621462580) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 936823496263729160) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121147495) (lf 96764002959392) (lf 8121147495) (lf 8121147495))) (node (node (lf 221195) (lf 15301640220) (lf 221195) (lf 221195)) (node (lf 106114751783085) (lf 102263037788218) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396576851988690042896) (lf 792710507210866700) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195163) (lf 7231979452087373643814) (lf 3195163) (lf 3195163))) (node (node (lf 14161191059) (lf 109962706092076) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 136347898544204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885001) (lf 6789149498030877360148) (lf 16711885001) (lf 16711885001)) (node (lf 3457357) (lf 1071957873766760504) (lf 3457357) (lf 3457357))) (node (node (lf 18143888236557) (lf 16643981388) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272048) (lf 666607518621007880) (lf 106115624272048) (lf 106115624272048)) (node (lf 66528037642343) (lf 1071939182068498454) (lf 66528037642343) (lf 66528037642343)) (lf 105562444922908))) (node (node (node (lf 1204359) (lf 1117002667811340360) (lf 1204359) (lf 1204359)) (node (lf 837764100167843978) (lf 1026919679543509044) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119310502125705) (lf 7305577262904345001996) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121032793) (lf 909835981346619424) (lf 8121032793) (lf 8121032793))) (node (node (lf 94567463469188) (lf 98963160465436) (lf 94567463469188) (lf 94567463469188)) (node (lf 3557187603) (lf 963875881829974080) (lf 3557187603) (lf 3557187603)) (node (lf 6107619411) (lf 7969885229540465754124) (lf 6107619411) (lf 6107619411)) (node (lf 3309863) (lf 8781505956480817807402) (lf 3309863) (lf 3309863))) (node (node (lf 98966046916740) (lf 125356405981236) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565532897460) (lf 1035945568885227606) (lf 105565532897460) (lf 105565532897460)) (node (lf 122609909481630) (lf 7453313349478921994260) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359067) (lf 891820485338775620) (lf 3359067) (lf 3359067))) (node (node (lf 6375858207) (lf 15301640282) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 855758700152094728) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 7969822184643240591382) (lf 1957999) (lf 1957999)) (lf 13422911560))) (node (node (node (lf 2483134469) (lf 1117010364392734806) (lf 2483134469) (lf 2483134469)) (node (lf 96768634470564) (lf 864791189650931766) (lf 96768634470564) (lf 96768634470564)) (node (lf 13624688778) (lf 6789095450437302304780) (lf 13624688778) (lf 13624688778)) (node (lf 925761) (lf 6494019616045590200356) (lf 925761) (lf 925761))) (node (node (lf 1695883) (lf 109956263641116) (lf 1695883) (lf 1695883)) (node (lf 1387139475112755220) (lf 963880277192114248) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 103367511432038939215151126) (lf 7969669061156398088212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3424565) (lf 891809490222497840) (lf 3424565) (lf 3424565))) (node (node (lf 1543675913) (lf 12214845494) (lf 1543675913) (lf 1543675913)) (node (lf 102816283967642) (lf 1117019159479009382) (lf 102816283967642) (lf 102816283967642)) (node (lf 1876069) (lf 7969876226739257507860) (lf 1876069) (lf 1876069)) (node (lf 3342697) (lf 972888577166475338) (lf 3342697) (lf 3342697))) (node (node (lf 11208532131) (lf 16107159664) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 7453250292487068925960) (lf 1630279) (lf 1630279)) (node (lf 131957436235950) (lf 909809595080851478) (lf 131957436235950) (lf 131957436235950)) (lf 1116987274916986924))) (node (node (node (lf 319495) (lf 1117024658312331376) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 1035927978309894198) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 972854491231813644) (lf 7449731147) (lf 7449731147)) (node (lf 3244301) (lf 882795693897973796) (lf 3244301) (lf 3244301))) (node (node (lf 3288604689) (lf 8456405020) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 1117002666804592712) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 855765297221861396) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3359043) (lf 7674728341350577111096) (lf 3359043) (lf 3359043))) (node (node (lf 5972959241) (lf 136352327729216) (lf 5972959241) (lf 5972959241)) (node (lf 7084410014100092207262) (lf 7231754255613330292744) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808136231) (lf 972858890352525332) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 125906229436579) (lf 94566456393772) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 8781505937789120135176) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16174940336) (lf 972862187813208090) (lf 16174940336) (lf 16174940336)) (lf 900819990092513334)))) (node (node (node (node (lf 155659) (lf 1080969472745799744) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 900818889976905780) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 8781623031379431981064) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523800631) (lf 936849882931986464) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 16643981340) (lf 1269899) (lf 1269899)) (node (lf 132504104607917) (lf 9150666026733141884986) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716465226405969936) (lf 7453313345080875483148) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3326235) (lf 7453376409769309945894) (lf 3326235) (lf 3326235))) (node (node (lf 12013756563) (lf 125355869110316) (lf 12013756563) (lf 12013756563)) (node (lf 3825655861) (lf 1117010363385823316) (lf 3825655861) (lf 3825655861)) (node (lf 1558297154224275482) (lf 8781397857995132813332) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260753) (lf 8191237178713918963774) (lf 3260753) (lf 3260753))) (node (node (lf 1279038238836817932) (lf 15301640276) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033730115) (lf 7010438362724686807048) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227529) (lf 7453250300183650320406) (lf 62129454227529) (lf 62129454227529)) (lf 9328869404))) (node (node (node (lf 1335435) (lf 126450682920971) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 98964503085108) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013001) (lf 8191020978444014092300) (lf 119311039013001) (lf 119311039013001)) (node (lf 16712122584) (lf 936859778536783904) (lf 16712122584) (lf 16712122584))) (node (node (lf 385035) (lf 837769590141796380) (lf 385035) (lf 385035)) (node (lf 12148170915) (lf 1026926276613275712) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 936825695286984716) (lf 46734814781461) (lf 46734814781461)) (node (lf 3309867) (lf 7010591507102250238000) (lf 3309867) (lf 3309867))) (node (node (lf 5838725143) (lf 12080627764) (lf 5838725143) (lf 5838725143)) (node (lf 136352328261812) (lf 1035945570495938646) (lf 136352328261812) (lf 136352328261812)) (node (lf 1777873) (lf 828743702276407316) (lf 1777873) (lf 1777873)) (node (lf 3162463) (lf 972885278631592004) (lf 3162463) (lf 3162463))) (node (node (lf 12819095703) (lf 1032282) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 936823494652723208) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856897071) (lf 7674701301061115166742) (lf 62129856897071) (lf 62129856897071)) (lf 14362402902))) (node (node (node (lf 9463472261) (lf 9329000538) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 9150449851752004452406) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 7453178237092054122508) (lf 42336231399437) (lf 42336231399437)) (node (lf 3252619) (lf 7010555471708161441828) (lf 3252619) (lf 3252619))) (node (node (lf 1433759) (lf 1026930672914726940) (lf 1433759) (lf 1433759)) (node (lf 101716973625493) (lf 109959619182664) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 6789095454835348815892) (lf 122610110881991) (lf 122610110881991)) (node (lf 3359031) (lf 7969930285327948841008) (lf 3359031) (lf 3359031))) (node (node (lf 3825475607) (lf 12483117114) (lf 3825475607) (lf 3825475607)) (node (lf 69823350956091) (lf 1117019159881777254) (lf 69823350956091) (lf 69823350956091)) (node (lf 1603336999258325028) (lf 891794097059708948) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162479) (lf 1071971067906293840) (lf 3162479) (lf 3162479))) (node (node (lf 11476983971) (lf 7084369473998944649260) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 7231952413996934955016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407076245678) (lf 972859989864153110) (lf 131407076245678) (lf 131407076245678)) (lf 837768496066019380))) (node (node (node (lf 1368199) (lf 136347898544139) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 1116992771602710582) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 738667311682322444) (lf 14027448523) (lf 14027448523)) (node (lf 3162383) (lf 6789194543922755797030) (lf 3162383) (lf 3162383))) (node (node (lf 11879456909) (lf 136347495645212) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 1117002667207360584) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 936830091722489876) (lf 48934106603593) (lf 48934106603593)) (node (lf 3342661) (lf 7674737348549831868472) (lf 3342661) (lf 3342661))) (node (node (lf 10330573028832359645192) (lf 117661166649416) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 864796144030826654) (lf 5534689829625983565832) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805726941383) (lf 693636808134836246) (lf 135805726941383) (lf 135805726941383)) (lf 3219847)) (node (node (lf 125906229436549) (lf 94566456442924) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 7969876220142187741192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811059) (lf 7969849208440028119066) (lf 811059) (lf 811059)) (lf 100064887128118)))) (node (node (node (node (lf 548899) (lf 105562176995392) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 1035926877187506228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874249) (lf 666609712812425228) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712130791) (lf 882809985133166624) (lf 16712130791) (lf 16712130791))) (node (node (lf 42334217805837) (lf 963864884028997660) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564880044) (lf 900825484630753344) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16174948553) (lf 8781478918390379118604) (lf 16174948553) (lf 16174948553)) (node (lf 3522845) (lf 8781587019075087368230) (lf 3522845) (lf 3522845))) (node (node (lf 5704425491) (lf 11543756844) (lf 5704425491) (lf 5704425491)) (node (lf 4362543157) (lf 125352782102612) (lf 4362543157) (lf 4362543157)) (node (lf 69825364451415) (lf 7674611227969055965204) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391829) (lf 8781541996272953114686) (lf 3391829) (lf 3391829))) (node (node (lf 2214846487) (lf 1032276) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 7674521149379438624776) (lf 13624713411) (lf 13624713411)) (node (lf 13282196222757368004680) (lf 7305703369191469744150) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 136348770959388))) (node (node (node (lf 1597603) (lf 126450682986507) (lf 1597603) (lf 1597603)) (node (lf 1351106279510458380) (lf 7379535399074901999670) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 972891882211819656) (lf 675616912067182604) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8523604031) (lf 972891874627551264) (lf 8523604031) (lf 8523604031))) (node (node (lf 81605370723245044590002182) (lf 100064014286876) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 105561572851776) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 5682272796012252938260) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178801) (lf 7231979457584931782704) (lf 3178801) (lf 3178801))) (node (node (lf 118209782145171) (lf 12214435894) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629402) (lf 1117010363788755030) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181475939) (lf 7674701299961603538964) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 8781560015069509140550) (lf 3514795) (lf 3514795))) (node (node (lf 2214830097) (lf 15301853284) (lf 2214830097) (lf 2214830097)) (node (lf 125907571876035) (lf 6493992579054663139336) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438291503) (lf 7453367393773962166294) (lf 69826438291503) (lf 69826438291503)) (lf 16107044875))) (node (node (node (lf 10000375941) (lf 125353654567012) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 1116992771199762486) (lf 7449485359) (lf 7449485359)) (node (lf 1495239061920055308) (lf 765688905285763084) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3547567) (lf 7231979450987862016036) (lf 3547567) (lf 3547567))) (node (node (lf 1187857) (lf 131948912148508) (lf 1187857) (lf 1187857)) (node (lf 99517749035156) (lf 1117002666804461640) (lf 99517749035156) (lf 99517749035156)) (node (lf 135804250415255) (lf 7453178241490100633620) (lf 135804250415255) (lf 135804250415255)) (node (lf 3440955) (lf 7231979461982978293816) (lf 3440955) (lf 3440955))) (node (node (lf 5973155863) (lf 12885524544) (lf 5973155863) (lf 5973155863)) (node (lf 96111964126363120197550110) (lf 1117024657439916144) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369781412) (lf 8191264177221939052564) (lf 15369781412) (lf 15369781412)) (lf 3309935)) (node (node (lf 15235113123) (lf 837764097147093036) (lf 15235113123) (lf 15235113123)) (node (lf 118210990497987) (lf 828737105206640648) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129856716849) (lf 747682203089240090) (lf 62129856716849) (lf 62129856716849)) (lf 98965375320116))) (node (node (node (lf 9740205138888510980100) (lf 12214255644) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 8412580091001303466042) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 8781397853597086302220) (lf 13893198023) (lf 13893198023)) (node (lf 3293455) (lf 7231952430489609371686) (lf 3293455) (lf 3293455))) (node (node (lf 14027202705) (lf 1117019159478976540) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 1117010363385823308) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901719) (lf 6272631656766815633428) (lf 8120901719) (lf 8120901719)) (node (lf 3260743) (lf 7674755362948341383224) (lf 3260743) (lf 3260743))) (node (node (lf 85232590957989897477251082) (lf 131954818023496) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356228129) (lf 6789068426640514777096) (lf 35738356228129) (lf 35738356228129)) (node (lf 1108016365720846534) (lf 693636812966674454) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1138716)) (node (node (lf 1026919682161262724) (lf 819754093865517108) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 7674737322161552801800) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 765703198936973344) (lf 2023635) (lf 2023635)) (lf 102263910203450)))) (node (node (node (node (lf 1204357) (lf 963880280480464968) (lf 1204357) (lf 1204357)) (node (lf 102815948431523) (lf 98964502904884) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502125765) (lf 6493920523659648335884) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781943) (lf 891820483057057824) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000834017453136398098442) (lf 819754091852234780) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1466419) (lf 105561572606016) (lf 1466419) (lf 1466419)) (node (lf 1080978823360086160) (lf 7969849200743446724620) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3162407) (lf 792726999885283370) (lf 3162407) (lf 3162407))) (node (node (lf 46732801187861) (lf 12080218164) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 1117024657037197396) (lf 106115288719541) (lf 106115288719541)) (node (lf 12913288357382309134366) (lf 792714905257377812) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3539285) (lf 972881980096708670) (lf 3539285) (lf 3539285))) (node (node (lf 4228112411) (lf 14362165334) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 693629111553441800) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098570) (lf 7010591492808599076886) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 12080701492))) (node (node (node (lf 1409359877) (lf 136348770959444) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 8486340043499488362550) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291179273090748661770) (lf 7674521151578461880332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1040497) (lf 1071975465952673824) (lf 1040497) (lf 1040497))) (node (node (lf 1433745) (lf 105558753935388) (lf 1433745) (lf 1433745)) (node (lf 1387139475112869924) (lf 109956800544840) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775720983) (lf 6789077440436839301140) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309873) (lf 855780693203468336) (lf 3309873) (lf 3309873))) (node (node (lf 963870385950048390) (lf 125356540198966) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911211163) (lf 1035953265735155812) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 8781505944386189901844) (lf 15369789603) (lf 15369789603)) (node (lf 3539301) (lf 8191327255104513048646) (lf 3539301) (lf 3539301))) (node (node (lf 1335331) (lf 16107044970) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 8781397851398063046664) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110621361574202983892762670) (lf 7453376400973216923670) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1138814))) (node (node (node (lf 13221666949) (lf 136347495776267) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 963870384271835190) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 882782497342226444) (lf 6376005711) (lf 6376005711)) (node (lf 3293449) (lf 8191210142822503530532) (lf 3293449) (lf 3293449))) (node (node (lf 5435957261) (lf 126450682986524) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 1035937872572366920) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 8781343814799604269076) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277119) (lf 8191210153817619808312) (lf 3277119) (lf 3277119))) (node (node (lf 3825377289) (lf 125357211287616) (lf 3825377289) (lf 3825377289)) (node (lf 106115691405471) (lf 6051162634893771505672) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 8191291198819703324692) (lf 1892455) (lf 1892455)) (lf 3424627)) (node (node (lf 10773132750418740527108) (lf 900814491930394668) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023060679) (lf 7674701293364533772296) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175186128) (lf 882790193923620890) (lf 16175186128) (lf 16175186128)) (lf 98965375369268))) (node (node (node (lf 109960357789828) (lf 622620) (lf 109960357789828) (lf 109960357789828)) (node (lf 62125695672337) (lf 900822188511789114) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 765688909446594572) (lf 16040714439) (lf 16040714439)) (node (lf 3293463) (lf 7969822193439333613606) (lf 3293463) (lf 3293463))) (node (node (lf 1812127763) (lf 1117024657037197340) (lf 1812127763) (lf 1812127763)) (node (lf 135801968320663) (lf 1117018059967332428) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901705) (lf 7231862348601457147924) (lf 8120901705) (lf 8120901705)) (node (lf 3162443) (lf 936849884542795832) (lf 3162443) (lf 3162443))) (node (node (lf 102265185853578) (lf 14362001484) (lf 102265185853578) (lf 102265185853578)) (node (lf 106115691389105) (lf 7453151213295266594824) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720617126) (lf 891795194289324054) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 100059182235659)) (node (node (lf 10847144912192639614982) (lf 7379562419573154644020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 7674755336560062316552) (lf 44535120453641) (lf 44535120453641)) (node (lf 1728691) (lf 936842186350477344) (lf 1728691) (lf 1728691)) (lf 102263910547514))))) (node (node (node (node (node (lf 155653) (lf 105562445135936) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 900818887158333492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874309) (lf 8781587002582412951560) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121147479) (lf 1071953475719790624) (lf 8121147479) (lf 8121147479))) (node (node (lf 352267) (lf 15435874332) (lf 352267) (lf 352267)) (node (lf 132503030849709) (lf 963872583295090746) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 8781442889593360089100) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3244315) (lf 7674701309857208188966) (lf 3244315) (lf 3244315))) (node (node (lf 10403111059) (lf 11543347244) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 117653784674388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006221000) (lf 7010510426915794632724) (lf 136354006221000) (lf 136354006221000)) (node (lf 3178833) (lf 7305793463174249873470) (lf 3178833) (lf 3178833))) (node (node (lf 15944730714125) (lf 1032268) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953518256) (lf 675614713043927048) (lf 12953518256) (lf 12953518256)) (node (lf 62129454243913) (lf 7010501420816051503126) (lf 62129454243913) (lf 62129454243913)) (lf 9328754716))) (node (node (node (lf 1335431) (lf 109960223506504) (lf 1335431) (lf 1335431)) (node (lf 837765199679471754) (lf 1035926878798266420) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311039013061) (lf 7453151215494289850380) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121032761) (lf 936857579513495584) (lf 8121032761) (lf 8121032761))) (node (node (lf 253969) (lf 1080962874132037660) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 1080969471202115648) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 891789699013197836) (lf 14430134467) (lf 14430134467)) (node (lf 3326247) (lf 7969876238833885413418) (lf 3326247) (lf 3326247))) (node (node (lf 98966046916740) (lf 126455917625396) (lf 98966046916740) (lf 98966046916740)) (node (lf 1116998273120780468) (lf 1080981565830021206) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827033) (lf 7674674278363839266836) (lf 1827033) (lf 1827033)) (node (lf 3440987) (lf 7969930296323065118788) (lf 3440987) (lf 3440987))) (node (node (lf 10671579287) (lf 15435874394) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692867) (lf 882780298318970888) (lf 46734143692867) (lf 46734143692867)) (node (lf 62129856929895) (lf 828744801788035094) (lf 62129856929895) (lf 62129856929895)) (lf 1138764))) (node (node (node (lf 4630618117) (lf 117656200593419) (lf 4630618117) (lf 4630618117)) (node (lf 96768634470540) (lf 7896071254737473241142) (lf 96768634470540) (lf 96768634470540)) (node (lf 113263322349706) (lf 7010456379322219577356) (lf 113263322349706) (lf 113263322349706)) (node (lf 3162371) (lf 7010528450110397169700) (lf 3162371) (lf 3162371))) (node (node (lf 1302663) (lf 109956800512028) (lf 1302663) (lf 1302663)) (node (lf 101716973740197) (lf 109958277005384) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 675621314945531924) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3473717) (lf 8781541988576371720240) (lf 3473717) (lf 3473717))) (node (node (lf 3825393685) (lf 105565599039546) (lf 3825393685) (lf 3825393685)) (node (lf 855786745484361882) (lf 126452293779558) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731139018789) (lf 882786897804951572) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359083) (lf 1071967769371410506) (lf 3359083) (lf 3359083))) (node (node (lf 11476967587) (lf 16644030584) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 7969759126551875895304) (lf 47833655337027) (lf 47833655337027)) (node (lf 1080995317645164718) (lf 7969930271034297679894) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 94567060717612))) (node (node (node (lf 581639) (lf 131950456062064) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 1080963973644107830) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 76972793528332) (lf 6375989319) (lf 6375989319)) (node (lf 3260685) (lf 972867686445547556) (lf 3260685) (lf 3260685))) (node (node (lf 5436088337) (lf 117653784674332) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 109959619362888) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 882786895388737556) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178821) (lf 7969876246530466807864) (lf 3178821) (lf 3178821))) (node (node (lf 5973155873) (lf 12885934144) (lf 5973155873) (lf 5973155873)) (node (lf 864796144299327662) (lf 7453115184498247565320) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 131407143526599) (lf 8781623037976501747732) (lf 131407143526599) (lf 131407143526599)) (lf 3473785)) (node (node (lf 99517413499013) (lf 9150548925446248644652) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 7305793433487435923464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974931) (lf 84669374922778) (lf 974931) (lf 974931)) (lf 100061195714571)))) (node (node (node (node (lf 286731) (lf 1080969473014235200) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 98963160662068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 1071931485487693832) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798679) (lf 972878680487821344) (lf 7986798679) (lf 7986798679))) (node (node (lf 1400971) (lf 1032220) (lf 1400971) (lf 1400971)) (node (lf 132503030833297) (lf 1116994970625966138) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448521) (lf 7674674273965792755724) (lf 14027448521) (lf 14027448521)) (node (lf 3375389) (lf 909818391173873702) (lf 3375389) (lf 3375389))) (node (node (lf 14161240211) (lf 126455380754476) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 117656200593492) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558295504352788506) (lf 6494019607249497178132) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293521) (lf 882809987549134910) (lf 3293521) (lf 3293521))) (node (node (lf 1279039888305586188) (lf 868436) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033746499) (lf 7231799291609604079624) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738633) (lf 765694407004733462) (lf 66527500738633) (lf 66527500738633)) (lf 126450682527755))) (node (node (node (lf 1597579) (lf 9329000524) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 9150666023434607001652) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211819716) (lf 666609717644263436) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16712122552) (lf 972888576092618784) (lf 16712122552) (lf 16712122552))) (node (node (lf 385031) (lf 864791188308672540) (lf 385031) (lf 385031)) (node (lf 12148170899) (lf 1035933475868033088) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 8781587004781436207116) (lf 48933972254741) (lf 48933972254741)) (node (lf 3457325) (lf 7231952435987167510576) (lf 3457325) (lf 3457325))) (node (node (lf 5838921751) (lf 102266795671606) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 1080981565830152278) (lf 1531963) (lf 1531963)) (node (lf 14899937488) (lf 7231979442191768993812) (lf 14899937488) (lf 14899937488)) (node (lf 3277151) (lf 8781623064364780814404) (lf 3277151) (lf 3277151))) (node (node (lf 14966579351) (lf 126459138850916) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 972852292208558088) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438324327) (lf 7969849206241004863510) (lf 69826438324327) (lf 69826438324327)) (lf 15436177510))) (node (node (node (lf 10000343173) (lf 136348502523994) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 9150485880549023481910) (lf 3288719403) (lf 3288719403)) (node (lf 44535388872717) (lf 7674539165976971395084) (lf 44535388872717) (lf 44535388872717)) (node (lf 3318163) (lf 7969786163542802956324) (lf 3318163) (lf 3318163))) (node (node (lf 1695903) (lf 1035937872303685660) (lf 1695903) (lf 1695903)) (node (lf 101167217918116) (lf 963880278534307912) (lf 101167217918116) (lf 101167217918116)) (node (lf 122610110881943) (lf 7010456383720266088468) (lf 122610110881943) (lf 122610110881943)) (node (lf 3424567) (lf 8781587024572645507120) (lf 3424567) (lf 3424567))) (node (node (lf 5972959255) (lf 136351925076026) (lf 5972959255) (lf 5972959255)) (node (lf 69823350956087) (lf 1117024657037197418) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603338648727093284) (lf 8781541973183208931348) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244399) (lf 999917871512141912) (lf 3244399) (lf 3244399))) (node (node (lf 12013854883) (lf 819749698637578284) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 7305739390291907379208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974385) (lf 8781623039076013375510) (lf 1974385) (lf 1974385)) (lf 900818890580885556))) (node (node (node (lf 1630343) (lf 136348771008632) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 7379562422871689527354) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 6789149493632830849036) (lf 14027448519) (lf 14027448519)) (node (lf 3211535) (lf 7010555472807673069606) (lf 3211535) (lf 3211535))) (node (node (lf 14026940557) (lf 8456454172) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669479) (lf 136347495596108) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 972858889278324756) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162439) (lf 7969885253729721565240) (lf 3162439) (lf 3162439))) (node (node (lf 1269787) (lf 13422510152) (lf 1269787) (lf 1269787)) (node (lf 860289795624386718) (lf 5682263782215928414216) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 135805726941351) (lf 6789095455934860443670) (lf 135805726941351) (lf 135805726941351)) (lf 3416479)) (node (node (lf 810742502000967812) (lf 94566456573996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 882780300735184904) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 7969876230037792391194) (lf 679987) (lf 679987)) (lf 1116992772206690358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960491532360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 98963160727604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745161) (lf 6051198665889813790732) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712130775) (lf 936853181466918944) (lf 16712130775) (lf 16712130775))) (node (node (lf 80999653353768227677749252) (lf 1080958476085461020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080961229026328720) (lf 9150485886046581620800) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027399313) (lf 7231979437793722482700) (lf 14027399313) (lf 14027399313)) (node (lf 3244321) (lf 972868785957175334) (lf 3244321) (lf 3244321))) (node (node (lf 3557007381) (lf 100067638165556) (lf 3557007381) (lf 3557007381)) (node (lf 66524816023605) (lf 126452293746772) (lf 66524816023605) (lf 66524816023605)) (node (lf 69825364418639) (lf 765693307493105684) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424597) (lf 7969930293024530235454) (lf 3424597) (lf 3424597))) (node (node (lf 4228128799) (lf 14362034262) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 7969669054559328321544) (lf 14161584323) (lf 14161584323)) (node (lf 13282196226605860044872) (lf 7674638250666331865110) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 9060728860))) (node (node (node (lf 7158066364012550996100) (lf 9329000532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351104630041640972) (lf 837769591886659638) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 972891882211803272) (lf 6789077436038792790028) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 69826438225983) (lf 114356189265952) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187979) (lf 864793387331960860) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 9150666030031676768320) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 675621310113693716) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211569) (lf 7305766433879904206896) (lf 3211569) (lf 3211569))) (node (node (lf 118209782210711) (lf 12214501430) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414162721943142426) (lf 1117024657037197402) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 7969849205141493235732) (lf 7181492323) (lf 7181492323)) (node (lf 3391845) (lf 7969930297422576746566) (lf 3391845) (lf 3391845))) (node (node (lf 4362346525) (lf 131956831289446) (lf 4362346525) (lf 4362346525)) (node (lf 125907571875973) (lf 6789149491433807593480) (lf 125907571875973) (lf 125907571875973)) (node (lf 110620845065368920025317422) (lf 7674728322658879438870) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 16644137080))) (node (node (node (lf 11074117765) (lf 1117018059967332363) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 100064014532662) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 792710503452639244) (lf 1695823) (lf 1695823)) (node (lf 3178761) (lf 7305766427282834440228) (lf 3178761) (lf 3178761))) (node (node (lf 1140957193) (lf 8456339484) (lf 1140957193) (lf 1140957193)) (node (lf 101167217803412) (lf 109959619231816) (lf 101167217803412) (lf 101167217803412)) (node (lf 122609976631495) (lf 7674539170375017906196) (lf 122609976631495) (lf 122609976631495)) (node (lf 3506491) (lf 7305766438277950718008) (lf 3506491) (lf 3506491))) (node (node (lf 2214764553) (lf 12885590080) (lf 2214764553) (lf 2214764553)) (node (lf 96114251522628260181950494) (lf 5460866824533992112136) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 125909249589412) (lf 909808495569223700) (lf 125909249589412) (lf 125909249589412)) (lf 3342703)) (node (node (lf 8338730055520019054755) (lf 9150449846254446313516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 8781478916191355863048) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584161873) (lf 765696601867157530) (lf 7584161873) (lf 7584161873)) (lf 963869282075574283))) (node (node (node (lf 79174032212100) (lf 12482723868) (lf 79174032212100) (lf 79174032212100)) (node (lf 1450033) (lf 8486367067296275890234) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 7010528436916257636364) (lf 14966972619) (lf 14966972619)) (node (lf 3326223) (lf 7305739406784581795878) (lf 3326223) (lf 3326223))) (node (node (lf 936845489248239752) (lf 126452293746716) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 100617327796375) (lf 117656200593484) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 6493992585651732906004) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293511) (lf 909828286778523704) (lf 3293511) (lf 3293511))) (node (node (lf 85232590957989897410068490) (lf 136352864600136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 7010429355525432049672) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 792716001010778134) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 94567328481308)) (node (node (lf 1026919682631049348) (lf 819754095341912116) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 40136939708425) (lf 7969885227341442498568) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 828753594659684384) (lf 2023603) (lf 2023603)) (lf 102263910252602)))) (node (node (node (node (lf 1335429) (lf 109960491647048) (lf 1335429) (lf 1335429)) (node (lf 6862972516324592599178) (lf 963869283418030132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 110514274869385) (lf 6789068428839538032652) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577650871) (lf 936856480001851424) (lf 16577650871) (lf 16577650871))) (node (node (lf 774698310208405636) (lf 864790088797028380) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 963875879145603136) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 855760901994168332) (lf 1728595) (lf 1728595)) (node (lf 3211559) (lf 828755796904312874) (lf 3211559) (lf 3211559))) (node (node (lf 98966046916740) (lf 12080283700) (lf 98966046916740) (lf 98966046916740)) (node (lf 136901614297269) (lf 131949851967572) (lf 136901614297269) (lf 136901614297269)) (node (lf 105785658223678075989245982) (lf 7010591491709087449108) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359063) (lf 1071961172301643838) (lf 3359063) (lf 3359063))) (node (node (lf 6375596059) (lf 131955757547606) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 7969687068957837836296) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098538) (lf 7231952421693516349462) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 12080734260))) (node (node (node (lf 2483101701) (lf 9060728916) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 9150422830154240180278) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385788735498) (lf 675616916899020812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1040449) (lf 130849266532384) (lf 1040449) (lf 1040449))) (node (node (lf 1695889) (lf 105559156588572) (lf 1695889) (lf 1695889)) (node (lf 1387139475112869908) (lf 109958276939848) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48934106488855) (lf 7010438369321756573716) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326257) (lf 8781505959779352690736) (lf 3326257) (lf 3326257))) (node (node (lf 963870386419851398) (lf 126456051843126) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 104466155454634) (lf 9150621013826612281444) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504007363) (lf 7305793440084505690132) (lf 15504007363) (lf 15504007363)) (node (lf 3178857) (lf 972886378143219782) (lf 3178857) (lf 3178857))) (node (node (lf 2617548835) (lf 16643981418) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 6494019600652427411464) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507192058063) (lf 7674737329858134196246) (lf 132507192058063) (lf 132507192058063)) (lf 94567328858156))) (node (node (node (lf 13221798021) (lf 136348770959466) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 100064014581814) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 891789696731185164) (lf 7449747535) (lf 7449747535)) (node (lf 3326217) (lf 855774096133701668) (lf 3326217) (lf 3326217))) (node (node (lf 2214731785) (lf 7114227740) (lf 2214731785) (lf 2214731785)) (node (lf 93696104730989123407855638) (lf 8855473093253559795784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 747678904554356756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309887) (lf 855785091249979448) (lf 3309887) (lf 3309887))) (node (node (lf 5972860937) (lf 126456722931776) (lf 5972860937) (lf 5972860937)) (node (lf 106115691372719) (lf 6272523563778688778248) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029942616135) (lf 936830093333495828) (lf 61029942616135) (lf 61029942616135)) (lf 3506547)) (node (node (lf 10773348923200854310916) (lf 1116987273641558060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486173379) (lf 7969849198544423469064) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175186096) (lf 891797393312579610) (lf 16175186096) (lf 16175186096)) (lf 98965375500340))) (node (node (node (lf 109960827576454) (lf 688156) (lf 109960827576454) (lf 109960827576454)) (node (lf 11215908654132681342992) (lf 1116994970222952506) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 6789194529629104635916) (lf 16040845519) (lf 16040845519)) (node (lf 3326231) (lf 8191183122324250886182) (lf 3326231) (lf 3326231))) (node (node (lf 10134659219) (lf 131949851967516) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 8456585292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 7305649324896429572116) (lf 14564384969) (lf 14564384969)) (node (lf 3195211) (lf 972878681561825336) (lf 3195211) (lf 3195211))) (node (node (lf 102264984453258) (lf 15301640268) (lf 102264984453258) (lf 102264984453258)) (node (lf 106115624272048) (lf 7674512142180183867400) (lf 106115624272048) (lf 106115624272048)) (node (lf 62129454243941) (lf 936831191234117654) (lf 62129454243941) (lf 62129454243941)) (lf 100064886702108)) (node (node (lf 10847144912193109417990) (lf 864790091615698996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745223) (lf 7969903241739952013320) (lf 57730333745223) (lf 57730333745223)) (node (lf 135255098540210) (lf 882802288551657504) (lf 135255098540210) (lf 135255098540210)) (lf 900825487650652224))))) (node (node (node (node (node (lf 286725) (lf 1035933474257109003) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 900818888634728500) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 8191327221019652587528) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147447) (lf 855785088431357984) (lf 8121147447) (lf 8121147447))) (node (node (lf 614411) (lf 868380) (lf 614411) (lf 614411)) (node (lf 132504104607919) (lf 1026922978078392378) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716465226540220432) (lf 7010591487311040937996) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3277083) (lf 855775195645329446) (lf 3277083) (lf 3277083))) (node (node (lf 12013723795) (lf 11543412780) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 117654858416212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 7674593213570546450452) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211601) (lf 7674728344649111994430) (lf 3211601) (lf 3211601))) (node (node (lf 18143888187405) (lf 14362001492) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 6124994647185017716744) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 6789149499130388987926) (lf 66527500755017) (lf 66527500755017)) (lf 5637373963))) (node (node (node (lf 1597575) (lf 109960491941960) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 1080962874132480052) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 7674512144379207122956) (lf 114912455598217) (lf 114912455598217)) (node (lf 13872496543862660726840) (lf 108858631045152) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 385041) (lf 1116991671687872540) (lf 385041) (lf 385041)) (node (lf 12282405043) (lf 1116998268757950528) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 8781541968785162420236) (lf 14430134419) (lf 14430134419)) (node (lf 3195179) (lf 882798992432857130) (lf 3195179) (lf 3195179))) (node (node (lf 12080816260) (lf 131953475846196) (lf 12080816260) (lf 12080816260)) (node (lf 136351858475188) (lf 1026938369899003990) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827025) (lf 7969822183543728963604) (lf 1827025) (lf 1827025)) (node (lf 3473755) (lf 936856481612562500) (lf 3473755) (lf 3473755))) (node (node (lf 12819095707) (lf 868442) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 891787497707929608) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574827) (lf 8781478923887937257494) (lf 69826572574827) (lf 69826572574827)) (lf 1106004))) (node (node (node (lf 4630683653) (lf 125353654517850) (lf 4630683653) (lf 4630683653)) (node (lf 95119165653132) (lf 8412580088802280210486) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535388921925) (lf 7231817308207136849932) (lf 44535388921925) (lf 44535388921925)) (node (lf 3187075) (lf 7969759141945038684196) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 963880277192015900) (lf 1433735) (lf 1433735)) (node (lf 101716973740181) (lf 1080973869248577608) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 6125012668180596998164) (lf 119311441748167) (lf 119311441748167)) (node (lf 3506485) (lf 909823888732012592) (lf 3506485) (lf 3506485))) (node (node (lf 5972877333) (lf 12482936890) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 9150666050922397696102) (lf 1564735) (lf 1564735)) (node (lf 1603338648727339076) (lf 7674737328758622568468) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3457387) (lf 972891875701358672) (lf 3457387) (lf 3457387))) (node (node (lf 12013838499) (lf 810742499382820908) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 765686710423339016) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436039342) (lf 936831192845123606) (lf 131957436039342) (lf 131957436039342)) (lf 94567329153068))) (node (node (node (lf 1122439) (lf 131950724497520) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 100064014712886) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 7010501415318493364236) (lf 7449731143) (lf 7449731143)) (node (lf 3293453) (lf 6789167522324991524902) (lf 3293453) (lf 3293453))) (node (node (lf 5436219409) (lf 1117010363385823260) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 9150666034429723279432) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 891794094777696276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195205) (lf 882806689014251576) (lf 3195205) (lf 3195205))) (node (node (lf 5973155849) (lf 13422395464) (lf 5973155849) (lf 5973155849)) (node (lf 864796144299327646) (lf 7674476113383164837896) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 131407143526567) (lf 999880488116797460) (lf 131407143526567) (lf 131407143526567)) (lf 3539321)) (node (node (lf 125906229502117) (lf 963864886713696300) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 7453367386077380771848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974899) (lf 6789149501329412243482) (lf 974899) (lf 974899)) (lf 100064886947894)))) (node (node (node (node (lf 548875) (lf 1116998269764829248) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1116991671688069172) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 5534689831825006821388) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798647) (lf 101162049536032) (lf 7986798647) (lf 7986798647))) (node (node (lf 1663115) (lf 819749693805658140) (lf 1663115) (lf 1663115)) (node (lf 132504104607889) (lf 900825484228100160) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595529) (lf 8191183108030599725068) (lf 132505178595529) (lf 132505178595529)) (node (lf 3440925) (lf 8781559997477323096102) (lf 3440925) (lf 3440925))) (node (node (lf 7748434236364146507923) (lf 11543593004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 136347495645268) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 7305676346494193844244) (lf 1826911) (lf 1826911)) (node (lf 3342673) (lf 7674737351848366751806) (lf 3342673) (lf 3342673))) (node (node (lf 1302559) (lf 16107044948) (lf 1302559) (lf 1302559)) (node (lf 97322144410151951708749891) (lf 7305586267904576503816) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66528037642313) (lf 7010555464011580047382) (lf 66528037642313) (lf 66528037642313)) (lf 126453166161948))) (node (node (node (lf 1335443) (lf 136348770959436) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1080962875072053300) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 8781316788803793485836) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905708208312) (lf 111057654333472) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 647199) (lf 100061195714588) (lf 647199) (lf 647199)) (node (lf 12550856883) (lf 1080969471202246720) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522516036) (lf 999876090070286348) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3506477) (lf 7674674293757002055728) (lf 3506477) (lf 3506477))) (node (node (lf 84023517546408279781031942) (lf 105565330604086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 117656200757334) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 7305766418486741418004) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 1071964470836527172) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 131956697071716) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 74773770272776) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076833839) (lf 855766399552307222) (lf 61030076833839) (lf 61030076833839)) (lf 1138794))) (node (node (node (lf 11074084997) (lf 136347495645195) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 900819989488533558) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920104516) (lf 7969687071156861091852) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3350935) (lf 792723701350400036) (lf 3350935) (lf 3350935))) (node (node (lf 1695919) (lf 1117002666804314140) (lf 1695919) (lf 1695919)) (node (lf 101167217918100) (lf 9150548940839411433544) (lf 101167217918100) (lf 101167217918100)) (node (lf 135804250415303) (lf 7231817312605183361044) (lf 135804250415303) (lf 135804250415303)) (node (lf 3522871) (lf 972874283515314224) (lf 3522871) (lf 3522871))) (node (node (lf 3825393673) (lf 12483280954) (lf 3825393673) (lf 3825393673)) (node (lf 69823350956063) (lf 131949851967594) (lf 69823350956063) (lf 69823350956063)) (node (lf 125909316706469) (lf 7674755343157132083220) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260783) (lf 1071975465952804952) (lf 3260783) (lf 3260783))) (node (node (lf 15235080355) (lf 7084387488397454164012) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 7674674271766769500168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856913489) (lf 999881587628425238) (lf 62129856913489) (lf 62129856913489)) (lf 98965375254580))) (node (node (node (lf 1122313) (lf 11543085084) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 864793388674187322) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 7010510422517748121612) (lf 14966989007) (lf 14966989007)) (node (lf 3244303) (lf 8781442903887011250214) (lf 3244303) (lf 3244303))) (node (node (lf 11879456905) (lf 125352782102556) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669463) (lf 8456405068) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 81370840039444) (lf 5973401685) (lf 5973401685)) (node (lf 3211591) (lf 891813888269008952) (lf 3211591) (lf 3211591))) (node (node (lf 50031738724379) (lf 125357748158536) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 666607513789169672) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 7010456384819777716246) (lf 131407143297191) (lf 131407143297191)) (lf 3359103)) (node (node (lf 1026919682631049378) (lf 9150666019036560490540) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453701) (lf 8781532959386884407304) (lf 44535120453701) (lf 44535120453701)) (node (lf 1666396739890462770) (lf 882790196339834906) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 864793392365174842)))) (node (node (node (node (lf 1106053) (lf 109960223162440) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 1080962874132299828) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485877828) (lf 6124985642184786214924) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712130743) (lf 999903577189629984) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000833945388945089052676) (lf 1116987273641295900) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080969475564880016) (lf 900825487046672448) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 132505178546321) (lf 7305766414088694906892) (lf 132505178546321) (lf 132505178546321)) (node (lf 3277089) (lf 7010555475006696325162) (lf 3277089) (lf 3277089))) (node (node (lf 5704491029) (lf 105565196386356) (lf 5704491029) (lf 5704491029)) (node (lf 8120639541) (lf 136347495776340) (lf 8120639541) (lf 8120639541)) (node (lf 12913148743045081579550) (lf 7010555462912068419604) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473749) (lf 936853183077679166) (lf 3473749) (lf 3473749))) (node (node (lf 6375612447) (lf 125358687682646) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 675614717875765256) (lf 15235326147) (lf 15235326147)) (node (lf 13282196226605860028488) (lf 792716004769005590) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 8455946251))) (node (node (node (lf 1089541) (lf 136348502523988) (lf 1089541) (lf 1089541)) (node (lf 1351106279510409228) (lf 7896044233139708969014) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 58829979623499) (lf 7231799293808627335180) (lf 58829979623499) (lf 58829979623499)) (node (lf 14093884494345342271550) (lf 1071971067906097184) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1187975) (lf 102263037575196) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 1080969472141819968) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 6124994653782087483412) (lf 1761367) (lf 1761367)) (node (lf 3244337) (lf 7674701315354766327856) (lf 3244337) (lf 3244337))) (node (node (lf 819742003734659206) (lf 117659958689846) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276715) (lf 131949851967578) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 8191210134026410508308) (lf 15504023779) (lf 15504023779)) (node (lf 3457381) (lf 936857581124190278) (lf 3457381) (lf 3457381))) (node (node (lf 4362346513) (lf 136354877866086) (lf 4362346513) (lf 4362346513)) (node (lf 125357748953282) (lf 7305658325498614562824) (lf 125357748953282) (lf 125357748953282)) (node (lf 110621361578709332567638062) (lf 7969876227838769135638) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 1106046))) (node (node (node (lf 13221601413) (lf 1080990361923141643) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 963870381855916086) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 828739301008474124) (lf 5436465227) (lf 5436465227)) (node (lf 3211529) (lf 7674701308757696561188) (lf 3211529) (lf 3211529))) (node (node (lf 2214731789) (lf 117653516222492) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 1026930673317609544) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 7969687075554907602964) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211583) (lf 7674701319752812838968) (lf 3211583) (lf 3211583))) (node (node (lf 3825475605) (lf 117660629778496) (lf 3825475605) (lf 3825475605)) (node (lf 106115691405495) (lf 5682227753418909384712) (lf 106115691405495) (lf 106115691405495)) (node (lf 125909249589412) (lf 8781559987581718446100) (lf 125909249589412) (lf 125909249589412)) (lf 3482023)) (node (node (lf 1351717) (lf 864785694911365164) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 7231979435594699227144) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454063665) (lf 828746997589868570) (lf 62129454063665) (lf 62129454063665)) (lf 963869285632622644))) (node (node (node (lf 900799099506311300) (lf 12885426204) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416622125) (lf 9150449853951027707962) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 7453250294686092181516) (lf 16040714443) (lf 16040714443)) (node (lf 3227927) (lf 7453313359374526644262) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 136347495776284) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 136347495645260) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 6789140490831622602772) (lf 5973385289) (lf 5973385289)) (node (lf 3342663) (lf 8781560007372927746104) (lf 3342663) (lf 3342663))) (node (node (lf 102815008776339) (lf 13422805064) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953509409) (lf 7231790284410349322248) (lf 35737953509409) (lf 35737953509409)) (node (lf 1071983720075411622) (lf 828744798566613014) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 98959536390155)) (node (node (lf 10846928735012479320070) (lf 819754096684089396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852103) (lf 891787499989942280) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859795) (lf 91266444738592) (lf 1859795) (lf 1859795)) (lf 102263910383674)))) (node (node (node (node (lf 1597573) (lf 1035937872303685643) (lf 1597573) (lf 1597573)) (node (lf 783720904639398026) (lf 98963160776756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311039013063) (lf 7010429357724455305228) (lf 119311039013063) (lf 119311039013063)) (node (lf 1117028512710705334) (lf 972885277557686304) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 79174300680324) (lf 900818886352863260) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959857203) (lf 1116998268757901376) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 7305793435686459179020) (lf 5839167571) (lf 5839167571)) (node (lf 3227943) (lf 7231979454286396899370) (lf 3227943) (lf 3227943))) (node (node (lf 10000416900) (lf 117659824472116) (lf 10000416900) (lf 10000416900)) (node (lf 136902151184567) (lf 136347898544212) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967038159) (lf 7231952420594004721684) (lf 14967038159) (lf 14967038159)) (node (lf 3408215) (lf 7674737355146901635140) (lf 3408215) (lf 3408215))) (node (node (lf 4228112407) (lf 136353804124246) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 747672307484590088) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545428901930) (lf 7305739397988488773654) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 12214919222))) (node (node (node (lf 4630585349) (lf 117653784674315) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 837769594705231926) (lf 97318390243469) (lf 97318390243469)) (node (lf 113263322349706) (lf 6125012663782550487052) (lf 113263322349706) (lf 113263322349706)) (node (lf 991345) (lf 6789149506826970382372) (lf 991345) (lf 991345))) (node (node (lf 1302667) (lf 1116998268757737500) (lf 1302667) (lf 1302667)) (node (lf 11363446580124630417428) (lf 1117002666804346952) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232641372183) (lf 7305586274501646270484) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375413) (lf 7969876242132420296752) (lf 3375413) (lf 3375413))) (node (node (lf 7896026205551422750854) (lf 131953610063926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104466155454618) (lf 1035953267077333092) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504007331) (lf 7453367392674450538516) (lf 15504007331) (lf 15504007331)) (node (lf 3228009) (lf 1071965570348154950) (lf 3228009) (lf 3228009))) (node (node (lf 2885984291) (lf 1032298) (lf 2885984291) (lf 2885984291)) (node (lf 125357547602052) (lf 7231889363602151653384) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507192058031) (lf 891795196571336726) (lf 132507192058031) (lf 132507192058031)) (lf 1035922479140667403))) (node (node (node (lf 73735) (lf 1117024658043895920) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 1026920779055136822) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 909804095509102604) (lf 5302214727) (lf 5302214727)) (node (lf 3178765) (lf 8781505953182282924068) (lf 3178765) (lf 3178765))) (node (node (lf 3288473609) (lf 131948912214044) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091763) (lf 1035937873914544200) (lf 105015777091763) (lf 105015777091763)) (node (lf 8191327264458147414166) (lf 765693303332274196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 7305793459875714990136) (lf 3350935) (lf 3350935))) (node (node (lf 5973155861) (lf 12885770304) (lf 5973155861) (lf 5973155861)) (node (lf 106115691372703) (lf 6493884492663606050824) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029942616103) (lf 8781587009179482718228) (lf 61029942616103) (lf 61029942616103)) (lf 3252619)) (node (node (lf 99517413499043) (lf 94566456328236) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 8191210127429340741640) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507124760752) (lf 909811792090497050) (lf 132507124760752) (lf 132507124760752)) (lf 1116991672963498036))) (node (node (node (lf 109960827576452) (lf 14362001436) (lf 109960827576452) (lf 109960827576452)) (node (lf 11216124826914795126800) (lf 102263037722682) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1712209) (lf 7010555458514021908492) (lf 1712209) (lf 1712209)) (node (lf 3408153) (lf 828753597881057318) (lf 3408153) (lf 3408153))) (node (node (lf 10403094675) (lf 136347898544156) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1117024657037197388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 7674584206371291693076) (lf 16711885015) (lf 16711885015)) (node (lf 3260747) (lf 8781623057767711047736) (lf 3260747) (lf 3260747))) (node (node (lf 837756402512576650) (lf 868428) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953567416) (lf 7969660047360073564168) (lf 12953567416) (lf 12953567416)) (node (lf 66527500755045) (lf 972859988789952534) (lf 66527500755045) (lf 66527500755045)) (lf 102263909990428)) (node (node (lf 88859811120685952352403462) (lf 9150449850652492824628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 909801898499457032) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 909823886718533664) (lf 2023543) (lf 2023543)) (lf 105562445021248))))))
set_option maxRecDepth 524288 in
private def p28759 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4fe034813e80fb019c03e409f8112027a04ec0890139028604480a0827701a409d413980d204e203cc06700f13d4e0458f5282f3022c0bc417d811605f21f3c06d07cd0fa603683e887c701b41f150878c2618aa7bbc3991eed3d960278f64a10b09cc8074fd980d23f62356c7570d59420e280903f8c2a18aa81dd03b03060604612503b98be06146744fcf84a2038c1ba827c8d0f02140cd832f0d0e05c2354c02300620f92288c5130a2240ec1aa43eb80da0faa343c2170d521a1a36ec72f0db91a7e12d8063033640fc34f8fce8db3096c0cd832f1f9e0d5434fc69f0ebe1b6245ec8bd0c7a23b2840c031077d41fe04581a920e541f60e181f0a0f709b42e5507980ce013c03c46718ea21cb428c40b38ce202ca7edc04b00ce3f6a83bc04f1f2141d6079846d01a12cde31f8b36a0e703cc838c46f01a101d6012801d00e922d67f68098915722ac1a688b480ff014403f506f896e146a836c4930bc541ae0428ff0a0d31bb432a506780be021c3279046a0cb1a0c3775063896e148a21ec38d08793fbe7f780b2a0c309547e7505f81e6417237ec76b0df94176046826101a1110604784408cd7017c059866b0ed21954039800703e9416e14680d08a3b18d428e505985ee0db2222c08f0889415e4da89bb0b5a270a82ac5d30911414e035826301a141462378522a09f12dc7f8504d817a0a5a825c54303e1411e22b805f071a411a824c05f208f0fec1e5466f816619bc32c80728ceb19d405950458c6a0d5221ec5990879192e02f864aa087193c1e750418cd602ca0fac1f503f140ee81d80b2925b0d2c496503f865e0d4a81ec37505013fbe7f781fca07719c436dc7510db51aae39786aaa0730e04195503784ce172a81ac069035a133409c46e98ebe1ba2819c1c5048940c607e8fd28def1b7c37b4fed9fda02ca817c1c503d919b633680b29fbf0cbc0598fdf02e13d7e05984891ebe19aa816c2670bb53fae0e18feaa05718e45a04213865e084a3b6c06b0ed940a60428212a04f18f44fe46a98ea21aa280cc0672031409638786df0cd1199e355872f0ccd400e165832a956718ec559423f811203ac11f9002a04718e4515464d8c9a1c3a810c8dd142a045c45148dd822a046446e501f84c6081280ec0ef07013f0e05c80c51fe91db61318fc28ce719cc05947138eda1c4a80dc29f057940660778ff4a02f190c5a750158c7e2d3a809c639145140463208b5093d30a941a8833293cb27a428989e4a01f11c4068469b81d21a6a7e9c06903563f4a806c2cb03d9402e29484e2a0131d7c34f46598ebe19627f8c06101663fc409746d18ee21b42803c0cd06d92ac65588639156519863b58660a00b3f2c13f500380aa02727fdc08500c607047fd82150d3a1a9e3b586a69fdf3fbc34f500180c63fea7f6c66b0ed2197a351c0d9045e09fa34dc08900960272327c6f70c9b02cc32786748c8f1a6c35186470c9a195437a8fec8de319bc059464b816619ac33786470c9619543788fed9fda01ca7ffc75f0de13ff6351872f0de93fee0e081f89ff30e3425f83d09fef19843b586b49feb013403a4ff3811e11ac06846778ebe19da7f8c6771fdf1d7c33746bb8c9a1aea7f6c00907953fae137806b05ca08127f4c7510d0d3f5e7eb869a9fcf09bc1814fe58ed21a6a341c76b0d051bb63b486ec9fc71c142414fe181663f7e341876b0cd905ee045817a9fbb02e41484fdb81d201d27ecc0fd026d19e633c87510d413f5e3b486549eeb023c7ba4fd58c9a1a8a7e9c2e7026d07d635180b30c9a19ca0f7c1ef003a07d27e8c42900f505fe045817e9f9f07040fb417f820a05fa7e6c27d1f9702cc35987690cd53f2631c89129f8f02e405d836c9f8b01ac1378fc38386081203dc06700f53f06035826f0386081a7dfc01f1f7b00cc0f6407780a201da4f7c9f10c7627ba1b3c08b02fd0d961b380cb06c91b3e06683688ca7194c3674fbb839a073c2fe46c18eda1b027dcc2a7059d3ede30b831f0c5d3ed60e480349f6701540f846cb8ee21b2a7d8c4a109610b7609682dc8eb71d6c2f747158ec61c5236ac7290e661b527d7c7110e471dc439147218a4e176a328c7210a1219443924fad8e221c763b8871c9f57045415e4fa9857a1a3c361c7630d853e9e147828701a13e960e9826d043d3e8e09684c29f4309ac10e4f9f84d2087a7cec4eb1f37127c2574f99803600c41dc4f97867e0d0c7cac08d038a09ac10f4f9389b613540874f9180ce03bc03a4f8f8592040408e4f8d811e11cc1cc84449f173e2c60083f917e93e2e7c18c0307fa2fca7c4c11d005e07ca7c3c27f1f0b1a6c3b486b29f07103c1fb8bf69f0301b41f2861907c53dfe3798f7d8ea219e27bdc2a905993de606180c9006907260e381c90bf93dde036847307c53dd623a84449ee7176c2f182671ee311f40684f6f820612a27b6c5f10bee13827b5c06700e91cae3b4872a9ed303f408f4f678a0618c27b2c06701de01e27b1c4831ec31bb47afc7690e09139613385c889bf13942f984de887f023c1c9843e9ebb11b4036841907220f927adc06708da10841f2407780ce03c42138076887f11ac21f4f5988da10841f14f5783d6078c01a4f558396087239ac76d0e69125621b850c891b123424a80d08edf1dc43b74f53821a05e27a8c5f70be615e42b982710409) (q (ReplayFast.packedGroup 6 0x458e13481cb040d4586131915aa2bf262c4bc83a912d107460e881d30bf94576042824d0ce5456e0e182068c8b018c0de8644a2b3118c1c6856307a1455e2b183cea2ab021c2308732a2a7096c0d186f0a2a3135c1cd83ea9933111c2268c98a29f11ec1f4514d84c2087a8a5c2610472071410e5149992201046954b498c7218fc5a44ab78c7e2ada8a3c5e11569451631f863915d12ad68a191450c7618f455a514596a6190c55c51438c7e18e455bc641156d450625284d9073a17f289fc3d3006944f6299854aa277017485151398892111c61051379852054460751358c2a13fc315506988b20fec83483cea267112404b51318a0e10e2814c22b205144be02c8122a05302543339028a25b023413580d0a257017401a51298a7a449e30d85fca24b119c2ae83ca9fef3fdc13f5123819e02f4103801d00f144862e982809f430694082813e90b311e41f4472588e61c9242bc1a7067609ac1b1483386763e82403c617063a18ba14cc4fd07710a4e14c80bb05251e361ab82af06791abe132836c8d2314c42a443c18c2e18b2093c0ff06cd0486093801b024108ce119869101021e34041818b0f1a045c419423390b21abc31d863d10ae201c119906d078108ce040808504ea0a2c119481f84d60daa392c39907c90f0640f87251065078629d81e10aa50ede1db801f0781442e1c983b890931b2415d482b8bf2155a392d10b0e4a20ac424878d0e2a0e9c25081170965447e2f8862aa23b0aa41a1511b8e261cd42a385e9095d44660f382d2a22f187427351158c3a0c02889c5f70aa6154402e83950771167e2d3859e8e871c5436947018e861c02888c083010e440425087250e2a12c2887c26b06d144363718706a0b714ec29c80348f7f0a1482d423384661efa885c083010e21248808832a2130a2c1c051078516177a882c1c5043d168604380850b41440e237849901a1168629985a0a203128428650ff80c61bd47ff8fd50de200340fc50fd810e118c39950fb803607b287cc39108360f8a87bc057013d43d61978354a1e70b2c02c81f2a1e3198437750ef871a1004876c3cb20d341a403950eb80c212fc3ae8f7f025d43a601f80df081a01ca873c25106ea19cc36e8352a1cb036422580450131438e22580450ee143868708ba901aa317a870c0dd01ae2d9286fc2670bb211c42e250dd834a05fa86dc0bd0176171a86cc10b05520d9a86bc1a5026d42761c884db2139435606d8045089a0262869c295019e126a868c42b00f9432e268841f0276432c84b50cf8062040408183eb219b15942b585fca1970b8c17790c9873a0e6c2fe4fdf810a095c7ef4fd79fae07e2863c3970771431623683e49ffb3ff40fd50c3854e0b32860c2d720cd42fe22d8732a17b00a409b50bb8722134484b50b98cba42de3878488a16b06b409b50b380363daa845c2550382021403186f10ce64024355908aa163099c14850af86b60342856c265035e41ca7b8c1af1ee142ae08f812702020b32854c3890791429e25b8138a14b01741dc5085835601a484250a3872e0ef2227c703089d42860fc801307950be617c82f30bf9427e127855f0ba216d27b8c2731ee13ff67fe83cea13b11e41f1509b889a025a84cc0f11ed5425e23683e2a12b02ec05c8368a12703b404f509187220ee27c3c24f0abe17447c381f8a11f12fc097508d87220faa845c1f7042e0b5c83ac32d06c5419e196836ca0931964039504188f60e441f2503d8c921afa806c5611ff70e241e54ff984e63fd623d80d09fdf09fc321827c872f0e5c1ca85fc9f1306743994f83809a3daa182c18506091a1e09c861d05fd0c1607c868685fb0bf42fa8304916b3ff41e54771810222d20fac06303e91dae0318fee8ed3117c833464780ca191a343c2570d0d1b6603186d884270214109476388b612223afc251207910f6043843c8a3b11a428e475d88c23fe23adc0591f111d6603690748eaf1164824475584aa3fea3a9c05920191d462088f8280e7017c0394171810605c20fbc06303ed02660408098842b021410a4175810605d21e6c06507990f2e03283ca812b020404a443b810e10ea1e4c06507910f4603283d0879f01941e74173810605ca0fdc06303f507fe03181fe83f3018c0fc41fd80c607f2097c061025d10e60438438812f020404b409b8102026a10bc085042d1d2e0348ff48e8f1d8c3ad46cd8ec61b3200ac75f00291cfe3af873e8e671da482046458ed2191237dc7690e951b863b486fa8d931b8436446b18dc21ac2349c6e10d251a0637086808e531ccc39447198e661c62348c7330d211d163ab87468e071d5c38147378eae1cda324c7710c910e3e3b8838e8e871dc43a246df8dbe1d523a0c6df0e851cc636f87308e1f1b7c38746eb8dbe1baa397c72f0ea51cb639787408dcf1d4439646978ea21a5a371c76b0dcd1a663b586988bdf1d742f746498eb217ba1c7c6e3071d005632480148c8b191400a5089865e066c12b8352a0c3018c830501f80d6407a7d2c08d1f493e7e0468f9e9f4302347d04f8f80b23e3a7acc06d1eb1028e04480a2840b01ac1024443811e110a106c06b041908260358208840f01ac103420b80d6082a112c08d04490876046821c843f023410f4221811a08827aac08d1ea9088e046822287cb01b41f2413780d204da09ec0690279) (ReplayFast.packedGroup 6 0x1a403380271c36472c5c94e1b9736009c03483fb235d009e01381431dbe009c5cd80670282386a8f9c4a1095d47c60de91a4a3df07b42ab51eb87ea3c9a627c1870302313a8ecd1d9080e103479b4b9b804e47bc0888b9b23d547be013815523d547b60c380d7012d2e9e5d38b8ea3d7019c0368069171e009c5d3c141174d471e5d28bab07de2e9a70dcba500ce0fcc5d740279c363b7c0138023002e14ac08f91c6a3d30fbc5c951cf87f2473a8e3c067238e2df28f1c61909cd386e70d840d23c601b40348dbf0292389a8f3c22f013147668ec8f1e9c3701b476f91e300d2386a8f1c40107ea3b7c8f183f51dbe10040a48e20a3cb05246dc51e380d236e2326c64d090d475e0de81f69dbf0fb48eb4d498e361b241614d3d9a7a2f342058ede9a7b0ffc1f88bca804f0fb40138023002e0ee469e811f1a9134f60118017023e01b403391e316f2102c69e51e387fe0fc45bb4d4980da019c5bf8d4907ea350a8f0c3fd08122f928e9d1d31e42105479151d38816474a8efc3f508020ffc79551dd838207d28edc3ff08020fec7a3500184aa400235ac6990d6947565fb83f117d92fee8ea8bf496cf2fec2258b66a3b3104c79151d7804e005c1dc4e1b9c3636c28eacbeb07e630228e9c40d1e7947468e8841108263cf28e8cf35082a3cda8e7c3f317d1473629b85529bbb17dc2f884e28af71b0416145778af617c42bb4c49989237740c28c5c9893061c0c08c489c37052470d4b9b80da01a46bd814319cd2db65ab8b6f16aa060c5b64b5796ae2d640c28b9a96af061c0c08b56a1db004c00390eca39701b40348067172e0fe45c745478a62151a8e4c28b0709471e03691c707f6101c69e51c780da019c5bc83ef16ed46de0348067236d47168788096a387185c18f862ca383046425a503da07a0aea8dfc6170c5d46ee5c28153174146de67091b7237646f65b9814b16d546ee034806702ae46e60a08b88a36f01a46708067170a2dbc0a28ba099c333840b0814902aa32ea670d1b719c2053c65a51b78286056c6bb51b583fe19e409751b3972605045be51b18292055466051af8802371a8d6c2390521406e08c901b0d8e1c648b951aba2d2406a3cfc1e710560b323cdc79f06161e6a8d4c5370af1469e7b5801d0409469612781f48c8f191c0fc41d58bee17ec0ea51a3844a0abc19f51a1834a467e2688138a33b0e241f883c8a33706f48ccc25d03f141262418755a0921c22025c04b0ea93f460288fd0a32f3de41f2519588f60f9282cc26f20b140a605e80bb0b951a261c984448ccb3eec1024171865e08ac3328171000a004481446658d123fa435586650426001c04a51938a0e05d2822c1a304be4112814c24d205103ee0cc80fb025d464603081a10ce5463e1d085fca31b09540ff518b80b60efa3aac0e900f109ee0438599038207d40fc87550d4a09ec36f85b4a3130c4c494518788ee0e8422247278e8a1c9a8c2c61d0bf945b6026807a8a97185c31542bf875612d438b871b0e6e1b242a585eb057d17a61d585e78a66151a2f2c5e50bce45b2255c5e90956152a8c1c5370aa1442e2a9855100ba442a8c0c61d09b945fe1d983b50069420600d9080a2fb015c051517b9dd22f541fa8ef0a2f32ed473983f51ce92126299854910921cea8bbc089011a079c1234fd79fae01ca8bac11722e542f62808ccc986f42f461d8447186d42f6224844b1b693eae12a87329bd3184c3164cdf80560812665c4ff1999332636880c1017e32e61b6837e8bdf17bc3e3c719095d1df66708ccb03063072368c6d10f6a1df465c86390f8d32e631f8c4510cf18e44334cb38e6e1b12622c089011a0a2c1224c31853a3eaa420c29d05791df636887b50efa18e43fd47f39d2e08bc63a47eb88c61fa62dc872f0ce51df63be87731d421f223bed0bd018200ac10282110fd20dec3f587910efa3a84044808b186231123f4c0c1017e1f4a3f3c22d045231fa3f0cc670456392a3ebc5330a911f4e1b683808f93023466487c90306061466f47c9999202240468c190302314a3becde90f211b4601480190642047405a8f6b061242f4044808b0f961b443f0877d0f921f9c14f82bd0d8e1c643eb8cb309421fa23e5c7cb022e04543e947cb8ef204643c446d18f9600a400c8321023a1fcc36887888f971dcc01480190642047405a8f6b061242f442087cb053a0af436387190112022c3eb87f5094232ce258814d02a22dba420c02900320c8408e86d08faf32cc607818319691b4685e8309064203040158205226a0a94046808b0fae0af435f86d1197204b416d884102de331a65cccb9065e32ca3ebc08b0fb61f5c0b7812d19651b4615286cb0da20ccc0b7884105bb184416e5173893e13bc25851718c2204b42778117098645be7d684b09d4300a400c811e9cd3084421b8ea11b160b6c734516d896245ae15e91698d921c6a8b3c2cb064d30c68b382db196635ac0c38c30a17b02fc85e51678112022c6e98cc7030e30fa6eac7370a8d3326044808d011631046ea8187199143be22f90eea2cb030405a82949bd305bc4254c9ba2ca37a2622c08901161d9e622876698b334d40c28c9a988b459c671818518b11d9e6228dd88ca7194c3b34ccd8c2a18ba626c18703023132622cccd030e31128b3c1810306307a631c18518c5459664381831c0d))) (q (q (ReplayFast.packedGroup 6 0x12ca97bc1d912254bd614e830b2511497692e913c8a2f02cc3738516a5e70a74185811905794bc6190862ca5df185c976c31d0c591676299859ca5d711dc8c7d18f08894ba6393859a9feb01b47fa52e7896649742f3528f83b24a3a972c5e325c741dc21752e1a1920faa96fc3ad0e714b761388664a5b704648b552d98aa201740f645ef893e17ba96bc4a51ead110623a8440a5ab12942fe52d388d61102968d17f0aa14b3e172833c903f0d0c40f833ea59b0ed42aa528982324a22965c1c30af14b0e29b92c2a5930f6c21952c7838a4532962c5370aa94b0e1ed926c9f5f10dc7d749eb93da277c4f584a109294b0600e80330771449e29b9126a57f0c4448a49fb93f628241898a948f9b009c3e652bd856a0cf295dc6010c0e180c53152b9867e0d0404682b4856f022c0468340856b0ad415b8034a56f033c05e82949f4b0cf47d285fca56b15e42ba92b388f60f8a945c78d06ae4a2a958c3930885496e235925b08894abe13185dc8a7f186c29f85fca55b0d0c19f92ab84d6087a954c40f08120ff478f4fa9853a04541858fa903154a9e54d809313ad47be30c85fca20f186c90147c78882110c2358477220e47ba39cc5e70f8e1ce2952c17906854a8e2fa862c957b0eb41d58abca5430464258529f80ba0ef288dc3ad2235279e4e6812d13cd4a7605e80cf05214a069408440a3bf03bc8ef516ba2d612d294dc72d0de94a6608c926fa4de1ce294bc2af0f1a0d5c30b831f1f3e0bfa94ac1d70746490a949c29d0c1e1922948c5eb0b35205e0138816a51f0a7415d502da05a178a81bd0370bc54a3630d8302a5173e7c9135289a2d64892943c5030c554a16184862c80ab0154051518f873e463a941d1cd0aee178490a876ca50311ac23b85daa3df00cc00f91eea4ff124c2ed527d8c72288a93dc1d9012608d293cc639163149de1578357067d405e80b821ea3df0e841c991eea4eb015404f4cb399660b02939c8bf248f190492352718486091402a809f01da178a937c719096922fe47f863d117d2a6654c863d160533c666d8cf1030630ba936c6190ae549ae1579128a4d310b40288432a4cf0abc1b0833ca4b309cc2ef5237a4b20892808ccad190a175c6584aa98b0e26b2553c0cd06d51b5636a863d0c722a9a36acaa90c822ce219ac6d506692ac6558863b0c722c6a558cb1d0c7e2c7a54fcab10c7a2a7a558caa10c822c7a518cab10c7a40424ffc9ff0c8248da4ffca310c7a27fa932c2610449498e018801f0245498600f81f2a4bf129401a525d8e321ce292bc47704da495a92dc3a10726154292cc1d3038a154a92bc2250066111292ac5f70be21372929c1a5020a05e2928c761249f1b0438982bd0bda12c2925c537249549360328770a497184c2b94add8b4e16b456e5249806a0adc7c5c4a70bf91d467c587509f5f12848808faf095d491e31c88c0a48b129c0999116a4833dac217501784c2490256dc3ab1f392abe557863d202d2ace56d8ae0955f2acc5574d4d878e353280ac6c910812196432863b0c722d32432d01516a1217e42f863b0c7e21a242fc8650c72217a517c6390c7e28ba516ca2d0c7618fc5185013a02628aa921cd4909692a7e31c8a9ea48309b42ee523f839609a41124a2d945e18e4516523d8bda0af291dc26d0b8d48e6300860713ed48de31c8a00a0930384824417184a205c27efc19b1fbd318e3028c62a413038490447e788ee11123f0c7e70fc144860739120a2a7018c8a9523588b6146a834c0e120d143ae0d090eaa1eb095c87a50cf88f6433a3b4c0e10ed1485e23f9216a3cf010c8f351df84c6469a8e7c401239d474e8ef91d2a32706748c95189863246228abc46722ad426e06d909aa2e3127c8b8421384ae084a3b1c0e50ec51d7e071875e887b117c21e451d834614723aec0650eb910e622b8438a46706a40bc51ed808247b282cc1ab20b1468608291a0a1af041486b523185520cf2905c1a92415424e02990929eab09a47aa522f8ac6191a916c479099643e2915c1d9046948a60e18204a44f0abc17f5225823245ca911c263041548860e18208a1db43b40fd521f8bf215e290ec2a9067d46361c483cca2df03b40504fcf84523f3a323d0ed0c8d37ae0e0918c98c7127c63184ed22dd378e1d6913c98c713b424f84c498b331646f54c4f989e318c6f1460d8c1a18143048b4a82bf057c5b5521b81e614b2907c58b241d486630e861b07cd485e1fd91d895bf2b6c56f85a515c92b6e2d485a715b5485630d85370ae547464ba858312e13e2e8e88f8aa42703bc14b51db868608e47cb49fb86320c5c4fd4751a3a2300c3a88c08a3a3476c8e8521192de483e2c789b0a41b0eb41d58966a41704341b3520988221222903c04d1ed148160e281f0a40717f41cb92018a7e00d28ffc391212d10e61c58447087147f61a1836c9f3f072c7cf51fb809210142a283b0a3f304147e951f78aee15cc17d8619027d170e0d5836a8b83170406785c2a3eb098c10351cb84a2039c2eb8f5ea35f2dfc0a78cc2a21b100c22680db08b20e248868f6323394436201844d008a036c27783af221a120a8ccc38908b2113402290d50ee2198c0958fff07913b7e03e807b1c3702f45cdc01f07c52e4e2b19198804f01a45cd80271726386c1ff84011b95386e0348067172a0ff45cb4b938a56) (ReplayFast.packedGroup 6 0x2e569978b8902ca2e52997c16302c24cbaa03c20b040e0bb47dd48958c7e2252a02c1d10439500e0a48cc4997f052465f5401829a2daa6b7c1951add47fe1908630883310648ff53ff871a117c1e553fd8172033424d43bb80360eea199c2a506654fee0d6813ca37b055c67091bc9f97094c7e59120a7f3279c0498a51025a2bd21ddc03107754fde0a0814b18394fd622691ed23f61bae3758668a7e7341467c8d2d1a5e34e42a285611359434607890d0a7e3013c2a881f2a7df4fbc2b08e550a8a3c129f7ce410a8a3a0a9f6c1cb04d208129f5c0fd1f8604da9f4d22927cf013c9f2c0bb1ed50a5e0778263052d4e36082938ca7c704f409d80b9003601e29f0c47307320faa9efc1ef20fa4f76153831b00b20b3a9edc55f23361a943a08590a7b343fc1e593d7801e4f5600981f4a7a70fdc24153d187263dd22ddc4690b754f3e07e813aa79b09c410553cb835604f29e4c11b10814f1e22b8484a78708040f652a3a5460b324eed3c313b94f1629e83df0af14f0e31c89dea78317ec2fa84e08a2b145405953bf86363ee29dec31b21854eee2b1855f1ddd19be02f866ea773039c13f84850e1e1af29dbc44723f5467622c84bd233941c60788067035e41c29dac08d04d203429d9c45f071a0f2284ec419213948ce0829232a11f068484744ad87120fc425683ae8df31c4c37c53b181be01ca9d7c467037a22d29d6c49f09814eae0a18141175d4ea614585dca74f09b40e891a2a74b15bc9a0512184a6448287ac19b21e9479e06c91e6a33301848cc47eb810e1faa873c19521cd22d62b188b517250a0e144828301a14e8e02d8f99023d142e0b7850aa743016c1dc5037a06e176a7a6d1af1a4e2f440a18da297f7474c5fd4f3b82660c0a603cf4d1e761004603534fa68a4d3a9cfc5f30bea043a0b8c0d902e14dbe9b78558a73b15b42fe44b3894212ca9cdc61b0af14e6691f8575272f16fc11253958ac225c29adc05b02452ae69ad8ab8a5ab14ec2a950af8c3a4b52306c60d215d0a161238249050a08929bfc311125d46e615391289f170bbc2fe4f29842208c25d0cce1174246e45b94e99923a24641d3891a889f10dc2274e978c323e2a726cf291e11391e81485e098eb1f8474b8c75045e3912640c08f26fd31e60d7833e98d331a474c8c81045a3932634cc69045208bc63c4c6998d208ac72349c9869a0d2c4e44f2d816a03041484f299e5218d479653938b0e26e29c8c26104394e1e8c1938723994e3e028807aa71b069409c538b9d56321c1178e50a7130ba419f4fdd81963f729c3c05d1f7b3ef41dc5385a05242c284dc04521354b6631c937a838f17e40e392d8a7070aa416751afa35e056c0a28b94a1f700bc87d538180ba15429bfc39300694df62fc8552a6f70c5c4955379888614e41c98556a6eb4dd46768b7f0292330a9bbc28b04914dd69b98b9502aa35fa9b9c14102862eb29b8c5dd09224d7a9b7c3b90a72154a9b6c28b04860e049b5c26b044908562cc8214a6d30e7c222536783864d9618182ff035604e29b1d18525af4d3c96b4aa581722a929b0c26f040d4d7e13985caa6bb11e41f25353a6a627c29adca8d069229aa8c2c2a723091a1e34382fca6734ce469a4a4b8c364d142fe4a3d947a292a519c34b14654d661c8934aa687250c4a7834912c924b69a1892d125d4d5e08485fca6ab264c8f989aaa6a72d441088a8ca6a30fe42098bcca69f18747c5534d8aa617e4166534b85560ab401a534585624d129a4c0cd07c9462626984c90bf90c5618a863923114d1e7a78f1b0c6a3d329a2c2b300694d0e1a6835112894d06138820694ef3aa478d832f1be109ee12e827a949729dc1a88a4aa67f0b5416982a70651280630e84a7056617f218aca01062a2712500cab9062e280218ac315125528de1a5834d146d4ce699c8daca67b0c4c495533b979234740aa8e06a673050c5ee533780b60ee409182a7072d46268c48962a66b258c537c30f1281290e5378351148528f61a6834b1479040608081030bf94c4e3009312a57f47444b950af8c062caa54ec317257d0d661ac90ae95232a7427b8a90953b2a742788a8e952313bc5484ae195c218ec5724acd88f210ca562cacd15892b3e99a84f709de2b3a583c6190ae92b3627b84ef15992b1658384f115894cd658584f1159136c6882923093ef0c444fb4b8d9b6a2e341fd8db08ca3184425184370a2619447d144dd89c642d426e53338c02181459853318c02181c534532f8292368a996c0bb01720daa995c39107cd4ca62498432a64f16342c489729047009c4114fa38a263e8a992c7610c4d4c8e0968da2a63f124c98f443187b613f421853218c422a7a98fc4fd26053e8e2518fa2a63b0c8c316531b8bea18aa513ca2b0c76289a15fc119057d2b9e575863b15cd2ce659a8b38a633275431e89f0a62f18f454a525da4ba47ca98ac617250d2cd631d8b34a62718243058a58a6230c841bf513d8c264a1a39cc3ab0b161ce2552c0bd0a451ff631d8aa48e4f009c3fe44958e4e12527d9c1c51f6532ce0ec8cb322794c3e7d38384a61b0f7c2b9530b8bae4012984c6190bfa480629e9200a60f14fc01a5305806607c2981c3db08594c061d6926f1bc54bfe2529128a5fb409424146e18dc2197a97dc0e70ba6094c802503d853a0c3481e52f9a2d2)) (q (ReplayFast.packedGroup 6 0xfe439f86410b292aae1fc85d301ce116485b86bc950f06ac09e84cd18520ff46164a8588ce461c6174a75a1ae29ce6088a478322304a3a7c25f08ba0f8c1f284b709b6156c6158635034616e491a86e70e9d28f601085cf0ba2309c60d82650eb128ee2b1838908ce0f4251cca3917d60fec7924a3987de0fd46004a33859a3ee44ebc059023d1df6621877c93a729d4544834914c5273e52f8aab06922a1a4e5c9cb148e0d4453949cb869a0d2c51c49c994ea0d341a58a3a920b133c26385fc91b7236c4e589cf06a2275a46dc9c9139a0d244e948a189aa13647dd485390a62eb4706814f1afd214e8dd815102ce35da423ca3d157120d60a8815d02c632d2416c0b91ed520a69a291149043187427045098946142240ed1391a81205640a8d4f0896309a40ac44d088e3092406c80d1c860944722480d849a095c725475581c21d543ed480988f6172a402c38922491ffe23d93a50ade00cc1f547f788b20fdc24447f5803e0f923f8c05d077d1fbe22387db0b321f7638386fd08751f6e22393c68f9f097433547cb8686069c19e47c991b6046445047c18232045c45447bd838e07ba3d6c10b06cd1ea610383068f4b1e9446b84f7118d1e9627884ef11891e8e1a68a328f432954541834915411e665428a5b06922a8a3c8cce1174246f45b7814517091e3e1fd83ef17d91e2e3bc85e28f0b03bc03f4783880a3cd23bcc0ef00f91dd688583b68ee713bc9ba44ed8c0e40f214cc49f09da12c2010cea100420a643bc40219d421dcc010877510191dfe250811709611dd69df885c8ee700843b9877f177a19043c287990f161dd43c1478b803200ac42e81f127791dd640488050ffe1dd43f74785988a1e823bac2110ee91dfe14c8029003204743bc4775811e0224046808b012631dc620843702de1fda3b9c2990052006408f8779177a45dc3b9878b0f7a1fd43e4477385320064014811f0ef22ef405a808f011a1dcc3bf87850f221dd421b82111a2237e40aa8f6b17851dce5de808901161f243b9878f106a20b43fb87c1022e024c0b78c108f1f2ef43f8843712091de63ed87790f9e1f7421b87728f13313c66b4773811e0224045903b0f52377c0c38c4a85331dcc14c8c5105720064014812301121f2c3d48789005a0efc3c784930f4644e43d247a38112022c6758cd50306309a3c7c821102a10dc40e4789804216344298829086e211a14cc2b90112022c00c802902461f2c0108621005a0c5c3d1878f07da161c3c48cd70a0a0a648c187ac8f47188c010478f8f1e156c15c80890116006401481230f96030c060802d00561dcc66b87a3040e331c2b08b5f09fa0faa3d4c08f0112022c81d8cd28f1f150c62885cd0042164439e8fe50c4a0ae4044808b003200a409187cb0f121f248008cc70f5203040158cdf040d1e263c7878919bf460c94a91cc98a30084433c63f10ce0082431c74525212036320863f101921765de8cc88a1310dc974850890a3104c2068d408ff308b41158cf480430084061802d0ff244d41f1913d07d51fe641788110f86023442e808f01121e4c0498851086e31dc10887f9177a1f7c3c9808f011200a400c883b024a046c61248119022218a624c5f50bf215ca5d9c0390b2e3a3c425c7410cb91eee70381491b351ebe20091d880431ed40109064856f14ac2f14021a386332401080bf018602d406091c319be02240148019011a022c5de82b723fa487c2e5811d0f5e1eec3d6879d0ee616b408a8cf09023311440847f58fea084442547f184221fd421b87f0976315845fc486d830a3142431c8630c7621b25afcc4928212d6e5d88bb316b608a45af4bb3845608b45d94e6f9cde15847624811a872204290fc5f5243d50ee60a8545184150e631e886ca86f030406185caa86b030c05f8522a23b3ffc1e54e8d8dee3a32832c7bb0c7a1e825dec08d011644723aec75d20ca464a5d8cb5d176208bc5de54338bea0b32a18c247285f03ac04f45e7875a179a11dc23b0d3550b683b8384a857414c2ba54298c72264a15dc5eb0575509e31c88e2a84b18e45654b1b963618ec58f5423849e07e2372c6ed0dc9471606d93b308924712a10c4492091229e4708119114d507e24b85e2a83b16fc2ee44ad808e12b27e5c0e71f95506e30d8306a833132c7bb5417820200d29a7c2ab0599373e0f391cc98f34d3c01a46b5835231e213ed33f0655076e0cc819d1b9d037e06f824d037e00f4114827d0d6a076aa0ac4c90cc9375e0e190f286630d4415283309887505462181851bad3fbe11780d920121adc7f75415830e310a61fc187030230fa917ced50ac239c253acaad14ea0d445244f4584de0812798c467245d3a3e06a80729d1b065407286749d1709b41124ddb88da0fa262dcc5b1d1a3cc42b18f4498b7316c745855d1d1d316e2b0855f1e65311e62381850302316a623cc47030e376aa08d4111845331e6638c1699db007c03c4cd79852335c0c18ceca827333c0c18ce4a823339c0c18cd0998f331c0c18cdca81f308460b8c2308ce06f41c483f11169310e62b8181188550366778c2d030633622c1c58328190c160e08304a81b26c44e0857d136d502e4d8892903b224422c1d40b135e160c4d6540b8afe16244da4cdf99be0342a04c2cb07094cbe13985c68eb70b2c3ad4b95a65e2e540a6814b17a1) (ReplayFast.packedGroup 6 0x3092a34d465185e073c5aa5465981e02e40659465040e4e942ad8c232556519e6168c0f1ed63a8403e8c13009e014460d83ed029a3084a1d8c2921a20e2461385d708b2310aa32c0b9003a3dac609943916a94a6e06680b908462e6e5cd8078a34f02e406591a6836730a405c80cb24da2d546098f6b029a059400e8c0f183a06cc60b82eb040906ce614926d16aa304c0a68c0f034a304404180b91ed6013c60a8051031e096c0de8c2d28764a6c0fa81b311064b14442529ba4da2d5405c8c2d00fa143c2b08c23084214b2936cc290f9f058c60941cf985a304c0b08163183a30a485d85a301961f3c60b929b181e0bac102820b28ae073c268926ca177119c234845d08c6308c6158c27184a107ca0c47cf84ba063c94d8c0f182603743e783ed080210342098c23184242ec6135463897e0f3aa30c00f18320f442ad9162a5d308e414a509f8ba20a027fcc2d704093146036802101a244b4125826f04ca306460b8c1b03823fe40fc86a50dbe314484f40e188aa11b4613841301c21222012c1cb183212dc019802b004a096461792e91ee230ac25f8c230ade517623d83eaa5d309349748c1aa8b70084a2d8c1f28ba306403a8b5527da517e17b82e5181e053c60e4075a7da01d4750545b84a2097ca2d545d849a0964a2dcc1b185e03cc2389052a1db10042b090eca8b311d46154ea181de3dac6078c2d003e00dc0278051287651646108c2d184e1014077807d287e108c611845907123a8437786e30762110c40a545998264344892407580ee304c0798263185a0bdc17a82eb183e30741b98075040e5164027943b05a24b14491895b23860c5c4d8545981e63daaa2bc205005e04eaa2ac459007a104c688865d0e1e03842ea8488a8a70bd42fe839728a30424254544f8b9e30b29dbd3b7185951361c683caa89710846768f5aa8930b6c83086a50dee12f48c654478842309a9edcc1528764f6aa22c3ed081a0f941c88c20a883007c9594ff9804215842af8c231ff230baa1ec55b287a309c1348c1904c6306c1388c2f00c2092c8ae872f288216e4a21c5d11859510631a8c2b0a5250fe8928c12a87b09a460c808504c6306c1388c2f00c2092c06780cb01ce11742e986750dbe16e431a932d8a4630aa3a7cc2f0ba61174073855b0496033c25b83db0e9e303c030819f236a305c1348c1922ba16d639785b4a36b067c03082db00161bc47f89009002207fa005c00b001a46d23a7c3df0e9d410e25b855b07da0f6c611806520854826125826304ca305c60f81c105b641a60ff867901f509ee231827aa00b064c0ca8e43981e0bdc60f4657810a15bc6118065185a034c05e80b9017602d432b8b5501e241946138c13183611642eb824d0452401413f81970d7a30ac3878e430fee30a232bc1bf03ae15bc6118c2d0ab6034c05e803d080201cc87786550cae30948348699183608a40ee8689287541a60798c2720d2116422e8c230ade30ba834cc1301e6309c06980b9007a156c0429209184641a425b932d04ae096460f8c2f0ace15b4a0894398292303aa08c2f7027e4f1e0839356a65b017c0a48733181e06440ca8c11183e0bdc7d05209982603cc61380d3017a00f402f80850ade30bc6168259082605243998d11181e065c8de855b03ae195432d865d1fca1cb4387932d182e15bc6178c2d0826173c2c89209287643e4614532d837e09540fc52fb82922d52974c0ef25572d5494dc14918254a5616b836f26594a460a49235826e303a8eec4011859476661685d704ea034c23f83ed01ea44ac2118c0f185247640b28c1ca3b30b9c8fc93ed027a304460b80830322018c1278f5f237b136c6154f5f88b63d7a8ddcc2701e2107c6098b5502c630a2895cc13084644960a68c28a243157c61650b78ef2306a832c06701de034282fc2e505ee4fdc607503d87f60ffc6138529185140ee0ca82510e653f5e04282570de13e1e12782551836417c60c4f5987323d62762c39722553a861e591250ab615846178c1700ea4d02721c18f032606446078c11099a041409c4e0d85ee305a6fcc1ad0271337e1f78c2100a2337a6efc3cb1aff15846164d77838630540e680749143306460a8c1b048208a448541cd803a00cc0e781cd1aee072c60c81d7017a03c40778c1b048208a4450841d185a1554a1d890a914300cc1f188a10a5935de211890507c602f403c4d1181c201ca621cc43079533d607385d709113386114827e98874a6c2c848b588ea4da23a6c08523b90d3e078834f07da41e21a7ccb5185a174412e84670ac633843a685b90d6e4f64140834f183e310c45a838d25a63092670c56308ce3ffc80483cb00262e4a66fc3ed00f5335e07181970441334e0108c2c996b038c609417f82fe306480086a50dbe16d662885b482ff06bc19d8c13032605fc6074c518b32313e7c68c24988717442af8021049e018c0dd800d000e070460c826b043e0894113833b04fe304435b865900e62d546218c2b08d206746204c4384d641c4613845d148e4bea110c5d10abe31040428083001a30646088f87067609ac11382209883093c03181f5200a06ec0e08227255630623e7c55f00061f3a5e1c1971825000e001800d1fad2eb604384570cd52ae60cf8c0f09b64e32555cc2d0e7f2aac89085d301ce0fe422c873f0e12122239fc5d30aba)))) (q (q (ReplayFast.packedGroup 6 0x464c12a810d18213e1e056855b08ee309423e8c2b08f6308c055824b01ee00bc0d982251832095c60f836d20b20b5c32bd0eb181d02b6055824b004600a401781b301a202b41128c19049a095c60d8c1f20ca2d541038657182a517c3b640ad8052092c01180ab0062006c01782b5015a377e10382558ace4e72056c031065a02ac12580f70366042408684a7181e11146088c250b96156c2b78c230eba4cb2055c24b004600a401781b3182e09741278255185e306c60c80ab043e1efc2e340ab982e095460c824b005e089412e8c2f08ee309423d8c23071a11f461580231f0e309c12a8c19049e306c12d8c1f016202b405580f70062006c014832d056a0cec60891930d0a3ffc8ed8c15037a005401e8b5519be377a7c3c25d185e06cc2388f868b87092c0d991f905ce3f4c608813d01ee12dc2688c2307f6170c61293b30dde1a0c7afd0672325170e7e9803105ce092c7af8c1b06f6170a7afc2530fce30ba3eec1b3027116d622e847f184a2054807859907161f720ffc1971ebd03862af825d03f21a9438780e0839700bc0d9923508ba50542ad806123e207fc60b81cb183230b404282590b9e16d433941ffa3e200ac0d981ff010a021c60c8c2504c211cc94dd065255507fe12e806108ba50540dd81b30de240240ff82d905b6307460f8265097547c60c98c12a0d3097425f856320d1383603080631c1a303a8c8c2571831449661191250aba30b2892cc23071211641f683cb1ffe1c24a278762a1973084611838908b2019404783ed282a06cc23a90cb185e304c892806701de4194829905d04ca305c60c8c1f0ac6065488e8fd6a24b11fc21750cb88ea11fc0d9826720ca10ba7c5c2b302123e2a827ccf51859403ea0a847f184a20547adc45709052e6e23d81b304ce334c83246e3849e038c0de81f90d3a3f543718b9b1856116c8c88087189d2e6e23d84cb283248b41f18c2518420e1c9db466b84e606cc25dc37b06d5107e133900e842b096410a420b81e201f20fec1b30496094c8328c1a839f3f546f541b3839e2d540d983ed209d073e0d981cf184e104c61641b3839e309c0d9845b185607f49b48b5483fb073c61381b308ae309422d8c2b1eb6308c0fe8c29084650620fec1cf184e06cc22d8c2b035a07f460741b3a196304c20f8b550366307c0d58c0f0976073c61394151eb6308c1058c17031e02e40a68c29084641e43bc8c1523e2306a0d9d0cb083e2d546098f5b1846033405c866b181e06cc21184d1173506ce0d681b3185519ae1058c17039e309ca0a825b1eb6308c8da84b72536449225dc1cf184e50547ad8c230416305c0668087010602ac6128c11073206940d381a9181e307c61591b5096e12ec1f184231851107e609841f010630440d29438883f073c61394152196082c60b818f083e19aaa2bc6430ec550560728c12a197156c1058c17019a032c616855f2195469e0e28239043d432e2e58c2e9eb7082c60b8f5b181e06ac60f825b039e309c60980e5234e2d541fd84592196191a8d3d1a7209d48ee1f790a8a34f073c61384591eb6303c0d28c110106063c1058c1700c6304c07281ab183e096c3788fff035a30ac06680cb07da3d7c2e6900d185212e41e791570ab617246174f5b839e309c22c820b182e018c0c781fd1852304c0728f5b097e30ac0d781a9183e304412d80830de23ffc0a48b55209e40361f68429185a40346104f5b839e309c60980e508b2082c60b8063031e02e40a48b551eb6307c0d38c110106432c8d386f11ffe0f3c1f6807ca34f432c0e78c2718261164072820b182e033412e8255049e30bc60c8c1b234e0fb41e78fff0e1212242e6923aa34f304c0a4877916a9432e1058d7f182d3d6e0e78c2718261164072820b182e096c6bf91b483fb053460941cf9826469c61481cf029a303a0e7c1fd1836073c5aa90cb185a082c60b80b9035641dc60f8c151ed6096c0de801f1eb607e28d3c1fd1836073c5aa842b0ef1432e35286f7234e30b40e78b550416305c1f6842b0842109c6148c23184215848c684b9097a432c61541fd985a073c5aa8c130416305c0c7824f01c6469c1f6842b0842109c6148c23184215841c493d903fa11943528c2b0dee06b41e684bd181d3d6e2ad85611eb6308a8d3c1cf209e2d52865c1ad181d413e05c807c839f30b40e78c4381ba304a0e7cc430416305c0c781cf1846158420093d9083f096c8d38c1e839f082c60b93691856310c0c78f8d184a021c20f81cf24da30bc8d38c1f22a640248278c0f09a2304c95981610062432c60e504f84b60b6c3b581f70ab60044827914e8a3318f428c441f883e49b20e8c1d10449310e9b48c2b08ca310c61141fd8162082c60b856108ca07f461581ad035e303c16d8c1e9887310c6159369835a427a8d3c1ab213f50e46094c43819a1184612839908891756129909e841702e406593691826082c5aa91a7026a0bac60e8f6b003a081c2ad80b91ed60144610807d07da013c0b28c2921a24a6c6138c23185a11641c4943b0baa310a105d3691826032c0e7926d02c230bc60e82eb0416515c2b69414a6d351a4a328c2f017230b49b48c230aba519a9b4cc2d234e304ca328c2f181e01840658d77040e3a8430d8569183617449fb8c2f04a6304c071818f019a0b941708c1f0bfa1d7c35990fd26d2) (q (ReplayFast.packedGroup 6 0x304404180a90a3a0d14617826704e609b41388c1b183e306460b8cb5065e018c1b8859118461ae461587e7184a464c2308fe08b2302a41a28c2f04e2305c2c8826d183207040558d7f03f116460548345185e09c460b8063020a30441338c1b196a14740678083015600c48048f870de10dc60548345185e09c460b826d1832099c60d8cb504e6307c067810518220424083855b219a419c611434581520dc460d826104c6306460b85910d3a0d142ad9000868b164434e80a906e2306c1318c1704c230640e083451726308a1a2c0a906e2306c1318c17020a30441328c1f04c230641978107068a033c01883eb1f2630ac61686350abe2a222c8c105182202a41b88c1b04ca307c1308c19065e098c60b81c1019e02ac01886a7042e166462743718152033c0848107006200bc2c88c1706e2308c2b883eb026608221b8c105182202a42c88c1704de307c1348c19065e32d43388b55020e0d1413a86dd183a0dc41c189448dbb04146088107021202ac01782eb14ea0822338c0a9017642ca2c8c51d0152041460880830156164461584692242304c0318cb50ce61aec3a68c1904d61b7460f4591996a02ac018801b005e19c422e846708c6252c6138c23184a156c26d9097213a3d641f68c2116aa30b42e890e927b6196c35d872d04fe1644113904a8ce3018c65a851d020a304404180ab0ce61aec3388c1f18261b76a21875e8ce332d41108c2c8a3b041453940ad98a230b2054c51d01523094018844481531bfc61784630052008c0d9851d01a2034c0548c1f015a305c03181051822020c08380ab01ee1b74611867102663e4c1b68c2b065a06747f091928ce31b7461186ff185e118c01480230366147406880d30152307c0568c17020a304405580f700620fac2ad867126591b7637f8c2f015a305c2b186dc8dff14740548c1f0212041c018935f0ab643346118c4f0dbb00a401181b30a3a034406980a9183e02b460b8105182202ac07b845f0ce230ac52380830ed64f6416b8a868ce3018c041819d0ed602cc16b8fe91ebd147636e851d183204146088671184611e4239847b1856309461785070b32269a338c6ff184e02b460b86dd0a3a306422a80a9183e018c0828c11010602ac07b81b30ce230bc23e8477185630940ce80b30ce63fa47ea919321824182338c1c108aa041460880ab00362e4c2b186a50e9a1bdc0ce867118560e3423a8c248dff1b7428e8c1908aa02f40548c1f015a305c0828c11015600a4236908508de308c6178c2b0ac606743a646dd815a041421e8c11282a309c2358c2508de30ac283846d185e15dc60b9415184e11b46118563134914760828c11148e147401884428ce3115405e83cb0eae19c228ec1051822020c0558455015a305c03180b31fd2147461786f11ffe02f407b801b005e3094112832d232630ac23c846f1846309c2b1838d208e0f2c338cb5507da01e228ec0f7005e11f423b8c2b184a417c8c940a9820a304408380f7005e0d1c054851d1fd219c423e84770dba30aa338c0a9087a04146088347015a305c0848107005e1bfc2ad90cd184619c4833c19b015600c43a68f8788be313e2228c248dff172c05446dd984a464c19786708d73136ca2e451d815210f40828c11033602b460b80630106042408380ab0062008c01481b301661154068851d18561ae422c84571846309426d90cd27c11ae60188107021202a40828c110336020c05580ad182e018c21e80b30052008c0d9845501a2147461586b90d420d1c0178c2720e6304c60d8375050217342e4855b200219c228ec45b08ca308c86691bb232910f601180290366034ca0a80d108e2309a054c1051822066c1a38107004600a401781b3185e1474069941501a2309c236846f08d6308c6158c250c6a141c05486ff087a19c61b98c1881535054613846f185611ac6128507015219c228ecc2f020a30440cd80ad182e018c04180ab0dba252c05986f10dce3ffc7c384b70a3a308c51d915718420fb49c791dd16a9147625b81051822136c615851d0a0e313a7c3c1051822020c055819b015a305c031894b0ce63f548908347015a305c0838105005e06cc1b98c191bd60b5c09e494b820e0414234846708c630ac6118c251f264f8236ec55b185e0414608819b068e02b460b8063020e02ac01783731832070419786dd042e1664612874d0062115422246dd810602ac353866d08ce118c6278c2286e70cfc11240ad820a30440418109020e02ac05682d705ee0bac60f8c1d0336419c61180651efe09546178f87247e119c60c832f129619cc36e908906e6304a4a5d23f1832008c01481b301a650540688c2708d630942cc894aa0cf02b4083810905f617f40178569040d15c62b485710bf9417e196822494eb095461784670ab6020c616840114ea192a82ccc2701e24aaa7bfc02f040d02b60178204815702ac125802f040a02ac0568c2f04be307c82f8c1281633dfc09740ad8156092c07b802f015a11c423d847d08ee309c6118c2b184a02c410682d7201e416460784bf211e3dfe7bf93b2a0b300bc055824b01620834082810905f60bdc60f93a72321403e1fd8cdf16a93e1e159810505ee0cfa058c0ad08f6308c23b8c25071a11f46158471184e02ac05880f70062006c01180290ab630b41fc83cb0dde1a0c7c3832d056a) (ReplayFast.packedGroup 6 0x2940fa8c2f0ac646d460f826504d6306c60c8aab2002309c35286f722b228ec612843f18410296067801305b2305c0058c2b0dfe308c0548c0f01ee0294a0a8cb5184e306c4d2826704c204bc6178c190cf6158c0e741f580260b6460b80a9181e02ac07b827304da307c60c819f05b641aa009c00b18561bfc61180a9181e12f461486730152303c8f882d9182e1bfc61183d1183e004c132826b04e6306c60c8c2f010a07042b191a4802712dc1b882d9182e0d1416b83d1183e1bfc6118d7f05b2305c0098c110152303c03080ab005e1d340fa8c19037a0cec4198857182a452c113836f1f9a306a1a2c6ff184612dc16c8345182d0f4637f8c230152303c25b82d9182e0b6c1a2c345185e19ac6bf80ab05b21dac60b4345868a0b6460b86ff184602ac2b1876b06e3002c6158023005206cc0438c2508ea2a940684345801630ac0d980cf0a450b6660982d9068a09a460c80850156098c60d8cb50152303c1378c1f033e006c0a4943d16aa410c03d4345801630ac16c8269183202140558263183632d40548c0f04de307c0cf80cf01ee00bc0d9906306e10b6616c80a9181e0f44617834525550f460098c11021a042c0178dde868b1bfc61180a9185a3a8439f8c1a85b3002c61580a9181e008c01481b3184e11bc60980d101e24bea087c023005206cc069941501a211bc613400b805e002c60b810f04de3fe40058c17021e09bc0548c0f03421bfc61184bf0026304405580f705b23fc40428c19067648fa16cc02f0689043e0058c17005e307c08782d9196a306c1318345868a156c10342d9983e0b6437f8c2301ee02a4607810f211e19f437b86770016305c0d084bf002630440858061015600bc7f88fd7001e30641e882690ab619ac1068c2f222a18d442242d98dfe308c07b80a9181e043c847867d0dee19dc0058c17034212fc03080ab05b23fc47eb946085b3004c608810d196a306c13194070ab60d12087c00b182e19c460d8cb505ae02a460781a10dfe143c0098c11021a00bc104820523c650f2005c0a9181e002c16d82d9183d002e0878c1b0dfe308c21e8c2f0ac619e40548c0f034212fc05580f7068a002c7f842d9821e306c37f8c23087a30bc2b186790152303c0d982d705b212ec60e46798dfe308c0548c0f01ee09841328c19183e0b6c33c908e887b19ac21e8c128cd700c404387e7184910f60878c1b04ce10f40548c0f03421bfc61184bf015603dc7f893f705ae0b6c3358c1e8b2330a4806807a821f32d40548c0f03421bfc61184bf015603ee6bf80b3a1fe4f5c1e840138dfe308c0548c0f00c202ac04181990166305c0098c1b0b2232d42ad80fb185612fc23286750dee4f541e840fb8026164405980a902da4e7c37f8c2301f6117c6128a850af103ee07d8c1f0052004c60d875d004606cc65a8a4701a202a40b68031003629cc16b836d056a043a539c0830166305c0548c0f0332004c60d8cb50b22156c055876a81f7004c60d80b3182e02a460782db01f5004e0098c2f0152303c01481b304ce10f494d8a47802630bc0548c0f0332020c37f8c2300c202ac22a847708fa11c433a8c251856309c37b8a728b23004c61780a9181e066404186ff184601840558c1b196a291c33a86f70b2211dc23e8471184a30ac6138a73871a12fc80783c88b2306cc0098c2f18361d7401480230b21291e60d875d002630bc0118029036611542c8d02901a103ee3ae8cb5005e03ec539859120be306207dc6ff184602a46078023005206cc07d475d996a004c61780b3182e02a40b6939f181e1bfc61181b3019e09cc1368c1f18320b6c539846508b230ac6138523094e402a009c0b3182e02a460781990dfe308c055856308ce004c3ae8c1b196a2a2416d8a47183d1d7600986ff184602cc60b85630152303c13082651832307c0e0920905b641a425e8a89185630a4339d4150a52309a009c6ff184602cc60b85630152303c07b8023005206cc543801301a6505465a834501a2309c60d82db05b211bc2358c1f183a30ac612837b20ea1d72009c6ff1846119c0598c170ac602a460781990106018405586730cea3f5437b8a891726004c09683d095131bfc61184670152303c0cc80ab010602cc60b85630ed52a1e37f8c2308ce02cc60b85630152303c0cc808301560b5c3b583458dfe308c0548c0f01ee008c01481b301a650540688c2708de11ac61590eb184902ce01780b3068a32d48fa8c1a868b05b40598a87005e2a24134826f04c6306460f8c1b068a29ca544c0b31efd2a1e37f8c230152008c014802f036611542338465185e30ac138820d01a20acc087c10f094e2a922c8c0a9181e020c030859094e702a4607808300c20cbc2c8d0e7182502ce0b686ff184602a46078023005206cc5398271016603ee22a845920b20342059c0a90dfe05b45398271087a303c0cc80831846018405580f7036602cc7be8591211e03ec61584b714eb11f42914a73a73e31242b985f7021d291e132826b1836306465a874c8dff02a4607801b0dfe2d544d3d12b00f526960548c0f004600a40d990ad01e6307c82982db182d252e211852c8dff02a484f4007a762001c0fb40ad815a30ba36ec0030ed519e633c8dea8ce3098c2c8c02f1ff1147623c84731856141c61243719fe20d1616b8208815302ac07b8031020a))) (q (q (ReplayFast.packedGroup 6 0x3c461385d7196a0084033800b0ab615bc60b824f032a1adc35e90090e1e07e40dd81bd182a013c01a81b787220e646108c25080a1f6a0cac195183201d46178b9b183630b42b78c17049e15ac2ad817f01e2309c2eb8cb50042304c00581b30ebe0a04087827f183e0ddc607822723b230740db8c150dc650fa0dbc067009e07148178035058a43220cac075185e2e6c60d8c2d0ade305c127855b02fe03c461385d7196a400480486b719c2043c60a8c0f009e269a0bfc075185e2e6c60d847b185a0084609806703660344125827104da09cc60b8c19183e07040bf855b03f2402435b8fcf0ebe30542eb944720f105fe6098075185e09cc60f819504da30640428b9b183630b41388c1700c6092c65a80a9184e175c3af86b70d664024399906108ae116c16d8c251856303c1cc86b880eb30b40108067001601d42ad855f0aba305c6119163183202a4613941508ba173c0db8c15009e070c8ad803501760e1c1c8839902fe308461283ed0fdd06de61680750aba308c2af8c170ab606dc05d81cd040d06de61680750ab6157461180a9184e173c22e94150abe305c8b18c1904b200840d9817f07da107461084890b6a1c3423986bb20a6338460d417f80f2448c3fa40a981e2512a03ac0a902fe309c03b90d1185201d40db940f182906de0bf8c270152308c2338c2d00ee30841f9838907961bd47ea81b700ea305c078806703660d3c60d81fd200230620fed05d04c208e4247829480eb01d411981b70152308c2338c2d02fe309c03b8c2107e60e241e586f701e201940108c130366458c60c8259042a401433a8cb51836414c1319161091e081c0fe81e1052908568b18c192446488460d8241182a08a448640758152308c2338c2d02fe309c03b8c2107e60e241e58fff00ca168c0108c1300ce002c0d9857700ea013c0e180350a7a15cc8fb861b181e1db49f68fc50326306c60c8c1f196a3f5a03ac5a3015215dc0db8c2308ce30b40bf8c2700ee30841f9838907963ffc07880651826019c0d992c503fa01d49f693b51836123c65a85d10f66401412986f083fb30b40bf8c2700ee50ec60a81b70152308c2338c2107e60e241e586ef0d4e03c401081b3183222840df905304c611ac2478c25052a089c10a41b782fe082c613417f8152308c616873f18361de40bf8c290152308c616873f18360fe42e79415182610a4610843d224a3ffc6158709219606da0bfc17f046602a46118c2d07f2173ca0a846700ca00843fb87090e1e3ffc1e583cf071a12e425e8c251856303c2c8847503fa19d20bfc0a9184630b439f8c1b01de0fe42e7941508ce168c01081b30aee414c0bf8221184210a461487f70e123ffc1e583cf071a12e4a2c8c24844302a461185a30aee05fc616802103661cfc60d80ef20a60fe42e79415182610f48928fff18561c2423a81b78fb630920bfcc2d0e7e42da054c5a3015230b42368c270b9e05fc60d846d036e176c4da41b788e630942368c27017a30b41ec8f6500fe50ec89c92c512f905fe0548473184a021c60984791856065c2368c27185a173ca0a8455017a168c13a82530bc226d43d883d90c9a01fc89c40a9985a00840d980a9182e05fc60d80ef20a505fe0548c171aee304c0bf8c2b036e307c0ca837505ca309c22e822085cb03c4210807c844330b42e882750b46309c2f087b30f623f2a0dbcc2d0ba209d42d18021182609bc8388205184e178480282e51c1a11740db417f985a174413a802103fa168c6098067036611a40cb817f183e09bc068820501e20b947068c270bc206de60e87b306ee3f2a0bfc4690c6a1d7c2dc86fb0d6502a6616802103fa304c0548c2b032e05fc60f8221183632d42e881b70ebd08860548c2b02fe307c31a8c13032e11a4616802103fa019c0d980ef20ba3064800874d0d421a94a0a86e70dbe309c2dd8599184a41bc7ac417f88d230b40108c130366335c60d826520c902a6616802103fa304c0d980a9015e06540c88c1f182228f40bf40a9985a00840fe8c130152306c65a85d1036e1d7c0878c1f181e088485d943e836f018c616802100ce002c35b86b3201243f40fc919b184a06ec60a8399009e00d2054cc2d004207f403381b301de41748328c1904ca400460f86a10db602a416d80ab181d02a680086a10db6002c0d98353036e1b640548354836f400434e86a70382304c1a582170b6206dc3a64353801606cc34f80a906a5043e65a8c1300160a043af8377021e307a339c24f08b20fe42b08cf50e123ffc80490a08ce311dc13390648cd7002c3ee45919826065c0c88c2b2466304225dc04f00f510f622c83ef1ff5107e22c8cdf209d0f466118c17049e505422a8aab185e11f4615900f178635fc9ec43718342068c7214345a17201ca16cc00b0366304c94881f582c230741759438839f0654609410f9fa63072003c24f001606cc32c9009000e44dc16b81368167310c5aa40ab801606cc09c813709b60b5c6158635208a1b64054c32d06ce3042052c19722a9004e079841e801700c437f8c23001611547c3400b982602940098c2f0cd6002c615810f05b2305c37f8c230152303c03080ab0036064c0a486f116aa05347ff859080271bfc61182d9182e158c0058c2b014a043c00980a9181e02ac8f880b2814b004c16c8c170dfe308c0548c0f0156) (ReplayFast.packedGroup 6 0x11cc61280870cea1cc423c8c2b08f630bc31a851a842f073c61380af00ea308c00280b3182e093c0128b55196a017c0d9808503821d348ae86f10ab61aac3978659042a30841c882210e4a46541f28c25185e033c2cc85d31f96085c2db836f0696422c60f4221804a2d5400280b3182e073c6138659042a308403a8c2307da106c0034215807e101c68841cf815e01d4611806d000a02cc60b824f004a2d5465a805f036611b40e78c2d004203441368c19010a0854378874d0cb2156c8748f5d184108560e78075184601b423681b3185a00840688273183e068c0cd8c2b157230420e7c1cf1859073605780050166305c1278cb5001606cc3b582d70399073e10a8c25010e30bc03a8c2308da02bc00280b3182e093c0128b55196a017c0d985d10abe314460f81cf0fd643f43b5834d0d6617520e7c1cf183d085603a8f8d184502be0558075184601b40128b55000a02cc60b800b036604dc09c82d709ae134426d8c291856116c2348461184e30bc6128c2d19a60e647f9841504da30648308fe50caa4ec4874803718424d148838f5c80eb002c0d98075015e085203ac02516aa001465a80b3182e093c6bf80751859085605590a7015601a4110845f08ca309410a8c2a844300140598c17049e32d407d4215842a309c0128b5503663fcc81e80050166305c127802516aa32d47988c2f185a09b42b08c1920021a947f286f70caa0f3400493b0842b00140598c17049e00945aa8cb507f611646bf8646800b306c0028c2c83eb307c0e6c2db2469072e01f84070ea906de13092e8821f09848d640e187f63442002c02516aa00140ce40b3804a0b645aa4005800a00840d9855f0ac230bc61182671fe9001600280690157303c01292aa802707d46094005800a30bc010802516aa06cc070810f182e15dc12e801320ba034460c80b304ca02148008c1f0d42402436d81b70156303c89b819f05b642ec36e41b7804a2d542068415184230a491690bb22a630aa087c0e1000a30bc010802516aa06cc8298455036e308c62481cb184e11ac237945b184a30ac0e6876d182a310c08741cd804a2d54043840106e2310c32541cb804a2d542008021001650540878c150eda070c30d8ec5184210f401f86f70cba34420dbc45504c6008400581b30eb20f7461381b7006e3de410081ca836f00945aa8263004206cc3ac8c270826173ca0a834481c300945aa80e1033b0b6460b417f9f76081a087c02516aa00f48778c2508d6515461340e1800a30bc010802516aa06cc12e801320ba034460c80b304ca400460f86a11fca1b6c32a80e11846119c03a40e1804a2d54a22802516aa01cc01f80ab184244dc1c8841b07c9004e12e8021004a2d540d980cf08aa004c03a8c230eb211e42398c27185630942e78413175a03840ce81a30382304460f8c190676452c0de8c1480eb10043234013804a02ca002c021004a2d540d9801304ce309c068941508aa11ec23b8c23184a411c37a8fd5000a43bc01e8c1522c201d460b4005836600840098c27004a2d5423b8c2508f6308c82386f70cba1bd47ea847d18561154209941500ea305c2b68d11004a2d540058005007e00f46108c150eda070c76282d705ea195a03ac02516aa002c0d990ed05ae4a44609402582fe156c0128075036e306a03ac02502fe156c0878c2300ea30bc616802100ce002c0d981cd184e11c403b80d1184209c4136827307e60e2460b8c19183e43448008c290d4a512437b8c0f214e0f320e6c02502fe156c0878c2300ea30bc616802100ce06cc22c83f90bae085413880d108ee107c6128709071a4472012c17f00ea30bc0e68c170ada159c61680ef183603c461385d7021e308c1fc84590ab6304c0d98025181e33d4384870d1ffe1aec1e7875f096e504460f4025839a305c61680ef183603c461385d7021e308c1fc845901a605fc2ad80651826019c005819319ea1c2438687051ffe1aec1e5843d079e1d7c007838d1842307c3998c2500a2009464041cd821e308c1108c2c82ff043c6118c2d02fe305c0e6822181de03c460d8673184d07360878c23185a05fc60b856100ea30bc0108c1300ce06cc0e682151836004c1338671184e0344612845907f211f41c68c2b07963d843b14215982e043c03a8c2f185a008403381b3042a034423883d1184d0856616810f1846158403a8c2f182609b41398c19183e40047c2875e839b043c6118c2d02fe305c2b08075185e0084033800b036606dc60d85d7184e11c403b80d1184209b413983f31832307c868900118521a94a2486f7181e429c8c641b7821e308c03a8c2f185a008403381b3002619c46138c25282a11641fc838d07963ffc3848483227206560288f6a82ff01d46178c1304e24f348b1934122b6401460c801d182a3dac042810f1846019461680d301de03c460d8c27049a08a422c930a821f01d4617817f032a043c60a81b7182e07349a041b7985a01d46178b9b183605fc0788c270bae043c60a8c13036e1c3435d875f183e1c248048cb5049e06f4140929503ed043e0ca8c2d00ea30bc5cd8c1b02fe03c461385d70176013c8ad8c17049e06dc38686bb021e269c60741b7832a30b403a8c2f1736306c0bf80f1184e175c65a847b182606dc1f2945d07da44ac3b181fda37a303a0cacc2d00ea30bc5cd8c1b02fe)) (q (ReplayFast.packedGroup 6 0xd2c1a488b291bf33bc9d58d80917722ec70085d11c6d22ee2eb85cf1c0922962fc86aa86270c4c4ad48a39a3a381c0a08d9a84b7096c12b8e66884b10947ae8ddc858345a416043138626248a450c9cb139d215e2fa85fb03a1042e085817c8983128c28984c08c03181c3008a5a8c234c4c3088a6a86a716141a9410585660412429c46528c51e3e1fc878e82e3066c0b8476b88261daa422c459247508ce30c8232906708f47d94671811e19c2410c28b0485201601c8e8e8fef18649e2460d8c4218323fac0ed21ed1fbe15392d68fd73e6499b47e987de46623eec0e321cd1f3e3048fa28f93051c9b9460d8c02183236fc6df159d1eee18c8a6e8a7f0ac429f47b38b1a2aa23d8c0591f691dae01e8d108ebf06a403a475d81b23fdc04a475987e6201231ac1a30c6a1fa23aac48f0b7a0f6494141cd839a28e41ff83f707e22fa20e6c1cd0eaa102c2018bf28eab3c7c2088be4839b0734790474f8be217e41d0474d851e507a39fc613249646a48e6827124511cbe21a908d086514a615282dc8a17289c515850b204e228c8118a29141a1cbc5038529142a048450f8117074e13dc8f987110e3a1cfc27f852b143a18241728fa3252e27d239fcd610a2640fc50e450b945627e44519023145228343978a07142a045c1d384f7096a1c44391850b226a2872285c8a3093e142c50f44c59f5a1312397d013092614a4281852c8a53404c89a850f143a1cfc2748503142a281c24f852914561cbc3888adb1f3a28841d191828e5f182438e84c30c7a04b44fe91c313e914a639f85290e5d1cfe84385270e5f176c23e9036839b073479a47258e4a2d1c2d68b4c8e4b169c2d48b428dff2d2c5a985a516a11bee3dd8bc88deb38446d3814917a91bae30c84e28dcf079c99f46e389f22c3236fc4fb09e613e456146dd80b60ef236dd0fb225d1b6629b91ee8d7b138c07e84dc8d73016c7cc81228d670a7c16046ab86020c0c137817e8d4f37d46c3814917691a9618e90c28d430c84951462f86420b342fa862e892b10dc24a859a8a17144c285469f854e4d8a2a4c45909090ebe02283af0dd6025a15dc1d90e6a1b0415d85488cf713349c6467988fa171a33bc9c10ceb18e44e1466f8c7e19b631d89c48cd711f49af46578bf20acc15892d08c9f045408c88ba8c9720848c08133227d191e03693588bab2fa42248be68b7330dc6d945b78b6e16e44be45c3a1920f8a2ddc01d005e047a2dcd15f0b6e0e9c4b745b7a41a457a2dad13d22d916c63e48117022a284a2c8c11b2485147612b825b1be512e61a48351152d11d6230913088e70eb4973446f8206497a235c51f0a5a11b426f4455a0f64d7c19e441f854e46e498343dd9c56112c63043d180a6027a1e6c31d1f710e8686483e686ef18b416285fc86e328dc522435586aa15f42c2896e86ab25c42c589ac86a716044d7434f900a119c3274345805e006c0f843318742110a082d2770f1a0d5c0829163060d0b9614585e285b74d2c16942d98aaa17e416942818a6e4b3212ed3dd2779096615382cd222a07940998034846714f4986422187b646a210bd3bd1ef6425210acf9f283507f60fe8117023222920fec8df022a285a012c025190631ac1148c7a83eb3d3405681f5197605745c441f582a2051c5b941cf8196081a0e6ca39080e2fd20d9c06b000906765ca885282bf046c8d584b481f7084419840b3853a4a22057c07720ee178a056d1af02a6059c0af40ab82422e8203ac0ff02f100fe6b68183186900960128e9b045a393a012c22f04563922009c0e5217d0046131876d0386458414893df230601749df81ec801708e4149400785520b4a001c003015500160e18ec4800700945aa819d0006001460980f3184e19ac25b802516aa058c61484d1099a308c6158459032e001c0b0825b183a170c60f40058cd6001461184d1185200943e78b54800b00945aa8c1b000a305c33584b7001630ac266926c8017093c2328bc3000f000c06980fa800b00945aa800b0366004c09b4003801606cc03a8c230006001c23c8c2b0342303c09c800300ea308c0038479185606840028c0e800f000c00391f1181d001e003866a801b0e441f14007801a307c00180af00ea308c03681b3000a303c0cc81a1182230ac0458f71015900160e78c27015e01d461180b3182e00140128b5509a230a420880070e12413a006c00300ea308c0cf81a303f9000e0e78c27015e01d4611806d000a02cc60b824f004a2d5465a800b0366085c60c8003184200fc20382150cde1954043800d1fca30940fb847305ae44b40fa4003842e306404681cf184e02bc03a8c2300da00140598c17049e00945aa8cb500be06cc1c880110de2021c6128473225a034460f826d185e07342ad874f00060fb47bb41cd8166305c89082328023085c60c808d039e309c03a8c2300da00140d9822100220f9489680d107c6307c136874e8023088480481cf184e02bc03a8c23000a02cc60b8cb508f611cc6178c250ba6021c00883e70ab607346208c1e802300945aa805f000a32d405780b3182e093c03a8c2308e63094043866d0d0611e461591550d66073c613847b185e174c140836f019e085c60c81b3096e096460f836b221e0b5c196833b03ee3044008851d02e9096600280b3182e093c65a802516aa017c05780751846) (ReplayFast.packedGroup 6 0x12dc1ed869b0ace48040cf80f7032604bc33e86f7028235048c68d46808f013c7b580f101a602f405c8683038600140f993e91fb641dc1628feb01ce066421193bf025201841a782551ea6487451383751c3a33ac6308e151c4a38046f08047030a05c41288dfb24ae3d541ee8e2b044e117c3b84375828234646998cd500060dd40c18876869f01841f6819f0326050468c8d5d1a8234cc6a38d5f00060944040834e833f018471a8e1d18c238dc70a8e251c020204129819f069d1a6e8578c788d0700140e1804f00ce07cc16782a7040a03041388c4907aa4d2a2dcc2710409066e0cd90f5065e1b5c341817285f718e431f8b0081cf039c9f482f51472013c7b580bb22b602d400281c300ce07cc16780fd147a4bfc01a40e7a7d2013c7b580bb22b6186c00281c301ce4bb40f9c04f03e5039e0278f6b0176456c00281c301ce07ce0f9853727e1039e0028fdb009e3dac07893e9017602f48ad80e705f6042418d856d93060e7e320895285f711141cf91b8821330dc2dc82fb1871039e08493e9000a070c07385f9054e4fc2073c04f1ed602ec8ad80b500ce15b429b920101fe039a2b6c04f1ed64fa405d915b0c3600140e193f10bfa0b3c086811e82134fa40278f6b0176456c30d8005038604242b393f1054e0b3c13cc101023d0426176810927d2013c7b580bb22b6186c002921520fa089c13c853d0ae50bee2268dc084f3013c7b580f101a602f47ed90771b72371c6cb8c3d1b0235cc6e88dbf05f601140c8845d04a64932084d3e9009e3dac05d915b0c3603c406980bd1fb641dc00283ed05da48542b9827920fa14f4113810905f730dc2228db3089a30e2176d3e9009e3dac05d915b0c3602d400281c300ce15a41ea93f1268a285c1674109a7d2013c7b580bb22b6186c07880d3017a3f6c83b800507da15cc29e8279285a111408442799876020417641098bc209e408484830e123ffc17d85d712c206d446942fb9b32364c3ac8d9085db35f46e48d951b7a35c46da825300ca06441a74279917635d46bd8d8308b2094c9dc41998a4614b2047c041030e4712002d3e9009e3dac05d915b0c36023c01080670386066400282ed0852023c9f4804f1ed602ec03381c3004206648ad861b000a280403b804f04f23daa176c537210109e6552852c83330acc153917f03e5042622c845d08ae3cca073c1c3059e07ca058c9c1122209e44b1408f885201dc0cc808f1aba3d1c0ac8e34811f0bb40cc8429009e070c05882712452023c0f98fb9147233146e581591b01023e05882712452070c9a085670ab615b483b808f07da1074214819905da28ec22c804f00ce0424046917f14020beca298cc51b86365c6b9944d01ce1bbc3308a47187a08f434d4a478082061489941098212291602781db816a3daa084c3b3016209c491481c32682159c83b808f083a10a40cc82ed1476013c033917f03b6042452541dba2fe4d042b3855b08b201941f68dc31b2e363450082fb010e5134073824d1ae63ffc378818f14ea076a058c04f038602c49f4408f83860e4c0478a45040a033c2224a458386013c058c0b10fb9023e1c9804f00ce070c047934104e215b4914934525d528ee79e8d4b02b2389a4e7c45d20a91f769f2820685db0bb40cc842919de051c71c42fb8766022c8bf810d14950bb62148199148902c60588199885206649f482fb0fba00a40188103009e070c033814b029a3dac77e80bb21e6456c17689ce8fbb4fa40278f6b009e070c03380b50176291c3ee42fba7d2019c51d874b01fa0bd417d80b5000928ee9f481c300ce28ec9f390f31f06456c17682e10a6e02d40808004947706642148a3a948f186c8ad4a3d81fa3f0c09c4a3b9b9605946d24199883a389c03b8e3508b210a471c804f0386019c83b93e91ed63f6c70182d7016a02ec0698c6522b6020430d87dd01ee0acc07e80ff020636046f28255097a066471e82531fe11f76762917f059207ca058ca3b083a10a451e861b0ae614f42fb80770386013c0f982a720fa0fb416b80671f7241dc7b58fdb1fd628e405a80bd048a480c91f80f7065a11143ee8e191c4e38e46c08e2f033e12f405847dd948a371c6df8daf1b2e30f422e806501021f72522c141029a358a51ec04f038607cc51e8d691f7238f451c81411ba128f67a78dd71c7a05947814a3ba42a10748c14a3985d64fa24e7d1cd0a6e273a515ce3d1c4e158c6fb4a299ea617f2513ca270332064c0cf8dd8944f289c0c8819b1af1289e6b78d6a944301cc402803b0005287e4228a1da1e2435250ccf6d160d22b60418f88814b115c07280a51fc50ce60d383390f5922ae45588ad116d27d64fa8f6c942f019c0269416942b4bdc49543bf80a20efa47dc8ff0c7623ea3fcc7f90005284e7a485d11d9528360d5837f1fb91c96042824d0de11bfe39286fe81ab037406a8c5c9397272c0f0917e8df317d42fc857489d7128c0b78494882f13ac7ce86f9082d281e3d18a7a93fb2dd40a88cbc93f30da413292589397272c2a847c18f82238c08a8a1a93eb4d746ee49cf82021ec24e5d05b03d215624d6c1e125a1243603684330e4d20a60609345105122ae45688aa8a2f020c28384610a2d22b648688ad118120a630e8fe7105122b61a888ac934f0fb403949a58f8246ac7d848a7914e045c08a8a18921b))))) (q (q (q (ReplayFast.packedGroup 6 0x163210ad2770f1a494c10a4a8586be0d7424bc48f092e034253cc01d03ca0b4c029828494e70b3c4758a3287ab0f54a2890cc94df4e3490e47ff8ffe506a52dc493144e293e21992691ed5293615382e7027203f416743bf8c7219044b24017892600841ed84fd086610b493483bf210200cc3fb84a5002e0bd44054a4b9b4205245e74a478bee13542b9458d92ee16344d94a3b8a56176a51cc5f70ad2139a513d21b143b12642f146e389e61b8a503c5bd07b215da4f4c46d0b85273e48685890ce9272e07f817c935f04cc00b49ad901e4e6a491c35706fd243631f902a91ff03f43c448eb81fa0c0a473c35f01a10b0624f811b0581234e252880a8e8f03fc08f460b91a6293453c8aeb15b2233c5648ad3054a182c0b784a113d21b4c3a3853315c5234e31c8976918718e4434c641152d1e8e8a28ae6897318e45274349869229041a484b914d90d2650383490f46293a19ac2a504220cd2286d253060d0cd621b84a302de0cd4286485f858a1fba426c109018e053c421c843109a11242238c88909b3b842268c8a818f031c5b38447089a2d92421cc8d1de6112c771483d9812053c6e54837864e0e12418d3491fb120a62dd82d2904b05e403a8345000d208e05d849a81ef03ac0504017802e03da34dc0170d351ec600b87b09037005c4e54817802e20a2409c0171359195e00b865685b7005c16d4259802e0962237c01708dd203e00b92009017005c984464b802e192a20fc017083d1fbe00b8ec48fdb005c52547e3802e416a3eec01724911f3600b92bc8507005c14147c5802e1fba34fc0170d3d0d6600b83588f7f005c9a547b7802e4d123d5c017261d0ad600b82b48f4f005c95c479b802e480a3cac01722fd1e3e00b905c8f07005c3df4773802e440a3b8c0171ee11dbe00b907e8eb3005c7d34743802e3dca39cc0171ead034600b80d0891b005c2464035802e00d2393c0171ea11c3618789308dcb0eb446146d785ce4f2a333d11b26490b0616092a0866705bc3bf8743066518de2bf89708c670d544b94213867605ea0dfc043045a06fc04a8667042518064d885d5862e248a2b3c0fd0271121e9e38138818f17545b140c5972e05846c040b7829e052c5d740b387124eba04ec1e7269901a608f82d2804f0b2c9ba40238a063eda00bc0270612121c06380c5002e1e6c65c85672705005e00b8027061201a200bc4870046005c08f93be80d7127c39c4067812608da013c02700ce01ac31c882500ce217c033806b0c72124c24380b70046005c41e811f0f2a045c17287c5013a000c049883080cf019c2b391b680d3008c00b8123236d019e0138487063e0c8489a80671036205c3f180b30f99019e3d38487064244d428180170046048c03480670ee61eaa064c3211ecd01ae411806b0192031c42f84930b96176a036c4ef1f3501ae42f882300da01ac0338577243e21a42d1860109fa124c2748843106e10bc304849f07463e6c388876f0e3a18cc31b8513109918ce304806b00d20d1c319941b098604b43f646bba62a0c8a341c4590791121e24387b68cfb2e140a38b6e890f18f4243460180da019c99445798e2e15f42988dd48acf008c00b811e8a7b052c5d24487902618ec40584870e4e124c03385031219121e31c880e88cf25d44d88581136d115e22b8c0323d63cda231c5f90bea17ec2bc92dd1891117e17282ec88af485c3c78bf6838714ec0e1855287bb2ffc71781491b850f3e1e78185030633aa1e7c003030231821bac5cf0bae3b421b4ce211bde06046a242ed85da4c9c90889ae85db2704907897484ff0fcc3c142559e563cf41f78f46813302642434005800a12ea0f9c44d008a0fbc1c4843d0dca0ec20cfca1d0879064e04080871895039e47f88eb0a26239a023c0bf177a0da2002c047000a070c0278f6b0176456c07382cb03e5039e0278f6b01e2039c00282ed0859039e83b906d009e070c002804727d23dac05d915b03e60b2c21190770c36039c8c1907d044e156c06980bd1fb610ac1f683750b4615cc29e8445032609540cf827f0cd2052c75690d518f909fe22e86f70e1e12242e78ec327fe3b1a0cfcdff18aa067c6fe425584a6174c4e7870d0d7609fa0c9c061079e094c12a8e0b1de63b8c646819308c6438a12ac14b1c3a09541ee8980879f38040a58eae86eb039c0948047038600140278f6b0176456c0f982cb27d2186c164842320ee0c048c1907d1fb6089c05e842b07da4cbc2ad85730a7a11141ba83cf1c52052c77843cf88be4ffc3778fff0cc21c2422b814b079e3ba222bce371c0a33d471e43cf9d62439464943759c62052c77b434f88ce0f3a023c1c3009e011c3ee42558ba2174c71a40f78c3a138c6ee85fb0d35011e00281c303e6011c9df93e8808f1a0c0e1800503e641dc023847f058a3fac02780f724620cfc9f6831d1ed602e48a38f5304a903de9f4861b0406013c7b5907701ee02f41a7857320da171a1a7c683038600140f9831d008e11fc83b8567228d03de21180f684d31814300419f808a05c622b8449090602668128098825f0214040808718ed03de023847f0d06070c00281f3058a3fac027842d0a5a4e942b8920b2306176c7ed907d052e09141348372808f011c0278f6b01e2034c05a93e905ae3f6c83b8683038600140f982c51fd6156c07383ed00ce) (q (ReplayFast.packedGroup 6 0x5c0f18b670442106431283c303ae45f401f82cb20da09d43118231802e18e4118889911f2238c45b88e91e5210947cd423189da08dc08b8003096a4fe438b87110e361ab4391868102d2060c4f58093046229fc1088afc807f18940f183c3019648dc0e3874d00421efc56181d7002e0b3c08880ff01fa433c249906d149e09d42748639007e226445988f911aa22dc47488ed042204b421b8d8a807f13b401f84b5046f2a0c57789e316322c3419a8b10807f1c5c38d86ad0d0200fc4f393f9046d00fe01f816889db28fc5338a5114aa29740b78fae88d311a431a416b82d60efa25cc2cd059e0d144eb416b82d618e444643c38196087c2764299855620a20b5c1c720da071c31c8913132618942558017004205ac1a2823f0eda281c3ac82990596045c001809313090a661bf81a713ae1df20b5c28f038e18e424989930c46189456884ab002e045c93f816b0b7a0f6446e89a082d70a64096871b18c61a041e1816b08c601bc169842f210212e246ec3db09fa148452d4591a5961c9a276c35b246112ae2559183239a0e8c0eb84ec8443186411044ed8c721894311888d125616444c944ab9f922b4431c862503de24ac4d9928f03b21b1439b80170c420c9c495812119ee237429984ed0956264a568c0170c72250a2c6c0930b1923d631c88f49573046c8b541c7838e2aa2534c63914d11ebe3d791cf17ca10145f94a7ba6a22f3c2008eea93b73bb42008bd0901703fc40f47dd81da49d22c6c117000512e602d811e8583048400141c78cea0efc16084b9038e509225cc58d0c42005c6e783272391071e2c691cd230618840108537002e2ae425c81c715ce078c1548b671f2e10647d085bd0b7e4414918835b0eb213e4282940926e912e600b82c10fba12e431c8ad113b62b944688a7b15aa0cd456044198bb610642bb42c1a85216348e681d7002e13d43ee880b1b9e18e44d08943111a24ac14e82c09017163440591cd230614dc57381e305524ab47cc81791743032c1ad8db0901713d43ee858d239a460c02e8621002e2ae440581e316ce0ee47cc917d072205f42bb8ba10a0a1d425d0c5d90a56502431c878911192d9e3b6941d0409202e9c3858c8fbb16348e6918300ba008429b80170c322e840f0828b27520b942df87f5245209143fb87dd246d071e30c805d0a6e00840e381e316ce0e5c3ee41c7804243ec81781c710160d0c19e81a71ea52e862c685370c3247348c1805d002e2b9c5b390c695cf3efc5734b9b95b6090a5cac80f0ae92e4e2de83e10aed2d9e010846307be1efa5b2c0fd1bf1098e8b1826296c71b2491e4b578a6e46a41c892b496ab18845584b439a924892542c10326b5005e00b86758c7e19d22c7c0b9052904c61778131090d098e103826304850bd617a8621257d0bd62c785871369005e17a801709260b941df44eb8c420c5200bc017077d0a4632092a7248d041627e92c8802f041400b82f524fe168c12e93bf277a078c56180ff24ee0a44542863907a91096356871687ab26ac4df898513722684446894f0a6a13aa148d3bf04ba4ef40f18ac301fa1d3430d875507b20d7c4d24105802e0bd493f8493205a41b40108657020a0a4481491830c3647341da83b321f607b40e191a9224e0f6c2544105802e0bd4249927f0e9a0f5481b847b16a63dac212842f07660412212c01705ea49fc24983d5206e11f423d902d14b62d4c274802121f644143f1878d0aa20e8c5aa4105802e0bd4249874d07aa15642a98b43084a0e8c2f88105169613a45aac6250c7224ac4c9888d02be253a5a9d06d0926006c1da92e316850f563a6927f20da008432b91830c3647343aa83d921f60d7c9ad80112352506c1ed83d496a30b8c863441f96be10041fc8b5716f90bd620f8aa9002e444c0f091830a6e373c7cc86b915ce0e449359215272e0bd42f187f504890bd600b9183072248542de91cd0c3646a4002926b00421e0c17a82f122510bd630d91a9224e0b8417a817d03ea14940d8441f802e107c5544b4d86f60994148929d093240da20fc0212306473402e8b4d00620e5420f8fbe969b14dc57348ffa71a23fa561c02115571e543f18550950b4ef40f1831b04ba1d3401086570c3a2aac5618f6b0e721e5454283d3085d2d2e5808a4e891f11ec5274425884a123c06680bd00420f5c3a19244968f081c9a092ae968700842ac92d50f29109601085590aa60ed43f1903702661092583c41d000a46a2555c31b277e03f45554b01a8ba176a573c551214a154a56dd27504892b6625d8acfa71e1562561c2ff040e0a1c1be4ab980ee3d942f14aab86060c040e1936093eb14e44fa4aa98c724e4c4bb4a89886e38b2543d14126b9273e18c895a8f6700cc00f81f0802f005c2bfc57f0c6f18e44d9457f8c7215fc4dc42158f6618dc3d9896e802f273c10a89cf077e005c17281210b764ef412e81f0934b0a9c18d830087b300843ac941d01a1005e00b89cf042b124c2c64017877e273c1728215139e0f6400b858c87b316341df8a890a5a2a1c9df842d07b2148c1af837f0612188c4d24a898c4a0efc27493bf13492a1e4e783bf05ca4efc1db8017150e14b45528a4f07b2148c1af837f0612188c10a89a4950f273c1df82e5277e13a410a8625134b18e44c989ab129e26944954215855e0d5c10a458d8c72) (ReplayFast.packedGroup 6 0x105c52e40c5816e031221fc127087e2b1431a862f0b1e20f420bc309082d18d60938ac5087e47fc2c78c09107a0c6c16586351ac5163e0e389bc887f141419092a30a0a0c8421f862d238617d42c784b8887f049c57081e50a0a0c8404e862d1bd217d416783b7023e00c429583e708ad019e3568066877b4c141de4127887e012c09386210dbe14148b684bb00f601f40038299003602ec05c80ef044a0d9c3c4824118d22252478cf2b18122fec2038ddb1e8d18d60a188ec887f2be431a81270c421b7c0e38505087e4ef44788b09a7462b969be82d291e339942aa92c51e5608242e0874f1d2a3d3c79e8bfb016510fe57c8635024e188436f81c70a0a30240f38ae50a9e10fc47e8dcb27462c222ccc5991e9d10fe09386210a0a1b7c0e3831b161a23c411185c126563aa47a78aaf0b321d4421f8f4295cb2be40f581270c421b7c0e3850515ca23f43d18f2b18122fec2038f47212e00c408f937495cb049c31085050dbe071c9df82a7023e00c4081912715c92be61db8af8961b4efc12e874724ed2be609386210a0a071c36f8f2b18122be48a288fd17f6101c6e58f47212e00c400f811f1613050c6b14af9824e188428286df038e0c6c41ec7cd107a3bf2573c031003e047a572c5c107ce3d3c5fd8aae95bf0aa400392ad00b61d1a56bc26527fa0db2093cad7024e0c2428287cd14ba06723e6c7cd054e299256ec239258d2b6e8648f790b852b5e0938309070a0c24318862d0bea0b341678059023e03fc29591db061218b42fa82cd1bd20b3c02c811f00620f9c8e1863109d22974240809d077a115c498897712d625b43288966807700ec01c800295ab2f14605859917f92abe56f8aae8f5f2af456b83f315a9115e3d7845695af2efc5f7859917cd2b460a78ad117192b565f88bf90b322f0229ec53d17192b4620383f51b792b0e02d805d05a92af65ff8bc70b323032559d1d323a91b46278899e8be70c6c5de86d08b2317dc2f9859094f703cc8694a638c762c0a4e4c9c914c6104c2028bca94c72f4c2038ee694bb45b425d82d486eb0dd47a78ecf0ba63d1a2d2ca7b17a63bec1fd8eee824f049c33785a491fb04f49fd80b9019a126c29648f1a77e226430d81008deb260c21b89a88b0b16144db45a794ba3b922d2c9c1024f0c848e181270b4a37a431685c115be17d478182cd059e016408f803107ce3bc491093951d011696093832123861f346f4862d0b8217d416682cf0976016408f803107ce0ee48bd86f50b4a169c595812d14c522c649a812d130d1bd66d28d9d07e6367a2f4c1170bd1049e093899c8bd30eac93785e8824f470c19087cd024e22c40968de911fa170447885ad1b4d049e8e183210f9a049c8b68de90b82415c37a4aaf95ba2ba253fc21113c1296e0679006824f4c440938384882f2abc52d841694cb0b3416780591ed129862b4830294b721941908a5b09d218c252dc321217a37a42818a5b1f6e1f342e08da31dfe29842d48a67025a2cba530ca61025a2ca23becef11d0215847814127a7060b54093823f0ef929765e883f51dd9105e557841710c9296e1908fb7199a1f345329323165920a653d882893933bec5e7840d1dc526ee5598ae4882f26ec4c683211996296c52e8417238602742c7c9e709030e141bf86af04ca163a20bcb3b15f22c9c56b89c90b0a12041d3841694bb150c55e83b706aa3b9a52dc3211bd1295631c8984948f44a440787ec93af275c04f828494733ec48f9811107460b62519c1e722ee1e7c16683b3076a1efa509c1df05b5281e108822318f527d627c932093d7091c932824893cf18d41548f7b27064ab40f5874693af02ec14688570485274e2fa816a93932cec1e38ad691f3045c08c889e91db372c9e793e30e4d075610d81d482ef00a40bb48e98a6e27d246ec5f11471119e30c8a46842b085423346118c0a1842260c6090981146e22d851a90db039443641b981ca06e2109c30b1861069e0d38212872b0e547b741938106064a45bc24f1fdd22661538a328f8b17dc3e247e981b61fa2071c0e32075004e0cb80128a37065c28d486d88b24f4a0dcc197037120a67738eef07de3bea3e6d3cf02760ab416747bb9e222f841fa8f0c8aff18fc2bf47a7872e462a371c6390dc5011e06080468e4f358c71c815518111a0684c842c86eb0dd4509463583c60a62312c311127d188e019839b0e4d0a060f582808aff13cc27c8b0888e34b0c110827108e1071e0e3867489db366c0a88bc888e311c42e344ab95b6208223ec78304721f2a0bbc03100361f343d3821902ee03420e3c3bf038e00fc212c28b20d90f664e489d287ab331c61f886d1ba508c62fc82ab055a1e542a8403f8956071c1ec803f0c72124c2f1927f206e11ec5a99029014211f413a902d002e18840108a5b1ed613a427e842f0c3e0e8c1d987bf084a0c245a683d505a6075c882923104610f5631080170c3e168c08f81031f4a0f52255c1c7007e124c1ec927f206e11ec5a980170c420484249927f206e11ec23e80cd20520c9c52d8f6b09fa04f43c84425859e4d3408f854f02010f6601f857e867313e45894069806600c400f81f100d1049e19c81a7024e0b3a19aca0d06fe06bc27342378c421eec9bf416b8bf60ab426e403f877e12ac0b581c7239a460c1d183b507661d54222874d07b2))) (q (q (ReplayFast.packedGroup 6 0x61631780df01e60b2c008831b0eda08fc0eb85f306420bd4236849b0eb20a2c2ec85210f66431450c90d706d20614469841516d90da60c2836911a518be06f837b0be60c8418d80110c5e0b4c00385f5055605ac1db860b04e603cc236849b0eb20a2c2ec852127221eba317c3b701be0dec190831b002218bc139860b243a03fc3e6c52d0a4205e2317c2c701be0dec190831b002203cc317846d09360a2c2ec82990a4e157c8a6860b0f5f242c2db8f2b1d4a39340e393528c5f0bd43059231243a098486b876f09bd163e55f8ac90b1a27622c2c5210a3e1d62235c183037d0c1656a8304883f237c0aa9402881320f45c1430596fe2e745dc8bc516d20c145ee43dd8ea24244139c2730c5e1054204840f17d10bd65fd91d323c22aca0c2c3b70b6e23b46a18ca1030a37b2135c109028e106206fc0df00220b142f9832106360e0413581eb03c6079c40e83dd05ea435c7e992ad00623e6420b8a5b07ca115a17ac0df04d6004419082c5059607ac2f981e3103a0f742f18417083e0bd426790c708d6102e20583598f9a2e5a17ac01101be0b1413581e703d6028c2f981e3103a0f7419082cb07020c6c2f1841701ea3e5422b854f1f321dd4478835902fa0bd220fc52d150e1d421eec38101be09ac0f38011058a0c6c0f585f303c620747ca9371083e435c29583dc88d7071c2c289c0883f4ff495691fd14b6208a1eec0110be60e0413580df058a07ac0f181e7103a0c8418d937127fa3e5423592d30936170420b80bb23fa05e40188f99218a474c5fd87af0b1e2aca17ac41707ba0bd420f888a87bb0f7444b890f0892049a487c003275630f2469c4f709f62382135c0df070200442f98321076e243c0ef88d305da1e8c4f2826b08ae18bc26889ba93cb0c842f98381121e037c0ef88d305da0c6c16580110f460edc0eb87dd13ca13a44dd84d121ae104447649e581be0c8416583810be6243c0ef88d30f460bb439384f709f62c6a469c8d305c9243e06f838106420d147e9890f056e0bb44ddc3b706d9243e1c080df068a3f4c18d82cb058a0c844878f9717422092487c60b12164dd2205c897112a4eac2038b8286d30da42058b6c921713ec44948f1819a4a9452d48ed8b6e220c43e888724ba2202469c499092212ac1ac936a912713dc4c8483183c6207629b881488232d7c5b683f5188e000c2088183199d205674b88d30069106640a881d1a7d104667283f519cd037e06f8ae501be4e8c2ac40df8642037c176841105a60ab41db83811fa60db2208c32101be0bb41db838120620db62db889484e718bc135c26b0816100c601426b97da104479340df856e0a64190831b00220ae420c82d3000e0ab4305836f07023f4c9e0852106da09ac139936d01be45bc2f0441988320e0206fc3b70b6e20c44768bed1cc63b0406f8ea690632fac75f8e6101be3a9220cc3b706360a6481885b71126004423584190be60c842f185dd212612641398359043a182c41888ed882a00fc5ad8910906338840b18bec8d7b17dc2fc85f10a7223a416988310d79225e60191b11c69225671091e517d9224e6db8beb0292387a448d3bd1ef60db2447c311126518be317888f080a101c604488f980210347a3483da7562e5a3e6cdc7080e36e237cd38d05f912067bd848087f70fec5da4129909a04a2368caf31606144c57b46a18b82115c2f486a1257e3cfc7978cb1181a1164022844d20911a866028f4b195a071c8e88bb286fb3f048b0837c8cdb27944f84653909a24ca29ed1c70a7a052c8f48b8e8c6b13ec36846258c7e18922f4caaf137504a60948ac082a317a473d81511b0d17a60b3814f1b1115de77d8ee7089a324221fc43f176e15745dd45298cda27021fdce7507f639e210ac6d714dd049e52a898280d3115c3054011824e0044034804b26ee0a649de8a5d22da01f4184832105a6001c05c828f0a0a1b7c86c822307021e246348347112e223c4498891007e181c31386530a5101a600886a10a0a1b7c14c812700d20aa47bd800708324ab42af863501fe0e0408f833b00a631a44818911007e085220cc2e521264dda034c12700224ef414c841926da18d42f485e30c6a0edc09380110d42141436f8577277a0a6420c936d0c6a17a41c086d70c162fec03482c726e917a600886a1277a17a4093463580222c242ac45e98dbe141430585e9076e16dc317cf2b1e4a104c5f545e98bb20edc5fd846d07d21be403445778f9a06722afc28706f6087c19e4419a03e3d141c043bd80b609e210ac90b121e21bc2f48906802312ec0084069a12e11b41f4918300d104a631c8abe80230ef431783210a0a1b7c00883810dae4dd2008c62f06421b7c28283bd277e049c1bd8287234e48c4008801f00ba07ac3058bfb2566425c2ed40118c5e0c8436f8505077a4efc008852d27f64dd2008c62f06f6049c14391a724620a2c1de828f002208fc19085050dbe0b142f993bf083208546ed91130c3e17f486387e317f64dd409488ff11da00fc46744198bb215dc2af8419212e17c42a880688c5f0ef43e68790877b049c1658059059250243e691c906fe047c14784b90052279c1de819d0a0a14ac6f48a5b206d0ef61bf92ef06be14143d584910e8614b210ac3bd042a23c4305455f8bb227a42bb443f8abe2ec220bc9770c7225d2093c127087e) (ReplayFast.packedGroup 6 0x15623acc63f16391d4614c8ade8df73dec31083288d6b18e435486f90d691af631c8ab109f21af235ac639136626144a18607132613e435a46f9877e00440e386390cea244c4468985129e1d3496a80930142281c4df46e595da024c4f046bd8c7e2c7433382fa8d6b071c33346af8c721aa618889428b1316244e146a18c7a2712279c4f316611996120895081c3028c050801b01c1194e445898301262442323d2ad099e3d4a317c3a7078e327a2ccc2a906861f2c41244a38b32235c25188d88c170a2c83680108bb30824910934e8b33128424f88e48b1f078c555458d959a1cba2c3cc472826000a2afcddb05e915568d891b28a83000c5ac8143186514f65af840116d9038605c8366807b00f407045178ff233ca276c6f9067d137e3038666831306d40c444cf8196087c3e54481a1ae207c0d5833e88db1ad43af881e86d74414084416b8bea0f6c0b54109867a1f2c1b540c78832031c0a1810888bf34e46d781411c31107e6968bd702aa384a1ffd14f1bb6176a0b0c3ff0f75056e0ad8b7502c2338a0adc15b02ae2e8a205c7ef05a1102683c8f651439100e46286e511950ffe1ff8bd708023c121ffc40d07e62f620a9c16502a50fde57386dc87e3384c2068ba2828b228c0a28157029632f20a2cce3028a35e20a9c1531af10f0e69b8e1702aa2f7a116ce9f1ca608b464a4371876e0bd21acc0cf154d0cd678e8f1308022f8a13ccb1714fe2a02132c27904ca3c142028f0e84f33c4413c8f16860b327478b844d1e190bb605d80bd0b9109fe3cc837106a228dc53840c5818a18e498b425584aa4aa41768f2707ee3c8a12ac25504fe3c941fc8f2085db100c1f88f36848750c412141d18f42290c1a5834d1469059e0e8816709d90a0e0a68d9a84f30fbc786426587f20fcc78342418c8618f457441d19b5a2f740a78ed882cf054c0b38b8a82531bec094816102962e2a094cd79029e2e8a062c86915d502de0108a77268e1fea04ec8dd102901a60628bd31c1e05246d240118022297425d916d00fa0c6c00380bb017203bc3e9403f83a20902008c03f070a01a401f801106fe0d7c30e82a704ba4efc9de889904f22994014830322c214dc46e83c30a3e0a0a034c03f070a01a405b809d03d6004401f828b10ba0dfc17688310252279c3574129807e0b3c0f580110516047c01893a304ca03dc66580cd0a4211141f284df0a5604a44148ad10a790bb601f828b04ca0b243c8426594ca28341568136816f01a4145809d007e0dfc25c82a905921abc5068790813b004401f8069051621741bf80f7050e332c7bd82d5059a224452d85fb0bea2834290833527823e340e490ab0a56007c18291cd0c162724329884d0622260a034c03f070a00fc0088ccb013a09940f382ed03ca08e41db837f016e4e0c56b860b00d20f744e484d1018902de164803f06fe0edc0088ccb05da047c53280ff06862b5c3058359016e2722132c03f070a102401f82cf055a0ffc1328295017204dc3c84409813a08fc42e803f00220b2402c92b707fe099414a80f3097220c42a193a319961a84354811e813b102401f80111996027401f82ed076e16dc7738e2102c22fb2204c03f09010ffe01f837e87870a9c25c436d854e09e45328a6080d30edc034436987be118a182c28b0eb20f9419a41c99586191a0d8d2bf1e9d037e7a185991d5100fe0d880df274600fc0dbd11903ce4df201fc03f01be4e8c0d885f3064200448be81b7058a07ac0f1854f103a462413081c910f22aa42c741c9839222142c3888a83932aa44c889110b1a260a0dbc0df27462b940d840df8362037c0f3855881bf06c401f80df0be600440db82c503d6078c40e81c9099e432486283e5232a0c120e4c03f064214ac22b8416836f15640d8c3b7007e037c1bd8321063600440db81b10596072411c845f2462182c22b84d104c3107c20441c983620b2c1628011007e06dc19087b304c2115c26784c709a224140e4836905da102a1b4c541219a176a130c0df06360dec190860b0f4648c414391048363037c0d8803f036e0c8414587a30022115c268832108be0db20d8c1b70642004401f81b10f46115c26882ed06d906c600880df007e06dc18d828704c2115c26784c709a2132c33281b1101228ea0d8c0df06f617cc0088b930eb206c414c83c31396042c169426181be0c8418d860b05520a642af41b78a5600fa0c2c5d9147500fe06f85f3064200440c281b7007e098416281eb03c6079c40e83690ea2105a1b4c39120820f94182c5db256d09860c2831b04c2004201fc1b7030a037c1bd85f306420c6c00884b70fea098416282cb0eda07ac0f181e70a9e207453d8f5d0bb2149c248877509be1d648a690d7031e105c01f88d316da0ffc5af403f8f120c146038369007e222a1b4c05f1be23aa471c8f1b1e86095c06e851684c3154c8e686bc836f061406f85f306420c6c00881b7058a0b2c0f581e3103a0984139852d0a42147c3ac84e5257e17a43938d6902ba3032130c0110be60c6c0c281b7058a078c0f5881d03ce037c53d90df0aa21244390853907ca49520dbc555258a1af20c2c3b701be18bc1bd8321063600440c282730c1648c490e8239068a1f320c2c0df063618bc3b6837b0642004407981850c1648c490e823904c206dc86b876f0f66176450c90c509bd)) (q (ReplayFast.packedGroup 6 0x26bc3ca46a981c24e1c0b7457f81c2186c0b78309239a08448c190fb0cae4d9c3ca446f933e27144c189a90a1226f2070c30901c2470c23780b9017a1eaa237c121114e2444050846f0005038618481212386229c49180e088df222c04989828863144c4d4416f82de0274189416f813a470c4d840e191f610c400180e10dfe170459c816f19b510c64f7809314c62bfa0b7c16f0d51096637f85c11ac9084630d9183239a2d5c02e93c283e33eb47d8414f8e9e4cac2a8409d8422150c04e802b00320c2421886bd218620440f8409d84b2053c10883090afe430c0f28fb903be11bc1538a65251a186c1b6809d0a4a1baa12cc6bd0862179c0a7861b04220a9c2a18309277a097400893bf285a13ac1018a65134a0d7c2468ae70c360db43f8842e829f0c24108814f054e150c12c84b88d67187415393bd06fa29ca0a7c14f0d7a10c42f3457f84220a9c2a1857e8d430a9c18482ce8bcf1a844b1414f8612084415393bd06fe179ca1680110d7a10c42a184b9084a160c2e086ff181a053c6e844eb8c3613aa276d1c927bd084635e843112521e6435e831508620c248e484ed137a2534488821103b2222c08a86b30d8a1ab493d89828f331af421889c10d7a19ba168c9c30c7a25820e7c2a705a23ee40e781df21851e2631d864312c91d9631d89928a8f4a642a34737a67a25922ddc95507562542168c2a70b760b441a293651f82456c18080cb02711af630b92848b7716ec0e7c1cf26c223ac9b241cf86020bfc0e785668d6b000c3fc822f1a191ac626482f889db4a2c30e84ec8d532a3431d8a8a8ccf0acc79d460b848a09240e284b48b972c0c1d68b1e886310c42a192d9054e15fe18484b889d74a3407e9364886310c418483192392219a218c4eb0612430c7dc82a70a860c64008942d0afe18743d3843104b115fe7dc91c90afe430c0eb81110c420bec558930110c913ae18484eb23921ad22ccc3171249096630e82a7059a077c7dc8ae714ca09647e083028b130c5c49344f5819603342e5435786ae489a013c0270339137e0199260891f07bc19c430d98e2158c6524235956213e40fe42258a86071c112888f044a18940eb863914a2181c57e87d70e6e1d9431384f915dd08961df81c70c721aa411282350c161af211ac625044a18e418681d70f12137c58c88e30fae024c39d86b1046a083c108859915050c36247822500221894212863903ae299c3eb873b0d6222cc1a289cd012608d41078211147e0aa45d092a4844b071c112830d09ea089431281d70b120a7431c884915f9162631c8a5089eb089431c8a10844b071c1df8639044a18e427a862503ae16244c944f58c7218940f78621145a48e450d8667084a282c27a8a1a8a13144c28443198c720c62312c625077d0c3648d830d12651ad618b8a2e8c4b189419c93bd25b1189619c86250d6a0ce418491c88d6b0ce41848a9d1ef61ad23c7c01d14251aae15389d28bcf06ac2f34611896e18420bdc82502f511a612f846883ff03940ff44ab851612aa2f3ca4d279511e631c87c088e7024c107922a8673071c23c8639067226144468993137e046c2f3847316c61cea2c4c2b9075a153439d86c90f3111e631c828513650ce623c80110c720ce414286ab084a16244d946ab867211e4355860b277a1af6310863f26621af2355c639050a1aac23c860b067111e631c892a86731e3c9de83390c7224ac00b879f15de235427c84788f3f005c97b87990d8a1cdc2a683ad13251e663e082c286730a143c793bd0c7223bc511801716260ce423c478f838e0a1431c89931366261426f89428f1327344ef89e309bf13e426f476f875a15323a3ce8d07911bee454809314211aae31f8b4082e304cc35540db81b605c237cc1431af51b3e1e38ca2850b086414284eb0d9e0a144fa46cf838e0864142862113fe2a7c23c92468c1b033c36742db8bee2292142c55705b61e8427482848aaf1d7c16dd1cd05b513b615783570f1a3e7c27642db8ab20e8c10c863925b208640e382da8a1b205401a85fb07be139a25ac35726d50b6e16d86030c4e1d84389935485b716c458a82db144907f6310863f145a2ac40fe82da891f18fc534447982360b6e2f292510c4d0a168e684930e9a40b493f85cb0926123a121c11b25f24f22112c31713ed026606d809884334df416d91cd0df20b34112917705a61e6437d876f0c420a1427484b51036154c00d80fd0be2090c183821906c2125c28680bd149e11e4296450d88aa1e0c2f044b589d24734166876f05a64e8c36f85570c3a23a4173850c850b156437c822505a6016c1218219059a45dc16d87990df64e8c3a392d523460d8424b811f01fa1e242fb83a3239a044418481c70c4241b493f828d0f1e1d0c23d91170c1a189c3b08713096a2a7a112c6f905b60b4c53c85bb044a0a123ccc01126ee1d341e8422584860f4405d822485b718e43cc86f905b6155c29b9143277a1d6495d879f0612071c31387610e2628e459b450d8a1a0cfa16dc2db0f4318e43cc42db87461be48bb914300220ed41d982db022228cc18493bd1b9e4aec0e386270ec21c4c31c84b50eb11e6627c87588f13016c3a3938907791dd627d84f9158d1d460088ab48df31d4437c476fa2c64b3a3afc6390ebd1db694e85de8ebf13ec27c8aca86330c644b247518ea2) (ReplayFast.packedGroup 6 0x13a41b182410022001c1a4846302160d9413f876704aa028c70d80a084ab0aac4eb94411475088e0c282d2842b17f431192b482134fb4084826f246106169e782cb058e043c0f5821507ee13a48b68ae706a60614111852b15ce0a648b6801108ae3ddc1f192b3019e02f40668359040a16dc1e88075049248741b98263112a09540da892f12ae254c4af89650ca2256212ac3f1052224b44e14223802205741f1846e830b2b9c1fb916d056e061422b92b30bb5085616593a3258907ae0088329210e043a0b0c46d0a590576067904c821f095416280110652058431483a1097607ac1db846f03d6088c12a816100220ca4314815d042a0b2c162801105e20edc25d852b0022043c18942f1906649d405d8108821f463c06780bd08ee042408785e082c309540ae8215059612ec008835682bb095416281eb00220ca40ae862922760e8425d801102c20d4a13fc403083d05760f583b704aa0b2c25d801103d611941a4836502ba435c09e80b924ea09fc3b387a482bb0d241b2815c84ff3c2462c840282c30d940b083d903a209fc45083c707561604791425586a6088c178807d01e23b7c9c7831704a90bc61e18353044607ac1b88011076e14ac178845686e30d4c0f5839506e10f0e1a9822306d6088c0f583b708ca14ac1ff8456872b21646ed852c86d73f6c03e828d04910d8e5208a6d151e22e41998a9282bb4ce44fe815d028e2e2a1a9c01104510c5e3bc807d21a2391a114c9510c7a25da111c22303d60eda111c1eb00220ca4111862904521d6c25d82c507420d4c22b831727fa04f218bc4bb062e09821a9c4bb0eb600441a9821521ae4fec09d813d0dae0d2400d80b9013e1d9c1e188c911a2144c4634353897618cc1304229844600441a98007045243447ed807d1dbe01ec05d80b900360d8c1b3836b04ca0f3c455436b86920d52114c1eb044608a41a9831705a60ab409d826086ab1d9c43c435380220ca431482c722da0e842378228866b16ec4ad431786a60d544da4223862e088c25d801111fa0d5a111c01104460ca218bd16d15ce0f9c17a8229802219920f5c1eb062e0dac9d181b70022125a111d31b05a507ae18b93a3036e0c5c1b5801106524e8c314822303d60b14863422380221704995938f000e4b041b2822304520e5419a88ab07b2074413f81171a9908a61b282930b8217a41a489031cbe3a8c1148ebc86d70dac18b938f00223e6409d835687bf133c0bc92ac872b1e2482b436ba7460c5e1ef839500220ca42358629062e0b64162836b092f14ac2ed93850bc50dae1d0836b08df14ac22b436b8a5617a42e08011072a0a4c1d082d924420dac1b283491e3a3c647448ebd0ce63c4a1b5c39505b201540f1801109020dac067846f0a721114189446f8c8e0dda235c0110652447c2a844658abe09ca1efc2cb0ab10e5688c81e710550d5e9ba8a91106a1e940da867c863324bc0968956862f45b425d938f05b10c4e0638966828733ac5d581431af9098e4438875110221bc43d8e6910e5073e1f483e7017a33b20d8cd3d0b4d05be00d82b321450476931811d0f6e23aa056c0dd08d5027673a84651cf9008e01180ad013a05ba056c0290612226204ec02300520c2444c802323861e7418b87b48047098c0d880ad0612008c29b869f2185008e04e80230626073a131c309015a098c0d890c305b73ee402c82da86270c240d8861d0c590b6e0f181710d3d098e13181b10c3a0274184862d039d098e0d880ad06121aca0d8c1b104c602b415391830612449c1ca82ce852322ec71a8e3d0ba6380a131c309036237a404e823283630a4418c8291002e098c16d80ad062606c40f583090b1e03f4a16806885231af42f3829104c61af4184837f06ba0d7c24b85db0b460be64db89bd0a6a11ba148c6bd0a51098e18480ad0362098c18980550d7a00441ab80170ea20a4431c864105e20be2148c055265618e4320829086af06c405683130612098c35e82db00aa2b9c28283e712ea26dc4cf86530c6a1b3a189c0ad0612430a148c29115590be65508aad1546230454b92a70c5e2a6a178cddb07d2453c3b642db8d4202b2131c1e7218508ce4d98639136106c60568023013a0c240d881cf939e26c20d8c617039d008e0568011054e027418480230972472448689b081c317c416d40ad82de038405680230612472496c8528815b027418481b11996180407080ad239a07a418a91c903c214dc2bf84a507be1fdc119820304c619e48c042638612332c18a852506fe1ac488b41b1813a0c241e08601015a186c07085370aa22d5c8e681e9062a431c178837e815b03841848313015a332c18a81e104c60d5c2918171006a154425283910c3a0dfc17c84e70a4a138a056c0e106260c2456c814f07820c548e483570dbe141405682f50b1217040d840ad95b24dbc889854f02420c241e08505062a0dfc17c80ac8627027418991c30c010f3e2c38b5f07de0f3c6f083cf189a33522c4c6ff0b1216642d4937a8aff1edc34d41718bee14e40b8437d88f2229a131c37d04c50d5e0f081e90ab2154c13180570be20d5c4f541718c3a1edc0b880348a47187433342918c82230c1488aa3078e3292070d2d901c205ba238cfdd253a148a0b7c30907820c52070c0e102de15fc35484fd0dd6124c23846eb844208041ed930324d2)))) (q (q (q (ReplayFast.packedGroup 6 0x3f4402690d101523f6c0248e5d1cae319c7258e551ca6406422682b719f247b417586631c823ffc2b0843c81af3f448688fdb0ef245b403e807b1d6e31fc7598d170172006c226814123da363c3318139233e3ffc25b88451d6901267e8804d21a202a401b842300923c5c7838f0f1d6e005c2a290191a6605046d582eb1d0a15844d892c5136d012621183ed1fa2013486880a91fb60394024801702ae044c80c8c7f1d663ad40218545089a0e240f983b10ab615843748e6d0cc60bac8b180d721a9044e026803704f901267868f111d7632741828049071240640408d3908be061c8f682eb075e197c74381130c89055e054804d0636039421183ed1fa2434401b8fdb02ae3c347888ebb193a0c141c49019141e34e408c8115075d055e1b784231fa202a416b804d006e15641c0901901de3dac00d816502ae3c146968317030e40d41758f0b1d0606e40de85610d2a40240fd4165806e3f6c64a8545136102a60268037065202a41c041578a8a113457d414b9d7205346c740d78fc21fcc14c40a9809a00dc19383290022406407790771ed60b4c00d80d704de042c85a86ab02d602a429640d7809a00dc1939019065241dc16985f50bf603bc7b58051000e477c0088fdb08460b6423193f30282055c2c19109050e501406b822d192a061c43740d7809a00dc1948327002240648ef907721a20b4c211846301de3dac02882d927e605040ab8fdb01ae052c9f78c97030e220a0abcdaf09fa042a0a5c38901ae15847208c6f27ea3a1206bc0d7044a1514633818711e5035e59f86391679013601b80d7004605940ab8199070603bc7b5804d029634d20ccc023046e4cd20a5c14b08463f448688fdb028a34b40018d331a5e435c0858767096e426c8788844829745b403e807b04e2051206bcfdb190e035c0a590d11fa23b5c7698045089a06640a28d1d23da198c3348fff0dd21c3c132807d00f612ec05c80ef00364e2c189426587da108c76e8ed507120b1a0ccd0d11dae3f6c6438fd11da611348b6804d07da108c7b58edd1daa02ec077845907123aac2eb81850e123ffc37483cb23f6156c917915b1ca1052e7ed8ed902b2053468e8d9b22da3f0c07e8fd9147a1d2c30e80bb017a03bc0788eab1dae052c0cc8ed51dba19cc7388005033f430c9ad414b87da0f6c26d91511dba05fc1324037806e052c17880b90506067c76c81591a3a45b485e8a3c850700dc0a582f101e23b5c7ed828301de4e2c6438e511fa23b4c86a844d0cc61ba41a9916d08463b7476a838923f50d4e01b8145078209fa189c139233e12dc50f8ed485e300dc7ed814b190e0a0c728807d1ed601440268ed31a3a056476c90d108463b5c76e8ed507124fd20a5c037004605940ab814b1ed601340a2827f1a69052e01180370172052c13f81450a0645b2141c0371ece12ea132ceab190e39c476d85d701020d5a0cfc14b05063b620a5c023029605940ab8dad1fb234d20ccced9190e3b5c769910d1da900de0cc8037227a12ea01bcfdb033e0bc48688fd1062609941a9877922da01ec00d803706aa395c6338e4b1ca60adc04085d7080a0bac81a8e411cb60d5e031824f03fd0d562a28eb31a5a3c1c64a8317045e175c0c382eb0eba093c7414353a27a0662132c199227a06641788fd1258a434413243138332067c1788fd1258a434413f8313056e0c5c2a2913d04cb44d476f826512dd0c5e6d481411a590c4e2da819885e3421c0cc419f8332156c7ed8c9d1cba0c4c75d822f05e23a1c131819f1e22108c76f916d09a2117a131cf1b04c605341758dae833f3f6c64e90d11fa23c5c0cf8f0c86270664077913d00f90bc60de88b728450b1e21e83b10afa06120cccfdb033218a48688fd10a0613fc8b6807d00f6073c05d80b9003a006c132820702720b1c18382af0f5a0d52163c07d00d6407419141998c5644d430b810b04de3e0c7e180bd01e20662162ce5902b233e2059cd051a5a34bc0598d3a856f33e40a08d848533395c7228e5518ce3614729880d0fc21fa2148cf1b02b234e213fc10b0a0201f403d82718172006c09b426f84de05040a68d3484df32f40ac8dac84c73c6c0b18159029a2f8469c93eb1b5d095658391828403134409d41d58a7e08040ea4241a4e6024c54c4229960210ba111d195218a176a107c3ad1bc6075c17293a910424ddc23f85a3041e02442ce870108a5085680a873a840b11347b1843c81b3036439241eb8c7a25420c2c3ef0a91043e0428faa821704ec09e801b1059031e9ba8835018e1f240ac8b84818f20d4a008b6e814718ec4d040a1925a4d0a035c0110652043c05080a30a6e01aa051c2c50c260ddc10a85912452033c2e1406b81420b140088329021e184c89d81eb01420b1425d8011065213a40c2810f0c26028c7bb85c3219227a495980bd019a04f451d92750452031c4bc897f12fa2604035897a814700440f580a1097614ac22b82288143061408780a11dbe118c16940a180220ca4087818503d6028c1db818504460ab40f5810f00220ca409d80a30142184c0858011000e0d942db8261083e2284496858b1385042e00382ad08c6042c09d82ab0bf24e6412a8f770022001c1b28a3b056e15bc07b82630b6e161a051c61305b22d5c960820504e2033c87c924a814307ac0c2810f04460edc00880070692) (ReplayFast.packedGroup 6 0x3a0401e8e6b01de37d45da82051cee0e342248483014a1c24383823d0dfa06ea102ce81007a39ac0778bb51bea019407680731cf202e411582050ec61c24382823d0e5616cc28d86a702aa12dc163420580e639e422d80ed01a602f42d5820504a71a24739423d81da02e47ff834f10a612dc6c38155058d08ae6fa8e81010201cc73c80ed03fe173c73f403d810201940398e7901da094c2e981ff1be9003e0308e7500ca39f407680731cf203ac7358df5001e39dc043803d1d02094c2e981fe807b39f473b80871bea03ac735806500e639e4076803d1cce09340ff81018bae39fa01ece7701d22ed40398e790176040401e823d220900f65da803d1c7d04060398e7908b603b406986550cba1bb438790470912156c2e682ec801f03ac73580731cf2116c076822b1bea03a403280731cf2116c07680d30e121c147ff8101002622b400786a71bce0f2425b938c820303ac73580e9176a01cc73c80bd04a609347408e67088a00cc1c38e8b0eae156c22a40619cfa01840808e7707320bc45da80ef1cd6094c3f38e8085e337d40d081551a05074e0b18e7a834f060c6f341a19bea01bc05c81a6820301cc73c845b0172068438487070cb21bf433081011cd603ac0778c6d1bea2ed422491ed1a06069e0b186a71cf613442b3410181da01cc73c825104a609347388e811cce074c636844923ce38fc0e281a71ce601744028bb502020b146fa41a78872141c0d38de6820302f405a8391083a00d41f28f810aca04020e9ce6700e639e40748bb51cfe1dac71f823d1f29068607680731cf2034c241844918da03ac1158e6a80c301cc73c8e7d08b603b40308c6d01d203ac735822b176a017c6fa80731cf2116c0698705115a058c3538de7234239ea06dc0ed00e608ac73c406180e639e473e845b01da034c04080db1b0e01840d081d281b7036c6fa422b99ea39fa06dc08100e639e473e845b01da02ec17884b7060a004c02f8001176a03bc73583131cee036c113822f045638fc8828e668627017c5da807312963dda182c0ed00e639e406980bd0e0a120c22684491ce639dc87c8f771cf610740b18bb485e339f40cb808100e639e422d80ed01a60bc40e9c7330e0a074c24142f181da01cc02f8bb512962064268852c81db01cc73c80ed1cf6103c73f40f381c6340a076c3ed00e639e405e80b501da39fc2098405176a39cc07780e900a20e4487c922d1cd631b46fa83e509a2131c73e85d7032e361c03082f104a2094c1268e711d02399c2b290cd066e1fb407942f180e639e422d808101a619340e9c4491f1a39da079c2511f8e39c2076c3ed00e639e41fd8e7507de4e3c73940e3830601d46f340d98ace361a039c0f1176a017c0768c6d007202046fa80f31cd602e405a81630d4e055415b8e7b1a06159c07e84b709a2133473a809d1cfa065c17880730caa196437680e301b242a41e48e711cce39cc1c386b103a6016c01a42f181e22ed46fa81631cf61a9c05c81551a06159c26884d3056e0fb43f5917880e7034c03942d98d4e05542668b651a050b1e2b38d02858b47b468142b79bea2ed435381551fb2340a152c1c30b710a6630986190a090a4643e8115123906de0f3936f036e016c2ac40fb854a03ec1a886d30d9a0b72143c31b23910a0e6488efb17a63c042bb803908b60262138c32b1a4d09be23b9187088a154426f426584ca227c08b8a0484cb23e408a88c4824b00640148793105e1f7c41d812502361062131c03900822e0a11bcefb22923bd406d8c90845b116c2308f4084330c2c48f41fb8716112c23a86e1012d07de7138d4b02aa2fda0f9c6b50a2d06ee2d7843a82d7173c2424165805a0da440a415783ce08620a5c31d00d5044e30992ef00d618b2059c643153502a61918617065501de37d89c6809b496c2ed8477230e1a242a84049849e475a01bc04904ea0e04059804d0152434478b8017006e258c0da888a809b01dc02482750152013401b811301e23dac7c1804f02ca0a4416280170a8a26c416c9038822702cc03b816b1e2a45b40a6842d1b56035c51e40b3809209d41c08037009201dc23f80a901663f6c182856c816709d400b838106f2258a03bc04904ea02a401b8fd100ee02cc0b5814b052102ce0288f6b016a4e3c20e80771fa202a4026803701663c5478b8f0f029a005c6d582eb01fa3a142b089ad136d02ce03b804904ea02a401b80b30226052e2eb80170bc62702089cfd1009202a416b804d1fb6397464e8113037a22dc12781f68227098c74340b380a23dac05a938f1fa20124054804d006e0b2c8018a850e9a02cc2eb8017138102ce78d814d1b5e0b8c17780fd072e1ec2024c0a905ae013402480b300a24e3c03b841d1ed60fb405a80ef02963ae475b8ebb1d6a0b8c17782eb02b211641cb8e6d1a2e158407e8a3d006a12dc0dd8ffc81670124054804d006e044c80c80ef20ee09bc03e8f6b05d60fb4162816502ae05ac2108291002e15144d892c505b224a44c890df023202ca0b5cf1502b234ca0abc165015200dc7ed829108fe055c93441659e1205646964157802e260c7c68c98822701247ed8c7f1d66052c75c81591a2e3e0c51e80f11d6e443475a80d789b614b2024cfdb21a23f4406b83ed0846012483b80051d6e31fc7598ebb1d6a39b407284590ac20812024c0d70846)) (q (ReplayFast.packedGroup 6 0x14110804f2106010421080450c3a04cc3db864b060e19ac7ed907700a241dc8a34051805e0c6c25a824521f50116020842101ae010421083d7000a088481b9083008a079c1934045800a0884253804509c201042108031005e420c3a98f7500a21bfc2e08fdb20ee014c12c8e3b02823732029c05304d62bfa029c6532021014601884a709c2013c0178f750b82071c7b590770176087c31c875909f20dd406f8b4e808b010421084d90a5901060278680807b15642a983b5032a02d43f140138176099ca15400f80ba10cc1dc4001800237d2004c0fd26b500060008009176a003c6c381411f06340a007ce7f001e00245da803d0026434473c403d80122ed40008e7b02b21d2c681401381ca4e3425b81a523423f4433d8e751ce639f404e83f3108a3ffc3848cf50ec6120c73585cf088e3a043388e76801f00245da8001001e340c0ac8e7b21663f447398de71a0603e40c08191010640d473e801307da10ac2118e791cfe39d404e80e500ca00f46368041027206ac73891cb1fbe39ac11d8e6680830fb40c084b7108a1bcc7ff86970e12515c0dc4013800201f2007c009176a00043a54009801201bc0aa8d030d4e2994090400980de058c73d80611cfa065c0aa8d030d4e03f406e805f0bf617d42fc800f18da020401c801305ae0bcc15782b1054e39c49ad8e73008a014473a809d0082002486e8de6801339f40cb80dd03060022020c0cb0496121c37884b71ffe42a2004c16d1ce200e473e805f0082014c733825b0011014e040821d1d16089c740809504be3fb2028c0fd09a204e49c680bf1bce060c0fd8e7707324f843d885751c7e3a2c0df8e66808b03f49ad8e7300de0fb48bc840709a239e493190968027003c636806f02c639ec03081551a061a9c07e93cf040212dc04e80128083379c73880411ce6016c09182c9055238fc0df88571ccd01066f38e710072020473e805f000207ec8548e770dde3ffc33086f1012a09441138e6b25020a52009ce7500de004c739917907120f2437b865d1009004e2fc85f50779003e0aa8d0300020f42004c32f01061444197808302e6066c7f48514800302d405c80090bea37d40008c6d01d22ed40aa82b71a060a9c029811c8003003c73e8df500e639e422d80ed01a6020402284830e0e1c1438586610d2e01040dc80970002010c01c80131c7e2ed483b8e6b04ee026a020c0411a0637d405c80e2808b01cc73c844d008a39ca020c0731cf2003c73e8df508b603b40698041030e00f4739804525fa025a022c0731cf202f422486891ced00f622692fd2135003e552803d1bea003c73a84cb09b639ec0a68d86801f003c73980e918da01140398e79089a12dc42286ef0cc2036a01ec00f1ce601cc73c8bb5007a39d435384cd1cf644340528c6c807b132c26d8150801f01cc73c800f08b239d491684db01220bf401e8e710722002407680b501de014420e8383056a0d22048c0731cf2003c22c8e7509b648b473d80d9007b05445da400f801e39ec7e88bb5012237d2007c03d001e036627480090bea17ec05a805101b2138c1c882b50f6e3f1a06cc0090bea17ec179810709b6137201ecdf51ce200f45da805101b23f4473d40d9807a2ed40778e6b04a202946368081096e002407680731cf202e405a8159029a340c6c384db1fb239d43db8065070e1d1a052c0e9176a37d401ec09103a5003e5da81631be900266fa8009176a00f40e94009817203a46368df50012061c079400981d231b40398e79001239cc22680ef1cd603b4069909b0cd21c3c080848a8013002473a80ef1cd6003c07680731cf202f41c8841d26ba0f8c26a8e7f219a175c0b5400981d231b401e8e7b001e01cc73c80a51ce6002422493d11ced00260398e7908b237d40748c6d007a39ec07680b910da1c243838fff0cc247b468180db00120f2425b84bd01b1036e0748c6d01b637d2052cdf501d231b40398e79089a21b43848fff0dd246742568d87240e340a01ec0731cf2034c01e8e75014a31b407580ef1cd637d407a8e73089a011473f85d7030a1c1c33080da82d717844b940f59fa203ae030800e81b7034c05c91ed01e6025a052c00f01d20182048c4cd0292361a030cdf505b22ed201ec00f01da01cc73c922d099639cc73f803d18da03a40758bb51cd643a42eb865b03961cb473b93e10ab6071c2ca403d817a003c73f922d1ce6132c07680731cf2034c226803d1cd603bc5da8061014a3a0404893e11cee1f6c2e684e4814b11740b540919ce601cc73c844d001e03b406990cd116a3d6c73b40619bea1c1c33081a1058900f600780731cf2024405e8e7f099603b413a85d7007a108c07a403d90b2170c4b9856b0bc1003e73e80611cea003c6368df5010201940398e7908b603b40698197007a07fc37880a5176a03bc0808e6a807b00f40398e7908b603b40cf8bb501de39ac128824d1ce2399c06d87090e0e3ffc37e8661034e39dc1c68449276611d425f8de71b0e0cec86e41a780e639e406980bb0376479c71f81c5220a3a2c113833b034e026a0ddc44d0fce0e4c739419f80e639e422d80ed01a602f405287090906112422682531ced029603780ed00e639e405c80b51ffe058c3538155056e39ec68180fd0ace12dc30e84c9108a1a0c73983870f62067a01ec06500e639e422d80ed01a6) (ReplayFast.packedGroup 6 0x460c140912703ae2b740f182cb0b1e04c406983a3093a191c7a98029038e0982014c8bf0ece2a7c05784af1532019c38b4019801e124c296850307da41b403984fd00ca03dc93f8267051e0dec18d85f3009a0a94118801902220b4c56e9077067a00a4329804500c6039c028811704f2314a031c6f519510146073811702aa09e45ae402989d20fb42e681c704d2189c3b08713005232bc6558c9d18ca31ec638822d0ec603940d18063021e1c12014c1c709d200a42ad91830eaa0e8c20d80d1031e01440c38e191c6a14747178e270ed22eba028c4a3095e509a014c11100a213d430f854f090e098200cd06d06f6013400783ed092614b428184fd00ca03dc2e68019050a2b74165812f0051006600783ed20da124c296850309fa019493f804d0b46006416591cd05f1019607b85cd02420cac3e3837b06fa000c040802900a6356c0328d5280a7039c33680930da100a614281c715ba41dc6778b831ace357468a8d3900be095c0ff401981ee000c3298285038e41dc5c18d671aba3554131822d2841003e01480190112014c0078029003202e406681a9035e06b488480b50a4e176c81b91cd2306373c0f4823f04720d0406b861b0a4a02fc58386570ffe10ca06bc315077e0c944238c9b117d02fe83c86b907ba02fa029c00f0052006404480cd00a613d43904053a39a460c8438613227a37a402981e916ae0b84863400f8052003c23880b58a4e178a007c721005229d427a91cd0a4e178c83b802914ea13d400c8aa50ee2149c8e69183035a14941bf800f0596031a007c7bd21f63efc25490cd001d022655290510e8500a600c80290112147c29390368113147c29085370c3202243b985bf00261772044d183239a14843a185e301de041403cc05d0a6e0ee488992c11f7e46140b240298a3e14843c18a1d0a3e14843c180d1173609b429385de803311040158019005200b404480b5286a44d406c807901ae45dc29385250772460c09291970c72073441340d7a86a44d406c80d71e5a036ca1b85dc81b700b400c83b92305035e05a808d0956035a06cd27f09260014082943681af0064015801103da155c3da40d393f20b7c1748a29068502fe13289fb0dbe09c2058c35b070102be4e889f106962752052c1c5202d027648a890103b224ea04dca151365024645382c080e701cc89a809100462a74494830b1281024603991350332008c184801109fa024416782d5055a1aaca1683d310ba07d43df813703ca28341c2409180e644d40cc801109fa0c2404d942d1f1e02440ce409ba26a066400884fd00460c241668f7b0bea17e415586ab19920f4c0e48a17086a124c312852881230c24532407380e6027404880231282267c04d89c4813b008c357409b932210c48b84097998a158465b409181220c444454091804621ca039c02300e602444394095880a2dda048c3091ece01cc6f480910c6213a40118095126d023e08b811513e501ce18480731ece00441858919061201cc7b380110c5a17fc31884e91bd20c2c43889250432023c48e407380460c240cc8f670c6218b430984e90bfe025c187887712ae25744aa831900e645d41e3849f0989025e0118091126e21cc04ac93d126a250c8ba83c70e221c7426089388123008c498408f893e45d409683c7098901ce011870d12a1014e29b855121f21cfa028c5e320ee1544972839d0451010615382d2807b0c243188198804b460c8e6873f00ba4242002d083000a0a14020803d011a02241238021011202348b280250f8500f60288053076a10a420e80052106023c19380730079023e0028fdb00a606540778249076602f42228429083a109c02082852106436c961808f01624ef435582d327d637742a9408f8dfe32147668ec900cb11244c14053800a1562028c0050ab201448418199032a03bc1c24051800a15640288005076a154c8e681c302e20822028cfdb008200141429083044201440ca855880a326dc05d80bd01e217140308983083a3e344214041800a15641da80511ed5001602781db000a013c020874d1ed50106002804100a303bca0f4041800a010402787e30aa2109c40980512162178a028c0050082013c52287e30aa2109c2ed40058082013c7b580b50fc61544020804f1ed602d405e80b920ee0014110908307da10741d987950e7207149ad805105da1a2402989b7038e16c46aa81790b6235a468a8d1b19de342466c819104f5014e7b582ed01e202e47ed84b718b6014c03083270f1a0d9c03281c70469019637f88a719e2222a029c023153a0192028d083009e3dac05a804107661ce41958199083a001411082ed00c20142020d08300a6010455a4051877e26da020c041083a10a40298427000a088484183ed00a22d244db40518a9e013c7b582ed017a02e405d90771fb601cc0188029005e001425b84450122316c3df81e7043e0142039c029005e26ba028c05122ce01940e38073011e0c3422482fa80cb1bfc047898300ca39bc2248ca70ce631ca047ca2b00e63cfc6b4808f1961024683b8a01106d0186030800080e73a447a585631e6d019674985611e7101869dd877c80a702bc020c0410062013c8418f6b017a11140278f6b20ee03c41c28fdb077e0664421898280a30b3c1c180ff23f9010627e8040808b2c5c08b88f68083129c0188029005e))) (q (q (ReplayFast.packedGroup 6 0x14c89a8029001e01dc0448091012e10044b84097970212fc5b540918ac2025c66e814916e102264b5840116f62dc42b0808880cb0064022804d00aa00e49608025168e0064022804d00aa00e4014913500ce0244012807900a625ac20092c1013215842ae806502822e7a048c05301220f1c04cc019008a013402a8039004a044489a80290f22052c2d8409180320114088913500521e440a5826480f3015401c804d008a00a400c802500ee0984033cf99226a04ec1e0861716a1018e171813a80a7015401c804d008a44d4014801900a600941ff807703ed009689a8de90c262d5c86382e10049014e02a8039008a013489a80190042014c6f4861316ae444c0128f9905c2291a029c021008a01542a9804d226a00a400c800f07fe01dc0318f99258201e40a580530a5a289c315849121ee17d413280670a7a05f41ef845508fa1772033d0210b6214d40334053808a44d400c83ff00ee018c03c814b147616c481085a30a6a0a4408b805280f300a40398e0902aa2f3203bc04500aa154c89a8019024200440a581e7092e18c2031c029008a44d400c83ff00aa01340398b7919ce34848898f9900c604ec65f406399ce185c2fe82e3197d015602692b1008a44d43108029003214bc2fc85f10a7214ec29b854f0e9e431c31693a11f32015c0a5805502724e347e9813b0196468c17584f500c62d7c033800316f233f46688d2f1a1e03540df40678b6240843e085ad00a5018e03180670b62408451581551579019e0018b8319de340466c8d39015a3452031c0630ac216c4001807716da2212031c3d500c616c4466840116e1018e2ae843f1a161004132405580aa013402285f9003217c486380570a724e8429b91350e9e14ec3108029001e0984031800300ce01dc5c08b6b097e02242b0807881132ca4591843715e101e65a38b7080ef150c2e684011765019e5bc8cbf19cd018e0148045226a14dc00c874f00c62e9c0aa86f880c7150c00c8029008a18840268539274217e42f890c700ae09842e6806302aa10045d9854080c70064014853b0a6e013429c93a104c2018c2b0855d00ca05045a38b9e80cb2e649a08b8680c7011489a80190be218b40a585370b6101560229135003217c4316814b009a17e486380571f3214e49d085370e9e4ac43108029001e150c2e6806300aa0982031c05721c244d409c938d1fa604ec0c982eb09ea316c2d88d5316f634c46ab805f08d1015687085cd00aa018c2008a211096165a031ce23029236ea02acba916f605045c8405390fe2234440850910f5013602285510be20134295862a80a345cc8e083a712d501360229135003215442f8862d02960cc48c183ff0ab2075c03980290bc6115c11f812104ca25ac20c8a0316862aea022c04d00a6011402885db0bc6019c007804d114e048429684e90b460064014806515a6233c55f8a0900c60e8c02a8ae280cf4de4958826e80cb35546a7841316f5018e2ac826f047e106202ac8a7024201cc02a8063057a1b14381874508a2166c372852f0516442c1958d2280c717ac2f6829d053e12545298a8102da49dc54f40558efe1c5c4318ab880a3013402880538dea26f2028d25b009a011401480510242229c5bd4051a4b6013402280510242229c6744051808a496c0aa8163024214ac6a8404d808a01cc0148285038e0134028832b17a6014c0908d2a80a705547074051a3920b94884828b064e1f74305404d850a011436d804d00a24aec00c8029038e011403980530ebe1c9a029c28500aa075c0e384e90c4e1d8436084790c72000c161807680a314dc01c9183050a00640228fbc809b00641428045009a006402283bf050a02943c6802900e61d7c36d9113050a01540e381d721f63efc3de817d0446014430e85fd0a9e014c20882652819014e0e388f50c06189c3b086c10c721f0416188a880a31414393404da30601e41084045803200441df8019001e00440db804509d249cc54c86d5153e045c3bf87170e3628c498c82410e061a4c21b818d08a206d41d38a94808b14b423f925b22de01140288053009a2afc27b8aec80a72c3c27b8ad280a3233c27b88e0809b224c4ec8ae3152a06d4049843718bd0116939804515a62b8c55f8a95036a2a22022c99115320e9c36a84a1095e1c5c2278a3080734e042a94029803210245674019801e41b4249852d003241dc7e885588033173400783ed20da124c93f826700e600642968503005203dc01c80450ca6323a022c00f092601cc296850309fa0064836802901ee17341f6927f04ce00e4022804d00a62d82026c0210b9a003c1f6906d092649fc1338073003214b4281802901ee00e4026809118ae08c45328149186901362e6800f07da41b4249927f04ce01cc00c852d0a0600a401c84fd00a5011664880531e0100e614281c715ba41dc77d8bd31d3a383c78080e50ec6017c042845b032e1c14399810f04ae000476e806905ee48a2014c3ed0b9a089c1468a33024200a414281c7047e41dc11b92b1050500a65198121044e17344538d291a4a34ac22d80211036006c018809f1ed6110c0488b731a4600e422480988033003c249852d09fa140c93f85a300320b941958dcf02ae0be200cc00f092614b427e850309d241b413a927f07da03dc032801906523cb48588fdd270a0a9c07791cd0a6e) (ReplayFast.packedGroup 6 0x1b8c01180170c72189c30289a0805b04642f2402b89f22c7200ac0810029009e013801125de0312013c02d0066009c015846e805b00b418e801101e500ce016831d002203cc013802b05e900b60138023005600b40d8852b105100b625d90c2804f009c9778750804f009c00783f6804f003c01382a71f720bbc1cb929f05a5009e9d18041005a0b2c9c780c7005a0c74013861d0a09009e15380350a9e17f401a80110066011c9c7802d063a1f1428286df004d00ce9c7802d00660c7401a854f05960a9c183915b01821a7c28280c6806b0a9c89d4033876e153c015939b040615cc01980c3001e171a019c1e3054e3e643f7402d854e0044016861b251a0c0402382cd0782186c011938f00560a9c0d983bb012e1b7c28289db1df900b69c7802b054e008c019830105fa50cc02e915b0b4a02ec067802d008a41f2019c3c1054e0b341538fc1060618749c78505033900b605f83b68057020c016839124320a9c00880930056011c3f7803500b60b4a015c02d0722004415392190056020c03a8033010e0f940498307060203b49d28571063a119c04c885f011a03ac0444099872200441dc805b04f900ce0498391005648641538011001a2b6c306805d00b600cc18040938722006c1dc4087819e18341f087a880eb00b41c89219054e021c9ab807509ae4612043c02d010e4cac03a85370775021e2fb8083005a0e4490c82a7002204cc09a84d101260f94043804705ce1e6c02d840a810f13440168083026604d4049839107ca14dc90c8087100e0a9c00886dd227609f2049c02b0722486415380110186033c30683e11ef21fbc103805b100e09f43434083a58200b203ac00d019a04e2015c39124320a9c008802b2582026426792ad021a03fc2fe83cd059e09f42a7817a80570e4490c802b017a0f941f1807503be075203ac2a70022026407a86d902dd00ae1c89219002200ac066836124ce05dc10d809880570e440498bbd24320a9c008808300ea0b3c13e86e700560eec42f4075854e01d41a14093879a02d41fb40838722486415380110436026400d80f50bfa020c18e83cd14ca0db4070408387224864153821b0022026407b83f7012602fc04191cd029d03de00886e7077503d6008810302de0f343734099977a0a9c01a87ef1586016c019c6a504f900b604c803300620a9c016839b003e291c1ce869b07d202f403e8ddb2192185c282827281e712ec8b6827c81db0a9c26889050ad2506a075c4fb0f69026604c831d002203a61df85e6813303a4862909701322262074d21901d201f405e83e507c6021c25d8216810f0a9c88a808705fd03a601189c881cf18ec4d540e58c7a26aa071c4f725b5037e281801881bb0464927408789ae15c2042c2a7063618742768a7281070b2c0904081810218e43dc408181be021440080df010a03740418081022e062c34680870e46440440140df8c7a1ee206ec0850f0218f43cb4085810a0064281801109d2037c06e8777022e44443ec40df810a00642818011010602043e8878723863ea43f240dd803213a427f85030022037406f871b0d924bcc8e1877a81bf00642748119222213fc8b9883e81bb037434786c30e2a037c08d84b10bda01cc15e40dfa2ea1f5206ec08301020372042c0e301ca2154007886110b6021c042874901bd039642d85a10e92038e41c8083010e1ca4880884e81bf167c43540dd822e062a06dc2a9021103661ae88e681af15540a140d5a0660922049c03101261b7204cc4a7056615c429140938036129c09982b30062187404988170a461b640bf409382420c74007875080c74c4c3088b32803318c419080af0242026425b8fb701ae006448a8871025a036200ccfb70c620c8404c84b701ae036c05781210612489480d87110d9600644398875025a0a7416e8cc3068e018a00cc0991f6e18c419084b701ae036c912871b0d9202bc090830910820b0c49981d700320354001809312024ddc03c863b1285006604c84b71f6e04ec00c88fe81b702bc090887d11620366661813b027a23fc00d80b9013d035e3188321015e02641848fb709e213bc02a887d126a2474420829d0d8a1afc35686cb05ba0d1c4c9863b06a201e44a3800f0c56262c2fa8425067a241c239897881ab3f6c06340a38ba201e2031cfa100c60cfa04cd03f0146265c04c89a0814740fc318897b0642247c4c38fb7126e0c244cd829d075a046465989090146267410a820e803304ec00c801b285d023e04788af0232226a069c63d12ad019618e928700c902fe0f382cc816f142c0e387d68003176400040b583ce1a92057c291022e046443840ada26a052a033c0671bd1029632180788133003c31d8078812f0b6c29b869e812309548e64063820e018a015c02b0f1d022e30c850c8113022c05b407985a219dc03c91c3127d01e6444913500f201dc4934079933a084c363871922ea263a03bc3211ece0042033c31d227a019689a806a80ab25dc0f584170022246402a896909fe25ac97a91c3126101564bb8055082e3edc4988011123221e410986bf001e421c4b789710a624a4c4b684a112d1015631d897280a735742038d44809b0fe46734045801e126a014c64f113900960548f6680334f2c1c0400f803201140268055007200940228055009a00649608b4700ca4ac401c806700f2)) (q (ReplayFast.packedGroup 6 0x41b28025097645b403d807d0ef2185400d80bb01720d9c16985fb007e501401a876718ea21ba01ac1d11156236c08b81f2800f44d400b4001802e44d400b80070552009c0088481006a052c034806700e600040228b89179a15844cc812d1279011606c80ae806b005c05680171996005c15482cd27060164008802701b62ef401a861307d20f9c066803102f2207a01ad0c90742170c95980cd10162e52003d16d0976001a015c631002f19bc00b812101d201e40078017003a07bc0228233012e01ac09380b7075a000c8be8cfa802f024c0748079003a005c00884fd0926003c25c82a701a1005e03c8093016a003c11980e9003a020401a84b90536020c1d6802b05ae005c299807109de17ba041c073013202244ee80b3010500d603c80930102003c11980e9012e007401a8087013612e48b9829b0e2203c407a403581d201e400e800f00690206074800f003a027404080350129020603980e9003a0234042802b016a03ec04040b5801e03a400e82a90971024e049806a816703ec015409380f203dc01580b5001e08cc0748097002249fc00a85a3012602cc1d680f8812708cc29984b30e2e1d142cd8093086e03e607c8098816b03a418d80b481ff005407cc4ef03e21f3a07bc0e900220c6c27e849301a3034429640f5893e182432440f3a0ee0b4a078c5330055038676980e11da903165be8d59018a3572076cb7d1aba03646a340eb829a382a071cee3179e038477540d190ba16142f1407f80fe34aa057ce090292367a03fc0af1a3e4cac69080d901c62dcc69280f100fd02be06880cf1a4a376c6904097815e037c03580af01be045c04b40af802202ba073cda10282382a072c505053218b204fc3ed013d01561f7805481c70fe402a40e187ea015206ec40700a90366200805481ab0ff402a40d1880a0152067c3f300a903262068054818f13dc02a40c5882a0152061c3c700a903062c580548027032c009408b901e022a009c0c1002502ae03980aa80eb264c4a18075125502fe30b90d10c5502c61d4805480c7115c02a401d988a0a2c17293a924e2124424c826d01a202c400e4017802e018a05bc0170ca502d600b89408167005c2e5409f802e164a04ec0171615026e00b8a588133005c5794097802e222a04ac01714a5024e00b89c4811b005c4f04089802e2c0a043c01714d5021600b8b1e8107005c53e4081802e2a02038c017133d01ae00b8990806b4ef412e93bf068a047a016c50f0a5900ae00b89bc8047160402a4017802e18dc0078674802f005c0118224802f0894035802b0ec21cd400b802d006a1dba016c02d05f501ae5aa802d805a188454f801700561d8439a862503ae00b43b7839e805b0ce401587610e6a005c0eb87d724f2075c016828700561d8439a80b7023215ea016c639005a27b40168675077e089401587610e6a005c2a1808100d64ef49df81d727be1a442a683a3168a4c7c0384081844a00b400b802300561d8415d850a805b0efc112802b0ec21cd400b85430fae075c9de802c80eb0ae439b888d0486128400a405380ea014c007807880a7140c03a83b7136601e4039850300aa13a408c82bf03ae026c090852b06d6014a03ac50300aa13fc03a83a715ea4bd452891c3016501d603a829d1286470c3c44075932601cc281805501c624aa029c05310a202545be405380a62e0a035c02700d501c6153831b09d501ae31c806b0022003c55b406b877e0154008822500d6175427d863914be2c4c30380dd0ec2071c313406b8022089493e405f806e381a026c61300ce4c72012c02700d5005600a80550112020c03a8024802b0224440804d010604840468115002a0fb44c489a309ee0eac1db8d42809b01d40078080802b01d400a804d036a2562026c0751179005627f899509fe0234274804d00be01c4043807300ea2564440808513120cb4912928901ba179424f87110e3617ac15082a30cfe1c7c3498169031204ac0ba86850d16005439883c5074a0e3c9d684610a31013604184ff024202340438b6f07da082c76f8cef009a33aa046c083124101d604491c300e9021e08a811911b1021604189951242262480d894880eb01d44d480831242039c00c84ff01be0154274808514ae23945828b25053a01cc0078ab907562c82042c98925ea24e2041c0830112021c0428321097217d497840878112021c28180190102023404480872106140c249906d0a5a0a342c68b4b003e3e42046c089227a021a044c0751351020e03a89ab001e2cd4041800f01920202043c011010b26ac31e89588107003c0088081935603943fe40758c7226aa02dc63d12a9011e420809c808b00b4a0540418af23e6a00ecb9b1d16007404f80d4806b075c3124025804a4a1a019cf650f0a1562016c639013500ae320863912ca00cc31f8017004618e401a80410066219c022802b277a0a9c04b84b8805718e431f8033005600cc31f8a2f002e008c31c8627005a2c72020c0330c7e005c011804506fe0d7c1ae886700821234013877503f90106019804506fe219c1c2828901b218fc00b80230c42010428f8ab10a5a13e427e802703f9011601980170046188418d8a2f1562046427c85e50c4d010699986e30c4d00d699984f30c4d00ce0198c4505ca126424880d9221100ce0198625001e008c042848e8067) (ReplayFast.packedGroup 6 0x1b0006000402e906d0bea001480c80f2800b006c000805b0002010424980210a590006005803f018e00140018001006a00f4027803306660052002c0450007007c0058003007e0024012800d000a00b402192f50075000e00d8025000e0044020806d0a56000a003c03f018e11fc1db800f0022015402680070bb60abc00b85bd0b86018a008c009006d003e01f801300310026004801b0022003c31e804880130074012800900ba008c90680c70a8d00960058050802f005c3c5401f801e006a004c0770011006601c8008802701cc01a8051007a00cc038815e8013014c015805b00ce007c009813b020e012c9e5802b00ea01cc86b80190022002419f80688013003c1dd80088033134400c401f80ce004c09d8107006200bc09e80cd01964f2c9e78fa1003e01ac02a820d0b920fac19f807300c2017c99d401f802601d4015401987ce0fa401880cd027d004e015805b00ce0394039801300ce00ac02d8019039e0fa4037805917910066015802700321f04033805b003e367c0a08e08803f16c406180468033009c015812100b6007c01380aa8027009c015812100ce016c009807300fd004e3e0808f069a006408b803e801303845e440038012004c01280650005009602b802500ed006600c8028802f02fc00b404d8032013400b406580ca005a03bc019015101d613f801680e3006419a406f80320d62036c0190c9d01a600c892c80bf00641ec405da50e005a02dc503002d015e30a801680ab184c00b404f803224ba024c01912b5010e00c8956807f00644aa403d803221da01dc019149100e600c8322806f00644ae403380322512009c02d0022006400480130645000e0908002805b4c5400b4021802e420c2c6400da27a005a001c011002e006401682b900061aec004400b8c7a0042002d083002d000e6ae800b000634640028d4101921de45be40058016000c68c83b7001e0012005cd4701da03540678d591fa23502001c037002e00640018cff0016350402e83910042002423d9041001a3e042b284bb018a131c3f683770645002e06484bb16f9000e00b80031a8203245be91351dbd000e01b9041212215bc02b8d070006093c0de800b006500de13a85e10146357a019c0190012012416b83230022004e15c802c8017010c117869d20121a6435b81dd01821a8a002c0170032357400286130a6e002c00985752352099c9098b7d018a03246a08b5709a2006490980d68027006400580050a6e357401082970526057406280ed03c21544916800d0072407c2688a010115002e00c8017000a14dc309855b0a8635740108009052605742a988130026024401c800b047e2df4689803b0066341c9148f8b01ad00ce0e0805f013d001600b8019000a00cc0ae90830a061cba002c019006603bc0ae8195000a15442ac85f90be2013c9709240806700cc00b8d5d16fa03b40648d41226a4caa005c2390016003c902400b8032002a016c01900aa00d401680370552120400c803f028e053401e8cea807f00646be8159007a330201bc019006a0d940508e1502c600dc5ed402d803200fc01a805b06ca00b202dc019007e00d415484811b8a0064719803d0282356201fc0170a06005c01f861500ca002202ac63d00a3006448b401b80f218ec0084009802e01cc00d8bcf0782002200dc01700e6332c028850322da01ec03e8d25003602e409c80e680a70f0400b40099c16005c037802702c605545258ef91a4a002407e93cf040214040714051802e332c0398ef9237e014469293cf01d63682028c1591c1501068438016807f0094013402d81423c52008c03f1366261400880531255004600c803f136601444c28035005a02c400080110142264c1db80c71e1100b64c98017006a250c89e89b90c1e00fc4d98051130a0eb400389a1093e13bc096806d00821c4403c871d092600b42614051802e13fc4d08993093e140c2748985137e00fc4d992df004626e4309811300a224aa01fc019007e2592029c019002e0ae44c983ad00a6152c03a4051802e0ae4029862a808f0064069401d803a264a01fc00f0149007602d8019802e0064038831f00d244d44bc893325ea25ea00cc01700d201dc08c805500f2003c00c84e9226a037c1db85b700a21c6c364801d002e01c401f812100aa01e4007831f061201a40f7804719f501de4c6801700e2264c18f8935003213a489a89870ca2005202ac765002e0064034803f0c76014a00fd38f21a201f403d8d1f1a4a02f400f805507ca3482038c01701be005c6f480170c5a185401f809700e6048403f406b8c5a005a034c01701be005c035831f007e01a404b891f123a24ac07f891480d700fc090809700e601ac68f803f1d3101ae00b803f024201a404b80731bd22494995891f01863482034c01709fe0062033cccb002d017e39e87411fca19740fc80a7134d01669958ddb00b23b4a008c01100020d9202cc0dd1dad012e6f48016804f005c7b38027008b00fc01a80010141009e013803f80ee005a013c017006a009c1b28f67000100f600b80010a060aa401a8160804f009c01ad2ef002d009e00b8ccb004e0514085815b2675009e9e780350a06009c0944035806a059c0a9805e806b00f476c402794ba005c02580270022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28759 : (runProg 6 (evenMask 217) (s28759,get4 s28759 0) p28759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h94 h110 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have good : Claims4 f s28759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4431 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z958,(R Z5351 u127 127),Z958,Z958⟩,⟨Z1828,Z6874,Z1828,Z1828⟩,⟨(R u57 Z3019 57),(R Z7439 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1207 u20 20),(R Z5549 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2042,Z6988,Z2042,Z2042⟩,⟨Z3439,Z7596,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5058 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R (R Z5751 u102 102) u127 127),Z1390,Z1390⟩,⟨Z2276,(R Z7093 u116 116),Z2276,Z2276⟩,⟨Z3671,(R Z7766 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z653,(R (R (R Z5145 u20 20) u84 84) u102 102),Z653,Z653⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6745,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2669,(R (R Z7200 u80 80) u116 116),Z2669,Z2669⟩,(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4500 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1073 u117 117),(R Z5404 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1851,Z6893,Z1851,Z1851⟩,⟨Z3071,(R (R Z7466 u80 80) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4947 u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u57 Z1244 57),(R (R Z5616 u106 106) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),Z7012,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3503,Z7654,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z5080 u20 20) u84 84) u109 109),(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1433,(R Z5790 u109 109),Z1433,Z1433⟩,⟨(R u112 Z2434 112),Z7130,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3719,Z7799,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z6783 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7252,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4592 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1123 u94 94),Z5431,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6920,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7492,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4990 u78 78) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5662 u102 102) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2210,Z7048,Z2210,Z2210⟩,⟨Z3564,(R Z7710 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5100 u20 20) u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5861 u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2556 u117 117),Z7147,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3799,(R Z7835 u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5190 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6822,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7278,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4723,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5499 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),(R Z6941 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3373,Z7542,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5019 u78 78) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1369,(R Z5702 u117 117),Z1369,Z1369⟩,⟨Z2238,(R Z7072 u80 80),Z2238,Z2238⟩,⟨Z3620,Z7742,Z3620,Z3620⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z5124 u20 20) u84 84),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1591,Z6721,Z1591,Z1591⟩,⟨Z2623,Z7167,Z2623,Z2623⟩,Z3859⟩,⟨⟨Z897,(R Z5275 u106 106),Z897,Z897⟩,⟨Z1808,(R Z6854 u116 116),Z1808,Z1808⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7302 u80 80),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4456 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u84 84),Z5361,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1832,(R Z6879 u116 116),Z1832,Z1832⟩,⟨(R u57 Z3030 57),(R Z7446 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1222,(R Z5580 u127 127),Z1222,Z1222⟩,⟨(R Z2055 u48 48),Z6993,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3447,Z7604,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5064 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R Z5758 u106 106),Z1394,Z1394⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7105 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3691,Z7772,Z3691,Z3691⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z6754,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,Z7223,Z2677,Z2677⟩,(R (R Z4084 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4532 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R Z5413 u117 117),Z1077,Z1077⟩,⟨Z1859,Z6897,Z1859,Z1859⟩,⟨Z3107,(R Z7473 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4951 u78 78) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1268 121),(R (R Z5631 u109 109) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2131 u106 106) u109 109),Z7024,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3522,(R Z7683 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z493,(R (R Z5086 u20 20) u84 84),Z493,Z493⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5807 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2485 112),Z7134,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3739,Z7812,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R Z6787 u80 80),Z1724,Z1724⟩,⟨Z2830,Z7257,Z2830,Z2830⟩,(R (R (R Z4152 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4631 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5438,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1928,Z6925,Z1928,Z1928⟩,⟨Z3321,(R Z7510 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4994 u78 78) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1322,(R Z5670 u106 106),Z1322,Z1322⟩,⟨Z2219,Z7056,Z2219,Z2219⟩,⟨Z3570,Z7722,Z3570,Z3570⟩⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1554,(R Z5867 u127 127),Z1554,Z1554⟩,⟨(R (R Z2582 u54 54) u58 58),Z7154,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3808,Z7845,Z3808,Z3808⟩⟩,⟨⟨(R u65 Z847 65),Z5208,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z6839,Z1787,Z1787⟩,⟨(R Z2876 u127 127),Z7286,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4256⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4730 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5507 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6955,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3380,Z7572,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5028 u78 78) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1374,(R Z5706 u127 127),Z1374,Z1374⟩,⟨Z2242,(R Z7076 u80 80),Z2242,Z2242⟩,⟨Z3635,Z7747,Z3635,Z3635⟩⟩,⟨⟨(R u12 Z569 12),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1603 u127 127),Z6727,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2655,(R Z7172 u116 116),Z2655,Z2655⟩,Z3866⟩,⟨⟨Z909,(R Z5290 u109 109),Z909,Z909⟩,⟨Z1816,Z6858,Z1816,Z1816⟩,⟨(R u57 Z2945 57),Z7353,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4464,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R (R Z5372 u102 102) u127 127),Z1032,Z1032⟩,⟨Z1836,Z6885,Z1836,Z1836⟩,⟨(R u57 Z3034 57),(R Z7452 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z247,(R Z4923 u78 78),Z247,Z247⟩,⟨(R Z1229 u84 84),Z5589,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u112 Z2064 112),(R Z6999 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3456,(R Z7625 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z440,(R (R Z5071 u20 20) u84 84),Z440,Z440⟩,⟨(R u12 Z1404 12),(R (R (R Z5767 u106 106) u109 109) u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2412,Z7112,Z2412,Z2412⟩,⟨Z3707,(R Z7780 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z6758,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2689 u20 20),Z7240,(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R (R Z4108 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4550 u102 102) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5417 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1868 u116 116),Z6901,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7478 u80 80),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4963 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R Z5648 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7036 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3534,Z7696,Z3534,Z3534⟩⟩,⟨⟨Z531,(R (R Z5090 u20 20) u84 84),Z531,Z531⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5815 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z7139,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3757,(R Z7821 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5181 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1735,Z6794,Z1735,Z1735⟩,⟨Z2839,Z7265,Z2839,Z2839⟩,(R (R Z4177 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4644 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R (R Z5463 u102 102) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6933 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3333,Z7522,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5001 u78 78) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1338 u122 122),(R Z5679 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2224,Z7061,Z2224,Z2224⟩,⟨Z3589,Z7729,Z3589,Z3589⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5115 u20 20) u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1566,(R (R Z5871 u117 117) u127 127),Z1566,Z1566⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7159,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3823⟩,⟨⟨(R u65 Z854 65),Z5233,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z6844,Z1791,Z1791⟩,⟨Z2885,(R Z7292 u116 116),Z2885,Z2885⟩,(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R (R Z4905 u20 20) u78 78) u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1174 71),Z5512,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),(R Z6969 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3386,Z7588,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z367 71),(R Z5048 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1378,(R Z5720 u102 102),Z1378,Z1378⟩,⟨(R u12 Z2251 12),(R Z7081 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3645,Z7753,Z3645,Z3645⟩⟩,⟨⟨Z620,(R (R Z5133 u20 20) u84 84),Z620,Z620⟩,⟨Z1611,Z6735,Z1611,Z1611⟩,⟨Z2659,Z7183,Z2659,Z2659⟩,Z3881⟩,⟨⟨(R Z913 u84 84),(R Z5312 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,Z6863,Z1820,Z1820⟩,⟨(R u121 Z2955 121),(R Z7393 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4380 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4477,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,(R Z5380 u106 106),Z1051,Z1051⟩,⟨Z1845,Z6889,Z1845,Z1845⟩,⟨(R u121 Z3058 121),(R (R Z7459 u80 80) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z270,(R (R Z4936 u78 78) u127 127),Z270,Z270⟩,⟨(R Z1234 u84 84),(R Z5606 u102 102),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u112 Z2076 112),Z7003,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3489,Z7639,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5076 u20 20) u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u12 Z1413 12),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R Z2425 u48 48),Z7123,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3713,Z7790,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5160 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z6763,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z7247,Z2735,Z2735⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4583 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,Z5425,Z1103,Z1103⟩,⟨Z1893,Z6911,Z1893,Z1893⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R Z7484 u80 80) u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4979 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1288,(R Z5652 u127 127),Z1288,Z1288⟩,⟨Z2194,Z7041,Z2194,Z2194⟩,⟨Z3548,Z7701,Z3548,Z3548⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1485,(R (R Z5837 u109 109) u127 127),Z1485,Z1485⟩,⟨(R u121 Z2541 121),(R Z7143 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3782,Z7826,Z3782,Z3782⟩⟩,⟨⟨(R Z782 u48 48),(R (R (R Z5186 u20 20) u84 84) u127 127),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6814,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2850,(R Z7270 u116 116),Z2850,Z2850⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4707 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),Z5479,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),(R Z6937 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3353,Z7535,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5013 u78 78) u106 106) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1349,Z5696,Z1349,Z1349⟩,⟨Z2232,(R Z7066 u116 116),Z2232,Z2232⟩,⟨Z3609,Z7737,Z3609,Z3609⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1581,(R Z6716 u80 80),Z1581,Z1581⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7163,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3833⟩,⟨⟨Z882,Z5256,Z882,Z882⟩,⟨Z1797,Z6849,Z1797,Z1797⟩,⟨Z2914,(R Z7298 u80 80),Z2914,Z2914⟩,(R Z4283 u109 109)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4909 u20 20) u78 78) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1197,Z5530,Z1197,Z1197⟩,⟨(R u71 Z2021 71),Z6978,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3427,Z7592,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5053 u78 78) u117 117) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,(R (R Z5739 u102 102) u117 117),Z1386,Z1386⟩,⟨(R u12 Z2258 12),Z7086,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3653,Z7759,Z3653,Z3653⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R (R Z5138 u20 20) u84 84) u102 102) u106 106),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u64 Z1626 64),Z6741,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2663 u116 116),(R Z7193 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4060 u78 78)⟩,⟨⟨(R Z940 u20 20),(R Z5336 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1824,Z6868,Z1824,Z1824⟩,⟨(R u121 Z2962 121),(R Z7428 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4439 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R Z5352 u102 102),Z961,Z961⟩,⟨Z1829,(R Z6876 u116 116),Z1829,Z1829⟩,⟨(R u57 Z3020 57),(R (R Z7442 u80 80) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1210,(R (R Z5550 u106 106) u127 127),Z1210,Z1210⟩,⟨(R Z2052 u48 48),(R Z6990 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3443,Z7597,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5061 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R Z5752 u102 102) u127 127),Z1391,Z1391⟩,⟨(R u112 Z2285 112),Z7097,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3675,(R Z7768 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z654,(R (R (R Z5146 u20 20) u84 84) u102 102),Z654,Z654⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6746 u116 116),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2671,(R Z7201 u80 80),Z2671,Z2671⟩,(R Z4072 u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u117 117),(R Z5407 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1853,Z6894,Z1853,Z1853⟩,⟨(R u64 Z3088 64),(R Z7468 u80 80),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4948 u78 78) u117 117),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u57 Z1245 57),(R Z5624 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2095 57),Z7018,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3505,Z7659,Z3505,Z3505⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z5082 u20 20) u84 84),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5791 u109 109),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7131,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3733,(R Z7801 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z6784 u80 80),Z1712,Z1712⟩,⟨Z2825,Z7253,Z2825,Z2825⟩,(R (R Z4144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5433 u106 106),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6922,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7501,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4991 u78 78) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5663 u106 106),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2212,Z7049,Z2212,Z2212⟩,⟨Z3566,(R Z7716 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5864 u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2560,Z7148,Z2560,Z2560⟩,⟨Z3800,(R Z7838 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6823,Z1765,Z1765⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7281 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4724,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5502 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),(R Z6942 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3375,(R Z7544 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5020 u78 78) u106 106) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1370,(R Z5703 u117 117),Z1370,Z1370⟩,⟨Z2239,(R Z7073 u80 80),Z2239,Z2239⟩,⟨Z3621,Z7743,Z3621,Z3621⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5125 u20 20) u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1600,Z6723,Z1600,Z1600⟩,⟨Z2632,(R Z7168 u116 116),Z2632,Z2632⟩,Z3861⟩,⟨⟨Z899,(R (R Z5276 u106 106) u127 127),Z899,Z899⟩,⟨Z1813,Z6855,Z1813,Z1813⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7303 u80 80),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4458,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),(R Z5362 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1833,Z6880,Z1833,Z1833⟩,⟨(R u57 Z3031 57),(R Z7448 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1223,Z5584,Z1223,Z1223⟩,⟨(R Z2056 u48 48),Z6995,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3449,Z7612,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5067 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u12 Z1397 12),(R Z5759 u106 106),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7106,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3692,Z7773,Z3692,Z3692⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z6755,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2678,Z7232,Z2678,Z2678⟩,(R (R Z4092 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4535 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R (R Z5414 u117 117) u127 127),Z1079,Z1079⟩,⟨Z1862,Z6898,Z1862,Z1862⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7474 u80 80),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4952 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1270 121),(R Z5642 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,(R Z7029 u116 116),Z2145,Z2145⟩,⟨Z3524,Z7688,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5810 u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z7135 u116 116),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3750,(R Z7813 u116 116),Z3750,Z3750⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,(R Z6788 u80 80),Z1726,Z1726⟩,⟨Z2832,Z7260,Z2832,Z2832⟩,(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4636 u109 109) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z5441,Z1129,Z1129⟩,⟨Z1931,Z6926,Z1931,Z1931⟩,⟨Z3322,Z7513,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z330 71),(R Z4996 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1328,(R (R Z5671 u106 106) u127 127),Z1328,Z1328⟩,⟨Z2220,Z7058,Z2220,Z2220⟩,⟨Z3572,Z7723,Z3572,Z3572⟩⟩,⟨⟨(R u12 Z552 12),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1557,(R Z5868 u127 127),Z1557,Z1557⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7156 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3818,(R Z7848 u116 116),Z3818,Z3818⟩⟩,⟨⟨(R u65 Z849 65),Z5209,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z6840,Z1788,Z1788⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7288 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4260⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4731 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5508 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),(R Z6957 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3382,Z7578,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5034 u78 78) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,(R Z5707 u127 127),Z1375,Z1375⟩,⟨Z2244,(R Z7077 u80 80),Z2244,Z2244⟩,⟨Z3641,Z7749,Z3641,Z3641⟩⟩,⟨⟨(R u12 Z570 12),(R (R Z5129 u20 20) u84 84),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R Z1604 u127 127),Z6731,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2656,(R Z7173 u80 80),Z2656,Z2656⟩,Z3868⟩,⟨⟨Z910,(R (R Z5291 u109 109) u127 127),Z910,Z910⟩,⟨Z1817,Z6859,Z1817,Z1817⟩,⟨(R u57 Z2946 57),Z7366,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4466 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R Z5377 u106 106),Z1044,Z1044⟩,⟨Z1837,(R Z6886 u80 80),Z1837,Z1837⟩,⟨(R u121 Z3046 121),(R Z7453 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z267,(R Z4928 u78 78),Z267,Z267⟩,⟨(R Z1230 u84 84),(R Z5590 u109 109),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u112 Z2073 112),Z7000,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3458,Z7626,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z444 12),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u12 Z1406 12),(R (R Z5778 u106 106) u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2413,Z7113,Z2413,Z2413⟩,⟨Z3708,Z7781,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5156 u20 20) u84 84) u106 106) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z6759,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2690 u20 20),Z7241,(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4571 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5419,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1869 u116 116),(R Z6902 u80 80),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u64 Z3221 64),(R Z7479 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4965 u78 78) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R (R Z5649 u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7037,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3545,Z7697,Z3545,Z3545⟩⟩,⟨⟨Z535,(R (R (R Z5091 u20 20) u84 84) u102 102),Z535,Z535⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5816 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z7140,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,Z7822,Z3763,Z3763⟩⟩,⟨⟨(R u12 Z769 12),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1741,Z6795,Z1741,Z1741⟩,⟨Z2843,Z7266,Z2843,Z2843⟩,(R (R Z4179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4680 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R Z5471 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6934 u80 80),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3339,Z7531,Z3339,Z3339⟩⟩,⟨⟨Z334,(R (R Z5009 u78 78) u102 102),Z334,Z334⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5685 u109 109),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2225,Z7062,Z2225,Z2225⟩,⟨Z3593,Z7733,Z3593,Z3593⟩⟩,⟨⟨(R u12 Z556 12),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1574,(R Z5872 u127 127),Z1574,Z1574⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7160,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3824⟩,⟨⟨(R u65 Z856 65),(R Z5234 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1793,(R Z6846 u116 116),Z1793,Z1793⟩,⟨Z2888,(R Z7294 u80 80),Z2888,Z2888⟩,(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4906 u20 20) u78 78) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1175 71),Z5515,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6970,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3388,Z7589,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z370 71),(R Z5049 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1379,(R Z5723 u102 102),Z1379,Z1379⟩,⟨(R u12 Z2252 12),Z7083,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3647,Z7754,Z3647,Z3647⟩⟩,⟨⟨Z623,(R (R Z5135 u20 20) u84 84),Z623,Z623⟩,⟨Z1612,Z6738,Z1612,Z1612⟩,⟨(R Z2660 u116 116),(R Z7186 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩,⟨⟨(R Z914 u84 84),(R Z5317 u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1821,Z6864,Z1821,Z1821⟩,⟨(R u121 Z2956 121),(R Z7411 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4384 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4478,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1054,(R (R Z5381 u106 106) u127 127),Z1054,Z1054⟩,⟨Z1846,Z6890,Z1846,Z1846⟩,⟨(R u121 Z3059 121),(R Z7461 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z271,(R Z4937 u78 78),Z271,Z271⟩,⟨Z1235,(R (R Z5607 u102 102) u127 127),Z1235,Z1235⟩,⟨(R Z2079 u102 102),Z7005,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3498,(R Z7641 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z459,(R (R (R Z5077 u20 20) u84 84) u102 102),Z459,Z459⟩,⟨Z1421,(R Z5786 u106 106),Z1421,Z1421⟩,⟨(R Z2426 u48 48),(R Z7126 u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3715,(R Z7792 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z6764 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7248,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4584 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5426,Z1105,Z1105⟩,⟨Z1894,Z6912,Z1894,Z1894⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7485 u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4981 u78 78) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5653 u102 102) u106 106),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2196,Z7043,Z2196,Z2196⟩,⟨Z3550,(R Z7703 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z5096 u20 20) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1487,(R Z5853 u117 117),Z1487,Z1487⟩,⟨(R u121 Z2542 121),Z7144,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3783,Z7827,Z3783,Z3783⟩⟩,⟨⟨Z811,(R (R (R Z5187 u20 20) u84 84) u117 117),Z811,Z811⟩,⟨(R Z1761 u102 102),Z6817,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2851,Z7272,Z2851,Z2851⟩,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4715 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z5480 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),(R Z6938 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3357,Z7536,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5016 u78 78) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z5698 u117 117),Z1358,Z1358⟩,⟨Z2233,Z7067,Z2233,Z2233⟩,⟨Z3610,Z7738,Z3610,Z3610⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z5121 u20 20) u84 84),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1582,Z6717,Z1582,Z1582⟩,⟨Z2613,Z7164,Z2613,Z2613⟩,Z3837⟩,⟨⟨(R Z885 u20 20),(R Z5257 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1799,Z6851,Z1799,Z1799⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7299 u80 80),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,(R Z4284 u109 109)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R (R Z4910 u20 20) u78 78) u84 84) u102 102),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1198,(R Z5531 u127 127),Z1198,Z1198⟩,⟨(R u71 Z2022 71),(R Z6980 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3428,Z7593,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z398 1),(R Z5054 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1387,(R Z5741 u102 102),Z1387,Z1387⟩,⟨(R u12 Z2262 12),Z7087,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3661,(R Z7761 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z5139 u20 20) u84 84) u102 102),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1637,Z6742,Z1637,Z1637⟩,⟨(R Z2664 u116 116),(R Z7195 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4063 u78 78)⟩,⟨⟨(R Z941 u20 20),Z5340,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1825,Z6869,Z1825,Z1825⟩,⟨(R u121 Z2963 121),(R Z7429 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4420 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4440 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z5353 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1830,Z6877,Z1830,Z1830⟩,⟨(R u57 Z3021 57),(R Z7443 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4916 u20 20) u78 78) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1212,(R Z5558 u127 127),Z1212,Z1212⟩,⟨Z2053,Z6991,Z2053,Z2053⟩,⟨Z3445,Z7600,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R (R Z5753 u106 106) u109 109),Z1392,Z1392⟩,⟨(R (R Z2292 u76 76) u106 106),Z7098,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3689,Z7769,Z3689,Z3689⟩⟩,⟨⟨Z657,(R (R (R (R Z5147 u20 20) u84 84) u102 102) u127 127),Z657,Z657⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6749 u80 80),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2672,Z7206,Z2672,Z2672⟩,(R (R Z4080 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4510 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1075 u117 117),(R Z5411 u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1855,Z6895,Z1855,Z1855⟩,⟨(R u64 Z3089 64),(R Z7469 u80 80),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4949 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R Z5629 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z7020 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3506,Z7663,Z3506,Z3506⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5083 u20 20) u84 84),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1442 u84 84),(R Z5793 u109 109),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u112 (R u110 Z2481 110) 112),Z7132,(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,⟨Z3737,Z7808,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1714,(R Z6785 u80 80),Z1714,Z1714⟩,⟨Z2826,(R Z7255 u116 116),Z2826,Z2826⟩,(R (R (R Z4148 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4619 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5434,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6923,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3317,Z7503,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4992 u78 78) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1316,(R (R Z5668 u106 106) u117 117),Z1316,Z1316⟩,⟨Z2213,(R Z7051 u116 116),Z2213,Z2213⟩,⟨Z3568,Z7717,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z5102 u20 20) u84 84),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R Z1499 u125 125),(R (R Z5865 u117 117) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2576,(R Z7150 u116 116),Z2576,Z2576⟩,⟨Z3801,(R Z7842 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,Z6825,Z1767,Z1767⟩,⟨(R Z2874 u117 117),Z7283,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4726 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5503 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),(R (R Z6944 u80 80) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3376,(R Z7562 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5021 u78 78) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R (R Z5704 u117 117) u127 127),Z1372,Z1372⟩,⟨Z2240,(R Z7074 u80 80),Z2240,Z2240⟩,⟨Z3632,Z7744,Z3632,Z3632⟩⟩,⟨⟨(R u12 Z565 12),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R Z1601 u127 127),Z6725,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2651,Z7169,Z2651,Z2651⟩,Z3862⟩,⟨⟨Z907,Z5283,Z907,Z907⟩,⟨Z1814,Z6856,Z1814,Z1814⟩,⟨(R u57 Z2940 57),(R (R Z7305 u80 80) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4331 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4460,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R (R Z5369 u102 102) u117 117),Z969,Z969⟩,⟨Z1834,(R Z6883 u116 116),Z1834,Z1834⟩,⟨(R u57 Z3032 57),(R Z7449 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1224,(R Z5586 u127 127),Z1224,Z1224⟩,⟨(R u112 Z2061 112),Z6996,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3451,(R Z7621 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5068 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1398,(R (R Z5760 u106 106) u127 127),Z1398,Z1398⟩,⟨(R (R Z2320 u46 46) u61 61),Z7107,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3694,(R Z7774 u116 116),Z3694,Z3694⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6756,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2680,(R Z7236 u116 116),Z2680,Z2680⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4540 u102 102) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5415,Z1082,Z1082⟩,⟨(R Z1865 u116 116),(R Z6899 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7475 u80 80),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4953 u78 78),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1271 121),(R Z5646 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z7030,Z2151,Z2151⟩,⟨Z3531,Z7689,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5088 u20 20) u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1447,(R Z5811 u117 117),Z1447,Z1447⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z7137,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,⟨Z3754,Z7814,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5178 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,(R Z6789 u80 80),Z1729,Z1729⟩,⟨Z2836,Z7261,Z2836,Z2836⟩,(R (R Z4172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4642 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),Z5452,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1937,Z6927,Z1937,Z1937⟩,⟨Z3326,Z7518,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z331 71),(R Z4997 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5676 u117 117),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2222,Z7059,Z2222,Z2222⟩,⟨Z3575,Z7726,Z3575,Z3575⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5113 u20 20) u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1560,(R Z5869 u117 117),Z1560,Z1560⟩,⟨(R (R Z2586 u54 54) u58 58),Z7157,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3821,(R Z7849 u116 116),Z3821,Z3821⟩⟩,⟨⟨(R u65 Z851 65),(R Z5221 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z6841,Z1789,Z1789⟩,⟨Z2878,Z7289,Z2878,Z2878⟩,Z4266⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4732 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z5509,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z6961,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3384,Z7579,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5035 u78 78) u109 109) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1376,(R (R Z5715 u102 102) u106 106),Z1376,Z1376⟩,⟨Z2245,(R Z7078 u80 80),Z2245,Z2245⟩,⟨Z3642,Z7750,Z3642,Z3642⟩⟩,⟨⟨Z599,(R (R (R Z5130 u20 20) u84 84) u109 109),Z599,Z599⟩,⟨(R Z1605 u127 127),Z6732,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2657,Z7178,Z2657,Z2657⟩,Z3875⟩,⟨⟨(R Z911 u84 84),(R (R Z5309 u117 117) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1818,(R Z6861 u116 116),Z1818,Z1818⟩,⟨(R u57 Z2947 57),Z7373,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4472 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R (R Z5378 u106 106) u117 117),Z1046,Z1046⟩,⟨Z1838,Z6887,Z1838,Z1838⟩,⟨(R u121 Z3047 121),(R Z7456 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z268,(R Z4934 u78 78),Z268,Z268⟩,⟨(R Z1231 u84 84),Z5596,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u112 Z2074 112),Z7001,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3471,(R Z7628 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5073 u20 20) u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1407,(R (R Z5782 u106 106) u127 127),Z1407,Z1407⟩,⟨Z2418,(R Z7116 u116 116),Z2418,Z2418⟩,⟨Z3710,Z7787,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z6760,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2691 u20 20),Z7243,(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R (R Z4118 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4576 u106 106) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5421 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1870 u116 116),Z6907,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z3231,(R (R Z7481 u80 80) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z318 71),(R Z4966 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),Z5650,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7038 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3546,Z7698,Z3546,Z3546⟩⟩,⟨⟨Z538,(R (R (R Z5092 u20 20) u84 84) u106 106),Z538,Z538⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5835 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z7141,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3776,Z7823,Z3776,Z3776⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5184 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1754,Z6808,Z1754,Z1754⟩,⟨Z2848,Z7267,Z2848,Z2848⟩,(R (R Z4184 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4687,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R (R Z5472 u106 106) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R Z6935 u80 80),Z1977,Z1977⟩,⟨Z3351,Z7532,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5011 u78 78) u102 102) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5686 u109 109) u127 127),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2226,Z7063,Z2226,Z2226⟩,⟨Z3595,Z7734,Z3595,Z3595⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1579,Z6713,Z1579,Z1579⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7161 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3825⟩,⟨⟨Z859,Z5245,Z859,Z859⟩,⟨Z1794,Z6847,Z1794,Z1794⟩,⟨(R u64 Z2895 64),(R Z7295 u80 80),(R u64 Z2895 64),(R u64 Z2895 64)⟩,Z4279⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4907 u20 20) u78 78) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1182,Z5516,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6973,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3390,Z7590,Z3390,Z3390⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z5050 u78 78) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1381,(R (R Z5724 u102 102) u127 127),Z1381,Z1381⟩,⟨Z2256,Z7084,Z2256,Z2256⟩,⟨Z3649,(R Z7757 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z625,(R (R Z5136 u20 20) u84 84),Z625,Z625⟩,⟨Z1614,Z6739,Z1614,Z1614⟩,⟨(R Z2661 u116 116),(R Z7191 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4056 u78 78)⟩,⟨⟨(R Z916 u84 84),(R Z5323 u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1822,Z6865,Z1822,Z1822⟩,⟨(R u121 Z2957 121),(R Z7413 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4392 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4484 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1070,(R Z5386 u117 117),Z1070,Z1070⟩,⟨Z1848,Z6891,Z1848,Z1848⟩,⟨(R u121 Z3060 121),(R Z7463 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4939 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5608 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,(R Z7007 u116 116),Z2083,Z2083⟩,⟨Z3500,(R Z7650 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R (R Z5078 u20 20) u84 84) u106 106),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1424,(R (R Z5787 u106 106) u127 127),Z1424,Z1424⟩,⟨Z2427,Z7128,Z2427,Z2427⟩,⟨Z3716,(R Z7796 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5162 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z6775,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7249,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4586 u106 106) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z5429,Z1108,Z1108⟩,⟨Z1897,(R Z6915 u116 116),Z1897,Z1897⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7488 u80 80) u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4983 u78 78) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5659 u102 102) u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2198,Z7044,Z2198,Z2198⟩,⟨Z3551,Z7704,Z3551,Z3551⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z5097 u20 20) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5855,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),Z7145,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3793,(R Z7828 u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),Z6818,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2857,Z7273,Z2857,Z2857⟩,(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4716 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R (R Z5487 u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z6939 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3359,(R Z7537 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5017 u78 78) u106 106) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1364,Z5699,Z1364,Z1364⟩,⟨Z2236,(R Z7069 u80 80),Z2236,Z2236⟩,⟨Z3611,(R Z7739 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5122 u20 20) u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1584,Z6719,Z1584,Z1584⟩,⟨Z2619,(R Z7165 u116 116),Z2619,Z2619⟩,Z3840⟩,⟨⟨(R Z887 u20 20),(R Z5266 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1803,Z6852,Z1803,Z1803⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7300 u80 80),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R (R Z4911 u20 20) u78 78) u84 84) u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1203 u20 20),(R Z5540 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2023 71),Z6982,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3430,Z7594,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5055 u78 78) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R (R (R Z5749 u102 102) u117 117) u127 127),Z1388,Z1388⟩,⟨(R u112 Z2273 112),Z7088,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3663,(R Z7764 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5142 u20 20) u84 84) u102 102),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6743,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2667,(R Z7197 u80 80),Z2667,Z2667⟩,(R Z4064 u78 78)⟩,⟨⟨(R Z942 u20 20),(R Z5348 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1826,Z6870,Z1826,Z1826⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7436 u80 80),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4451,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R Z5359 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1831,Z6878,Z1831,Z1831⟩,⟨(R u57 Z3022 57),(R Z7444 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z4917 u20 20) u78 78) u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1217,(R Z5576 u127 127),Z1217,Z1217⟩,⟨(R Z2054 u48 48),Z6992,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3446,(R Z7603 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R (R Z5757 u106 106) u117 117),Z1393,Z1393⟩,⟨Z2310,Z7102,Z2310,Z2310⟩,⟨Z3690,Z7771,Z3690,Z3690⟩⟩,⟨⟨Z663,(R (R (R Z5148 u20 20) u84 84) u106 106),Z663,Z663⟩,⟨Z1659,Z6751,Z1659,Z1659⟩,⟨Z2674,Z7217,Z2674,Z2674⟩,(R (R Z4083 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4512 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5412 u117 117),Z1076,Z1076⟩,⟨Z1857,Z6896,Z1857,Z1857⟩,⟨(R Z3095 u58 58),(R (R Z7472 u80 80) u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4950 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1265 121),(R Z5630 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z7021,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3519,(R Z7665 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R (R Z5085 u20 20) u84 84),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5803 u117 117),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u112 (R u110 Z2482 110) 112),Z7133,(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,⟨Z3738,(R Z7810 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,(R Z6786 u80 80),Z1723,Z1723⟩,⟨Z2827,Z7256,Z2827,Z2827⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4628 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5437,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1925,Z6924,Z1925,Z1925⟩,⟨Z3318,Z7508,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),(R Z4993 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1317,(R Z5669 u106 106),Z1317,Z1317⟩,⟨Z2217,Z7055,Z2217,Z2217⟩,⟨Z3569,(R Z7721 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1553,Z5866,Z1553,Z1553⟩,⟨(R (R Z2581 u54 54) u58 58),Z7153,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3806,(R Z7844 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z845 65),(R Z5207 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z6827 u116 116),Z1773,Z1773⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7285 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4728 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5505 u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z6950,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3378,Z7568,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z344 7),(R Z5027 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,Z5705,Z1373,Z1373⟩,⟨Z2241,(R Z7075 u80 80),Z2241,Z2241⟩,⟨Z3633,(R Z7746 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u12 Z566 12),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R Z1602 u127 127),Z6726,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2652,(R Z7170 u116 116),Z2652,Z2652⟩,Z3864⟩,⟨⟨Z908,(R Z5284 u127 127),Z908,Z908⟩,⟨Z1815,Z6857,Z1815,Z1815⟩,⟨(R u57 Z2941 57),Z7322,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4332 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4462,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z5371 u102 102),Z1023,Z1023⟩,⟨Z1835,Z6884,Z1835,Z1835⟩,⟨(R u57 Z3033 57),(R (R Z7451 u80 80) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4922 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1228,(R Z5588 u106 106),Z1228,Z1228⟩,⟨Z2062,Z6998,Z2062,Z2062⟩,⟨Z3454,Z7622,Z3454,Z3454⟩⟩,⟨⟨Z436,(R (R (R Z5069 u20 20) u84 84) u117 117),Z436,Z436⟩,⟨(R u12 Z1400 12),(R (R Z5766 u106 106) u109 109),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2401,Z7111,Z2401,Z2401⟩,⟨Z3696,Z7777,Z3696,Z3696⟩⟩,⟨⟨Z705,(R (R (R Z5154 u20 20) u84 84) u106 106),Z705,Z705⟩,⟨Z1680,Z6757,Z1680,Z1680⟩,⟨Z2683,Z7239,Z2683,Z2683⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4548 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5416 u127 127),Z1088,Z1088⟩,⟨(R Z1867 u116 116),Z6900,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7477 u80 80) u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4956 u78 78) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),(R Z5647 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7034 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3533,Z7692,Z3533,Z3533⟩⟩,⟨⟨Z519,(R (R Z5089 u20 20) u84 84),Z519,Z519⟩,⟨Z1461,(R (R Z5813 u117 117) u127 127),Z1461,Z1461⟩,⟨Z2507,Z7138,Z2507,Z2507⟩,⟨Z3756,(R Z7817 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5180 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R (R Z6791 u80 80) u116 116),Z1734,Z1734⟩,⟨Z2838,(R Z7263 u116 116),Z2838,Z2838⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4643 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),(R Z5453 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6928,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3328,(R Z7520 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z332 71),(R Z5000 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5678,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2223,Z7060,Z2223,Z2223⟩,⟨Z3579,(R Z7728 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u12 Z554 12),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1563,(R (R Z5870 u117 117) u127 127),Z1563,Z1563⟩,⟨Z2596,Z7158,Z2596,Z2596⟩,⟨Z3822,(R Z7851 u116 116),Z3822,Z3822⟩⟩,⟨⟨(R u65 Z853 65),Z5222,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,Z6843,Z1790,Z1790⟩,⟨Z2884,(R Z7290 u116 116),Z2884,Z2884⟩,(R Z4272 u102 102)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4904 u20 20) u78 78) u84 84),Z141,Z141⟩,⟨(R u71 Z1172 71),(R Z5511 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z6962,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3385,Z7587,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5046 u78 78) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1377,(R (R (R Z5716 u102 102) u106 106) u127 127),Z1377,Z1377⟩,⟨(R u12 Z2246 12),(R (R Z7080 u80 80) u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3644,(R Z7752 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z609,(R (R Z5132 u20 20) u84 84),Z609,Z609⟩,⟨Z1606,(R Z6733 u80 80),Z1606,Z1606⟩,⟨Z2658,Z7179,Z2658,Z2658⟩,Z3880⟩,⟨⟨(R Z912 u84 84),Z5310,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1819,Z6862,Z1819,Z1819⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7375 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4474 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1049,(R Z5379 u106 106),Z1049,Z1049⟩,⟨Z1839,Z6888,Z1839,Z1839⟩,⟨(R u121 Z3048 121),(R Z7458 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z269,(R Z4935 u78 78),Z269,Z269⟩,⟨(R Z1233 u84 84),(R Z5597 u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2075,Z7002,Z2075,Z2075⟩,⟨Z3472,Z7634,Z3472,Z3472⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5075 u20 20) u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u12 Z1410 12),(R (R Z5784 u106 106) u117 117),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R Z2423 u48 48),Z7119,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3712,(R Z7789 u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5159 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z6762 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2692 u20 20),(R Z7246 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R (R Z4119 u78 78) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z4582 u106 106),Z35,Z35⟩,⟨(R (R Z1102 u30 30) u54 54),Z5422,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1879,Z6909,Z1879,Z1879⟩,⟨(R Z3237 u61 61),(R Z7482 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4978 u78 78) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R Z5651 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z7040,Z2189,Z2189⟩,⟨Z3547,Z7700,Z3547,Z3547⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5093 u20 20) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1484,(R (R Z5836 u109 109) u127 127),Z1484,Z1484⟩,⟨(R u121 Z2535 121),Z7142,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3780,(R Z7825 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5185 u20 20) u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6811,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2849,Z7268,Z2849,Z2849⟩,(R (R (R Z4186 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4699,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R Z5473 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),(R Z6936 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3352,Z7534,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5012 u78 78) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R Z5694 u117 117),Z1341,Z1341⟩,⟨Z2230,Z7064,Z2230,Z2230⟩,⟨Z3608,Z7736,Z3608,Z3608⟩⟩,⟨⟨(R u12 Z558 12),(R (R Z5118 u20 20) u84 84),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1580,Z6715,Z1580,Z1580⟩,⟨(R (R Z2611 u118 118) u122 122),Z7162,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3830⟩,⟨⟨Z864,(R Z5246 u127 127),Z864,Z864⟩,⟨Z1796,Z6848,Z1796,Z1796⟩,⟨Z2897,(R Z7297 u80 80),Z2897,Z2897⟩,Z4280⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4908 u20 20) u78 78) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1184,Z5519,Z1184,Z1184⟩,⟨(R u71 Z2019 71),Z6976,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3425,Z7591,Z3425,Z3425⟩⟩,⟨⟨Z387,(R (R Z5052 u78 78) u117 117),Z387,Z387⟩,⟨Z1384,(R (R Z5730 u102 102) u109 109),Z1384,Z1384⟩,⟨(R u12 Z2257 12),Z7085,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3651,Z7758,Z3651,Z3651⟩⟩,⟨⟨Z637,(R (R (R Z5137 u20 20) u84 84) u127 127),Z637,Z637⟩,⟨Z1623,Z6740,Z1623,Z1623⟩,⟨(R Z2662 u116 116),(R Z7192 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4059 u78 78)⟩,⟨⟨(R Z938 u20 20),(R Z5326 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1823,(R Z6867 u116 116),Z1823,Z1823⟩,⟨(R u121 Z2961 121),(R (R Z7421 u80 80) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),(R (R Z5393 u109 109) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1849,Z6892,Z1849,Z1849⟩,⟨(R Z3069 u127 127),(R Z7464 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4940 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u57 Z1242 57),(R Z5615 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z7009,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3501,Z7652,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R (R Z5079 u20 20) u84 84),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1427,(R (R Z5788 u106 106) u127 127),Z1427,Z1427⟩,⟨(R u112 Z2432 112),Z7129,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3718,Z7798,Z3718,Z3718⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5163 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z6780 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7250,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4591 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R Z5430 u127 127),Z1114,Z1114⟩,⟨(R (R Z1919 u102 102) u109 109),Z6919,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7491,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4989 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1312 u58 58),(R Z5661 u102 102),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2207,Z7046,Z2207,Z2207⟩,⟨Z3563,Z7708,Z3563,Z3563⟩⟩,⟨⟨Z545,(R (R Z5099 u20 20) u84 84),Z545,Z545⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5856 u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z7146,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3795,(R Z7832 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6821,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2858,(R Z7276 u116 116),Z2858,Z2858⟩,Z4235⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5498 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),(R Z6940 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3372,Z7538,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5018 u78 78) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1368,(R Z5701 u127 127),Z1368,Z1368⟩,⟨Z2237,(R Z7070 u80 80),Z2237,Z2237⟩,⟨Z3613,Z7741,Z3613,Z3613⟩⟩,⟨⟨(R u12 Z562 12),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1585,Z6720,Z1585,Z1585⟩,⟨Z2620,Z7166,Z2620,Z2620⟩,Z3854⟩,⟨⟨Z895,(R (R Z5267 u102 102) u127 127),Z895,Z895⟩,⟨Z1805,Z6853,Z1805,Z1805⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7301 u80 80),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4308⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4912 u20 20) u78 78) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1205 u20 20),(R (R Z5541 u102 102) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2030,Z6983,Z2030,Z2030⟩,⟨Z3433,(R Z7595 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5056 u78 78) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z5750 u102 102),Z1389,Z1389⟩,⟨(R u112 Z2274 112),Z7090,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3666,Z7765,Z3666,Z3666⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6744,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2668,(R Z7198 u80 80),Z2668,Z2668⟩,(R Z4068 u78 78)⟩,⟨⟨Z943,Z5350,Z943,Z943⟩,⟨Z1827,(R Z6872 u116 116),Z1827,Z1827⟩,⟨Z3018,(R Z7438 u80 80),Z3018,Z3018⟩,(R Z4428 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28759 ok28759)
