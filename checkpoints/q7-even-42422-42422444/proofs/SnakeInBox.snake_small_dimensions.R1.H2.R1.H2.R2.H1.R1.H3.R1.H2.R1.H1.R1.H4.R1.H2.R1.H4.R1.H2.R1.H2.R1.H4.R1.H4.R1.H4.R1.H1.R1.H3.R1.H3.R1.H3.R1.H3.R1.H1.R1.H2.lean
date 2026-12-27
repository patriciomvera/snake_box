import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s36170 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342703) (lf 7969687076654419230742) (lf 90117)) (node (lf 8412526040113556504708) (lf 1032264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495237412451287052) (lf 9150593983432754987092) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676941) (lf 1103500668712976446) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 98964502642699) (lf 909835981346619424) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 9150539918246993887276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 9150666050922397696102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 7969660047360073564168) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537312403) (lf 126452897923174) (lf 7969885257028256448574) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 1035926878798266420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 1103503963892465676) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 7453340364479616499720) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 8634085118581622439964) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 116556688949320) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 138001460477984) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309887) (lf 8560036924712169029644) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335431) (lf 3383707) (lf 7305739397988488773654) (lf 1335431)) (node (lf 1035927981531652230) (lf 136353804124246) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 981902374967394390) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058031) (lf 1103492972668338246) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253969) (lf 123151745351691) (lf 8191264186018032074788) (lf 253969)) (node (lf 12550840499) (lf 1035922480751755308) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 137997836353544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1117028512710705334) (lf 6493947543058389352456) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256777031044682629126) (lf 123155772080156) (lf 8191327255104513048646) (lf 10256777031044682629126)) (node (lf 1531963) (lf 9150503894947532996662) (lf 1531963) (lf 1531963)) (node (lf 123160269373654) (lf 1103486372243030036) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227927) (lf 8781559980984648679432) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 11543314476) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 1117018059967332424) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 1130507971080994852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342667) (lf 8781559983183671934988) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 1026906483658555403) (lf 891797393312579610) (lf 4630814725)) (node (lf 26941055082509) (lf 128658296356966) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 8855464095949909688410) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856689) (lf 1103509466550960216) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187857) (lf 1117004865827602443) (lf 8781541983078813581350) (lf 1187857)) (node (lf 99517816152213) (lf 1008905279020531764) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691900407449987498056) (lf 1130514566271811592) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056413) (lf 999873890375434248) (lf 2056413) (lf 2056413))) (node (node (lf 14564139159) (lf 8855247889082935050268) (lf 14564139159) (lf 14564139159)) (node (lf 12819325111) (lf 1053942376819408950) (lf 12819325111) (lf 12819325111)) (node (lf 7181475939) (lf 1130500273559961622) (lf 7181475939) (lf 7181475939)) (node (lf 3293473) (lf 7453151215494289850380) (lf 3293473) (lf 3293473))) (node (node (lf 14966841503) (lf 131953475846196) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 9150548943038434689100) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 1130514568285077542) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277145) (lf 7231862348601457147924) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122439) (lf 16107233392) (lf 882796790993436704) (lf 1122439)) (node (lf 7449485359) (lf 9150395803058917769260) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522401300) (lf 8855473106447699329120) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056439) (lf 7453115184498247565320) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 1053962166686400523) (lf 8781623053369664536624) (lf 1812127763)) (node (lf 105015777091751) (lf 954862085505450036) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275482) (lf 137998104789004) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3187075) (lf 6789194527430081380360) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 1116978477548503068) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033746499) (lf 8855464078357723643962) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 1130500273828397082) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375413) (lf 792710503452639244) (lf 3375413) (lf 3375413))) (node (node (lf 12013854883) (lf 123157785346106) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 9150639015030982262860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098570) (lf 1103503966308384816) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506533) (lf 8191237155624174780436) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 155659) (lf 3506547) (lf 972859988789952534) (lf 155659)) (node (lf 56628540137507) (lf 136353133035596) (lf 56628540137507) (lf 56628540137507)) (node (lf 15906480331) (lf 1026937271729553492) (lf 15906480331) (lf 15906480331)) (node (lf 1957999) (lf 1130534361105285182) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 100064618856502) (lf 1044953867785797664) (lf 95118293082253)) (node (lf 132503030849709) (lf 8265123224305089069100) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 1080992561886003306) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 5682272789415183171592) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108525670547) (lf 1117021358502264843) (lf 7453376426261984362564) (lf 117108525670547)) (node (lf 66524279136309) (lf 9150666023434607001652) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832803997) (lf 1130534357749841932) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 7453367386077380771848) (lf 3326221) (lf 3326221))) (node (node (lf 1279039888305635348) (lf 8634103132980131954716) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 1117010363385823304) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 138002265882656) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211591) (lf 8191147079233580695564) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 117656804573195) (lf 7453367393773962166294) (lf 1597603)) (node (lf 15772016813) (lf 136354072559706) (lf 15772016813) (lf 15772016813)) (node (lf 7449862223) (lf 9150593984532266614870) (lf 7449862223) (lf 7449862223)) (node (lf 131957436268718) (lf 1103503967784779846) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 385035) (lf 136348502523976) (lf 7969786164642314584102) (lf 385035)) (node (lf 12282388643) (lf 1080958477025542188) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 1130494775062216712) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543862660726840) (lf 7969687068957837836296) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12282159251) (lf 136349911810076) (lf 12282159251) (lf 12282159251)) (node (lf 12819325107) (lf 954863185017077814) (lf 12819325107) (lf 12819325107)) (node (lf 122610177982622) (lf 1103500665894404116) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162395) (lf 8560289124092278980616) (lf 3162395) (lf 3162395))) (node (node (lf 6375612447) (lf 131952938975276) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 1117019159478976584) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266164902) (lf 1103492970386636836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490125) (lf 8559964871516177481748) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221568645) (lf 11543085067) (lf 8560172040397571784730) (lf 13221568645)) (node (lf 1351106279510409228) (lf 131957099724906) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916739) (lf 1035947769519194202) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 1103512765488545886) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 1053958868151468043) (lf 7231952435987167510576) (lf 2214731785)) (node (lf 1098977826827436180) (lf 7822338320538517733428) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564384981) (lf 1130525561388253192) (lf 14564384981) (lf 14564384981)) (node (lf 137455329968348) (lf 7305649318299359805448) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14564139145) (lf 7527091322972686172188) (lf 14564139145) (lf 14564139145)) (node (lf 12819292319) (lf 1116994970222919738) (lf 12819292319) (lf 12819292319)) (node (lf 15369789635) (lf 1130512368188047382) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 8781316788803793485836) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884652048) (lf 112162400469046) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964745) (lf 981896877409255500) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803303) (lf 1130525563401519142) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440987) (lf 7305658332095684329492) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 1106046) (lf 882802288551657504) (lf 1122313)) (node (lf 1450159) (lf 819749698637578284) (lf 1450159) (lf 1450159)) (node (lf 119311307415701) (lf 9150639026026098540640) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056419) (lf 8781280757807751200776) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 1026943869403299936) (lf 8560172056890246201400) (lf 14161191059)) (node (lf 135802102669479) (lf 8855419039062914973748) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 1130494775330652172) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 7453277314084833198088) (lf 3252619) (lf 3252619))) (node (node (lf 102815008792731) (lf 8412634117704157593628) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 1053944575842664506) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 1130512368456482842) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506485) (lf 909804095509102604) (lf 3506485) (lf 3506485))) (node (node (lf 1351717) (lf 136351925076026) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 1117004866230616140) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 1103512762401538096) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457383) (lf 7969885233938512265236) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 7969732112650693017622) (lf 548883)) (node (lf 10847144912192639614982) (lf 123159530176596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832738501) (lf 9150666041026793046100) (lf 14832738501) (lf 14832738501)) (node (lf 62129856897103) (lf 1130514570298343492) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112710479093893) (lf 1008908577555300363) (lf 7969786163542802956324) (lf 112710479093893)) (node (lf 132503030833297) (lf 8634085127377715462188) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 1130480481410842632) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 6789077433839769534472) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925125) (lf 136348502573176) (lf 8781541999571487998020) (lf 12147925125)) (node (lf 136901614297269) (lf 9150422830154240180278) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332690034775) (lf 134700106776596) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 8781532959386884407304) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230805) (lf 8855473069064303984668) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840311429) (lf 1080983764853276744) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608413863) (lf 134705744511008) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 7305793435686459179020) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 819740903148535836) (lf 7969885235038023893014) (lf 1409359877)) (node (lf 12550791331) (lf 128657893703776) (lf 12550791331) (lf 12550791331)) (node (lf 16175079569) (lf 9150666042126304673878) (lf 16175079569) (lf 16175079569)) (node (lf 62129856913457) (lf 1130534361642156102) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81605370723245044590002182) (lf 954875276826345483) (lf 7969876236634862157862) (lf 81605370723245044590002182)) (node (lf 6863008549520194945170) (lf 819754096684089396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769431) (lf 1130504670667014152) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933528) (lf 747672307484590088) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14429905047) (lf 9150359765465805717532) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078618) (lf 8265123229802647207990) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338081) (lf 1130531059751780372) (lf 6510338081) (lf 6510338081)) (node (lf 3440925) (lf 666609712812425228) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 112162266251316) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 128651317035080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1103509463061299236) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424597) (lf 7969687075554907602964) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 13690830859) (lf 8781559990880253329434) (lf 11074183301)) (node (lf 97318390243469) (lf 16107159664) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 9150666044325327929434) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 5534653800828964536328) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 1008923973335646294) (lf 7969876242132420296752) (lf 11879456909)) (node (lf 34638441930775) (lf 8486421107193269551156) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930389) (lf 1130534357481406472) (lf 136904298930389) (lf 136904298930389)) (node (lf 1040505) (lf 7010510420318724866056) (lf 1040505) (lf 1040505))) (node (node (lf 972878684649324680) (lf 9150404801462079504412) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12752191664) (lf 918836587021303866) (lf 12752191664) (lf 12752191664)) (node (lf 15504007331) (lf 1130525562327777302) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 6125012663782550487052) (lf 3457325) (lf 3457325))) (node (node (lf 1297089471455658000) (lf 125356540198966) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 57729259970569) (lf 9150593979034708475980) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093924) (lf 1130507971886301232) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162463) (lf 7305703368091958116372) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1188989884648439812) (lf 1080958476085461003) (lf 891813885987192864) (lf 1188989884648439812)) (node (lf 1433767) (lf 1026915279751938092) (lf 1433767) (lf 1433767)) (node (lf 9002984002601856041108) (lf 1117015861346893920) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1859763) (lf 6051198663690790535176) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1080987063388209163) (lf 8560181064089500958776) (lf 12013756563)) (node (lf 100617327796375) (lf 8634085131775761973300) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1103486371706159116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 7231952413996934955016) (lf 3383707) (lf 3383707))) (node (node (lf 120409073901723) (lf 8855392004271011168284) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161600707) (lf 1008918473160097864) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 1130534358689366042) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391803) (lf 6789140486433576091660) (lf 3391803) (lf 3391803))) (node (node (lf 125906229436579) (lf 14362001480) (lf 125906229436579) (lf 125906229436579)) (node (lf 128656552321218) (lf 8265123246295321624660) (lf 128656552321218) (lf 128656552321218)) (node (lf 9224444023324234498250) (lf 1130522266074546232) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3391851) (lf 8191264177221939052564) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 7231916392896497319958) (lf 1204357)) (node (lf 127005875364007) (lf 14228111444) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906480269) (lf 8412697199984778100822) (lf 15906480269) (lf 15906480269)) (node (lf 110621361578709332299202606) (lf 1103509465208782916) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 918820095555379332) (lf 112155286896651) (lf 7969876235535350530084) (lf 918820095555379332)) (node (lf 3691421747) (lf 8486529189186280128556) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 1130485978969063432) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 7969669054559328321544) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136348821) (lf 100066027552796) (lf 8560289157077627813956) (lf 117110136348821)) (node (lf 1515701) (lf 1116992771199664182) (lf 1515701) (lf 1515701)) (node (lf 105785658228184424395685918) (lf 1130494775867523092) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195157) (lf 8560181037701221892104) (lf 3195157) (lf 3195157))) (node (node (lf 120956816408724) (lf 9150666010240467468316) (lf 120956816408724) (lf 120956816408724)) (node (lf 1026932878448541828) (lf 1080987063388209224) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941383) (lf 1103478676735262756) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 7969885229540465754124) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 981870489734168604) (lf 8781623039076013375510) (lf 2483134469)) (node (lf 128655344124076) (lf 126459138850916) (lf 128655344124076) (lf 128655344124076)) (node (lf 131956429389968) (lf 8634085152666482901082) (lf 131956429389968) (lf 131956429389968)) (node (lf 16175194345) (lf 1130525565817438282) (lf 16175194345) (lf 16175194345))) (node (node (lf 1302663) (lf 1026932874287022156) (lf 7453376409769309945894) (lf 1302663)) (node (lf 1387139475112869908) (lf 837768495193604148) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526426865737) (lf 1130511267736879112) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056427) (lf 882780298318970888) (lf 2056427) (lf 2056427))) (node (node (lf 12416376981) (lf 7896017197248293535772) (lf 12416376981) (lf 12416376981)) (node (lf 11732412989545260630046) (lf 8855446061760190873654) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305049) (lf 137998775877654) (lf 15101305049) (lf 15101305049)) (node (lf 3178785) (lf 6789068428839538032652) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 123157382692916) (lf 12819095707) (lf 12819095707)) (node (lf 117661100425350) (lf 8265096220299510841420) (lf 117661100425350) (lf 117661100425350)) (node (lf 66527500755017) (lf 1103489671985922086) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359063) (lf 891794094777696276) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 15301927012) (lf 855774093314916384) (lf 73735)) (node (lf 1062946280693858444) (lf 7822230229749414133804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 8634103170363527299168) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 6493884492663606050824) (lf 2056437) (lf 2056437))) (node (node (lf 1450129) (lf 117656804900950) (lf 7969885249331675054128) (lf 1450129)) (node (lf 65424633159703) (lf 8412670159695316156468) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454570708) (lf 1130485979237498892) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 991329) (lf 7969741112153366380552) (lf 991329) (lf 991329))) (node (node (lf 50029859676187) (lf 918820090991411228) (lf 50029859676187) (lf 50029859676187)) (node (lf 1507504) (lf 963872583295090746) (lf 1507504) (lf 1507504)) (node (lf 57731139264581) (lf 134700509429786) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211569) (lf 7969687071156861091852) (lf 3211569) (lf 3211569))) (node (node (lf 1351843) (lf 136351656640566) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 9150611993433217990732) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 1130512369932877872) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375461) (lf 7305766418486741418004) (lf 3375461) (lf 3375461)))) (node (node (node (lf 221195) (lf 963869282075574283) (lf 891820483057057824) (lf 221195)) (node (lf 16040452263) (lf 8412634126500250615852) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 9150666049822886068324) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007269) (lf 7010429355525432049672) (lf 2007269) (lf 2007269))) (node (node (lf 46732801187861) (lf 123153758814219) (lf 8781695115361749106744) (lf 46732801187861)) (node (lf 135801968320663) (lf 8486529193584326639668) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 1130512367516958732) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 8560117987306438590472) (lf 3260681) (lf 3260681))) (node (node (lf 981886983952629915) (lf 9150548916650155622428) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1613893) (lf 963886874261880904) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 134701985955872) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522875) (lf 7305658327697637818380) (lf 3522875) (lf 3522875))) (node (node (lf 810742502000967812) (lf 15435874376) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1679437) (lf 981901275455766612) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 1103489673596534846) (lf 15906726061) (lf 15906726061)) (node (lf 3539307) (lf 8560289130689348747284) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 8559982887014198624278) (lf 155653)) (node (lf 1026919682631049348) (lf 116561923440716) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 182524098150412) (lf 1008922873220038740) (lf 182524098150412) (lf 182524098150412)) (node (lf 15906676909) (lf 1130522266477199422) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 954863185621057590) (lf 972886377069330464) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 954857687458938924) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511405016791359471638) (lf 1080990362862747750) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 8191020976244990836744) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147925139) (lf 1080992560946429963) (lf 8191246185913173721150) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 8855491096656953032756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 1130525561656688652) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 7969849198544423469064) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 8855446047466539712540) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 981902372551442504) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 134703328296992) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 7010555458514021908492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3178881) (lf 7969822184643240591382) (lf 1597575)) (node (lf 8486322024707295297670) (lf 14362329174) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 8412724221582542372950) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 1130514570432561222) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385041) (lf 125353386082376) (lf 8560262117887677497380) (lf 385041)) (node (lf 12148170915) (lf 9150638997438796218412) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 1103472077786349576) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 6789095448238279049224) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044238822162438) (lf 125354795368476) (lf 8560262136579375169606) (lf 10256777044238822162438)) (node (lf 172627486793778) (lf 918834387998048310) (lf 172627486793778) (lf 172627486793778)) (node (lf 1008928926708973726) (lf 1130507970007253012) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277079) (lf 8191327221019652587528) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 116559775957036) (lf 2214846491) (lf 2214846491)) (node (lf 47833655337027) (lf 125352782102600) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394278) (lf 1103489671851704356) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375437) (lf 8781695091172493295628) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 1035913685262712860) (lf 972862187813208090) (lf 9463472261)) (node (lf 164929965760548) (lf 131956831289446) (lf 164929965760548) (lf 164929965760548)) (node (lf 6107619411) (lf 1026940570264436826) (lf 6107619411) (lf 6107619411)) (node (lf 16175177905) (lf 1103512765085892696) (lf 16175177905) (lf 16175177905))) (node (node (lf 1140957193) (lf 963886877550231636) (lf 8560199068592405823526) (lf 1140957193)) (node (lf 101716973625493) (lf 1026919677798449204) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900407449987481672) (lf 1103500665089097736) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2007277) (lf 1044909887320227848) (lf 2007277) (lf 2007277))) (node (node (lf 12416360585) (lf 9150395794262824747036) (lf 12416360585) (lf 12416360585)) (node (lf 12819325103) (lf 9150666024534118629430) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 1130507970141470742) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 7969660049559096819724) (lf 3162407) (lf 3162407))) (node (node (lf 999903581552459926) (lf 136351522422836) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259987013) (lf 963882478899740748) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 1103500667102363686) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3342681) (lf 7453223277486374420500) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1237127) (lf 16107044875) (lf 891803990382395424) (lf 1237127)) (node (lf 4228243495) (lf 810742499382820908) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 9150621011627589025888) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023651) (lf 7969624018563054534664) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 1117012563415990362) (lf 7305793459875714990136) (lf 10134659219)) (node (lf 105015777091735) (lf 9150548929844295155764) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 1103472078054785036) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 7010555456314998652936) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 85770363273244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 1026922978078392378) (lf 5570617411) (lf 5570617411)) (node (lf 1603338648727093284) (lf 1130504671874973722) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391797) (lf 828739301008474124) (lf 3391797) (lf 3391797))) (node (node (lf 15235080355) (lf 126456320278586) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 1053954471447314508) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407546245347) (lf 1130525564072607792) (lf 131407546245347) (lf 131407546245347)) (node (lf 3539301) (lf 8560172037099036901396) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3539315) (lf 1044917583901622294) (lf 286731)) (node (lf 56628540203047) (lf 13691240524) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980237) (lf 1035944470984310868) (lf 13758980237) (lf 13758980237)) (node (lf 62129856929895) (lf 1103490773510832196) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479126669) (lf 102259413696523) (lf 1071975465952673824) (lf 112710479126669)) (node (lf 16174686383) (lf 9150566939844758159404) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 1117021358905032810) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 675614713043927048) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537312389) (lf 1117024658043895920) (lf 7969885260326791331908) (lf 10537312389)) (node (lf 171527639580724) (lf 1080962875072053300) (lf 171527639580724) (lf 171527639580724)) (node (lf 14832738461) (lf 1103464382010146836) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 7969876220142187741192) (lf 3162383) (lf 3162383))) (node (node (lf 1279038238836817932) (lf 8855464061865049227292) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182403) (lf 117656200593480) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777063) (lf 134704670638112) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 8781478918390379118604) (lf 3227975) (lf 3227975)))) (node (node (node (lf 873787397950718084) (lf 123154362793995) (lf 7969876227838769135638) (lf 873787397950718084)) (node (lf 12550774947) (lf 14630764634) (lf 12550774947) (lf 12550774947)) (node (lf 16175079629) (lf 1008923972731666518) (lf 16175079629) (lf 16175079629)) (node (lf 131957436235950) (lf 1130525565549002822) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 385055) (lf 9060728904) (lf 7231952430489609371686) (lf 385055)) (node (lf 12282388627) (lf 1116987274044571692) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 1103478674856214536) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775456473) (lf 8559982879317617229832) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429642899) (lf 10470015004) (lf 14429642899) (lf 14429642899)) (node (lf 105015911276699) (lf 8265105215404137693238) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 1103503964429336596) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 8781695088973470040072) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 136350985551916) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 126452293746760) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 1103500666968145956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539277) (lf 6789095454835348815892) (lf 3539277) (lf 3539277)))) (node (node (node (lf 10000375941) (lf 12080021515) (lf 7453376403172240179226) (lf 10000375941)) (node (lf 11879686309) (lf 136355146301546) (lf 11879686309) (lf 11879686309)) (node (lf 14295916691) (lf 8855491117547673960538) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 1130534363252768862) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 1117009264881107028) (lf 7305739412282139934768) (lf 3288473609)) (node (lf 1098979476296204436) (lf 7896125296833490157620) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136904298930391) (lf 1103509461182251016) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523735135) (lf 7453223270889304653832) (lf 8523735135) (lf 8523735135))) (node (node (lf 101165137297544) (lf 8043600157037493141532) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015911309471) (lf 102263037689914) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789603) (lf 1130514567211335702) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 7231799293808627335180) (lf 3326247) (lf 3326247))) (node (node (lf 1297089471455674396) (lf 116560447045686) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 57729259986953) (lf 8412724216084984234060) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 1103509463195516966) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473755) (lf 8560036929110215540756) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1188959098322862084) (lf 1032203) (lf 891809487940616224) (lf 1188959098322862084)) (node (lf 11879702695) (lf 9150422824656682041388) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 1053965466563592288) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056403) (lf 5534689829625983565832) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 1026943867054456843) (lf 8781532985775163473976) (lf 10403111059)) (node (lf 135802102669463) (lf 9150566944242804670516) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 1103478675124649996) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 7969786148149640167432) (lf 3260675) (lf 3260675))) (node (node (lf 120407194837147) (lf 9150503880653881835548) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 9150666026733141884986) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 1130514567479771162) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522869) (lf 972854491231813644) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 12483280954) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 8265105231896812109908) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943843) (lf 1130534360165761072) (lf 16040943843) (lf 16040943843)) (node (lf 3309929) (lf 8191246162823429537812) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 7231871356900223533078) (lf 548899)) (node (lf 10847144912193109417990) (lf 125358553464916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15906480325) (lf 1080980467258097748) (lf 15906480325) (lf 15906480325)) (node (lf 69826438324327) (lf 1103500669115629636) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552835717) (lf 1026922976333217803) (lf 7231952429390097743908) (lf 112711552835717)) (node (lf 16174686353) (lf 8855446056262632734764) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068487) (lf 1103463281693196296) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 7231799291609604079624) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 136347898544139) (lf 8560199085085080240196) (lf 14295408773)) (node (lf 1515703) (lf 918834384642572342) (lf 1515703) (lf 1515703)) (node (lf 69825498701915) (lf 137998641659924) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 7453376393276635529224) (lf 3293455) (lf 3293455))) (node (node (lf 121506572230797) (lf 1035913684658733084) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182341) (lf 1117012562409111624) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 134706147213344) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408201) (lf 8191237151226128269324) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483101701) (lf 85766739034123) (lf 8191246163922941165590) (lf 2483101701)) (node (lf 15772115107) (lf 131956428636256) (lf 15772115107) (lf 15772115107)) (node (lf 16107962572) (lf 1080981566769725526) (lf 16107962572) (lf 16107962572)) (node (lf 7584210993) (lf 1103500669518282826) (lf 7584210993) (lf 7584210993))) (node (node (lf 1187975) (lf 963882476215304203) (lf 8191237165519779430438) (lf 1187975)) (node (lf 1482805) (lf 8264979113515059462196) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 1103486371437723656) (lf 66526426882121) (lf 66526426882121)) (node (lf 1121531563521933496) (lf 792708304429383688) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 118209782145171) (lf 774704906270769180) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 8634058111277509328950) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 1103512760522489876) (lf 6510288929) (lf 6510288929)) (node (lf 3473693) (lf 6051198665889813790732) (lf 3473693) (lf 3473693))) (node (node (lf 6375596055) (lf 116560312827956) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 1117024657037197384) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 1130534359360454692) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473749) (lf 8191048004439824875540) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221666949) (lf 14228185172) (lf 8560262112390119358490) (lf 13221666949)) (node (lf 130304007577765) (lf 16644030584) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569923) (lf 1080983765792981082) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 5682227753418909384712) (lf 679987) (lf 679987))) (node (node (lf 1187981) (lf 1008923970718318603) (lf 8191237171017337569328) (lf 1187981)) (node (lf 31339772698647) (lf 9150503893848021368884) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272277) (lf 1103463281961631756) (lf 15101272277) (lf 15101272277)) (node (lf 1040497) (lf 7231871349203642138632) (lf 1040497) (lf 1040497))) (node (node (lf 118759605059720) (lf 819740902544556060) (lf 118759605059720) (lf 118759605059720)) (node (lf 1556664) (lf 8855392020763685584954) (lf 1556664) (lf 1556664)) (node (lf 15772442819) (lf 1103509462121775126) (lf 15772442819) (lf 15772442819)) (node (lf 3506477) (lf 6789095450437302304780) (lf 3506477) (lf 3506477))) (node (node (lf 1335331) (lf 126456051843126) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 1008918475173527628) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355549880550) (lf 1103489672657010736) (lf 136355549880550) (lf 136355549880550)) (node (lf 3277151) (lf 8560081965106489327636) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1188989885118226438) (lf 94566456066059) (lf 1071957873766367264) (lf 1188989885118226438)) (node (lf 1564847) (lf 1116987273641525292) (lf 1564847) (lf 1564847)) (node (lf 9003002017000365523092) (lf 1035953267077333092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1728691) (lf 6124985639985762959368) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1117015861950873696) (lf 8781541992974418231352) (lf 14161240211)) (node (lf 105015642742935) (lf 8855446060660679245876) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 1130507969470382092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 7305739390291907379208) (lf 3178761) (lf 3178761))) (node (node (lf 120409073868947) (lf 9150539909450900865052) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 1035940071326974024) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229092) (lf 134701180551200) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 7231862344203410636812) (lf 3440955) (lf 3440955))) (node (node (lf 125906229502117) (lf 14630469704) (lf 125906229502117) (lf 125906229502117)) (node (lf 128657491853515) (lf 8634058127770183745620) (lf 128657491853515) (lf 128657491853515)) (node (lf 16175177963) (lf 1130525564609478712) (lf 16175177963) (lf 16175177963)) (node (lf 3441003) (lf 8560199058696801173524) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 7305703369191469744150) (lf 1335429)) (node (lf 819750800901554310) (lf 123159664394326) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 8634058128869695373398) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361574202983892762670) (lf 1130531062973005892) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 918828891648401540) (lf 116557292929096) (lf 8191237164420267802660) (lf 918828891648401540)) (node (lf 3959857203) (lf 9150611975841031946284) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 1103466580228128776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 8191029983444245594120) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957683957892) (lf 10469572636) (lf 7969903275824812474438) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 100064014434358) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 1103478675661520916) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227925) (lf 8781541966586139164680) (lf 3227925) (lf 3227925))) (node (node (lf 120956816408716) (lf 1080949680932519964) (lf 120956816408716) (lf 120956816408716)) (node (lf 1026937276495052932) (lf 1117015860944044104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941351) (lf 1130500274499485732) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 8560181039900245147660) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 1008892087498440732) (lf 738675003700281370) (lf 4630618117)) (node (lf 128655344107682) (lf 131956697071716) (lf 128655344107682) (lf 128655344107682)) (node (lf 16107962512) (lf 8855446081551400173658) (lf 16107962512) (lf 16107962512)) (node (lf 132507192074417) (lf 1103509465611436106) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433735) (lf 1026932871938015243) (lf 7969885243834116915238) (lf 1433735)) (node (lf 1387137825643986964) (lf 918833285130944564) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769417) (lf 1103490769484300296) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056411) (lf 891787497707929608) (lf 2056411) (lf 2056411))) (node (node (lf 14563860629) (lf 8264952078723155656732) (lf 14563860629) (lf 14563860629)) (node (lf 11732696719070832541726) (lf 9150593966940080570422) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 123709958095064) (lf 1103472078725873686) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211553) (lf 7010429357724455305228) (lf 3211553) (lf 3211553))) (node (node (lf 14966579355) (lf 125356405981236) (lf 14966579355) (lf 14966579355)) (node (lf 126457193447558) (lf 9150539935839179931724) (lf 126457193447558) (lf 126457193447558)) (node (lf 66528037642341) (lf 1130511269750145062) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424599) (lf 972858889278324756) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 15301640203) (lf 891802890870751264) (lf 188423)) (node (lf 1433647) (lf 8264952087519248678956) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 8855464099248444571744) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007267) (lf 6789032397843495747592) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 1008926172358901850) (lf 8191246178216592326704) (lf 1204243)) (node (lf 105015777091763) (lf 8634031088580233429044) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 1103466580496564236) (lf 1794139) (lf 1794139)) (node (lf 925793) (lf 8191102041038283653128) (lf 925793) (lf 925793))) (node (node (lf 50029725442067) (lf 981870486714122268) (lf 50029725442067) (lf 50029725442067)) (node (lf 1597507) (lf 8855446063959214129210) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 137999044313114) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 8559982881516640485388) (lf 3244337) (lf 3244337))) (node (node (lf 12013838499) (lf 12214845494) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 1026932873683042380) (lf 50032947060803) (lf 50032947060803)) (node (lf 199018987479138) (lf 1103492971191943216) (lf 199018987479138) (lf 199018987479138)) (node (lf 3391845) (lf 7305793440084505690132) (lf 3391845) (lf 3391845)))) (node (node (node (lf 614411) (lf 1026919677798285323) (lf 972885277557686304) (lf 614411)) (node (lf 16040583343) (lf 8486421102795223040044) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 1080989263351119972) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007253) (lf 7231790284410349322248) (lf 2007253) (lf 2007253))) (node (node (lf 10182836931262867980292) (lf 1053967664244621323) (lf 7305793463174249873470) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 9150611980239078457396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 1103492968776024076) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 8781478916191355863048) (lf 3293449) (lf 3293449))) (node (node (lf 981886983818403986) (lf 9150566931048665137180) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 42336097181763) (lf 1008922871206674504) (lf 42336097181763) (lf 42336097181763)) (node (lf 1892455) (lf 138000520839200) (lf 1892455) (lf 1892455)) (node (lf 3162431) (lf 7453232280287582666764) (lf 3162431) (lf 3162431))) (node (node (lf 1026919682631049378) (lf 15704342600) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 42336231399437) (lf 8412724220483030745172) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 1130511271360757822) (lf 16175177957) (lf 16175177957)) (node (lf 3162479) (lf 8781695095570539806740) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 882787994900365334) (lf 286725)) (node (lf 1368103) (lf 125358016593996) (lf 1368103) (lf 1368103)) (node (lf 13758980293) (lf 8855464092651374805076) (lf 13758980293) (lf 13758980293)) (node (lf 15906480301) (lf 1130525565012131902) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 1008906381149601846) (lf 999907975236206624) (lf 81000834017446539126980612)) (node (lf 1369155862660497424) (lf 8412679162496524402732) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 119311441748167) (lf 1117019159881777254) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 8559955857719852957704) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 1117021358502264839) (lf 8560262132181328658494) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 9150639001836842729524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1103509461450686476) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 8191210127429340741640) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 9150593952646429409308) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 1008923970718318664) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 134703462531104) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 7231916387398939181068) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 112159246352395) (lf 8781478923887937257494) (lf 1335443)) (node (lf 11745468579) (lf 123159932829786) (lf 11745468579) (lf 11745468579)) (node (lf 6375989319) (lf 8634085150467459645526) (lf 6375989319) (lf 6375989319)) (node (lf 131957436268774) (lf 1103500669249847366) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 647185) (lf 128649974579211) (lf 7231916401692590342182) (lf 647185)) (node (lf 12148170899) (lf 1053936879261270060) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 1130493675550572552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147481) (lf 7305604282303086018568) (lf 8121147481) (lf 8121147481))) (node (node (lf 10256777044239291965446) (lf 126454307012636) (lf 8781650087062056714310) (lf 10256777044239291965446)) (node (lf 1414164371814629402) (lf 8265096208204882935862) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269373598) (lf 1103489670777962516) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293463) (lf 8560262102494514708488) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 123156845821996) (lf 2214846487) (lf 2214846487)) (node (lf 56629748359235) (lf 1053968763756265544) (lf 56629748359235) (lf 56629748359235)) (node (lf 8781695141208057757862) (lf 1103490771363348516) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440973) (lf 7231799298206673846292) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000343173) (lf 1116978478555529244) (lf 1044919782924877850) (lf 10000343173)) (node (lf 164929965760524) (lf 136354877866086) (lf 164929965760524) (lf 164929965760524)) (node (lf 14430150867) (lf 8634112174264247173210) (lf 14430150867) (lf 14430150867)) (node (lf 16175145137) (lf 1130534362850115672) (lf 16175145137) (lf 16175145137))) (node (node (lf 2214731789) (lf 963886874261880843) (lf 8560262118987189125158) (lf 2214731789)) (node (lf 1098979476296319140) (lf 1116991671688036404) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709622509781) (lf 1130522262853320712) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007261) (lf 6493992579054663139336) (lf 2007261) (lf 2007261))) (node (node (lf 14563844233) (lf 810733703289798684) (lf 14563844233) (lf 14563844233)) (node (lf 12819325087) (lf 1080963974583681078) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 1103489670912180246) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 8191020978444014092300) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777233) (lf 12080627764) (lf 53328528777233) (lf 53328528777233)) (node (lf 40136939708425) (lf 8265123241897275113548) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404901) (lf 1130522264866586662) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359067) (lf 8191093040436098662420) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 16644104312) (lf 972868784883023904) (lf 1368199)) (node (lf 7449468967) (lf 8264961094718503436332) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 1035951068054077536) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 8190984947447971807240) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 119855828156506) (lf 7969876246530466807864) (lf 10403094675)) (node (lf 135802505339063) (lf 963869284760207412) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287405265141786) (lf 1130493675819008012) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3219847) (lf 7231916385199915925512) (lf 3219847) (lf 3219847))) (node (node (lf 85232590831888008332066826) (lf 7896125283639350624284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 8855473085556978401338) (lf 6644359235) (lf 6644359235)) (node (lf 128108474425509) (lf 1130507970409906202) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424565) (lf 882782497342226444) (lf 3424565) (lf 3424565))) (node (node (lf 1466531) (lf 128655343566906) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 9150666036628746534988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 1103509463866605616) (lf 16040960235) (lf 16040960235)) (node (lf 3408231) (lf 8781532965983954173972) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 7231862349700968775702) (lf 548875)) (node (lf 10846928735012479320070) (lf 117661971955796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713566560397) (lf 9150639019429028773972) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 1130512371275055172) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552868493) (lf 954865381221548043) (lf 7231871364596804927524) (lf 112711552868493)) (node (lf 11879686289) (lf 981879285223211052) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 1117024657439916144) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 6051207670890045292552) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147990677) (lf 131950456062064) (lf 8191246189211708604484) (lf 12147990677)) (node (lf 12416639157) (lf 1116991672091082804) (lf 12416639157) (lf 12416639157)) (node (lf 8265136760400524181660) (lf 1130485979774369812) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211535) (lf 8191237149027105013768) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305586188) (lf 9150611967044938924060) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377247941) (lf 1008926169741606984) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805324288199) (lf 134705073340448) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260743) (lf 7969849200743446724620) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 9060728843) (lf 8191237156723686408214) (lf 1089541)) (node (lf 15772000419) (lf 125359358771296) (lf 15772000419) (lf 15772000419)) (node (lf 15101173905) (lf 1026938371241181270) (lf 15101173905) (lf 15101173905)) (node (lf 131407344877742) (lf 1103509465343000646) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 647199) (lf 8456306699) (lf 7305739406784581795878) (lf 647199)) (node (lf 12550824099) (lf 8264961099116549947444) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 1130500272620437512) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775325369) (lf 8781343808202534502408) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282224791) (lf 8412490002516081475612) (lf 12282224791) (lf 12282224791)) (node (lf 12819325083) (lf 9150548930943806783542) (lf 12819325083) (lf 12819325083)) (node (lf 6510338137) (lf 1130525562193559572) (lf 6510338137) (lf 6510338137)) (node (lf 3244315) (lf 5534689831825006821388) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 11543756844) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 1080992560946430024) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1103503965503078436) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 7231817312605183361044) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 12214919222) (lf 7969885237237047148570) (lf 11074117765)) (node (lf 11879686285) (lf 15704506474) (lf 11879686285) (lf 11879686285)) (node (lf 14698602707) (lf 9150639022727563657306) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 1103512766159634536) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 116556688949259) (lf 7969849220534656024624) (lf 3288604689)) (node (lf 1499191) (lf 8265060178308352278580) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1130531058946473992) (lf 15101272279) (lf 15101272279)) (node (lf 8523604031) (lf 6494001586253917896712) (lf 8523604031) (lf 8523604031))) (node (node (lf 118757323341960) (lf 8486322014807327686684) (lf 118757323341960) (lf 118757323341960)) (node (lf 860289795624386718) (lf 7822338323837052616762) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772475619) (lf 1103500666028621846) (lf 15772475619) (lf 15772475619)) (node (lf 3375405) (lf 7305586270103599759372) (lf 3375405) (lf 3375405))) (node (node (lf 10625756950164884652048) (lf 117659958689846) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745221) (lf 8634085144969901506636) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117024664621465828) (lf 1130531060959739942) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490139) (lf 8781397857995132813332) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 918828887084204043) (lf 972874282441244704) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 837764097147093036) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406084) (lf 9150666047623862812768) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056371) (lf 5682263782215928414216) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 1035951068658057312) (lf 7969885253729721565240) (lf 12013723795)) (node (lf 105015642841255) (lf 981883683269722164) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 1130500272888872972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 8560081958509419560968) (lf 3285391) (lf 3285391))) (node (node (lf 120407060603027) (lf 918820094346887196) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 1080966173606936634) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 1130522264061280282) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277113) (lf 999876089398689804) (lf 3277113) (lf 3277113))) (node (node (lf 99517413499043) (lf 13690830920) (lf 99517413499043) (lf 99517413499043)) (node (lf 129207314768067) (lf 9150548947436481200212) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943819) (lf 1103490772705525816) (lf 16040943819) (lf 16040943819)) (node (lf 3342697) (lf 8560181044298291658772) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 7305658333195195957270) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 131955623329876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931085) (lf 1117009264277127252) (lf 13758931085) (lf 13758931085)) (node (lf 69826438324303) (lf 1103503967650562116) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552966797) (lf 102263037575179) (lf 7453340379872779288612) (lf 112711552966797)) (node (lf 1080961229026328720) (lf 9150593961442522431532) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976533143) (lf 1130484879457419272) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 7305586267904576503816) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295670933) (lf 94568469331996) (lf 8191327254005001420868) (lf 14295670933)) (node (lf 16711622839) (lf 954863182198407222) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 1103472078591655956) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 7969885227341442498568) (lf 3326223) (lf 3326223))) (node (node (lf 121506572181645) (lf 9150638988642703196188) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276964839618) (lf 119855223881800) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407143526567) (lf 138004682096672) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457353) (lf 8560172032700990390284) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630585349) (lf 963856091224653852) (lf 8560181045397803286550) (lf 4630585349)) (node (lf 102266259734690) (lf 136354475212896) (lf 102266259734690) (lf 102266259734690)) (node (lf 15034056848) (lf 1117010363788755030) (lf 15034056848) (lf 15034056848)) (node (lf 7584161841) (lf 1130522267282505802) (lf 7584161841) (lf 7584161841))) (node (node (lf 1302673) (lf 981896874993221643) (lf 8560172046994641551398) (lf 1302673)) (node (lf 29140480991253) (lf 8855274923874838855732) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332425) (lf 1130507969201946632) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121531563521802424) (lf 828737101985218568) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118209782210711) (lf 7527082315773431414812) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576148527) (lf 981884782781349942) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321437) (lf 1130488178931875862) (lf 15101321437) (lf 15101321437)) (node (lf 3490077) (lf 6124985642184786214924) (lf 3490077) (lf 3490077))) (node (node (lf 6375858207) (lf 117659824472116) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 131949851967560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 1130500274633703462) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490133) (lf 828743699054985236) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 14362402902) (lf 747687700647411744) (lf 13221798021)) (node (lf 130304007577741) (lf 810742495758942252) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 1117012562812010586) (lf 14698569875) (lf 14698569875)) (node (lf 1666396739890462770) (lf 630578716770140168) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456905) (lf 1035945571099918422) (lf 8560172052492199690288) (lf 11879456905)) (node (lf 30239992635415) (lf 918833288486420532) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885013) (lf 1130484879725854732) (lf 16711885013) (lf 16711885013)) (node (lf 1040481) (lf 7305658325498614562824) (lf 1040481) (lf 1040481))) (node (node (lf 118759605043336) (lf 8633913981795782049820) (lf 118759605043336) (lf 118759605043336)) (node (lf 1556656) (lf 954865384040333370) (lf 1556656) (lf 1556656)) (node (lf 15772442787) (lf 1103512760656707606) (lf 15772442787) (lf 15772442787)) (node (lf 3522861) (lf 7231817308207136849932) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 128655075131446) (lf 2617548835) (lf 2617548835)) (node (lf 12101532535098123534404) (lf 8486529206778466173004) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136355549880548) (lf 1130511270421233712) (lf 136355549880548) (lf 136355549880548)) (node (lf 3318163) (lf 7969822183543728963604) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79174032212100) (lf 98960878764043) (lf 891817184522125344) (lf 79174032212100)) (node (lf 1958063) (lf 94566456295468) (lf 1958063) (lf 1958063)) (node (lf 9003002018649834291348) (lf 9150639028225121796196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9224480056518695862450) (lf 6493920521460625080328) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 1117015860944044043) (lf 8560262128882793775160) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 9150593965840568942644) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029609626) (lf 1103489670241091596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 7969822176946659196936) (lf 3211529) (lf 3211529))) (node (node (lf 837756402579759250) (lf 954848891365916700) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14161633475) (lf 1117004865827602504) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 137999715434528) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473723) (lf 7453223273088327909388) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565637) (lf 15033172040) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173263995074) (lf 8855419056655101018196) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15906726117) (lf 1103509464403476536) (lf 15906726117) (lf 15906726117)) (node (lf 3457387) (lf 8191327227616722354196) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 7969786155846221561878) (lf 1597573)) (node (lf 1035923583015338118) (lf 126458199326806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 8855419057754612645974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090855) (lf 1103512763743715396) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 918828892453732493) (lf 117656804573256) (lf 8560172045895129923620) (lf 918828892453732493)) (node (lf 3959873587) (lf 1026915281496997932) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 1130488177992351752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 8559964864919107715080) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 116558702215196) (lf 8191264204709729747014) (lf 1237015)) (node (lf 16711622837) (lf 8265060179407863906358) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 1103483073708097556) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 7969903241739952013320) (lf 3162391) (lf 3162391))) (node (node (lf 990878240020267148) (lf 1116978477951549468) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 123153758814280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 1103483074781839396) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 8781541968785162420236) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 1008892084880637963) (lf 828746997589868570) (lf 2483200005)) (node (lf 128655344124066) (lf 136354743648356) (lf 128655344124066) (lf 128655344124066)) (node (lf 1728595) (lf 9150593986731289870426) (lf 1728595) (lf 1728595)) (node (lf 16175194289) (lf 1130534361910591562) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433759) (lf 1053954470104891403) (lf 8191246172719034187814) (lf 1433759)) (node (lf 1387139475112755220) (lf 954862082686779444) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12691792317210438565960) (lf 1130512367248523272) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056379) (lf 909801896485847048) (lf 2056379) (lf 2056379))) (node (node (lf 12416376969) (lf 8412526031313100505116) (lf 12416376969) (lf 12416376969)) (node (lf 11732696719070832476190) (lf 1008906380545622070) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1859683) (lf 1130494776001740822) (lf 1859683) (lf 1859683)) (node (lf 3244321) (lf 7231790286609372577804) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 126455917625396) (lf 12819095703) (lf 12819095703)) (node (lf 126458200121478) (lf 954875279644983372) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129454227529) (lf 1103490771497566246) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473751) (lf 999880487445200916) (lf 3473751) (lf 3473751)))) (node (node (node (lf 319495) (lf 15436144742) (lf 909817289648668704) (lf 319495)) (node (lf 3288719399) (lf 8412526040109193527340) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522515988) (lf 9150612004428334268512) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007251) (lf 7231754255613330292744) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 1008926169741606923) (lf 8781541988576371720240) (lf 1543675923)) (node (lf 101717107957927) (lf 8855392017465150701620) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 1130488178260787212) (lf 52232909840411) (lf 52232909840411)) (node (lf 1729451534196801632) (lf 8560036922513145774088) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 50031738724379) (lf 1035913683047874588) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 9150593969139103825978) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 1130493676758532122) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260721) (lf 738667307118886924) (lf 3260721) (lf 3260721))) (node (node (lf 15235063971) (lf 12482838586) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1035940072937799756) (lf 58829979623499) (lf 58829979623499)) (node (lf 199018987479114) (lf 1130514568956166192) (lf 199018987479114) (lf 199018987479114)) (node (lf 3424613) (lf 7453367392674450538516) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1155085) (lf 1116991672695062580) (lf 999906875724562464) (lf 1155085)) (node (lf 1450033) (lf 918828890439909420) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1117018060370149476) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007221) (lf 7305577260705321746440) (lf 2007221) (lf 2007221))) (node (node (lf 10182981046450943836164) (lf 1080989262411497483) (lf 7969876249829001691198) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 1026919679543509044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853197) (lf 1130514566540247052) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 7231979435594699227144) (lf 3326217) (lf 3326217))) (node (node (lf 981886983952621714) (lf 981870489130188828) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 46734143692867) (lf 1026937269984591944) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616135) (lf 134702522892320) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244351) (lf 7969741114352389636108) (lf 3244351) (lf 3244351))) (node (node (lf 1026915284114751620) (lf 16107044936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 182524098199620) (lf 8634085149367948017748) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175177933) (lf 1130512370872401982) (lf 16175177933) (lf 16175177933)) (node (lf 3285391) (lf 7231817313704694988822) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3424627) (lf 891795194289324054) (lf 548869)) (node (lf 30239724199971) (lf 131955086458956) (lf 30239724199971) (lf 30239724199971)) (node (lf 14832738507) (lf 9150611997831264501844) (lf 14832738507) (lf 14832738507)) (node (lf 8855504637150434525356) (lf 1103509464806129726) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81000834017453136398098442) (lf 1008906378532012043) (lf 1044943972181000224) (lf 81000834017453136398098442)) (node (lf 11879702701) (lf 9150548925446248644652) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881991) (lf 9150666053121420951658) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147447) (lf 8781316786604770230280) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 1117021359509012586) (lf 8781623061066245931070) (lf 99516339626131)) (node (lf 1515577) (lf 1053941277307781172) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 1103512759985618956) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 7305793433487435923464) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 1008892086894460956) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 1080981565829988424) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214755541699262988326) (lf 138001997414432) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162439) (lf 7969786150348663422988) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 116557292929035) (lf 7305793441184017317910) (lf 1597587)) (node (lf 12550791341) (lf 131956025983066) (lf 12550791341) (lf 12550791341)) (node (lf 7449731143) (lf 8855446079352376918102) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913796782) (lf 1130522267014070342) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 253963) (lf 131948912115723) (lf 7305703377987562766374) (lf 253963)) (node (lf 12550856883) (lf 9150666019036560490540) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 1103473177297993736) (lf 1777753) (lf 1777753)) (node (lf 8121032761) (lf 7453178234893030866952) (lf 8121032761) (lf 8121032761))) (node (node (lf 84023517546408279781031942) (lf 131951865233436) (lf 8781695123058330501190) (lf 84023517546408279781031942)) (node (lf 172627285393434) (lf 9150539923744552026166) (lf 172627285393434) (lf 172627285393434)) (node (lf 123160269340830) (lf 1103490770289606676) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326231) (lf 8781623031379431981064) (lf 3326231) (lf 3326231))) (node (node (lf 4228128799) (lf 126455380754476) (lf 4228128799) (lf 4228128799)) (node (lf 47834058006599) (lf 1080990361923141704) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076843046387410583718) (lf 1130512369127571492) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457357) (lf 7305586274501646270484) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 85770362912779) (lf 6789140494130157486106) (lf 11074084997)) (node (lf 164929764360204) (lf 15436071014) (lf 164929764360204) (lf 164929764360204)) (node (lf 14698586323) (lf 8855473103149164445786) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919587504) (lf 1103509466953613406) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473613) (lf 1026937272333533268) (lf 8781623047872106397734) (lf 3288473613)) (node (lf 1098979476296319124) (lf 98964502806580) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136903762043093) (lf 1103503963624030216) (lf 136903762043093) (lf 136903762043093)) (node (lf 1941725) (lf 7231862342004387381256) (lf 1941725) (lf 1941725))) (node (node (lf 14564139157) (lf 819740898920677404) (lf 14564139157) (lf 14564139157)) (node (lf 12819292335) (lf 1116992771602710582) (lf 12819292335) (lf 12819292335)) (node (lf 15772459235) (lf 1103490770423824406) (lf 15772459235) (lf 15772459235)) (node (lf 3260711) (lf 8559955859918876213260) (lf 3260711) (lf 3260711))) (node (node (lf 1297054836638056464) (lf 12214403126) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 57730333745223) (lf 9150566957436944203852) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835916005) (lf 1103503965637296166) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391835) (lf 7231871355800711905300) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 16643981323) (lf 1044926379994693664) (lf 1630343)) (node (lf 7449600047) (lf 9150404810258172526636) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237829) (lf 8855491120846208843872) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023603) (lf 8559919828922833928200) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 119855223881739) (lf 8191237175415384080440) (lf 12013707411)) (node (lf 101717107859607) (lf 8265123228703135580212) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 1103473177566429196) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 7305703361494888349704) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 8265060165114212745244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 1035930177333149754) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 1103489671180615706) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473717) (lf 891789696731185164) (lf 3473717) (lf 3473717))) (node (node (lf 1859747) (lf 131953878499386) (lf 1859747) (lf 1859747)) (node (lf 120410282221763) (lf 1080976069211586636) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726091) (lf 1130531061630828592) (lf 15906726091) (lf 15906726091)) (node (lf 3424615) (lf 7453376399873705295892) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 7305649325995941199894) (lf 286739)) (node (lf 10847144907794593103878) (lf 119860995244116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871693) (lf 1053958869493825620) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574823) (lf 1103492972534120516) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293049477) (lf 963872580610506763) (lf 7969741127546529169444) (lf 95118293049477)) (node (lf 16174686381) (lf 8412724198492798189612) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631495) (lf 1103458883646619656) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 6493929528659879837704) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295474325) (lf 131949851967499) (lf 8560181070686570725444) (lf 14295474325)) (node (lf 12416639157) (lf 8633913996089433210934) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 1130488178797658132) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 8560172030501967134728) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 1026906485403975708) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 1053962166686400584) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805324288167) (lf 138003608223776) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293511) (lf 8191210129628363997196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 10470088732) (lf 8560172038198548529174) (lf 872488965)) (node (lf 15772115117) (lf 126458870415456) (lf 15772115117) (lf 15772115117)) (node (lf 16174915729) (lf 9150639020528540401750) (lf 16174915729) (lf 16174915729)) (node (lf 1974385) (lf 1103512763877933126) (lf 1974385) (lf 1974385))) (node (node (lf 647215) (lf 954875280248963148) (lf 7305793449980110340134) (lf 647215)) (node (lf 12550824083) (lf 9150404814656219037748) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 1103483072902791176) (lf 53332287348809) (lf 53332287348809)) (node (lf 136904835801273) (lf 738665108095631368) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14429708439) (lf 8486276978811053899804) (lf 14429708439) (lf 14429708439)) (node (lf 12550824091) (lf 963870384271835190) (lf 12550824091) (lf 12550824091)) (node (lf 53332690018337) (lf 1103509461987557396) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 5682263784414951669772) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 12080185396) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1117021358502264904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 1130525563267301412) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391829) (lf 7305604288900155785236) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 1105992) (lf 8560181047596826542106) (lf 13221601413)) (node (lf 11611185293) (lf 136355548954736) (lf 11611185293) (lf 11611185293)) (node (lf 14430134467) (lf 1053962168028708954) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 5460866824533992112136) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 981902375571374166) (lf 7305793455477668479024) (lf 9731940489)) (node (lf 34638441930791) (lf 8412634130898297126964) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885015) (lf 1103512759717183496) (lf 16711885015) (lf 16711885015)) (node (lf 69826438225983) (lf 6789149491433807593480) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118759605059732) (lf 8633895967397272535068) (lf 118759605059732) (lf 118759605059732)) (node (lf 12819308721) (lf 9150503897146556252218) (lf 12819308721) (lf 12819308721)) (node (lf 15504007363) (lf 1103503964563554326) (lf 15504007363) (lf 15504007363)) (node (lf 3440941) (lf 7969669056758351577100) (lf 3440941) (lf 3440941))) (node (node (lf 1297089471455674384) (lf 123157516910646) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 48933166948361) (lf 8855446073854818779212) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582820) (lf 1130534359494672422) (lf 131957033582820) (lf 131957033582820)) (node (lf 3539291) (lf 7231916391796985692180) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740205138888510980100) (lf 1053936877918584843) (lf 1044931877552914464) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 918828887084433452) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406036) (lf 1080987064327864416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859795) (lf 666607513789169672) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1053965465221333003) (lf 8191246182614638837816) (lf 14161207443)) (node (lf 105015642841239) (lf 8412724202890844700724) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 1103483073171226636) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 7010591485112017682440) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 8265096193911231774748) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 1116994970625966138) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 1130525562596212762) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359035) (lf 1044912086343483404) (lf 3359035) (lf 3359035))) (node (node (lf 125905692565667) (lf 14227767368) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860459299010) (lf 963886876946251860) (lf 119860459299010) (lf 119860459299010)) (node (lf 15772442827) (lf 1130512370469748792) (lf 15772442827) (lf 15772442827)) (node (lf 3359083) (lf 8781541973183208931348) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 7969741119849947774998) (lf 1106053)) (node (lf 127005875298467) (lf 136353669906516) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832738445) (lf 8265123247394833252438) (lf 14832738445) (lf 14832738445)) (node (lf 110620845065368920025317422) (lf 1130525565414785092) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 774704907479523460) (lf 112159246352456) (lf 7453367401470543560740) (lf 774704907479523460)) (node (lf 1466419) (lf 1008900882987483180) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 1103464381204840456) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130775) (lf 7453160220494521352200) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626117) (lf 98966515908636) (lf 8560262135479863541828) (lf 99516339626117)) (node (lf 16711622839) (lf 1008906378532159542) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451415) (lf 1103473178103300116) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 8191246156226359771144) (lf 3178773) (lf 3178773))) (node (node (lf 86321998758028) (lf 1053928083168247836) (lf 86321998758028) (lf 86321998758028)) (node (lf 954875284410613892) (lf 1026943867054456904) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127008828350631) (lf 1130494776941264932) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490121) (lf 7453376395475658784780) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1409392645) (lf 963856087935844363) (lf 8560262110191096102934) (lf 1409392645)) (node (lf 128654538801314) (lf 15033417824) (lf 128654538801314) (lf 128654538801314)) (node (lf 16107798672) (lf 8412724223781565628506) (lf 16107798672) (lf 16107798672)) (node (lf 16175194349) (lf 1103503968053215306) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433745) (lf 1008918473160097803) (lf 8781532975879558823974) (lf 1433745)) (node (lf 1387139475112869924) (lf 9150422829054728552500) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526963769429) (lf 1103489669972656136) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121530463204868280) (lf 855758700152094728) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 7896026205551422750854) (lf 7822230220953321111580) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216705591) (lf 8412724203990356328502) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321433) (lf 134700240994326) (lf 15101321433) (lf 15101321433)) (node (lf 3522845) (lf 6493920523659648335884) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 136347898544200) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 1130507971215212582) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539285) (lf 882786895388737556) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1105927) (lf 15033491552) (lf 792723697592205344) (lf 1105927)) (node (lf 130303739076749) (lf 7527082324569524437036) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 8486529217773582450784) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 6124949611188743929864) (lf 2023669) (lf 2023669))) (node (node (lf 1187977) (lf 1117010364392734806) (lf 7453376415266868084784) (lf 1187977)) (node (lf 34638307581975) (lf 8265096207105371308084) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 1103464381473275916) (lf 16711950553) (lf 16711950553)) (node (lf 991345) (lf 7453232278088559411208) (lf 991345) (lf 991345))) (node (node (lf 1269787) (lf 837755301054070812) (lf 1269787) (lf 1269787)) (node (lf 12752191664) (lf 9150548933142830039098) (lf 12752191664) (lf 12752191664)) (node (lf 1876069) (lf 1130534358420930582) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 7305604284502109274124) (lf 3178801) (lf 3178801))) (node (node (lf 11208532131) (lf 131953610063926) (lf 11208532131) (lf 11208532131)) (node (lf 12101532535098123534344) (lf 8634103159368411021388) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1925227) (lf 1103490772168654896) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 7231979442191768993812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106507) (lf 954862082686615563) (lf 1044939574134423584) (lf 106507)) (node (lf 12819226791) (lf 8265060173910305767468) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 1053967665586847844) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 6789068426640514777096) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 123154363039840) (lf 8781623057767711047736) (lf 1220629)) (node (lf 135802505322647) (lf 1008905281033994292) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224362949183415074970) (lf 1103490769752735756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 8191183105831576469512) (lf 3227913) (lf 3227913))) (node (node (lf 981871590655615122) (lf 8855401011470265925660) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 15235375299) (lf 112158642372680) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 137999849668640) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 7231871351402665394188) (lf 3506491) (lf 3506491))) (node (node (lf 125906229436549) (lf 15301640264) (lf 125906229436549) (lf 125906229436549)) (node (lf 128657491845314) (lf 9150566961834990714964) (lf 128657491845314) (lf 128657491845314)) (node (lf 15906726093) (lf 1130534360702631992) (lf 15906726093) (lf 15906726093)) (node (lf 3506539) (lf 8560262109091584475156) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 7231952421693516349462) (lf 1204359)) (node (lf 1035927981061849222) (lf 131955757547606) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 9150566962934502342742) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090799) (lf 1130534361507938372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 918828892453707908) (lf 123154362794056) (lf 7969885242734605287460) (lf 918828892453707908)) (node (lf 12282405043) (lf 9150620983040286703660) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 134699301470216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 693629111553441800) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256632915856606773254) (lf 119857237147676) (lf 8781560015069509140550) (lf 10256632915856606773254)) (node (lf 2039993) (lf 8412634131997808754742) (lf 2039993) (lf 2039993)) (node (lf 123710025162911) (lf 1130504671472320532) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211543) (lf 8560199052099731406856) (lf 3211543) (lf 3211543))) (node (node (lf 120956816359564) (lf 98967589650476) (lf 120956816359564) (lf 120956816359564)) (node (lf 1026937276964839556) (lf 1053967664244621384) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805189808295) (lf 1130504672546062372) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293515) (lf 8560199054298754662412) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 1026906486007955484) (lf 882790193923620890) (lf 4630683653)) (node (lf 1417261) (lf 15301853284) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 1008926171754922074) (lf 5839167571) (lf 5839167571)) (node (lf 16175177961) (lf 1103503968992739416) (lf 16175177961) (lf 16175177961))) (node (node (lf 95668115996806) (lf 1080976068271767563) (lf 8560181054193896308774) (lf 95668115996806)) (node (lf 101716973740197) (lf 963869282075738164) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900407449987498068) (lf 1103492968507588616) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056429) (lf 972852292208558088) (lf 2056429) (lf 2056429))) (node (node (lf 14563860617) (lf 8486313007608072929308) (lf 14563860617) (lf 14563860617)) (node (lf 11732696719070564040734) (lf 1035927978309894198) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6913040483) (lf 1103478675795738646) (lf 6913040483) (lf 6913040483)) (node (lf 3277089) (lf 7305577262904345001996) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 128654940913716) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575395639430) (lf 8412679180088710447180) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500738633) (lf 1130512369261789222) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227993) (lf 1044916484389994516) (lf 3227993) (lf 3227993)))) (node (node (node (lf 581639) (lf 15435874315) (lf 792724797103849504) (lf 581639)) (node (lf 4228259887) (lf 8486313016404165951532) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 1026943868799320160) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007219) (lf 7305541231908302716936) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 1035947770123173978) (lf 7969903263730184568880) (lf 1812111379)) (node (lf 101717107957911) (lf 9150539922645040398388) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275530) (lf 134699569905676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162371) (lf 8781397851398063046664) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 1053928081825792028) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 1008908579568877626) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339044) (lf 1130494776270176282) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309873) (lf 747674506507845644) (lf 3309873) (lf 3309873))) (node (node (lf 1368227) (lf 117660227125306) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 8855491109851092566092) (lf 58829979639883) (lf 58829979639883)) (node (lf 199018786078794) (lf 1103500667773452336) (lf 199018786078794) (lf 199018786078794)) (node (lf 3457381) (lf 7969876226739257507860) (lf 3457381) (lf 3457381)))) (node (node (node (lf 42334217805837) (lf 98965107228724) (lf 1044942872669356064) (lf 42334217805837)) (node (lf 1369121227842879504) (lf 8265096202707324796972) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232641372183) (lf 9150639029324633423974) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 7453151213295266594824) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645083369476) (lf 125352782102539) (lf 8191237178713918963774) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 8855473082258443518004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 1103500665357533196) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 7305766411889671651336) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 8412724189696705167388) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 1117009263874179144) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 138001057775648) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 8191102043237306908684) (lf 3277119) (lf 3277119))) (node (node (lf 1026919682161262724) (lf 16643981384) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 182524098199564) (lf 8855446078252865290324) (lf 182524098199564) (lf 182524098199564)) (node (lf 16175177901) (lf 1130514569895690302) (lf 16175177901) (lf 16175177901)) (node (lf 3309935) (lf 7305604289999667413014) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p36170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4e35c827b0c7218a28a6d14d193949e6212842124f12d960678b64a52303948f951cb816a472a689cd13252233540c08cdca523061c0c18d0e9a27344c6ad818519c14a3635e928ca51f0b0c0fc528d86260d3293ac29b24e94a2e18c81f8a4d749ac69a81a31a71488e13986bd0d7208e411f9222a5131aec35c83f324de0fe4943c02f01054a164068744a50709cc1a652818e7a49fe40686f6a4fb06040e352538d761ae46609167197947fe02e921aa35f475c1308deb24f649f492991af037a47646af8d77034604f409c8ca91a3201640c091fea4a71af435c80791abe06e4929527d819a35da8d7cdeb1a7a475c93d82610d7a1ae41398239047a483400d8021004a07646bb91f31b2e06946af8079245246bc654527b8d761ae4211842724f337048b38dbea4ef016c0589235024d49c606d80e124e149d615b81e306491dbe410876ea4e7032c0639257192149c68f98d5ea4df1aec35c916707e6102c67c526d819a032c650526b834a06ac6ad4e239b82160c711523fa47e0212934c81d0e01499e2af91e38caa478c3ec5265809a025a919d2330e89498e0d181830162020c917c70b10361bfa5b2c043012d264635e86bb188e2d940ae89908ddf108c2138e228dc31d0c3a486e10dde1bcc3c7922ea4c31c3c05846e981621c2c38786e10dd21bcc3c5922fa45e01ba92fc80d0f1549763a487d50f1d496e02e805f1b7d49660e9823ca4af1aec35c91dea4ab0d8423f83b4a4971aec9255253a35a4946139924f804a08f2926c2730479492e24a8528a493016c37652479ad2459c6b55245808e4522921c06b0006047a920c047094548c691880b0a47f1c0440e8758a47b016c08f523ba41a478291cd23501611bb637680b0a46f203439052358e4248ce406870e8ddb1bb438852318e260a0c3afc6ef0ebd48be00383aea45b184c52f522b90361c72914c05b006603248e6c06b01624734379520b84ee0194170821a8e5f1ff43974deb84ee1af435c8deaa3af1af435c86e504ee37ae0ef823c8dcb475c90586e51bd5489e1a791f5a3ea02fa372d1e1049a1b92912c04322911bb63768723023d482e6e791e1047e1af435c8273047a00948f98d7100f2482c91180cd1b29482e35e82730d7208f4010920b239202fc0e08e4aa447097402e91d0a443086c166811ea3d347a43a1521f8356047a90ec2770601486e018806aa42f0b3490b52198e861b843ab827ea42f09fc8b1820ca42b206c3a152138d7a0d34908c31306b1475640e872a8dcb4784906826d0d7a1ae4125823d004a47cc6d991e1047e342401c8d95018a475403b8d710306020438086e5241f1cec0e3520d8d7e1af435c825904e6481a905d1e10d7e1af435c80b7051a034c904c259240f076411e520590361e1a901c0b10e56207438652018e7207228ffc1c723fb02c48e68738a3f71af435d8178a3f31af48fbc34d04da0d628fac66d0cc2018c0328301238947ce0dc91aca3e303348ea805d038e1ce439e86e10dd21c2c3a186f70162083c039806b0af60ea401a8e312296387a8f7c7230ffa1d1a8f6c11f00d647ae38e91e990361bca8f3c73b0e33207438c51e58c8a0a528f1c8211009478635e82038d72080a8efc40b07e5477637787488fe3207c3f851db8e9202c43778712a3b31af435d91d2840709cc11c41fb83f6006c10151d79b2a47560d086bd0d76068c0d28d711aae474e075817ca3a309fc05891cf8eae473640d870aa397012c04b51c98d761ae42128421238f38c48b38e3ca38b1af405c80bb0699470e35e91c1816a02dc1a651bf80ca09dc8dec1d7043546e603091b8a377019413b81d7043946d68da89aaa37301d40a491b781aa0d628dac6d1135946ce00e802903f146c60249148a35f033c03a51ad8d7a1aec0be519782ba35c20f1d1970edd07860f081e30ce946ae0988300a35303dc0a64763903e1d8a8d2c67d2349469e34783ab0901469614f82c6a3471a6433b83150d6907760ee802aa34301340fe519f821a467633b82a1063a0b1a8cdc10f0331466633d844509921424087846ea32f20843b0519589fa1b228c9c431017d201e40386548f8b1cc43d8c8130f611bc637887c509bd46462708325231f1f343eb8776a31b1eb48c5c8210f89462633b85c90d61461e32a87c91026201a8c2c4810f5a1ee641087b8a3071af419882ad046d1d964098764a3030c7c1a9517f85260a2c05f408b8a16022a8bec1e704ea08da045c08b033545ee1398234a2f309c411b5177895645d621f845aa2e700640138396a2e30cc48b7c1d922db09cc11b516b892a123c07a516986de0fba8b3c36f07ed459614091638e86206c3ab477b90361dea8b0c06707761a6c1dc515f8f1a45763fe8722a2b70a8416241dd83b6077433a515980ce0eea8abc0670771455634b85208fa3206c3e851538c0a1b2235bc6770d6d454603080d500e9128e0308074893b128c332849ca29f14d4364514d99821374664514586d245128a5c06706ce0eea8a4c06101ae01d28a3c0610775451620283eea28707dc0f8802aa283181489fc66b0cba44f628586c8a277077c11a47db903e1f6a89cc66b0cba44de30291358a061b22899c6730cca06dc0dc82fea2630f74271512f8b3a44aa896c0f302ed112e224844b005544ae0ef8271044544a6288844309bd) (ReplayFast.packedGroup 6 0x70405480b500b2343c07081830e5604843ad83b9101a340c6d786f7009a02640358035082a385a687cd6f0a5e0ee46b6812101ba051c687472d8d7a0cd406480a9034202f402c86b90e021bcc37b881b101a1c7439e875b039e071c3958d6104ba09fc11f82388e5705fc0e081a101c206040c181210772378c6818d2d04ba09fc11f91ca87731aec288851514550cd619a82d30382032405481a1017201641a78d631be601e407092d91b3e00cc0ea87010de6206c36f871d002a04841ad847708fe0ee46f743358152068497e833525ea358496c8d5c866b068497e80c900b2038496692c50e3a060c40d86f30e020cd4907470180b200cc03543358e024b6467241c3819202a40d0805903860cd497e872b1aca374407092cd258a1c740bf818310361cb467986f300da49940198da08e5706840e1833501924bea19ac1c30152032405e8d5f1b6e038494392c50e5633a20e1c11d0152070c06480bd1a46357c6db928719d20cd4395c17f030234648e5823f00b24b941278db51b2e097c019827f00d649fc3ad4335a50e33a40548d5f0192068405e80590d721af40e3872b0e7e0cd43fe875d04724b9411f827f1b694a1e0548d5f00f203240d080bd0d721af40c181c70e7e1ff43828239047e00bc040472b81c201e439581629a4702a405e86c11a46066c97283549a470b5c701872d015235940708079023a070c06481a100b21aec35c928700da1bcc40d86df0e3a0054090835b08ee0fdc2908dff0a56348a943c0b5005a00bc01a8cf325fe37ea691c0a91aca01e406481a100b201b437986f71036203436f873d002a07241af8d231bf5380e05e86b90d7a4962396c11d0152070c35d872d1bf60f141e78dfd1c06121c961472d815235940708079023a070c06481a1016a016439681210e3a206c37f87391a460724295843507f210549438cf29a4702d40c081831a4633cc02592ff882a0262396c0b90d7611dc29085371c0611f46fe836707711cae35d872d0e56203440e87210e7604840e484770a561482978c02f25e14bd606480a9034202f402c86b903aa47b492182650faa35c43a492f4a5fb032412e91eca5eb08442bd862ca5e3060c04052dba5b236ca907c0bd1b351c0606481a1017a01648f6806b04ba00cc9728d9a815302a40dd8701103e3722380c0a90372068405e80590d761ae435e881f25b636dc6bb927925e24a7411e823f004a00a40bd83f702fe370403d920f103a1c040408ce925ca36d412f91d0a5e718f46da52f1805e00c467492971a314a6e02c929aa4f31aec35c9278823f068497940a9837606e48ec81a1017a0164054811f1a72350c6a880c904c64bb497a92f101621c3c406874525ed4bd60dc8354823f01a497a811f019249b46bd411f8152068408f92fb84c647b297bc0bd0d721af497b51ed80b2490c3ea8749041a003c00291eca5eb02a40d080bd00b21ae435e811f04c64bd492187d50e924bde92c820ca487016437d872524854bd605e80c901864a669728ce0a46710a48e44205a466084a08fc0a923b206e43368661040a0c140dd81a100b21aec35e92991b023814064806b0de61bdc37c881b101a1ff438e873d25ee047c0928b3501b6145497a52f99b12459c6c352f78e7e1c8c0d080590d761af408f812501b6144497ac17b02fe0722979c6cf067d486e3888d758ffa1dfa686d2d91ae902a605481b906aa47646868cd9005e06ec6a892ed0372350c1318d390192068402c80bd25e24732686d1d90376354497681b91a86098c69c80c90342016405e92f101621c2c40d86f3252e486c68652f180ee4bbe9728cd8a5db1aec35c8421084a352c8b38d48815306e405e80590d761ae435e82d725323604064806b0de61bd440d881d0e161c7438092ed015209746e8929d25ca08f411f8cf3004a02040bf817aa5db06e46c080c9037638140d080590d761ae49768d2301ba048423f8dfd22ce37fc03d842101614bb60dc8d81019206ec70281a100b21aec35e929701ca33cc0bd807702fe02c42108425251237fa975cdd105ae3502974c6bd04da4a7a903d2370e59366e35c86bd240e366a96cc1d925b14b9e0ec81fe8f231e0c3c852e58d721af41268238a5c71b444b1522fa45e02c2970c04d049e4b7e0ec81f8a5bb1c3405852db819235da935c1a123f649aa96cc6b90d7a092c11d52d7a502071a96ac1d724154b4e3688c7aa5a30164061808100da4b3e93f8702a59b038408f52cb8a22317a8dec06523794b268d680e5033d4ade36086bb0d7a0064028804d256d4b1e134823c903f1ae435e92bc8ee3207c3b852c580b203240d281c7023e48dc39e52c38a6e1482960c59107794996068825124c94afe3688b06a57b077c138823ca57709ac10d52b98032010c95bc19f02f547f68fe81cca56b050c1a952b38c7a18a28dec26b23794ac613e8354a55f1b5457847c7903e1f1a956c71301614aae35c8a4d25560c7c95647af903e1eba955c6b9149a4aac956c6d114954aae35c8a4d0cb2198435a84d70daa28c2954c29b05714a9e3688a4ca54b1b5c64452a385360ada950cdff0846382294ec6b90d7a4a7294fc1b906994a7611d8239004a02f48d6529b87a200d403751d9836e476294bc6bb0d7a4a5a94cc6bb0d7a00bc0188cf31a464a5e072818f02f54a5614e83370649)) (q (ReplayFast.packedGroup 6 0x1dfc5b48b670c162db42158b5f0a222d64252849b0276066c68989568eff01e402c80b10e16206c37f86b90d760fcc1fc815d010e4a246748ced0b0637523aec0591c62387c01a8cdc867b008405f42098d721aec3ae806e82c300bc042406f99fa096c6b184dd1c7a48cc0d7807900b209cc1348dff1bba1b3c06580b10e221ff43bf833d1ac648cc03c81af19fa096c02c84dd04d2377406580b10e1a2074371870b10361bcc40f8dc11c7a09cc6ff86cf017605846ea857b1c46452c7088035077a0eec037847706b60f3c00a8e350412123493b8d2c9bab02c438987d50ffe18cc30c4cfd9ac6137471e9233035e01e46ea80cb018637749728cfc9bab016435c86bd103e08f46e080210052074c132872d0af60eec7114dcd8346363a6d9c0cb018633b26d7c0cb084a16043774da1878a1ba26cdc6b90d7a08f401086bf0d721af411c823d017e07646a84d97804602fa6b1c6b90d7a358c6bfc0211adb02ec11e4d6381521afc35c86bd04ea08e411e81d90c5202fc31e8d5181a609626a5c6bd0d7209d411e80290d760fda6a4c6290c5a18e42d34d0f9b0e343c1dc4d35800e01b238ac715016134b66a884dd1a95348e6ab84231a95346629581ce9a1f060c9374d0d8d761ae48e34d098d761ae46fe8e0522ce13746ff4ce580b2048266ec3c500dd1d0e35d86cf09ba25f2391c4770def038409046ef87961ba602c86e88c23459c71c43b98dde38c420f8e3c866b1c2c05841c38dee20343ad82848153207c05481a1017a016435c8335077218a431781c30c22357c6bb8dc924f201e406480b10e16206c3ab8723050a36d2391c6b9017a4acc1dc4611817a1ae41dc833500b21af43a18d8f019218443918de28e87070c05e86b9077218b42bd80a90342016435d86bd0e86356c0648cdd047a00a40e983f70e5a01ec6b54cdd8d761ae42108425248d1d0e0e180bd0d720ee4316857b0c52068402c86bb00f21d0c7018cdd0e5a108421292f899bb032c31e8d7a8e8701e40e180bd0d720ee4316857b0c52068402c86bb0cd2198435e80c919ba16b42d3916724b218bc396820f08421d0c40d863d0eae0a146ee4cdd819201e40e186b9017a0ee4314862f034201643088ce519ba33ce05891cf0509339605e86b90c5a1af42128ce50e4749643914ce59bce16246ec4cdd8d7202f41dc86290c2218e46f341c38d7202f41dc8629038606f466e826304ba18f46e84cdd8d7202f41dc8629038606f46db825f25e50ee60e181bd0772247e48f826504ce36da48fcdcf04c638221dcc3b9066a02a40d080bd00b21ae435e891f1ae2392c8e4807901621c2c40d86f3047a07643808db299b3495c684491f87720cd448f8dc9015235bc03c81a1017a02e402c86bb0d721af411e802903a60fdc71c84230e5a15ec2c183bb1c55247e0e181bd06aa10a41dc80a9123e357c05481a1017a02e402c86b90d7a08f4972802903a6337403b872d0af6160c1dd8d68923f10a41dc81a100b201e4058870b10361bcc48f87011a19247e21483b90342016403c80b1123e1c2c40d86f30dfe070c0de80bd0d721af467286cf19b2137411c92e5047e4bc467e4ce580f202f435c86bd04724b9411f92f119e533661dc80a9017a1b0435d92e525b2066c4be81830e02339248fc0bd0d761ae43aec6bd0e0f0fdc014823c877302f406480cb01864a646bd41c3866a070c05481a1017a016435c86bd1a6a34f46a880791c064bb411e80290772355c13287070e5a032c06192ef1a811c1e05c857b0b060eec6a443b9838602a469a83351aa21ae405e8d3d25da380c03c81a100b218b4314857b0e0e1cb412e83b88e5b476c107470781960ee631e8d40866b070c0df8d3d1c0602a469a80790382350c1318d390192068405e80590d761ae41dc820f0af64ac43168d411aae160c6a491671a96108c058870b10361bfc19a43b983820d540e187490faa1c1c19ac0a9037e34d403c8d39019202f435c86bd04724b9411f92f119b1070e05e81c3066a0ee43ae80c325321cb23aec2d704c606848f6472d86660d52395d21b01610ee60e183b91b011c8e12e80bd0d7218b4314857b0c5e083c8b18284877302f40e187231b1e0cd435c83b904ba09946bd8d9523c20a3c31443b98152356c03c81a1017a016435c86bd07720b4c6bf834f1af6032c3958d950c5a18a42bd862f050a1d6c406874524b2083a395cd7b0852488a391c1c11b010ee602c81a125ee1d243ea872525990cd66bb81c3815202f436086bb0d721af40e181c1066a357c6e483b9047a4b940148ce903360fdc0c18dc109ba247a308c0bd0d724aca1dcc1c303820cd46e492710192068405e80590cd2198435c8db506b246bc31692931b9a169c1dc807300d64a6c1e9802d005e00c46dd8dc519d2346420a836708d20e5a1dcc6f30dee206c406871d0e7a04841dc81ce866b032402c83350e5a1c8c39e873f101a1ff437b87450e221d7403580bd1b3600bc0028001005a03240d080bd00b21ae412e8d23050a02c4107817f0c5e184431491f08e470cd406481a100b2071c0bf872b0e3a1c8c40d87fd0de61d5c388874700d600b40008005005e00d46878d23834202d405e86b904ba09fc14280b1041e08fc3178611012e18a46844d0f816a33b497f8dd48e57068406481c702fe073c396833506b2) (q (ReplayFast.packedGroup 6 0x184437b916724960c146918d5724f60b5c59a861516651bde35d80a90a4a01bc0ab86c10772495c8a28537033638346878e27079e256a308c0a907420ee4134877e82b71aec35c83db2466392c21384230c22358a0acc1ad00f2016447283db123e02c4387880d0f161c840ac8cd90e4623940d6807900b202a41ed891f01621c3c406878b0e42056466c870b10361ce437986bb0a4a14ac294847702b61bdc92581cf1a711bde6c381c90e0205fc0c18da724ca33e20acc6bb015214a423b852500b21bdc29b875d02b1239603780a90d760f6c6748dc91b9e1b3c06c88e51aed33a60d6807900b20f6c48f80b119d2019c0548cf28e87060c3a14ce980de02a435d86690cc21ae42d58d6319d2160c46f8c45189218346a08c469b131e243cdc81d0f3535de13480be9ac71aec33486610d7238ac71885ab0d9e312462788e50c16314c6a0c2690d721af411c83bb852202fa0acc3a1075a0ecc1ad83611b7e388c71e406f81520eec03780c10192032c6c08d7b04da489a037c81f02b201bc4f1c9e306b11c7638e881b1a81278e13980a9251901be0ac86bb00de02a4294866d0cc21af4136834d069e46aa0accd630c1205641dd86bb0d7237f44f191672541358e1dd8d6316b135265ac827b0152484a6a1c4cd0941278e48f815900de1aec054852908ee0eec03c80591bfa492c6a180e10356057e05892350241056640f815907420eec037807900b219a433086bd1a922d642d5842719b236543c5880d0e1e02c40d1815f1aee160c4f14d4984ea0e846a44d3581621c2c387881b101a1bcc3c58d350759352633486610d7235220acc81f02b1344e179834c92ab03646c7415987420eec0378079015201645878b59084e36ec66c878b101a1c3c05881a302b236246c0878784da1dfa0acc3bb07422c3c5ac842700f202a46dd805900de33643c5880d0e1e02c40ac815f03461e1c40d86ff02ae1b0435c86bd19c201f4017808307ba066c4aa4cd9884e0e8435d80a90a5211dc29280591a260d6c1b08dbf1c4633641d94dbf8d761ae41fb4dbb84b6247c6dac34f1b6703648fa4d13884e1aec054852908ee149402c83ad076a0f242c18d129b2f290c524861314a129065208a430c1a291a6cac26104ca36d21ddc3bb0192032c0618ce11af5363e032826b017d33863868ce0961f19a433086b9161d355e37b871d103636546a0c739039d34f61378cfc9a1b4a040e746f78d7602a4294847700b21bdc718924b1aad056e0d6807902b533661e485371c692c3e13786290c5a18ec2d3475d879239121ddc1ad00de01e435d86b90d7a0eec1ec916707e60fdc1fc802906d22c3c6a5823d047609a411f875d1a1a3764706803524de48fc6c7475d8d721aec8b384271c3e33643ae8035259e0212696c26f06a92c3e35d80a90a5211dc35c83f706d20d6c01491670666016435e881f1a9608f448f826901621c2c387881b101a1bcc3c5875d1b2e01641d683b5078a160c6dd43bb835a01bc0548d63161e0eec1dc842300ce492c40f8d2324f60b5c6c492fd1bba33ce1348cfc8777207c587806f1a1233cc03781ad04ce01e402c80b10e1e203439083bb0e4702a402c86bb1b7e492c69e87230a510eee133805901621c3c40687210e16206c3ab833301521aec35c86bd1a5a02ec29484771b2e492c6a083bb0476368611f827e87771c3c406874500b200a40e9820f0af60eea6a0c05925d604946a04d978e16206c3ab86f30d721af46ec8d8f047e08ec0ec87011b4d363e133827e9a5b02a46cd4cf384ce01e40d6805901621c3c40687450e16206c37983a119e63704711820f000a01aa679c07900b202c4387880d0f1602a435d836119e614a42928477075a0f24689c5371b8933ce1b0805901621c3c406878b01521aec6794d098152340e35c86bd04d208f40108cfd81b202fa679c58319da0ed2587c06f1ac60ccc054866d0cc21ae435e8e3d103e373c67983b907be492c1828d5701c20b5c6ca8b0f02ba4b12679c81f1b9e0ccc48f81ad00f202a402c86bb01621c3c406878b19e638c49258d570a52038416b847724ed33ce05486bb06c233cc1e48e450a6e1492679c0a900b21aec1d68ced88ee14a2674c70b10361bcc38092da99bb0b5c8f6471384ea18b21edc6b904de4aca0adc0e105ae49da037cd6300de392c35c86bb02b6459c715842700f2207c6e482650b061c4c1ed8e05035a3372389c06f0e25337666e86b90d76459c3748e2a99bb1ae435d91671c560f148a28e1682b701bc0ad87138192363a386c26925c9056e6b1806f1c9638e4211815b1c0a0f6e03c80a900b21ae435e881f04e6372411e834d04ca074c166820d0e921f543898dcd0161056e0378d631c96108c03c81ad00b2099c058815b1bc618cc1338cf282b71c3440e86e30e16206c37f806f00f2016435c86bd04d24b9411c823d1a0608fc0e9802f02c202041ed815b00292d9e06080be8eff1aec35c80d90413365c1fb406f903e358c3bf8b5900de48cc0d780790d761ae4104825b04e609a41fb8d091b6e37441b48583019636846fd4b59a3ae38223bfc81f00de1aec35c820907ee00a412d86bd04d208ec3bf92571b651dfe11f8d630cc21ae435d806f22ce19a42d583f706d20fcc91981af00f2055c02c86c10d7a19ac058870b10361bcc3ae86cf24ae) (ReplayFast.packedGroup 6 0x1f5c3e647b58fae1ed23d4c7d70f511e5e3eb87968e6b1f5c39a47f590061fd23f4c8030fd11e9e40187a68f2b200c3ca47df90061f7a375c8210dd51fbe41087ee8f071e0c40047ed8f061fb23e1c7830f851f563ea87fe8fd71f543f547d38ffa1f4a3e0c7fd0f811db63fe876c8e7f1ff439f46e3903a1b8a36ec8230db919564058654900b202432a46eb900a195200ac6eb00291b9e37380148dc71b8c00a46df8dbe00526a0c0c900b235026bdc0e100b6487a6b5c0652575359606b843a8ae719e42b942c98cfa0b226b1c065225d086e032821a84470194111421f80ca087a10ec06504390886032822086631af419846b18cee1ac2237c67b08dd13ce35d84f289eb1aec27a44f78d7613da278c6bb09e104de03181368ae319e42b845798cf215e22bac6790ae915de33c857688eb19ec23a44718cf611c2236c67b08d911ce33d84728be31ae42f842c78cfa0b1a165c67d05950b1633e82c48d6719dc35946b58cee1ad21dec06707791c361ec870c9ac301bc9294d5d8d2a46226adc67d22b5355e1b791569a97011c8a84d4980ca44aa668c06f19a133260378cc8998b01bc6624cc180de330265ec06f197932e60378cb8996301bc6584cad80de32b2654c06f195132960378ca4994301bc6504c9980de326264ac06f192932460378c90993b01bc64e4cb580de32d2666c06f1999350e13d80be9a834b5c0354d398aa600aa691c5f70d91343e3b3875190061d42684c0cb23fd340e30086c899f3097c066827e99db06b402e82d7259933a636d81ce99c318bc21d43bf80ce0efa3bed2370ef91e063ea87809667032c8f649e385a647b2386c2050cda198438691d913c51c361028ce12386471413686bd069a47841ed801b00f606840de81c125b21c3411f807500de2ccc64c47a18f061e82670c20504da19843368ce1060206f46d94ce1869e0812599c06f193a32848a68ca51922038401c8183018a02040b286ff0e53206c3944b0f80ee031c1208039010108161aa881f0409252e0dd8cfc87b71ae435e92c6840b08141ed806f196a1b0435d86b90d7a1c34134823d004a05ec95a819e87b708148ec866d0cc20c141ed894b22a1253e072802a9297011436086bb0d7a4ae23c3cb210ebb1b4459143dba556476403786bb0d721af46548cc11942326402e826300f6069c16b83db19a2108c94e92d90e1a09a411e823f194a324401280c5007202a48d683dd03762cd43678cc88e93075c0fe474380364522102c81f04091c8635f86b90d7a482411c4711899a14ea102c20506a902c638880b0840b1ae435e8d03017a081411e801b00de452464e42059a0602f403786b90d7a1c841028cb48e43340c05e806f0d721af43908cc1040b081411e472187b6247c68180bd0d8219b433086b90d7a1c8418292d90e1a08f40cd820500f201bc35d86b9195232646688ca1194a324402e82d7084600e40c180c5129e498c1ee894a8e430f6c68180bd0d721af40df87210e86006c11e4743816a02e403a472180de1b046688cc919421c340cd874319210ee606a80be840b03540adc021003601d2054d22f010901be3a4806f01521af413b834d05c234241ac406f8e9202a435d86b90d7a08141dc815b014202ac3a4806f0152016435c86bd1abe35848f08273047a08fc1a681d3242d0ee60ad80ab0e9201bc05486bb0cda198435e826d0e420d341a7830123b2356c0d48d6f249635a45878ced0771056e3a4815b0eba37ac599475d8e9202a43c3875c9667056c05486bb0d721af4599817d19b3009c1fb4b3382b61c8435c86bb22ce1d2403786690cc2357c6b48d611a96475c2d584270b06217c91147218e9202a43c3415b903e1d24336866102b61c848ec875d13c74ba43a2c34f06011c86064806f1ab5056e05486bb0d721af40ad825b0e8a01bc6af825d04ca35841ed8d7082b71d2405486bb0d721af40ad8205a4a205f20adc15b0e920ccc0378d611ad6357c10284231a9108160378d6b00f6488c3a4415b8e9201bc05480590cda198435e826d069a0d3c166830123b235ac6af807b02b60814058470f80b202c402c870f101a1c84910478b890e05323a4c74906a91d7606480cb1af51d263a482690eb91d2640f874901521e2c03780a91ad223960338cf28e931aec35c86bd0e920fdc01492c68e931aec05488e50a5211dc29283a107b6247c330866b077247646a143b987420ee403780591ae2357c6b5858306c24b641da8d5d0f1e07543ea8749041d23961ed80a911ca1e2e134878a91cb198433483a10b5601bc0548d711abe35bc06c86cf0b0609a448080be8f171b0435d86bd0f15237e16b86ec8f1747ec0be801f01ca02fc068819e8eff4814379475d80de02a435d86b90d7a35943a2d24f02f901be03780cb019235ec03780c301923382385d1d50f1101be03789e30e151c8e03292c08e1701bc1aa46f7835a068c6c046e587f210da30ac91f1b2a1b92037c81f00dd184602c861080e7016403946118de601ca102c3db04da475c91984230efe0ee49258e3880df01bc13680a91b69056e385870f10362034379874500b201ac002820c82b30814058406f82b2036403780a907b6056c6fe80671aed056e5ac8db70d7619a433083a10b0616ac46f8d7682b301bc05486bb0cda198435c81ad02b2056c29283db0a56)))) (q (q (ReplayFast.packedGroup 6 0x48f29c3c26b27054e16027809a9407284c501838113dd07960f281e70ce94e0e0eb821c8dbf01740ea86dea703108c1b0858307694dfe070815ea6fb0fc41fb84fd26614dee03d842106694de613181b524c14dde06380cd1ca94dd602580d1049a026a9b9c1b9065a05d29b8c269046e0a542f985f0a6df09a412581d904694db636b86d117694ba6031936c9173113497448a38a82158244bc8a3112e0e0c45c48a3870a0dfc45147c38f621fca3bfc77f07591bf63e186fca6db019c24e4fcd84ba09847e6536b89ba0f829b4c59d04454d9e0d580e102c54d9613980bea6c703740708f2ea6c31b8c37a415f80b6057a9afc05500554d762a7935b8d3a19d29acc0b70c514d5e213857d075d4d560db80eb026d4d4e24383bca473069491c8124a6a30cb48bd534f84d60a52188c69906221ad2399c07f08061ccc0c5534d81a2026a9a5c50b012a067a9a4c9c1138616ec4dd534784da0d329a2c31d058d4c962809324a68714fc2af5341887e12a422e52678a7e499a99fc4d7267b141429d533b821a0b1a99cc11506320b1a99bc5010d914cd6280846ca6671a642e586b2a6631134279532f81ca05d2996c44708d91346268930ea65717cc3645329863e1ad2993c36f22b14c9629d932386b24c867228352a5db1f5c3f9439fa5da10021cac395003a0e7a98fc0d301354c76027840d26370da41cb52c18b964b0298cc76b056d4c5e3388576a62b146c29d53138f4e0ffa988c7a708014c3e27d844708dd4c363d787db0aba193c22d44e58a2e1392985c44708e54c2618c82caa60f04c434f84a4a60b1a7c17f5303888a11c2980c7b108b54bfe3fa85dea5fb19bc2b9857100aa0dac1cb52fb888a11ba97cc7ef0e994bde1c68576a5eb1a7c09882fea5e7151c2f852f189fa0fac27852ef89fe4ba2976c7ef0f454bae34f81310992127a974c16f09e54b962a5802aa5b7152c2a4802a87770a241dd52d9821e11ba968c0f903154b363aa8246a58f0a3c1aa52c3828e0662960c5470ae54aee3d387caa5730a6c19352b583b208da959c07b25414ac63e6929ea54315042ef529f8882138a94ec273065a4a7a94cc3ff0e671e9c399529380ba1e3c92f91dd251f4984005820ea51301ec2118334a50f00640fc527b89fa13da93cc36722ad49c60278098a4df0b0c02881fea4c70d841e5922e9f0709841338f82a4bb016c23f880b22be049a92cc1870101495612f8338a4a719f433c81fea4a300d406583d100d9493e2a685f0a497097c95692478f020ce291fc505033d48d601a83c5245f0ebc3bfc77f00d948a691490d9079e433a914c3c5079243427d0cfa10b063e5a913c0430131488e0db80eb02e94886302841ca25b13ac896521f816e37342a68628a4370b4491e4e4b84da392c14a521781aa484e02484a29a83069c6a0520f83620b5c91e5209826e12240aa520183f607f415182c69a730d9c6f945558aaa34e22ccc5930b3219d28ffc5090d9147ee285809aa3eb0dcc1b886748fa71f4c28c51f186da0e5a6ddc2551b7547b63e484dea3d31d4412151db8882137a8ebc17f056603ea8e7c7a90ed1472e0ea870123d208328e4c29f0589343e6878242a38f018c0de80bea38b19f433c81faa35f105c3645189a45648028b8c5470ae1458e02284a2a2b709bc31d8294a29b036414a512f8c861b22895c4db02cd3e7e1a280be9c8b09b47224d438382350a725c5fd0d9139160e08cfc9c7b038c09b4e3980aa0e5a71ac1bd00c6350a718c57b22b138ae0e480831c4f49a439d4e2386da0e6a70fc2d31af5385e3d383fc9c231c6c3814e0d892a0ef2704c06b0df21bec39f875f039e1b6c1424d95a4fe1c6c91b8d9500d93816017818303463502701c29b064537fe283846e9bfb3e5c2c08f9e9bf700bc0354df3892a455a6f7c399005207fa6f5c12123de08526f3c63f0d91378e0698195082e02626eec367072d376601483989bab19dc3644dd184ba15fc3189165041d373e23f81269b9b09ec3154dc986420d326e2c5070d91370637587609b77106404d4db78ada0e6a6dac8230e0536ce93f80729b5f034c04b4da781a6105404d4da186ce0e6a6cac0fd0956048213fc6fb0ebe09fa1b6c36d06d619d212bc2570d91361e03591eb1af536066d0809699cb477437d806a904749fc03543038d5e174a17dc2fb0cce0c0a410d25d075d1c3e032870e815301dc054472d80ba1cb20acc05d02b120760629262903709746d746e180be1b82409c1a52451203612f82849017108492a480980ee4b42403c6bd22e101d603380749007019c67e4801834a33923ffc1a525f9058603b81608ffb01bc8a647fb80a24a3a035c05900d501c602c807080db0164036416380f2058a106c05d0419021603b808482cb01e40b2416780f2059a1d8c05f07610ebe02f83ae810301dc04043e380f60f8a1d6c05f07590ed602f83b48767017c1d9421180ba084210ac05d0429083e02e820e84270174109412780b6049a090c05b0241048e02d8122824b016c09243e180f60f82041c0770105021e03b808687cb01ec1f247e79026201a3eec8130fcd1eee40987ba8faf204c3ee46e7901a1b9a3dfc80d0f7d1c6e406871a866b206c19a46df90361b7a3ccc81b0ff51e1640d87988ef31e143bc476b8f0a1daa3aac7850ea91cde3c287368f9b) (ReplayFast.packedGroup 6 0xf2c1e483631fee3f8c7e58fa91ff214dc415843b086a0fe420284151fe63d1c20f8d89005e030c47685831f7e3fea1b1c2d5078a0d8c7ee8061192a1e7a1b1c2d5078a0f241b18fdd00c232547fa8fe10a723ef40648e7107f2104c20283651fe23ecc20f83612876136c27883e108c61e746db927f0e023f12738c023002e134c1cb436581920fe420a8f450306512a1b1c06100c60b6629b814c85ab018473b8e83284e0d8c3ca869709963a0435883c105aa0b6473d4363a84e01840328e731e5602cc1b288f306c63a142c085bf087623b4a2388e886c7509c1b1836580c60184266814c86c711dc0308fcd1cdd0b660308c93192a015c01180170a364ebc8a28db728460e5c7378e7f1ce20fe420a943b00f6107c72794651cd90b5603080651ce6098c12e8e79069e39d2008c58304ca498492f83b500220d941b1927705b20b5435486eb101d509e0308e8300c6053429b8061284e3a0a7e6c06300c239ac0d280b30876019473980671cfa015c32293c31cea3a1c7e680cd084e160ca2883b5001a00440af54518f1a497c8ae926100120482795c52b28a13c4679583c31e21519e2a28572a8cb00e440e50df803e005c283850b2749205e337866309411e5e3cb8816a1a317542e985450aed42a605d80b30c8217543018294a123019403190a921a2438480e9091080a109c13290df00f6204aa31c26319b951862b6926ea8bf1b544884fbf8c7a3f4c12e8fbf28bb015c0d291cca8b31d8c15e4d8986c2107c05c857b0a4e149423b84db1b120ed22d4c0671fda01947e486090afe21742d2c5a90cc61692a2ac40b1e7d3f7601180170cf619e41cd8d248f3f02cc21a843b0c8a4f0c44494551fca3f3c06594590f3e3f74a2dc40727cd1e7e0328fc70b06099421380631f4a02cc21a83f9087618bc44480bb0172015c00f802100f60d843cf85d7046e08fc91886c9120206ac28581771f5951660328fc71fca160c132842707f218bc05d802128ae3f741b0879f0bae08f2a2bc4071bcd51562088de6a1e33cc40d28f2ca1d300bc8e650cba1960f441e290f0a197438c1e590e8a15b019c03283c5006a42b483890cb04ca514e06481c3838601aa6dbc023002e36daa28c795289f1b64432544da82600341da544b805e36d40414e11830e38427abcf57208206147b34f57830e06047ab544989fa50eaa23c5c50d36214aa22c3eb0be1510e16b82632471510601180170bfa17ec1cc4d899b120f82a19c023286550fe1b083e0a87b06ac9bf543b8172007c89e8176a4fb110422d87ad231649f42704e9f9caa39bc72781831cd93956a1d8e55030a3a7aa1dc1870302394aa1cc6d9108950de0f58562a86b15a41cc4e118106384407e54338bfa17cc1f8543184ca097477d863b1dc148be0098005245d50be169884ca85b17ec2b8542b887e469aa14c28f06b1509e05c8526a84b13f49ca54238046005c2b4839aa8431a6418a86b2a46b180c364489f86ba48d244ec89f095212d444e489f913e12ac468541f9b820ada8cad31926853c1603380611e4e160c78a4e9b8166357421d4795863e1e5435a87951d36018c033849d0d2a1a6442a884f109a21741d594209d3702e49c9852692031aec0598435232a2226059843b0bfa10d2442c06300c23a6c16b8f048f2b133c44288891202172c2bd85ad094e13543ca4901816610ea444c885016610ec2e4885c910b0c7ca0f8901110a1b5444449018172133c29394210d661a5446c94230756240246cc8d90daa2342480c9010daa23b2a11c8ab0daa227aa10c06700ca018c877903305a642f2a0fc6990d65507627f86c8a8374e7495453178c0607cc98b82c490a7019c03287bd8a8a169a3cac84f10ba1e541d588548f2b21544298859087e0e0c8d383d50f2a1ef29e1c0b327855066011840709d20fbaa0bc01b043550562f685ef0b4149560d39254a8270974949541184ba1cb2370c6e1041d503e11e82a70661503627f819ea8170d741e083aca8130754a03c265041d50162c893829a2709dc6895403816e18b2a00c36907dd4ffe13080c724c113ae275817ca7fb078410d479f87c6185c3ea879ea7f7025c89e809aa7f313740b353f7889e0ddc33a53f5833648fc072817ca7e717a49f8c37707e14fbe3fa87ca8ab31d843b586eb1032156435453ed80c601840a653eb80ca02fa9f4c5410a862f529f3c6bd0d914f9622293e38d3e19d29f0c44907314f7e1c193dd8a8215729d0c64b0c9a4e829edc30f23494f661c085bf0ab94f5e363819b0332012c04d53d58b6614fc2ae93d387fa4f463d487e0a63715cc2b8805526354f3e3f785d8a79b182c2a185d8a797013c04f53c9a1d63bec1e290f2a78f15042af9319a6321f8a849c4d50d69423633d86c8a01b424c80682d321194f1634a86b2a78718e421d46dd866a1b729e0c4cb27254efe26b86b4a77b0e149ddc80527731ed422d53b78bf61b227dac61d0c8d3eae7da8fab03063ce29dac55f27671f7c3b353b185320ae29d7c501098a4bea9d6c76325454eae2a0855ea7530d341aa53a787ba137a9d2c31902354e8e2a083dd0bbd4e8622e939f85724e763b587b6a7371fd43ba5263883e498a9ccc31906a54e5e6a58358a72b19f436453938d2e1ad29c8c1851ed54e3e34b84cf0d694e3613881df04394e2e94d9389a3d6)) (q (ReplayFast.packedGroup 6 0x1e6c93483e302c2175c11f8236918701841fc8425017201940318057003e39ac73988c30822101420a81b31cfe393c1b088d11d0a160440587890f360f8426d84dd1cda067c0bb48d1816610ec03080651ce6015c9e186451d0e39d49c0925f27fd230e03b807b1c9e103473f485383aa0832426c06500ce3f2412e82631fa20d3c7ec45a9828e0042105c011041614e40338061197a118e77c90ee8417434c0338061197a0d8c77c801105aa143c0598063086a104420281471f4e3f9c0d984210416118c278884d0b52236a426c01105aa143c1b1806700c602cc21a81471f4e06cc2028fe70842082c77c90d30822118c27884d5109a1b64471484d80ce018465e85a989ba50ec7d7420b80c2019c0598435028e39f420a8f3f018600bc03b8023002e0e6c2d486af0d5a214c03080671cfa01947e480631f4e0c5c7dc885d109a082ca2e45a980c2019c73e807700c63e9c0328fc9016610ec02b84d908ee3bac7e886450c7a16a47f7489d8f6e1dac15e4363a1a60d8c0308cb11df21b22414c42b099a135c1d4c3a911ad204e031806102950ea636886d712190d8e0088023002e119c2088396802302cc011801700220d8c1d4881308220e5c28084349027019c03088131de60f3c871481387920f0477843a986c6004403380611faa3bd48768e79078a43921b1c01105aa143c9748023003e005c1b185030a0a14041cb83a9274a204a1d4c01f002e0ea408d831d1ff2230c25c88d68753019c03083a91cfa0f3c7ed43a987920f0473d436380220b5428792e9016610d420885070752204c18f83629027019c0308e811fd20f147ef43a9802202cc86f843486c722747fc88c28023004416a836311a23cac037850f25d202cc033843b1d323b641d48e251bcd0ea676c93c30a1e4ba474c80b3086a01bc1e28f910f3e3c141d484250a1e4ba403280630042405c85890c720ca11fca3082611052204c84743a981960f141fc850f25d2018c02b802111aa402481581a928c210548088f4f00660ea2782c3c500ce0084914906d28c24242775c0cb04ba0cd40af86f3000601aa76cc50f25d23a640318ed90796235481b4ed98a1e4ba474c80b3086a019c032806300ae436481890bb1a1a032c0d9825d080a105488d8f9926f600bc74dc6f300d53a6642a84af10ad2346008806705aa143c974806311a243b481188d588fe2152468c06705aa143c97480630792408423d885480230d8c16a850f25d23fc400888d108f22152468c06700c601844684011816610d428792e900ce0194031806100ae3bac78a8e991db210940d9847f00223c941e185811e16101420a8f1d1cc6202c0639412802320a403080651db2018c74c80671e2a015c2d693c31e4e3c1475f88d5019a3a6c00888d69fe33cac16a4fbd80ce018465e86c89e57143c29d48d19d2a3aec23d852f11a13bde031806102a50d8e1b182d49a1b343488583d3221d34361e783d122450d8e28780b300ce0d8c77c8ff10a7610ec32288f71c4a0f3c70548f7878a0f2c1e4911686c7231c28786c90a76222216ac2d506c623dc77b8d0d078a0f247958fbd0a6a4452795c8f71dee3cac6864fc5a766158a795c3c507923cac7c8cef91c253cae1e483cb078a01bc05d80b300421b2486991171bce3a0e7e284369a1b0b541b188f71dee3a0c03780670a6a3e447128d0d22460f44877910a9a1b3bdc47b80671f22420c0648f2b213e442c01a806b00c6019c8189083034a0324686509f91ee018c0338f9120620b5477b9083034a03248768f2b0042518484f8d0d0e013e4677b83d3079e0d8c16a88f71d0614d403780671f22443c71690ef8d92434e0598413288210da7c8cef7079e0d8c16a88f71d0614d47c8806f00ce434c7058de6a1a701bc77c8de69f233bdc1e7836305aa23dc74185351e56019c8698f9120f1439e8a982949f23019c0319027034a032470580b3086e01bc0e786c90e7a106493f8dfb1f21434e059843706c60b5447b8ef71d0614d40378ef908261b227fcc4b30956232a6dac2411b6a0582741c06722420f3c741910c9f7b008c00b846b1f67140c1cb4ef786c60b5447b8ef70166019c0308fbd086e3fe486983c7079a3c1ca208fb300c2019c65d914ea1a73fe4059843721a63ecc77c80b3086e51048a750d38a6a3ecc7f88de700ce018478c83c11e1d3fe605984371f6614d40308cc300ce3c546f386c91e4a51041e18f0a9feb005c98f8feb8bfe1b227dec36305aa23dc77b8fbd1fe23faa1d4c25d03aa0904054808507521c0c942820e9fe3019c0308cc319760f0465b4feb8a6a3ecc05d80210d923f163028fbf8bee08da7dec2d506c623dc77b84131df2453c7d9c0b900ce018c33586610d7612842944ef98046005c33d867907353bde03380611e463c5c1e08f0d1d0714ec73cc023002e1044235839691ef0d8c16a806111ee14dc0a38ef6918f019403080231b7e22be3868cc0912f225c4578381118d23de1b182d51cf223da204c0b30c7e102421b4e79878a019c29b8e7891ef0d8c16a853711ed39e60a390ee91ef14e426988f69ce343fc1a790d291ef23dc0a390e69b1310dc30085d491ef01bc011801707360e5c33c8d0291db3be41e18ef086cb23cc36888f685ab018403382d51fd6018c16c83639e56215a16acf2b0166019403182d5078a) (q (ReplayFast.packedGroup 6 0x1ec412840b210120fe0338023002e0e5c1fc841501063d9a409c01101ee204a417c82f034a018c03381a92066068c7ff80150022018407b82d900c6019c6a380c90062018465e80b3086a222421d83f9107240d41e8902700d6105437a8f4d24d2233a41cd4491bcd20be00a8011019200c405c80b300ce007c430843511120fe441c88f3107e3ef428584fd02ee20ba41fc0f700ce018c33c86c51df2351c7058cf7033e03740c38e11070620fa479c0b30876222421a806700c6015c20a840b082e3ef433d86771a8e382c71083cf07a201ec7128e2d09b2191431c84771bae38bc2118eea907302cc21d8435002a019c0308cbd002201946de88391ef2105420b90af1bce0f4485f483980c6019c032901501ba36f4059843507f22224064803100c232f40c388cf1c221c0c3828457246e365439f88012176072423b84d90f2a144436489010a1620e2417cf57105d23b6130928890c3005400880c90062208c43048c38a72230a411c8230e7921862958015041703240e7401580ce018465e801100c632ec74a80dd0416218478a8ebb034a048491b873d002a14e447980c511d923ce29c852b00c2019c0318e95034a32ec65e81c9030e23b64618e5e802b018403380631d2a00441058ebb034a037409087250ebe457438f806100ce3aec0598435111210ec317801511da00dc01f8e5f082a3c1a476c3f924d2018403388cf1cbe02cc00b8097047e019403380611daa0934773825d019a0a02467c187119d236e0598017049e025a00ac3f90e3249a4030806700c63a5475d80dd00ca3b5465d8cbd01ee02ec02b8017004205fc9a5850b11a2397c20a840b1e0e3c4c01f835f01f601ec00a82b303aa08dc76482011bce45c2468c037119f0314041486180c2018c25391a890b3008c00b85011f6521360c38e2a8417082c295806100ce018c74a8cbb197a004407b8023002e3aec0d2884d27da14e426984d710b210ac1cb8ff51e0e397c01f8d89112e061c06285710392151c39d83f124d23c4c1fd808290b3019c0308f1910ca1704430484d841621340308067016610dc2818cbb197a233c364484d80220184033820b197632f407b93ed0a72379a231c0630299082e030806700c63a54779820b1e2a215c23186af289d1c262b885a98cde11ca231c06100ce018c74a820b1e2a02cc42b843511123c64231847709b221942df85b910b221741c6879e88c71e5416ac51510d1082e23d84af09661e54479401180ce018416a80110416118c2d487091bda018442688d091af160412e80cd25260ed400680132821213642680610786235a426c06300c2051c7358e6f08fe3f32384c5a9016610ec231820b05aa019c032806300c2015c00b8cb1195e39dc7798ecf1d223bc421288ed036611fc1ae93c30c8a4f247708583076a1e444268e5b1bc6379a2d4c463002216a43848061028e39ba426c07704ba031c38a47098b52118c0308eb48b532134231820b00220b540338061035216a46588caf1de63bc421288ed06ba14e446d87091186396a384c7090166018402b801f00ee031401d87152862098c21b8eef07f2020c0bf818326e63a8a46dc06100ce3bcc0318e9108fe109405d8791076a15ec2c188db1df516a6231801100ce01842d48ded828e39f2461c8c30d91233e05d80b300423a0a461c0b308323fd421b45a98022082c2318539119e01842d48e7b07863a1426b88c29b1302cc21b85fb112d233e16a88cf0022118c6c486c8919f143c05c806700c60184011801f0cd6198435d8c991b7e46b4252847f0ffa233a6c4c061028e324a46dc6390c5520a603180611932325c74983c31d3a14e4357882891af051c74248d1828e39ea426c463002201940308ecf028e39ca414c8c30d91118e231806f0022019c46888290a7221346f686c8909b14e40378067028e349c364482988c60044414884d00ce051c7dc484d88c6019c8384829816610ec3178829006a0f44231820b00220b54033884d21964f0c32290ad21e521360d480c9016610d40338057028e3fb442693c31fde10a403586f326f60cd47f3807728a9235616b87fe91a320a41e88463002223442d480671fda1abc46148d1841602ec05980670042432c31f8e82918702cc31f8d8890ab0904042482988c6082c008806721c6051c7ed481d8af6174a3cfc5450ae11e2612e881c88c7118c1e282d5084a082c00880b300ce0194030805710aa06cc23f8789219642ac3cf843b278619149e490c90b06032ca268eea8f3f11fc414478985aa004410583c5079621540a3878900de3f743cf8fe290ab018c80f81471f49118e16a801104160f142318855028e230a42ac0631f4a11fc42a48c391860f1410582d500c6235480f48c3802202cc266843490ab109403780b300ca018c02b8fdd1f4a3f1c3cf8437036614e43228ff51f9e3cf403b8eea88c70f2c1e2820b0022019c86581471fc50d8e1b1839684170044011801704160e5c059836389a610d2105c3630022051c231820a8f1311fc266885488c7140c0308c9508c5082e0308c9504163be41bc82d500c61e2423f8e6b07961e7c7d4478980c2325416a820b1df20de446183cb0f3e230c1fc84250166019403180571f963ea42028415087606cc7f98f4700f60d843c493811ff618f47758fd28f13030c05d80210f12) (ReplayFast.packedGroup 6 0x18446383e10a6e230c6638c9f194e32ac3cdc1b308fe033412e815e87c302cc0308435111210ec20b883f0f36069448083e1019a32ac41c8eec9203019403089011bce329c12e8caa920301940308eed04ba3b723cdc061193e20e476143e1816610d41fc843b11120d8420f80b900c2015c0af885908ee11fc3cd879507c2136426d867b0a4620e4794483f80c216b441f48c7918e019403085371186331c64f8ca71956326c0d9847f019a09749bf48c78166019403084351112105c364867b0cee327c6538cab193613640d280cd04ba11dc9bf4827817602e49468204904b0184011807b104a36fc6604825918e01ec0308825082e102c20c8cbf0d9120960598061086a209426988c3104e0dfc65b48c780f201ec03b8061191e39746488e531cc20f0ca0c8e6708121b2242cc71f10b24b7238bc0dd02be0cd423b8717195d21a639e8739246e0cd442cc3a702411c6e03786e71026005438d80109087457c1da471b918e02cc033806500c21b7c42c871b0c8618f42d28f1110d214e448084352876142c20b8e55108615f42c18edc90d3018436f88590e36190c4638061107f2164364471b816610dc21d883f0a72181438d485999960f0c65b483f817602cc14a471b918e1b2236fc8c701661abc32290a9087617541d2c53901ff19e4364406f8dce005400880b3002e01bc1e283cb074a03fc3828d8320fe1b7c8348dbb0c8a20ba36fc06500de1c148308d8301ba02cc68486f324560df483e8537086a10ec20b8de681ff0e9400a83cb078a0044018806f0dce037403280ff20ce41847af871b06c6030c82a83f9107e36d482f40ff874a00541e583c500de1b9c40980b301fe1b7c6c1907f0d5e1914854882f90c210ea36fc06f07473be4869882f06c503fe1d286e7002a004442c80ff0186032c7b040ff86c610141fc80dd01660e8c68486f324560df436f80ff1eda18bc29b843a86c702cc011801706c51b7e68486f524d200c4434808487470f2c01880dd00ae3d8483783a30e36415a07fc3cb00620374684825d0de61bd437d87190ebe0a044348f6f1ed203fc03d83610dbe3d72434c23f01ba3424379922b241e1bd438c9269079600c402b801f00420e8c041817f030a21a407f904526a241da434d05926e640ea42cc3a5002a0f2c1e286e7102641fc35783a990ca1b4443443a5802a0f2c1e2801100621b9c0598057019206941d28539086a10ec1fc8411082e36146a38db71b2a3e121d2c01507960f14008806f0dce204c05980570752351c42c888908760e943828d810c8a38643644d8181661c1421d90d51ba6379a1d2c0b3086a0fe421d80571a8e0f2c1e28d811b6e0e947c24db7819219147ca8d95830e512a6c0cef9111201bc3644859834a032401880dd0046005c295853709a6360442c839707f221346ca837d241e3e3c1a78f889b2b032438e4859834a037442c4d818a560694064806f0e0a216638e837d241e39c2382cef910b10ea60d280c9002a0f2c1e28011006201bc37380dd00ca1c1429b84d3099a135c1d48d8106fa371c42c90b29b0314ac064806f0166019400b92370e7a07240bf8099012e10ac20c8415216a36e412b90d087531b9c29b852b034a004406e801500ca0ea47bb90b3030e46241be43a98dce14dc29581a5002200540328023002e0e5c1fc842b109a3dfc23f83a88e0b06940648031094e03740598065086a0fe46c08d85080a36547c090c3119e384420f83610e061bfc38292370f0a1cfc1be927d07c136560598ef9087601bc6f34d85816610d41fc843b00ca015c85a8f772786191403b88cf216e429437f842704c20cd26c0c0b3087610d40378065082a42d46dc8de6995f32bc07e4d47834a032406e8d0904ba1bcc93f922b242a20041d583a7251d0e960648031074a01aa657c45709b10e960c381a501924b5a1d1c07703aa0e9438083a326c11c6e06180310046005c010856d01fe0e640fe871b07f208fc3818160874b075403b80c30e021bcc91592150dbe04841d280ab041d20eea1c883a91e7061c0c08f588dcf004407b93ec840f00dc03b80dd034a233c06287030dfe48dc3738335040e48f242cd0d30166105421a88590d91218629c86c8907f434c77c80b30c8a10dc417c4110d911906031815086fb06cc1bdc47f024103fe00b80211b6e15b40ff8457056603fa07dc3d11c15005600a801100ce20bc83880fb20d60dec1be82550c8202cc00b809900ce36140308cbd0d92141421a464186fa09540338d8500c232f48d7437d80ce36140308cbd017602cc00b80970136142c1be90870d92190414a437b80ce018c80380dd00ca418c01880570046005c7b38077018620fc43087030102020c11f83f911e6416c38081d50dea1b8c38c837b01fa41e422b839691e7005c010928a90c3019c031900701ba01948319237241e0d3c83a483f80ce018c80380dd00ca418c05c801f02fe3d5c0ba8321069e41d40d8826305ae483c923872481f700440338063105e401c06e806520c6005400f8d090de648ac907907501f605fc41f93731ead20fe0088015105e019c07d817f00ca418c68486fb0ebe097406580b3002e36021bec3d1082a41e207dc06700c6401c06e806520c6342437986f50e3249a4065803101fa03ec22b82b3107e41e41bf837d01063d9c970905b0dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4a452c079257121be05b823700520fc23a9c90310de17ec47d81eb048e1d4c3d484010702229242dc275017d212642d81eb1091230636a890e914f01ec03b86030bfe23f495987f70f5210041c088a690df240c2ff886e917b091c45e8400917f0cb41aa48bd8eaa1eaa439c07710e623fc0f582468e9b07ac3a68246909b05bc426486d83ae086a428c6d310d51d363a987a907fd1346268860110a1134642d807709a21d3443685fd0bee240c43892b303d622c696687f890db1d3403b88bf10da17cc0f588bd048e4be4959474d8bfe181445f44d19162134403b81eb048e1d343f792b3113217dc45248b5854e0bf2268c4d111632124302885089a316f403c807b00ee07ac123874f0e9a1d943eb918b0fde157c2b192b30c9e19441c184e305761b5c36d80f7116217dc48488c911c2134447748b1916a22c445b84d11181362613582209a6b009400c81fe8eff34d4000800d0efd36160eb821e9b0319c42d34d478a8e17d42b94d4181961b82672cce5042532be0188d4097570d741d84ba59c7a05524f6c0d30139189e13a85ed0c4d1b8691786e0922b0704292491180a2046a480c385114523ce07c83851a49237e47993912085236e280846e8b8316f42e048d791a22eac3058bb091a3183c3068ba4918f1a742a285a09187092c403489793ee17062e08a3c91130e141c189ec89d703cc275488583aa098c1064869819e489a42cc1d903f9213622384f2907706ec99748298cea0db4413c551005520962c49158902717b49be478983be45e238bc263059e0562382c0c900d51b9e2768524863b0c7435943e98bee154c1f485f08dcb245449181eb122d1b8e2828fea8dbf00c4065806a87c709ac10e4163a40e059a01fc583280d0056059801723f6025a008c6e700c6018401f80150dc6004474580b3086a0f140b18063082240120b1c3c50e2e0f2c0318061193202cc21d8de720150046371803f10260054008816300620f141e5871707c61b9436f806300c2326444486c88dbf0fe438b806300c2326403280570d8e13f4a1d8411080e404c8178f4b1ffa40a436f8077083e1e2480c46e587c6105c1e287170796018c0308c99016610ec3828de7205d0f8e059843482c71b8c0598435002200fc03180610dca39440c38037192e1b8c64c8015017600841fc88cf0dfe1ca43c28889104a104427e84071d2650ec74b835d1d12107c1f180df0346058c2eb8321047920960308063192e3264364471b8a16067a372c03f0dc600540308063192e3264059843b086a1c1420b8e931bce0f0c74e46e3807e005400886e3078a0f2c38b80310a7214dc295806300c2326405986c91186434c802902d205e3d2c06481a90c7e1b94426471780c63be46a246ed84ba4732371c06300c200fc64c8813002a325c43090d310511026283847287c3197432b84a4874f110422d4363806e2132037c1d5282100fe3738813007e01bc1b143a38dae1b4c4884363904e0e8a037c03f00de1b9a103c4ed02ed01be2028362807f01bc373801101ba0054059806500c2015c38d882507c21b8c0d286ed086a0fe4205803f1da63b9472e825d019a061c468926910b100fe059843508160fe40d280dd00c2015c1ae803f07860e9c2878795040e02bc052842710b249a44678e67278639a2103c0b3086a102c0308207191e10247334207816610d41fc81a500ca018402b8187018a081c38b8edd1d9a09849e18ede874f00fc1ae806500c2015c41d847f074e39941038eda9077069406e806500c2048438f9269119e395c72c8e6504ba109441c479b894a1362376c8250dc6008c6df80dd0a5614dc26986ed06ba00fc3cd88970cf23624430479b834a01841fc840b0f360294212884d1cc91e6e032806100ae1e6c76682071cb11e6e0d280dd00ca0184066884d1cae1e6c73246ed834a01940308ed31dca3c3412e80cd08fe10940af46e380c23ae41e18061193e3b0c204c409004636fc0598861086a515c21d43e1802a1b9c03788250e36204c00880dd00ca018402b83e11076107c1b086e31da63ae47728efd04ba069406688de8dc70374032806100ae00fc4348eb11d663adc12e81b1241e0b5c376871f26ee1c6437181d5110a3aba434c03f01ba01940308057034a21a47718ecd241e0b5c131871f0dda1c6437180c503aa39647628885a5c2475c46d4869834a0f0c06e80f7017202cc032806100ae03344428edd1da21abc12f883910d211dc23f81cf038e3b6c2958187086a13642918e57082e4c2a442c0cd034a037405c805704ba1bb441c847708fe221441fc5370a4d20ee032806100ae3af476b8f091dd23c040d283c3019a097416b8f1f10d2073c376852b084e4f0c79043e1802a1b9c03788250e36004406e80bb00ca018402b802107c23af476b8f091dd206941ae803f019a097442c91d524d21b8c0ea8ecb10764d4411a8ea7064206049b3483b847e093c92c8e6090730694066815e906b07e42bb43e1802a204c41386e700de209438d8011016601841f08839086a222420e86c50a1613f4a1d8e551076133c3ca847f106920e641380610a7214dc2698839034a06cc760483990721b2420f80bb004220fc9108fbe907f02cc0328061086e36246f38ed31d723b947868f0f08fe235a41cc0610d8619e465b841d112d0f8620f80dd00ca) (ReplayFast.packedGroup 6 0x1f8275ac2750e0d32567598679257a459c1fc823f0e0e02dc05e825b04e609a413a817907ee009c00e837706d2046c2518577049e101c6f38c9d192a332492d8cad192249cc91986f7006e02a2759c3f706ee0da42b84eb1a5621fda757c1e703b215ca751c4cd09353a76337866309353a660db80eb02ed3a5e40887630f5e0ae4329845c9d2744a48c693409d0f0d04a074b998b8e15147434b79a31a117a3cfc5c70f3d1f765bc8c3b18c2260c5cc84410a861a242f080f90fe61ec43ee845f08ba0f042c24e778b6639da748cbb51cee31ea745cafd15c239dc5634e878d2a1682742c76505792e9e3068613174d3a0e2db8e7696f318343098c6095ff18343098afe896312c425d8b789d0300ac1578e7f88a219d273bc5411cee4f7a73cc441253e463422d4e738a8239dc2ae4e55a5fe1f2a45fc227051e0fdc01188bf080e35fe35e86c90cbe10bc7cf8330802f05b400b4ba5974a054a0b6ce7307ce35fc04a84fd2696066c0b6816b1cfe08941348e791ca939fe11e80bf03b20a3412c4e7b9aee0d5273cc05104b1078e95c81e3254539de97685de9ceb00840ec83bb04b139ce27e816f228213ca738cab30bc12b7657086d315b939be1d585848bc3150c30985e09cdb03e49a04bad870645da00bc0171ca523464688bac9cab08f405d802a9ca713f4683c4f30cba1aec364498986124ec248ec76b276124361c8890b83ea15da00bc01710fb055c27e86bb07b226244859223123a257c95e842b1ca621fc71586c90cee197c32b8679060a319c43e86d30da224344cc80f9182121f668386d718fa2dbc2a0887c9a0f2db45a28c13191a266c14d92b9061203e43b987650571319e63386d30da2321a633d2a5191524366958d210d9e34ca485c6bb09fa1b2433b842d1caa10ac1d1c3a3121a1b444854ab38fce1fca4c4c4fd0d761b2433b842b00ad0d9636886d71615015e4c486d30dae2c3200bc017081613f435d805701fe0d9243ed2b925fe1dd21b2c91d1ca64af4911815707b20d9443e8d071566319c62d4e5998be1b4462e4c678a82177c3fc877925722d7c3688b5c98b7317c3698c5a956731ac3688c6890fb13f435d8dd4906331ac3698c6686cb2acc5778af10a82177c3fc8779064e0a5c14e8aad060a1a6472c4057802e13f435d86c90cee397433c867704560cb40b9801708160f9c1ec83f9047e0d9472a802b0182036406b842f005a096471581e900a21754418887d00ae4d22735c05b24710d9633b83649cd312d425b8ba0913b22742304e678b7a4f7a732cae10da22b7a00bc017081613f435d80ff123a10ec683c95f196533c613a864699670a3c0424c8f8da2266a4c4cb0b0da22c224afc01b003208f405e8174923b02dc05a823d004a05d243fc0e50235211625a84b709522e22404c9750da225ca042d2e704b1005e20584fd07ce1aec1ec83f9047e05cc197832d04561b2433b8679002e395401580c1005a036420280d7085e096471581e900a21754418934910fa015c40480850e0649fc4228187123921166c18d7924a2327a404ccf1191e34046838ceb1f0606d402c884480af03e402b88090a82177c3f987d70ac20e0c48d487d9a5634846498d331a3606d402c8267108b10a43189230906336447038e471a0a37946658e4d0352097c02c84290151202633c8677112e262a02bc6790cee26244af85bf1329005e32b867707f2005c031806502360c14202887d1966019c032806100ae19dc43f8e6501f22114418880906120042732cd2b1a42349468b8d27192606d401d8263084a030c054487f80ca018c6788cd319ae339c07c82d7106121f643f86d110f932ce36c88ca901301940318061101220c46598ca705ae325a730d3010fe5397660086d11805396e36889869cb32bd472bc6d115ed39561138171017d394e13993730372007c05f4e518ca60ae2715c2750c5138863408687156137b625a84b71589378e43886c89b8f14149fa4dbd8d7a4fea6ddc1bf24110d8e06283629b6f0e049ea4db580ba4de2686c1b324b92cce12e8b3290ab00e442a48f791ee34326cac1af27f135b633d93e49a2703648f24caf8362486a272c44309c92036066880c9017017c4054809805e2022481c4ff1205213627d884c8dcf06ec37342078376081a467c037119d242618f909291ff06f468948fd81aa4d3a47dc27926d122e627f88b8919317ec960407581aa01d20b0c0c302c1229e068835891231aec35e817b004e1ae40bc83f703720812438c6bd00421ae46b648638bea4bca275c1bb09d5214618f938e909706ec89648498bd645f23a9c27122751d36475889111de22949cd92b28c6f17fc2f985fd09a321bc47d43ff87fe17cc42885f511fa212c268807700f617e43a6887087ff214443188a707fe01dc03d85ff0bf6212c31b81fb1ee918de2fd85ff10910ffe428886310962144464875309a20fe436386c30d7e01ec03b87890c6e379c1ff83f10f460dbc2d287ef10be150c2ef48f18b061b82453c84b10a223fc06988a69183230447848a78ea6229c43184d10bf62422487c6f90e7e14c40e4490987f2026c025804d0086006c04e823704e621240bf807b1d963f0c84a8caf20b9240e0b784f491ff212c42880d309a20fe446488fb8136238600e83f091931d4c453c8a709a11d4e268807b00ee)) (q (ReplayFast.packedGroup 6 0x334a4c4c989160e2c146ea84f9255d26261ec89891baa13e44cf92a10fee1ea46378385080201fc53186d514b531be56a86d51599267e57e86d515dd26265308afb073e2b4a19dc4d10f1205b41ec899f01f20cec36c86d1154a2f8c6378c6a90e70a9c1a08330867703e436c86d118e64a843f987f90eca1f5c39b8755131221cc19d84f9152e2f4c395c1eb12010cee19093e70cba349c68b8d2b19a613cc02f842502ae0cb40c48d210352031419d82630e5531ce54e8c5f17b631be27c807f19a64f9a4cfd2bf133e1b4456a8afd073f01fc1c2839f254131062a08385254207ac9768560916307ac03f88b12541306643786bd086a13e46ea4c0b8f521002602c8e107e200a441ac37706d220d25b6c3970aed2d8e026809896c34ecc15d4b538fc21f8c3b587b516a60aea5adc04d16012d4e329845e9603034c04c4aff8f6a11822efd3d1080108ae00b85df04560fc41ba895f09f22c024afce5d10fb1b5436c8c148bbf005c2ef822b8cee257c115887d051e0fc400e81ff1aa210d2389c38507f9177e389867912be177c4eacb0319161b5463445df8e2619e44af801713aa03fc1ec828f07e20ddc1b4857703d20d641838b0315d22bfc15e87670ed21fd43da85df0c9e150c22e8c63096a2ea2581c6d911e71b4451b4713802e03fc38983f1004e00741b4811b11e631d46458b0517c226541c286d501f234944af8c6891e71b643688c6b18ee2c1c5f1899711e6257a389c71309f2257c32e8b0189e60cb496349878fee1ea41fe47138456089c00b80ff07e2009c00e83690236261c574871315ff03e44c2c99d0daa2612389c3f106d20f6457f8c5d17a231c42a092a1070a1fcc7f086cd0d963f5c7f283290e260cb41ba86bd09e63a1c3628b3b05321a343f3843f18521a6c9fb4aff8daa31f45f492a1070a1fcc7f087b10a5a1182574cb0d0daa2bd24c3c22b044e0f6436c86d115ee2f4c4c38c5f070a03e49508d250fe64f9c3b284e913123a1c59e487d8b96275443e824b27e215ca55ac02707e127562a285c50ae2266e1b483f0932715142e2857292bf13e49f3493988aa05cc279487d8e26191a416c935127a24e41c292a1087e12b4730482b926a24f41c28e728e9b1a6c2d045dd8d7a0a9c9ae416d86de0fc207fc4ff010b05bc68340178bba05b42ee84fd0d7603fc00b882b010a177427e86bb0e9a21f4279865d22691d367668dd51da61d32415c0850bba13f400b899327ce19dc76a8ed30da223d2042c5dd09fa1aec07f882b0bba13f435d86c9051e1974279895f08160212415c5dd002e089c729899302e210bc05f882d0daa20aa4c9c87d1ca526461ba83f69317141c202846d0892111c1fb4707816e1c1a4c1c5b9147125de34d85aa92e30c244ea494f8a2e137a4a0c46d08de0da44a748bf8a2a30623eec3690c6713542364017802e17762ee850b012a18cc7658cd902fa066a319c0950a1635fc35e82270d9219dc6028ed316c23b5a2eed167117e4af475a8ecb02f232542ee8bff1dba140c31986d312ea2fe45aa815d1baa19843348d691abe35c42d58583181518ce76e8c1312e22d4c5fa815d1baa35bc3658d708bbb325445f83d90bba015c31986d30dae2dbc62a8eb9133918ce4cd86d113322dac75c8c508bbb22fc64a87dd0cee3b2c0bc8eb5257a35fc8b383d9226a10b489c86610cd23b0c2d585dd0da64aac4a0890d09463af43198d77195925064a089771306264c4b18e83131d260e07c898316c630b45d18c7302ba0eac6b4498388824a843f987f70f621f3422f929f070605745a54977988631247418b9492832bf458085af1d15177645f8eb5192a1f7433b91350cd24af48b386610b5644e47618503085a3b2c0bc83d912824aac2ee890d09463af464e8ca9197a160c4c845dd93062ad4220898b0bba4a843fb87cd09be2ba428b897695d3110407c845d094e14ea55acc41188e39dc5c8498399123a445da8c830b6631ea4a0cab512822ba45858b0315fe465a3eeceb522ce0f64766883113063acc5cc85ad16b61f743698b5f187e261c632815d1d624f323eec7dd18dd2d6e36a86db1337266c6298eb916d90c9e8c78326930739d462d92a10ff21de44c186d316be30fc76d898693072d6c4c18c3b1db7057495c4e758daa1b6c4cd8c5316da31ec0ae8eb12541325645f8c951d960a3c20583f71cea3b2412c48bf8d7a3b6c45f8bff0a06375476ecedd0da61b446084edd98261b5c60a4bff9dba1b4c36a8bfe9dbb304c36d8c029db71af445f916707b23b6c28191391baa44d402b8c670cae19e476e86d30da226646288c7901f211042ee845f07062eca76ecedd0dae31544ce8c7d088203e495087f30f62117c76fc383176d3b764cd8c8d18a631ec07c844125421fcc3d8845d094e12b424d8c329db73b4476cced31daf3b5436986d118d93b567698c6f0dae31c2769c6d50db61b646464ed1880e3752418c8311d9f1b5436d8c889d9b3b34579caf30da62bda766c6d50db62c2a2eec7b30f5a1fd48c585dd0d96137a765c0bd0e0d3b2600e81fe9d8b00940be4c05980a35fe01183f696c3142c2168b6103353016285842f1afe2d860b480be931730144c58eb916c13b0e2658ec18d2e126a75ec679226a10b43348cd1121a128a344c5430d1239c275cc15d253e463c95c4eb78f6a) (q (ReplayFast.packedGroup 6 0x1fcc5f047a58bfa17ec3638bd700fe1e941bf8b9e8ecb17fc55286d10daa2a8c3f98a90873f2c1c36886d5160a1fcc57842b987b20e7c15c8765188202142ff85fd1cee17ec3f7898f117a1b443f9898c922f4e7c23047f38d8e135c29d47ef8eca0e7c15c80850d8e0f6403f87a506fe1fba3f5c7eb0f1d1fbe2fd89f68ecb0ae41cf80850bfe17f473b816d0bf61d944b4896d0a8207ac368893112d624fc4ac894907060a6434688a30fb21bac21e843f1d8625923b2c39f057202142ff85fd0bf60f6407c87650fde07ac32983830fe624f43688b748fe717f42ff87f3127e2c4c5b98299191217823f9c6d10bfa2dd23f7c0f902da0f6463a86d117b224fc58f82990d1a1fbc3f985c91aba1a5425386b308ba0c1c48e87b68fe74fa47388bd48fdf10f421f8ec3177d1d962fe85fb17b607ac424865381f22d4c451455d95fe1f8215cc0850bfe17f473b839f05721574368893d0bfe26aa2aec0850bfe26b215cc5fd02da17ec2ff83d90fde245c15c892f127624ca15cc3850bfe0f6407c892d0da2261c9e983850a8217fc2ae85ad05721fcc2f089a685731d943d8846108be129c32986b7060e0ae24c3c98714fd24b62ff892d154124fe15383410d320c543c482fc925b17fc1ec8db714e9245e2fe85ff14f629f42f087f30fae349c53747ef8bfa17ec2ff8a79153a24b454c80f90bc21fcc3d886d1153629c41bf917708c2117c54284a7087a3b021cfc0850bfe17f473b891707b202142ff85fb0bfa39dc52a87ef127e0e7c4de4a57803635aa4dec3d90fde17f456a86d1127a2b4a49fcafd0da22bec49ec5c91a411fbe2fd85ff127a295c3f78945127e24ee2f087f30fae24ea3f7c38500fe10043d187ef138a17844de4a57927a17f456a8ad10bc21fcc3eb8d27157524f62fe85fb159e2bf457c893d0bc201fc3fb87a91585238634e86bd10e613bc47081e50bba00aa52ac0850bfe17f42fd83d914ba295c531838514aa39cc3688a611a431a5452fc31f0d6529562ff85fb14ba15046908a5f0bb21fcc3eb855d0b66295273bc6c7048d39d656a86d115a52b0e200837f158539ce2e486d114c11a4614c86910dd539be2a186131cdd226e2bc857307224b9207fc0111135021604280ff09fa10ac35e8dd512bd398614c82b69cbb4ecc15e4e5789fa05bc279866f0ce6201c2bb840d0335394e3388806810b03fc27e80851ae319e49f3422b862e4cca042c0ff09fa08ac042842b1ad31eac4c2c82b130908ae07f84fd045635a43d58c8b0daa10ac6344d698da21b642158c6a9a571a7c098849e845708ac07f8d2b09fa35a46b88e571ca607ac21584fd0f5603e472e86d516760a6415d87670fbe228c1c18b9a9cbb2d1c14c82bb0ece1f7c76f88a29cb71eac54f4e5781f20f6472981eb27ce0d0432b8789254222d43f983071d09394e3d5842b153d35fe1c18b9c9ae313f43d5842b190535be35e8dd518f935a607c86d10db235a42a086d90da235bc0f58d710eca1f5c15e86a70abd35c61ec87f3254135be2158a969ad310ac62f4d5f8b921aca695c4fd1a561af46a8cdd508562ba2695c6d10db210ac57b4d278b664f7a690d22d14c5336620093d10ac132561c2807f0f4932263f98765057530661c08b8096e34c644804ab58da2250a54fcaab0daa2a5253fcaab0bc22a7a4cfc1e9132525fe1c18b7091634c4c3b3484987062dda3d5c67727cd1e9607c84010f4a1eac3d8873708be4b4421e815709e520d6014801d10691fe636c8e568eab1b4457e424789a205bc0cd418d8cba1b2207fc18d048e1af43aa80ff12ea25cc36a8dd509f225ba3aac6d101fe25d2123c18d045630141ec833b1092091c60c8c0c848f1af41ec88b125421fe43aa897f1baa13e44c481eb048e01fc5de86d51771262654186d514fd25fe5408bbb12cf07ac03f824691633064603484987b208ac602818d0676306456f433b86762124437c6d1181d21263688bbd150622c4604433b8da22b820c6c22b180a1af41ec818d01fe0cec4248995132e375427c86d51301212607f86bd109221bc6ea84f9117a4a843f987d7126224ee3728900926325b436a8966917b263c36a897e90df25ac4c68c411261212635e8943128a375427c86d512750cee07f818d045630143c4816d067620b636889968dbb1974279433b87b20cec36e84f909fe20ae36c8e5a8dbb4f9c32e84f302de1b44499896d1882263a19dc33b09fe20b449e882b0b5a16c449f85a50d3621242d3433ba7ce197432b865b09e605bc49e882b0b5a16c42d3893e831b08ac55a8c0511c21344437878902da1af41ec817f02360cec4c480f90dba267c27c84e9031a21cc547838519121b5454881eb00fe22f2644caa514ee01fc9888766951f2f3436a8be2933f1af46ea93e71546267c5f04a77954a2a3c5a047138ed60aea36ec0f90c5e0f6436e84f909d221cc0c692a10fe61fdc3b287a90e26322436a8b1d151e29da644ca7d16462a3e0f588e985320aea366cbd10daa2fa20c6c3d918ea063436a88e9151e01fc7a286cd1e7631ce1a18f9e831b31cc54e807f1e8a14c494c818c990731f436a8c5c98eb2f2c36a8bda8dbb4f9c63a865d1a4e345c6958cd3254213cc02f842500ee1fe40ab832d0e6e06246908531018a06a436682630db931d635e8dd527ce2a6c5ec899f80fe) (ReplayFast.packedGroup 6 0x201c00d8029072e15d24c4ca7b0bf6172c4c48abb0ae52b6661d8bcf18c22b461ee85e0959f2f4c54e8c3e8c6f18dc76c84ff0d7a2952561c0f703312b061bf9176848f05bc27f824709e92af670b87ca956b07645314a5d8a8a15d2518c5fb1325269e2fd85788c6f1b2c4b78ab50c6e1b644cfc959133e110436a86d913aa2edc25a837f134e2acc22d499f8db21b3231bcab512de2a8c4de899f167629dc61e8c6905322f441ee8b9b06fe31c434686d318da17ec55e84af0c6e24c44c985c50d36015497e8a3103f118de6318a5d0c6d2af62fd83dd08b61ecc3fa86371262264c55dc05525bd267e3688c3f08821b444ea8b3d173a232c76a82990d0e0c2425c83a70bf61eb43db86eb0ed6150c15b899f18c92ad64de895e87fb11041ee84b506fe116c1fe8ab38f4e1eca551c31315430d041a94a9d888244c254dc01b00520e5a54cc6790a8a4d6a465cbd306fe2e72441c3890aed03fe07f88830612232a542cc0309762e0253fcb3b096a2c6253ec309139529ee338854b11c129de61e8441180121164228ac515ea12d456f4845908a37b425d8abc908b2b0425c8ad689632c9425c8b16802f149c00b44af94ee211425884ae94f3008411880be94ef29ec53c8a7694f72fac60084b316f529e625684b9170929de5cd84ab185112be5f684af16fd29c634086870d062cfa157c26901a20a52156c2ad055e00aa537c3f70839298e134823694bb150c5594a598d0a1a1c59541c981fa479c0e44a558cf24eda518c6790d7a0ab42a5867493a30c7c35b49bd8cf21af428486c90bf625bc21949a797d226961ee83fc931f171c9e2498d821e067a4c4c5711ca615e24c3d1570b4d260605e81c1230525be33c86010ec9253e221894e86ef0ddc2b8424789fe091c3008e5690531af401582ad105125961b483f492831eec3e447dd8d021a1c5a0439f8c9a4c62011c965002f005c27d839f088e13cc2158022873f005c27d86bd073e25046ea85fb09aa24ea1cfc39f13a918ce2ff93e6873f0e7c00b86330fba0fca45fc513117d1f7628383f706ea1f72319c017088e13ec1cf86330fba0fc2319c017073e101427d84470c6525a60f589a4873f0e7c4b2c94107e5256661e86d518a925062ef80168aa31a742a886749273145c2898c2891c345b4198484d861227422efc67b0bfa141c9f344018a2e308a1cfc39f1386005c42685df130a19ec27d93e70bf617f420045df873e005c2ef867b09f64f9c2ff85fd0bf624ec2698a9e8bbf005c1cf84fb0cf64f9c2ff85fb0bfa177c47081eb0a8219ec27d93e70bfa17ec1ec893b127201fc66c86d50702134c5cd493989a61b32470c4fb0cf64f9c2fe85fb1276134c64145df87b22aac5f48c7d03d601fc2a08cd907022eda1cfc017109a0e7c2ef87558da225122efc39f002e13ec33d93e70bf60f643aa86d10a8217f42ff8ad514c601fc56383810bbe4f621cfc017073e13ec33d93e70bfa17ec426840110550e7e00b84fb0cf64f9c2fe85fb0da20e7c200c4d312750e7e22384fb09e619ec9f385fd0bf650cc2ff815712720f641cf894111c21b645e98a97167a01fc0f584009283150433d93e70bfa17fc36c8bd3152e319403f81eb0b6233649a183790fc211cc39a80f7031524ee27d844708da4c3c1b4893780a60e62499c5fb180924c62fd85450b8a15c2497c69b0ce920d672e88a280470fc40148023003a134c4a0463798e2178463140858bf620d200bc6370bfa005c35e8ed0802f005c042833b12bd24b645e93dc923b0e0c9ef88bda7721f82458c37f1cf1005e00b80850bfa0fca3f9d1e311450e7e63e86d918bd005e042833b002e19dc1cf86370eca101c6b447a5896a0e0c22d47658d7a44f200bc0850eca005c3d24765873e021400b833b0ec91fbe55a89448ecb1af44c286cb07e6142c364914507ee00a400e82010eca2a7c64181eb1b460e0c5db87a38daa2e6a3b2c6d10db2317c5ce8a9703d60e0c6d146cb8ff22ba2329c055073514b61c2930c873f021400b87a5002e0e7c0428653127e14b436a833b146114b61ec8c4f18ee2c1c22080f914ee1d843b4918b0f6a137c22e845f0a5a0e14635842b17c5194e042839f0ca61b4436a833b18d1194e1cf808519161b6419d8c6a873f18dc3d18637002e10ac329839f0d7a1d9436a84071baa396c5cd86cb19051d9631b80170856194c1cf84070eca396a3d2c83507ed194e1cf8085002e0fcc21586530f4719e4a2d46538db21b4462f8a9703d635fc3294017810a005c1f947658d7a101c6ea8d6f176e1b2e0f583830ca50e7e35e839f0c6e101c6a84637810a0fca1cfc0850da21b6457b833b88560fca15cc6570cb61682042c2b9010a0cec60786d10daa30343f98bfc867702142ff85fd1cee0ae419d89750da21b544b987f312dd0cee1cf808505720f6419d86370a821b2c0f5876500fe33641c08b7f17021b543f98b7a8ecb17f45de8bbb0daa1fcc5dc46cb8bfe26243f98a808c6f17ec6048c070daa1fcc5fd433b857202142fe85fb0bfe0f6419d440185320c2445882b6873f02142ff85fd1cee0ae42fd863707b229645648adb126e2b8456c807f0a820e5455e838108023e4c3d186cb279d0ae604285fd0bfe0f6473b82b9073e265c36889950daa1fcc4c0439f8bfa1b1c1cf87650f4a32545f18a8f0da2)))) (q (q (ReplayFast.packedGroup 6 0x22e0b7833106860d140b788e101160cf249fc38316e924f61c185b31259091e220844317d9064621680be802f091c0c8893d002e3962480c1d9234122d603e819e848f005c4ea88b5127e24f412382a7052e005c48086d11dae2a5c59e85df03d60c245e9897f14b30e045ce497f9a420ada49fc901116a24f412382a70cbe0a5c00b86d112be3b5454b8b3d049207ac1848b7117a5240612382a1002e1b2a3a7c1eb16c2228a32ad17f06b1091e123801713a9091e32a9199116a1b442a0893d0caa24fc123874f152d091e00b887302ae3b5c61582470bbe110c5e983dd1caa44c23a7c97f03d622d42a0893d0caa24fc00b8a590da230ac1238b3d08861d3a1cfc39f0abd209e34d86750de3153c4134655802e19544ea46a586260d4a32ac8b512fe24f400b85410caa2404368895f048e1a9454b8a5b088207ac3a786f11679240632a88b5127a24243688a5a8cab150445a897f127a005c53c86d112be3b5c1238655049211044808b3d0f131a1c3c44a798a8222d44bf893d002e05bc484887315f6296421e86d112be1e2459e4a5b980612b4615497f92fe1b4452d493f921224fa532c5510055296e49e8af915ed25fe49e801715f22bd2378c3410d3e1bc2484c16f1212238249fc44715f524f636c88b5802e22d451a490186822402484c16f00520cc41a284ff089a13dc53c808b07e1240632b86f0916b005c36a8a528fe70cb41a98355060e09f468782b68fb30e144808eb7074d1e163c286fe8f130a6418486eb2776156440782b70ab61aa23a7c2990612507a378c3130f1109262fe8764802f21444848249127e064435e86f118b22cdc6118c5f18b62fec21f8c651796467c5778017186e0f7428b84df0f9231b42a1893d18ad1cae34a8d5e8de309240c886bd0daa1b6c6168c77181231ec6328bdb0de2005c62183fd17451bc663b82a106362b6c163816f01ee2c4c62142499212214412444a9a73a117a124c4a9127e0644124919f116a14843a786f1151e2a445fe8c2515e230e41c281eb0a2e0e540fd909a8de324fc2548249233e22d43a7872b0fb22c745328aad16562c941ee838503d6145c22186f111451f6649f84a90492467c45a872b0a821d3c2908a930046064434681fb0fb20a644b48a5b088225fc3f94a5b97722fac1ee8d268fb30e5452d8acd15ae32543ec472b8a822a2460b8bf116622b9c3958693087e31823a7cc2b18d630fc57b8c0308861d3a549caf310622ffc5cf854108821d3c3698bcf184e2ce41ee8c888e9f15046158a97167a2f4c34981eb0532478c4804655990631aa124c4a9127e1af42858c3b10622ffc2a08bc3173e11048cf8ecd063e0d6413e82490da62a4c6138b3903d631b43a78242849330ac54b8b3d18de1a4c0f582990e9e1954124876b00fa0aec07b819e978705bc57d808b0ce60cc4470834514f112a648484a8977f07ac4d644a990a21b5449f86bd233e304c632801717922efc5e18541178a2f5414c84a8978b1b5459482991ab92f0e36a8a4c89531b542a08d5d09522f0c1fe8b8a895311042a086d50d2612a45e293bb07ba21225dfc6d5177e2b825e4cbc915da308459a8c4f17f20e1414c8693095210fc2a093ba9abb1b545f78bbd07ba2f12609c6db0daa3b347678c3318262d1414c85410d2612a421f93bb07062ed23ecc441070a0f7445187d92316137c2878023070a0f740fd90969aa31ed41d34d278a2e4282690d3b3114532560f589b89913145c644497f870a25fa620ceb711452f16349844318811bc637887d8917b22f448048b58cee064427f93e70c0e214400b472b95ce1cac5e247898f1222d2644cc6d23d9320e61f8bd314f6300a637cb3d185631bc57b4c7581221c6a481c3832775005e0b78afb0ce60cc41a280170a4e240a484c509121131be2218c6d85321a4c3f34c41a30e44a2484c9090cca3102632c50b1875318614c91e29883043c26a846e987717f46ea45db8a82176a57dc16f15f64bba207c40f033530a60f593c6980b4a7c2ecd3ef0bb12f5e03380be96f7117c75b93dc95b307ac7304a9d898e357253dc3dd070a0e9c3d989bd8fea4a824cfd1f5077d26261c283a71d6e158a31bc385125906460c8863712b30a8457c4247987e1b444ac4191933e26f4508824702de055c49f899f12de19e418f885106b20d4c9aa826d131217ec9f385cb03222dec3594989863e20c45cf8a9d08821f243d8829501aa052c0a980f7094e1172123c93f133e25bc4de8adb048e26244188bff173e110453d85c7063e21441ac835304da0d1414a80d501a2065c07b8e3d02a6129c22e87b30fea2b6451b4acf8a4a127a53dca7b0cce297a54ecb9f159e2a743698bce95b31b4c56c4b9f987e1b4c61d4adb85420c6c56d4b3fa5be45641b38576933f26f436a8a19133e25bc12386370cf224fc59f85fb27ce26240c88851173d2f5659183fd16352efe36a8c6f160e0ff45634b9f967e172c2fd9355063e1acc1ac8b7b8296198c6a58572967f1b6c36a8be718a63b3c1fe8bb4963f09e49fe4afd8ae201540fc499f937a267c8cf895e933f2bf436c896f233e267a589c3dd1d252bfe98f819a95fb0a840b78807021a0b22123c2470c6e21440b78afb9302149a4a0c94122512be618c933a95d3113c33a4adb900e0b1255dc11703ee0b2253dca7b11c2) (ReplayFast.packedGroup 6 0x2fa44588c54954b02d42944a9588564c7a549c13111564c14548c27704392a3e13d862c951b11fca1e48cb987e300c46583a695170f0c78a416b82d613ca544c6d513e92a1658a8b17096e2c6225ac9ff142e12d451a4107a28626040834a818d3a242433a4107820e0b1a53fc0ef0ce929ee34f8e7e94cf15cc33882c494b7187c11a49bd8a8e4b7c2b9498185460a9401549098552242249fc04f1b4d24f65398a95096a2a02496c1bf02a52426155802a909f004442748bd84f20872325c05d1dd5116e325845a9173145460f489d8d3e114415586748f97300c44e8af682131424225802b021211ba3bfc7cb0efe2a12455c69f235521be08682ca900b19cc17e47e5a60e13623ebca7f164d1f2e5db8c15096a31c23bfc4b9096e2e72074c05f0efd039e07380e90ce91e2634087e4885b0aac17e44198a16488207fc0bf0112371a048c5f90d72022e28286c880432a8c1238021002e1414253853b12b21a8c4c0842d0856201404584b915ba03fc0c883430121022e00b8505094e14ec4c0842d011602461aa82690f1235da045c3430da222ac0c84021802e091c215808b004221446334021802e141412384a70a76022c45c842b1302143c216880510de2144010865f1dba1d9445e84190882066c91f89bd02ae03dc1c18b7909c1008600b88b900421f2c0ab88bd088226f427083830f921f5c7338a8b1145022e00b8505094e14ec4c0842d0a5205bc045819b0cbe024420c8dbc80430cc401088e0920f1a6c2d1486f8d7a005c282867d0d921064086819e87473f1415b42478d7a005c28282470cf61b244838607074610c49eb816f233221ba483c3a3100b1af400b85050cf61b2429d8413130211b422384451009238e3408687168922a60b784f690df005c282853b130214a2402c5292679008601093648fbb1a840f247d983d626aa38dc367077d19fe21893648ab316fc2dd89fc89970f745e043a389a6005a19ec0111151091e55183a312b2132c19e824710de1f743688b07154a2d0462781eb05320c2422085588997005c28286bd0116197c364824909950e8e19e82470d46319a19ec017048e141435e86d10746238c14b865f05420a9c364824909961f6419e8a69166a2ac438d8b22867b2014220833d0cfd238e1d182470da22a8c00b8af901161f644718b3514f610ac59148e3802e201453d8441067a10ac56a4805951a2bb40f58309053225fc1c18b948fb32b845948a8306120a6461485bf1701103e40886a88747091c36b86d107462a8c5a243a3848e1a8c76e86d70da2005c28286bd074619cc32f82a10d922c2c303833d081e110462943a3848e1a8c76e86d70da22be40458b0b0746314a33fc4410a822ac433f8ad48f13008411b408b82de022c544471b83d61f6233fc6872779156615b87690ab235421d1c441067b15043c44247802e141435e833d052e197c15082a70746091c12486c90cfe132c38d8a4b0a8228a422088b5100a4eec0f58aab0d1a299a45ac385127d1c6e5698b05155e2bac58683850a82110434693ba8cff005c2828a81181a2eec56f81eb0a82132c5fb83dd16fe0e043a78cd901ee22d2265c16f08624f5a123c33d0746197c00b85050d7a2a3c15082471dba319c00b88b9099622f422089bd0706161440281eb154d132e5828b0915d619fc5624247854e197c14b8673002e141435e86c91dba103c6338541125a1f9449e82470dd61eb422e80f708321c6a207c16f081e13da1d1c0170cce275219ec017067a0e8c26588e3120e2a4463348e392120cf41d184cb11c629ec50448e392120e8c19e84cb002e22e452d88e3127a2a462188a8902d245fc05f834306a92a3e30386c892130cf41d184cb142d22e628d88b88997005c28284cb0d7a375430386770d2e379c35843a3867a005c42883a30856319a1d1c3a31212005c3e5842b117a11044de83830b0a2014545caa703d62c223e5c01708563b721d1c67d0492005c28286bd272a0e8c2168419033605a43e58190937b2edc3698bb2917b24f462a480598820e9a3e5c3431cf519fe2208584867b0cf433f87cb137a20146178be11916313421f83850a2e116c3d6918b09c2055c5444805802e14142a08a5b15f2201453d83851516307c45e8aea900b2f1c5e08ad3048e145c345880515462c8252dcc5514f62fa24dec017067a14140b78a5a8f970cf433f8c0d17762a240ab816f17ee091c1ee9131137a1f2a544c01714f3141452dc8e10336006c98f467f802e141435e8dd50c0e296c0b4816f0cfd296e19888e1068a008418f8654917b10fc0f588bc867b005c19e842b14b526060b4898094b7319c4968a5b048e29e43698c3094f3150400b85050d16145c76e86d3154e2be402b81eb100a2d0c439834102ae0d54270827d23d21f2a402cc6d05321f2440284e10f6a055c561845c94b7022c49ec6d318a124b661a8c15191a10fc2c28bb6923b0c1c16247e58d161a3459645af86360d4a19ec017067a136c2d781690cff14a499f45af802e141435e8dd50832066a2c2c3830b7a24b219ec6bd002e141461d808b14b619fc34a833d171e306c6278bf3189631141c185bd075614fc307930d0fca161219ec33d123a1b4c6108c490b5e2e5248ecc1d188e2e4421f893c8b5f10fc2d7891c94b7005c4eac4d726510cf65fa86d317f1)) (q (ReplayFast.packedGroup 6 0x2212410c583104200fa5cfc1a504912e6e3a386f900d600141074b9180f250f25c7c42b0c3a0fc25bcc28d050e02fa5b8c7db0ac52d76221815d09c12cfe32285d2967703e49544b3980a60e5a46dc4d311b52cde269853a966b0964143823c966302f43144a8b8ea616aa47bc8f71e162a2c7924b2d826645642504b2b82660c02594c90914f52c96332866701e9033e067809a964315241c58570962f15e42b98549072d2c568ea86f48b37166c33a47d78882117a258c4b10fad0fd61fa82049627152c0f7857296133abc11e49398c3a188411e48b9927222e461e4b0787e6081255dc54b15752c1619e852495d31a7c574428984b20a2411e410783ee041a57ec1d711552bee14f935c95eb146c9984af38d7a022a578c76b10321aa2577c63910c52bb61c5844908e52bae34d8e7e957717ec55d4ae79d8a08d256fc1c10661241e2d289071aad16e62dc8a4695bb11349f14a778d924b240cd49938bf64dbc4c949bd84d208d2458c5470ae626f4101c0550ae1063e2fd85c51f69005600a85fb0cf2063c282808b0336067c1019291258d063e00a85fb0cf2063c28486c914ee17ec28482038cf21b243348871116215da0c7c0150bf619e40c782030d9222c453bc28f241a0d5248ec1d9047522c60cd819f15ae4a443fd835283b719c40ed8afc87fb0a84163420384060ff4147835504e650a428583130eff0cf41a643fd840613fc00a877f07f91f2e05b84348eff2be40868319054a065c1a98741837205f21fec18f07fa042c96f43fd89fe142c101818f002a065c141817d067b02d421a4283804a4a1a101c50b09fe1b040c780150cf2080c11781f303ea0a3c0f7942906aa0c1c1a08329065a065c07b8101050612bc3bf86d1067a00ac2a4844f0cea1a6c36a8740850717ec1478341031e07cc117850b09fe07a448e83fd050610d4323940312620de436c87ca8507142c27f85ad0b8a0a0a3f9c6d514691d0657a8c6916760a643a044cb983e132c6174203831e0054101877f12b212bc25381e9108a4b7c0288047032e053409886d1127a1fcc3eb420392b2005c2a3850b09fe063c00a85fb25be076402a8051126215c40cb85ad02ae0cb41a98355060e0c4c149863b26e20f6410182831161080e36886d5180230f41018e78831f00542fd8679031e1b24334857710e321c40cd819f15ae03949488053040a29c61b4802a831f063c344c31910dd06561fa854906d215da0c7c50b09fe17ec00a8119132606541a98359052629c40c78a770d120ff456dc6d9146d1a2636a86d118d22d743448af494ef2b6c4314a718a1617ec00b85470aee15cc119832d0c764dc40cb808500a62db20cac50b0bf6005408c819514e21dfc56e88450bf6046427f850b031e264c43186d50da231a45ae868994ee2f446318c3d05361a22538c5fb002a04642858195123a29c456ecadb15b929c62fd811909fe142c0c783071326218c53885ad07fa0c4c1414add8bf6264ca01850b08692b6e2fd854714b62aee00d802916d929c628585fb0c8e036421a491d8daa1b4451a41958bf6005408c80170a8e15cc18981950c291fce14c87f2849303740904195802e13fc28585fb0a8e15dc3608993002a19e41968329032e014c09c814716da2cfc1b686a1122a12720c7c08507dd04661478258802b063c00a85fb0cf2142408c86c90cd619b42398abb05920e340f9931e802b09240c7819503e601342fd8679002a1b240e6c66d15f100562858015013602dc05a80d10caa0d54186834c832b09240c781950bf619e436481cd0cda24720cac195261109264ac818e840730045e8837f1735063e2fd8203031e09242a3822f127e15da465c0c9038d0ff660a8c7119162edc5f483fd18a91d0653b8bd118c630f4344c3dd0d1109260c78679049217ec35e808b15b6005a101c18f0bf619e435e808b049201340ec8adc831f17ec33c87410a121b2435c86690d76063c97b83f3040a1ae4284820311962b5c8cd48a7938a1b444e1418f8cf217ec3a085090d9248940c788a714e219e42fd85090d9219a433086b90cd60d3c96a810f0bf611cc9d7856d0716261c547864694e30134a14835903f2075c92b88ae831f19e42fd87410a121b248cd804d0cd614240c78ad708e607e41c68ada914f19e42fd85090d92495c10247418bf61d0418388a714e2142ca14835901a24e1404d85770036151c11d4a718bf6229c3a086790d9219a42bb8307285224fa453c741060e0134538850b114d29c60268741060e29c4a148a9494e301343a0830714e2229e4539429013529c633c85fb0d9201343a08307244a02540fc802903ae2b5c5388cc5095e0d4c33688ab02a606f48fc4a718cda1ae426c88ab06a60d648fc88af03824df23a0d2e1039a1414285874091970a3c92683548e83034c21a46158c8a0d52141ca710d5220443d786d9119507362fd8993244a18bc0bf86790d9219a44388cb10aee4c74102834f195a32849368adf0332327409c81a319320384573852b039a1cec3a091d50ebe05943fe8203047e02241418d43271a1852573c6610cd6051c66284af2296128256fd31d040a1ae48f98ad722e6025411d4add83f22b6e044843495af00a401291f3159b36fc102437586ea0fba561c04d263d2ab60878a8589a611d2258c4b109762a12458cbb7182a) (q (ReplayFast.packedGroup 6 0x2b7e0dd8ade9cab0f543c983a69ca7016402d805f1d2909fe13f87009c7b111434f8131094138ae33d86bb09f61b220e4c0dd034a0722713c4f90a0a05da067c043019d385e56683690409384622292ea9bdf4ebc28084c51bdb014c2364dcf887e4612191c337053a0c8a6b7c443274d31de6b78c77030a40f26dec241018e48626dbc6010af1369e30e924e9aff1b140cc4d6f830e31da402c665100935a613b821a91e3109c4784d5f84ea08f26acc5810b063fea66dcd5f1ab2061c66d4d5f830a060466f4d5d9aba06140c08f649abb3d540c3903e9913322479f4d5181ae35068ab8d27803a128a64acf431f62060c7dd4c899f72060c7d74821884e2082641cf3d1e6a3cfc21381d510430d741e0882098ef3d8c0c08f52961f04f463b83588b6b16d42de4a398032128a3ecca3d0fb2270a2dacb0f147616d451c4c7780c614ec09e932098af1b5c4eb4b0f8b6216ec52145bd93fe28f42de8a4e91db03140c388cf1c4e0742414c2c306b115a613d862888af23b46368457018a46c403e852b03a21cf439d923724d2315c63b8829182e15a45878c8324760812641c56917ef14048464b0f8a0211a406c867b161e10dc1fc808300061b24662926b193232f423e8120961f19143648cc5197a0f1c6664569982e20a463b8c570a56115c06281d10e7649a48ea88ed0a0231b4234853b236219ec35f841317ee0d641aa8c8306420d041a18c89192a2c3c6939367065a15a2693d01d1d1e0f2480d4c9586424754234929d0ad24d9c8088e8d0792403a644c053058615bc6f74c838a0211a429d867b0d7e2fdc1aa81c106b2434c232883b09ee19fc2098437016e0704552834d05ca128260bcc6d08d211945fe48298a0231b4234853b24f2146c28f914b06ce4584033852b08ae03140e8873d246e23b423291b10cf620a4082807d033649e41b3806700a600ac60b81a51905305e1b3806700a600ac93c8c99182d320e23b812101c231bc60b482980a60394414817c98ef115c6368c77021e4b8a63bc45711da31b423491b102a6043c18f896098af31b428080530cf6451435d840513360da436485f5073129d612e820e91db31b48d8813911da140433d86c914ea0d62476c6bd0d76451410288ff027222bc1ac47bf83ca08d22f3c3c907963fda261c1df0b16087222bcc6d192a46c40bf818318de130c280867b08d214ec5fb845727ce0d0c1ac8c890ad117963688a228ad304e486984130382014c062852b18ee016c0d281cf0e7a1ce493f8dfb08263a848c987bf0bce17942b447bf933618a42b4cea711da3ab225fc1e522f5115e28084690a7605fc41d867b098603148d8818318de32545fb805300ee14ac22b86c906b2104c09c8c77034a073c39e873924fe48dc3df8c5724f237ec7528ea9190611f46f38569097e348635185d498af016c20981c108ee146c8a28125059a0d3405b825b04f610dc19a8de70bf6315c1cc8367209e41341e98ea498ef40047448c7707a60d9ca1a9002992b19ec28091b102fe060c6378bf706a9320e64183c9078e3aaa641cea90796414a63bce8920020f247ff4c6f912232725fbc6c914eb104c63d44c398ee140463684690a7611940c180c5236214ac22b8bf719060d541ac8139192a3a248008c6f0df21f0426184bd08ee0704209852914ea24ec27b4c95990631b41aa817f191303949b94c8398ee104c35f85010cf631ee8978c6981b210da5fbcc770a0231b4234853b02fe46c4295845717ee06ec072932f0a02104c35f867b21a631a406c937306a931a621b8c7318d129d630186d114e92fde0d2811d030603145fb81cf0e7a49fc3df8c6f097a11dc23e92791d4931de28091b1030631b4234853b02fe19ec9f3883b193a1b22637c02f00d92fde0628ea9200200bc0d28bf7039d31b68d88c6298d702d421b4c69a25e0d52631d3af0a02134c0aa853b029a11bc18981bf01de04da630c5ff0bfa29cc03f8b7494eb29d403f8b7698b7006462d4325853a0c9262dc02707311c760d2871d24793166369899c98af107c213905098a706fc2924c518a8a171c2b94c4f83be312e138821a8e930dbc1df430d83f61d2414f830d00a20b1a624d293075e311e00680130e5931161f5927a988309e41104c3f81f24ec2324c13102a50e7e324839e9157307c48488aa987b131c3584c3b930200ac08182c6983f153c1db85a695fb0c3c14f8afd183d2bee33e8afa98731ae42fb8dd4985f15342d14c2986920d5a613c45109413096189835698470c348e445db8fea176a610c6bb2849307e1878a9289c3463c2704c1d84ba350260dc3310cbe1d942fb86052305305e249848f03c9304e2c8914a9813035c03081c1017d300e13880be82cb107c1b083ac81bf037c0d1816483cf08e411a81e70be130060d5812091b306cc6e7485781ae14dc21a47958bda38aa3c9c7af0f250b5642b86d911b2215c3ca82d510ad2ffe21381d510412ff628492d897f310fc2404bf7a50201b23cac79528bd2fd614d86ea97e717fc1478646917b167445e4bf1a7b607fa599c2d31665106604a8418915313fc454490d8c0a24325f6c5ed1d692fae30092f690ab031c42a4af589f22bd2589c60316252f6e27d932c97ab1a6418b93be823f099c08f4bd180ba510a5e4c1a724952f1e02d9450978b00dc7084bc3859e) (ReplayFast.packedGroup 6 0x143824eef8426056490a80011d353bb62c1842724be4a141d78013007d266e202899a8f0703340d487829dd7070403080d726c937462028f3c8f0718c42bf825d1dd601e40058f2f1ba2083c1968273047e1d2c11c87830bae185a775c25d00ba1cb4956923103a61f5411f861726a245ec2eb832911c1337666e8f2c9dcb3b94727813f1e860f04774d1b11e793b960de83c91e863b8e244883e9dc304f40a08e4f07923d0a76fc5eb151d3b5e2138f491a864fcc217921e9dab03247984ed38af63b468a38ecf803a4522766c6311e6e09b44014ec58b060d7421383b49d8746c42ea860321a13b06044819e98ef31dc7d5448b8916121433a4a9f891e124c0f04a97953e1b4436c8a969d7b126433a4eb992124c1209ac1351d6f1a7c24f416b89fe05aa75ac44309bd3ace00e91509d6319e433e81d703fd3abe45e859d00520efa756c01d22b13a9e21483349d2b1b645164e938096046a742c6790cf63a126f4c053023536060278a12985f18746174d7f8376139c0bc48df91be297a673c6d512553116078817491bf237c6224c958be609a430f8646988b1a5c33291550a4e0cf40dd8c4493a34c6c1ca48df8a6e27422ecc8df1929137e1ee85d909bd337e302913c99b7199c33885a099af01fc2014c899eae32225e2c6671b01156e799855b1e792c3e29384f909ed202e234839a8e17202c3858d949137180444d4b0b8c0215c20a8c105025613240a845a98a0e0e342d48bea95cb043c9a54ae3850e0642485c6030726242a55fc0d1013129f62a581ef17d508ce6ad83fd00a208ca506c6d1185926ce1c293dc91db1b4456348658c7617520b0d2cf02c1211633c86770ba91c663688b0a8dcb075c45e44b18cee19ec50b867b14fa19ec33e89b288b319146cc40fd8da2286201bc865094e03dc36286790cf600dc0a680fd08b21b94422852b0a76283424a84b11b2238641ca83f90e3223b46824a0d8cee19f457184b9157d268e57286d115c5211633b867d0dca19ec42246e581fa116425380f7006e053436289a3141a067c6bf86e5161e2f149a5867d19ae4b846d14cd78cf219ec1ca4bc58cf219f40fd893f1b452c3e253814d1afe06dc031929d06aa2de433c8969096e24f24b4c96914591b969aa80eb00c61b1429d86e501a6146c6398740941b03f407c8a0d09724b8a506c0f90cee24a24d1c0f7094e00dc43ec31302a91c6633c8677082a10ac2ea8e188dfb100c9e885628dcb0d54097806319e512f632882b681fb19dc07e8e930cf621f207ec0fd141912c60df80630cf2196c32b86770baa17448c986450c7216ac13b835481fb129c07b8037029a1b1429d81bf0a56018c33c865b0cee125407e85d50ba2191431c835512ee09dc8c940fd806e21946c88ccb1c5a00c406483c900da1bf425e403d819201b201bc0f7006e00f42538307029e1b1433b867b0cfa2c3c2578845026212c41848a16807b219422c91b11b0603f470c403790ca00dc22c803d2362386201ec03708b200f407ec45901ee1b1433c86770d8619f49128eab0baa067c8d886451b4603f467a41c5830e1b9201ed1b11b0500de43286790cee00dc01e8d91244a17543228cdf03d219ec3618d7904b209044d1403d9d2a00dc432803d027a07146fa403d90ca489401e8d051aa6031406b843501ba0fe45e241c59d2a00dc0f480f70d8a19e433b86c30cfa48942ea819f007a04f40e28cee81fb061c07e403d81ee1b14912819f0cf219dc2e885d50cf612bc0f484a70cae1b0c33e865d0942127c2c88589007a335c0e2c1870c8a03f612c86e4807b18bc9128e93007a018406e8b9f0e3e1c9438c875f01fa336c0e281870376339c8bf8de9050a33aa01bcea71d56367409e8d3b01ba2e7c38f8719244a338c01b818701f93aae33e86791d43011c9734e958a563a547508ea7a48a35ca750c0d7248248942518d9d19c600b409e80c5030e072469d4e95894e1b148d880d70a7614ac43286790cee00f474a92251d423a9c754c6450ba93a9e6fa8d05027a03140c381c91aa53a860f480f70d8a19e433d86c30cfa4894251819f04b200643728cdb030e081c67a841d14053a568d886790cee19ec6c88d830baa10ac5014e938cf62842748c6d112e93a3e02a81ff1d1b00a41cd4e8b8816034c21b4e898da22e0260ac6d3182937a6132825d1bd13a1e0ea8a74811b023412c4e85882a0e52741c0d3082a49c2348c53f0d2139fe362851f0a7539a607c89609b131b140e0853a927b19f433b867b108a19e449e81eb18bb301c7348c5c972f12e46c44b7d972e39a45be4d8989762fea509c6790cf6368248dc6d318f9219633b8865141a288425c89f090cb129c5098865097212dc6c48a130cfa246a73dc0f91241246e4d780f91235362607b86570cba362425080630b5a19e44fb85590b6239ec4fc4d898d8a27d429d819f092a3622432c6790cee28f44328a450b6627fa432c677094e284c33e89c301f224a443285ad01ee19e44ff85c1149e39ee362819f244a053409786c301a645fc05f8e778c42191a6c4d2250299284e33c86770cf6284c50b85bf13dd283633d8a0c846708bc11981fc988331046c486469ce7022412c4e718cf647fa733c4871aad376600d8dd89cbb012c04f4e5b8c0607cca334e598c0615ca72bc507071a11b2594cb290055)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30a60de81b903823cc479693631e8a200421084770e923d02409c0a5015e01c479a81a10a1e10847a0836f0e9233740db88128dcb03347984635837e06ec7969363195d0dee0d081bd03720704796936306f63d12245c2611f4d0b46065870084ff3cf48a58f3e82b7032c12f827f1f320ce2038c071189d038631e8f4880e304b437280e100e2056c79f40719e8e0b441668f3100e23d2479681a1017a1d0c10e848b0d3a165c79b80cd04c218c46148635024a0a143af872498533d241308f31059a068466a8cd305c20b7479d8675101a1d5c3bd833f0d9e3d142478f2a82b7038416882cd1e6201c47a48f2d0342109c0ad848b1e6e03341308eaf17e23cec170863482b702d40ad40e185a201c47a48f2d01c202f43a18591043901c603880b50036128c372cf311e5a05343728f4903be01c2372ce4f019206847cf8f9318520004001803324923ccc13086e51f223cda614cf9301920684614806b00124e22614c059034203247c98d87239a3cbc13381b91e7518d679c84770c6a3cfc23f8f4503823e2479d4635816a3502168c0b5017a3c12070cf3f084e0b341688f3b1f120c4c79c4071817a08742c588bd1e7e3e947a380bd04360b340968f2d00e211fc7a281c103763cec7978f311af60384392848b0ebe18d479b4071817a086c0968f2d1e8e0b3410e857b03420494393915d0f221be46148e4f079601c400383b0985302f410d812d091605246144fa5817a08742c58f47117a3cfc10d82cd0af606847a183c7025a3cb423e81250e4e45743c886f907622eac0038f3d00e246c472746358c6a20327cfc4270852108c79f8f451cce3d02757c1a104ce109c5f8847f1e8a06ec797936300f249225f8cbc71cd61bbe00683b50af64e32372c0e11e8e393c06480bd03ae21b4a0293831e7e15ec2c58f49084e227c79e80550ada2fc2070cf9301c23d2472780c903421b9479980331b0e01ac79786f3037648ac7a2812508ee11fc7578f3e8dcb03847a48e4f01923cec3728f3f07961bbc0398f450de606ec77ad22b1de93e66190823f0ea5047e7278f3b04be03244368f33006609fc11f81df1ac6352411b8f3f0af617b49318f4081c3393c06480e11e5e06ec08f8f93859a313a08fcf3b1e8a03240d0811f24851bbe06481a1016a02f41e5847f084a03a4133825f1e923cdc31e824b052903867cc81a11c9e01e40708f3f0afa109c37740e183be03847cc80bd1c9e3e7c2118f411f4a3e4a7d3c63105093e961b781a1017a02e47278cd519a621b4166938b1e7a01548a58a711212165c53d91569f3f038403c81a1017a1c3a7ccc0bd1c9e028c13382611e763cdc0ef81bd03723cb47978f911f273ccc0198d87059a086a7c8d1bd06964dba7c7c05904ca15fc7b0c72d1d370cd40028e9a981306f409b448b81aa09ac10e84a31e8e011c0248a5d0626012479e80470ab600747968f311f0609ac1668cd519a6053c4fb83c31e7e167440191570b2e3d2423b8487091604947a282ed0e4a3cec08fc781023d210e17382f306a51fae79e835d0fd508467c48f3b1e6206941688f3504221d1c8ae8125247a11dc23f8f8f26c508460ea803f10a608447a4825b04ba3d8479b42d184ee035c79881a52362128c6048f3d00363d141ae821d08fe15ec4218124841b0b440ea8263041a1d1c942915d24c2002491e4f8f9e8a06ec41f4f8986663e1618383529bd7149c29581cf1e6108560d8805b05ae002c9309277250a003c10a400b8012002c6f54f83834a069c79682f31e7529fe179813701da29fa7bfc27719aa334c01280f11efe19d453d869b04453dfe01282770b2a08727bcd20524563ddc16682f3024a3cb27bbcd631a923cfc2bd858b07660f2c7a34f75838217b47b7cb0f0a513b4e19684eb038209cc1a68cd519a63b4a7b6c34f1e713b4e9c6869d05da165c33a435b88ee035c1ad8f3f1ed23b4c7b34f6980c21d1c8ae812502420b5c9b18f3b03724d927b3d4090f1f4904799435b88ee035c1328583084e1e3c9c08ec5076a3d0479e835b080a01241cb93af08691e3e3c6878f22ba47740908f65801e083a7b1c59122b13d862bd85810c5618ec7a343b980c20ee27afc3c90a6e3d0a7aec0b501660baa7acc0d91e6d3d5e190817f02e93d368a28f3c9e97069c12f83349e533cdc034830702aa030405b87050e0200b40028f331de215b4a088f3503ae2fc410d42df85be33cc72780a5015e04c40968ce51e7e1094790c83f1e8933961668cd519a649e41de91571e7a15ec34e91f5006a0bc46728f3499e704fc16f487d9aae3d02175c25d19e63cda16fc2df01ae21f216fc131025a018c66a8cd31e52055417582df1e423cfc795d1f522ad3ca6098812d00c6350479f8f21884e3c7e42d8f489e3b0db49af4f1980ca3354669870100d63ccc01681d7006a00ac1b68f3c9e2b0b9c7964f11816e18aa261c25b04ba098479a84c31e913c3609f8f429e1710946048f449dd3502c7744f09a48a3cca313c2750bda189c1f883f3005213a411e8633046d3c16a0b84a28fd715f479e855b07864d5c3f585c294af295c2514f0190da3cca77cc99f1e7d3bd66bd8f2e9de7017438a872d0f42004c1f24ef1834206a40d28f451dc63cb20e3cb9b0e7e278c0e38f2d02fe3bbc1678f3b1de201e479780eb26e53bc619a872d0de6) (ReplayFast.packedGroup 6 0x1b3c3e9458f86b63d14410803f1e861d2c09f87911e5a11fc7624211801e018406c83c71e920d6c7a28429094600749228f330c8a23f42c78a571ec63b0c166884306263cfc9948f2d04223ce21e3c26f017d0eb69c68f3486b7083479f80d706b63d0c29b843b078e035c030800f075a12166018f34875b191479b86391e9209849228f3301ae0eb21e3c0d706b63d0c29b843b00c2003c05f83c705163cda1e3c3c701ae0d6c7a185370876215c2fe827d0c8d0f1e03080d7075f003c42d435b81ae083479f8061001e0d6c7a383c7017e0ebc13a8f371e8e035c79f8f490c6246c492087ea875f018406b800f017e3cfc6c7826f1e6a35642d289f886b7035c1068f3f00c2003c9228f3306b63cdc90b8f3d017e363c1ae83c104de3cd45ff8f4886b746c41ad43ad9e6207540668061001e00fc3a392850e7e1d6c1428ce126ca14ac1b8cf3b034e073a1adc0d7041a3cfc030800f1e7a0d741e080bf06b609f4775835686b7130c79880cd027a3cb40d2847d0616109c19fc2751e910c2e5e383ac841b3b3c106830b1e690b3e007825b04c20b3a185c061001e035c60142cf87723cda106d157092a018400780d71e3e03867988f2d034a0d6a003c06d000e0eba05cc57b0c5501c60a48f38801f0b3c79b800f1c9e01c479a80b50616083405c8f6701c108361068f47001e393c0388f35016a349c2c94339899a10ea185c00f1c9e01c479a81a119aa334c3a3915d0eda35d42e18f2d0b823d0c0a48f39090a387c1698f451e5e48f409281b901b611dc23f8f3b05f63cfc1318339077a455c19f830b064200a41b886cf05660ac42cc8f488b831d2c1068f47001e393c0388f35016a46c425185c1003a164a2e1c20d1e8e01c479a86111e86170c2bd85811e7e04bc1de4611801e04fc72745c38e96003c72791b10b83003c72782cf1e6e352c3f6820d1e8e3cf42ad83cd0b8618bc05c45938af616048a38f3e890b070431a8f3a859f01c479a825d041a3d1c0078e4f034202d48d884a324823cf42ad801d1e66075405c89a713ee0f0c1e68f3f1e86455c09f914708ee3cb42bd8f69041d02e60078e4f016a128c00e8019248208347a391b10ab63cf405c843b18d6226c4fb8a3b079a170426b8f42841b3cc40388f3519aa334c1678f3704ba033410642cf816a02f43228295087644dc635420d80e23cd42c98f4506fa083403c80091e5e06dc0dc8f2d1e76121416b82ce8b27164c0df8f2c8b2706ec79781c11e7601c479a82d719da0b3e8f782ce86fb10942c98f3e859f3cec0388f35001e393c92288851e6508360078e4f248a3ccc0388f3500ba068405892ad22ba47741678f2d041a3d140e081bb1e7633b479742cf80e23cd40de8f3b027a3ce41678852841b003c72792451e663cc40388f3500ba0684242936303723cec106837d17a112160078e4f00e23cd40d0923d02420b4c1bec47b1e7205247a1400f80e23cd402e81a1001e3d1c3088f3b037a06e40e08f311e5a3cbc9b18f45019201e41be8f3f0b2612148ae8e1f10023ce423b834f24f23cdc79e825d0e5300d48e64485801e3d1c3088f3b03823d140dc8f3101920df479f85931e5e01e40388f3500ba068437c87011e6612140584593885210847a488131e8112160388f35017a09742c9437d8c223cec0dc8f2f00f23cc406481c11e8a06f47969363001e3d1c0388f35034202f4212847f06fa192c8ae8f370df21c042428f328c23003c7a380711e6a068405a82630c223cb40db81bf1e5e3d14798807901921ca479b8645105e1ce4614482f80e23cd402e81a126f60cd47a08429084a3d2479f881386de2092394c6111e5a3cc406481b71e5e01e40df8f45001e3d1c0d080b50e52073c295843b00e23cd4131805d034218bc31c880d1e923a9c3ab47298c223cb479880c9036e3cbc03c81bf1e8a01c479a826300ba068439c873f066a2e6c39484250af63d244098f3e8c2301c479a82d704c6003c7a381a1016a02f466a8cd30c2233b40928f2f1e6206ec06488d51e8a472c79b847b1e66344c3228f4304a620ba308c72523ba01c479a82d7001e3d1c0d080bd28c622140658f330b273cdc242c24b1a25003e76a800e86f718f421d400f801e01c479a81a1090a3cfc2c083cb1892098c79d837b23d601ca242c6111e8201ec0388f3510fa3d1400781a1017233546698f8f1e9230047a18caf25361c040358f3d1e6600b4002927906ce452c34d84850af6164c33a9411055a4dbc79b4caf80e23cd402e81a1016a1bcc37c937b0e7e097479b863d1e6230a668c843a980301c479a887d1e8a0f4c03986f324fe48ac6da8f3b037a06e47968f2f08f64d8c600461186de01c443e85ad017a335466993271aae4584308916726fa11340b88b8f83ca08f2308c54d0bda168a007c0b5014a1ca47a4887d1e8a10942108f3f1e820dbc00783d1264e3cf4202833d171e10da007c7291e92029443e8f45084a3cfc007861090fb01c479a81a1037e070479694631e751ca605280af00e23cd40d084291e8a06fc0e08cdd1e75003e90a8729245602bc0388f35185215ec107821303a6003c6578f2d05ae3cec0e08f311e8a2004210847710f932be0d080bd036e06fc7978f4508423d041b785ed047a0fdc190912a985348ac05280711e6a06846148f3b10263d140df94631e59)) (q (ReplayFast.packedGroup 6 0x3cd2090c12108ee455a078c01901e2452472740f1843e3cdc013915708a211dc8ac80071e5a036c09184871e8a06cc093915d0dca15ec0038f2d014633546698b9b1e6a096c2ce80f11e923cbc2148b908247087c79b86e5004e45642bd915701463d0c091915d0df22e6c79a85911e8e0f4c0394123800e3cb406d84770245087e134800f100503be166821e800f001c19f800701de05661348f368253009c8ac40ef81de03b4013802519aa334c0ac8f3502523cfc12d83bf0266087a094c00702b23cd413b86e507ca393c213827d06ae03ac797812900f2028c01282e7043e15ec77086e887cb001c05b8a3882b31b94094800701d63cbc03c802702b23d1421483e51c9e125c79f8e310dca02dc037878e892f1b942c1806f1e110f96094805d01d63cbc03c80a3255a47741f28f3f1d3600fa1f2c0270256455a0acc02702b2109c6f98f3e82b31b9400382731e7604a402e80eb1e5e01e40519261004e37cc79f85831dda1c5c7708f38825303ac2cb8f2e800f3cc42c78f3f092e3d240138007085237cc7a2400781d63cbc0d1858f1e7e009c71881291e6a01740758f2f00f2028c00f800f017e030495687d501621cbc2c78f3f07ca3d0424b8f49000e3cec07780ed01b6009c66a8cd302b20b341a6832102ce136c1fb85d70bde185c33a8ecd09323d1c2c683be8b1f0f947a084971e92007c00780bf0182001c79d81291e6a01740758f2f00f203bc05180db004e160c2138f31034602c4956858f02b24a4c396872f0faa3d142cf82cd0026175c1da861b0a2e37240b343e5892e3d24211801f001e02fc06080071e7604a479a805d01d63cbc03c80ed0146036c2cd8f3f07ca04cc8b5834d1e8a0c840d792031b290f962cd8f3f092e3d2421183d9003e003c05f80c1000e3cec0948f3501d63cbc07780a301b6009c1df857b07ca3dbc7a2459b892e3d240948f350b06166a24bc0ef01da335466985e90c6a17ac315862f001e03ac0038f3b0bd217b47a0801f017e030479780a301b60bdc1a6832122fe3cdc142875923aa36547a284970b8117ae6698cd501da03bc2f485ed1e8215ec2cc859b1e7d17a600f800f017e001c79d80ef01da009c66a8cd3151e18a42bd85991e7e166c7a0842f07e1166e00f800f017e03040038f3b02523cd40758f2f0146036c20f83e51e8a163c2cbc1a31e61163e7728c4887cb017403c81af02b202c4166872f069a0c846ca41ad9daa393a003c0070b2a03ac79781ad066604a479a807901de03b40518025001e335466983e50af6166479f85930b1e175c2f68f451e82109426e8ef28b1f164c2f585ed0cea1a6c587861087cb001c075833301da00942cb8027000e17a42cd8f3f0b2a03ac7978079014606b40948f3500ba03b4077801f001e02fc2c787150f420d84316800f19aa334c2eb83e509b6184431ac5eb0ce9184624b85288bd3001c2ca80eb1e5e01e405181ad02523cd402e802701da03bc00f800f017e163c38a87a10666009466a8cd31e8a17a47a084dd0b2617ac2eb867507ca0d8479f8499077d17a62f6859f87ee0fc427e84f28b1f3354669859f1e8a10942108f3f1e820efc2c78ebc8b3f003c66a8cd30b363cfc2cf841f1e81167e315842f08624fcc33a84970a4d166e24a83be8b2f3d042f685928b2b007c0078b66800f007c0078b671e92165409581291e6a03ac7978079035a165c01383bf1e7e160c00387171e71001e0948f350b0601740758f2f00f2028c0d6926124fe497c09e8ee1000e393a2cbc0ed01d610a421384231e8a3cfc7a0916b0e9116567a481291e6a017407580270b2a1a6c2cb859b084e455c79f459b8bae15ec7a48f2f035a01e405192ad01621f5439f861b0d9e3d140d6800f1bd5165e075833301da00942c9459581d60ccc07780ed004a335466986750a9a164e198823c825304a4308425b8b2e167c33a40a384b600942c980a3043503ce06b8e4f079601ca051c0a31e9217a479f80f30b26036c0078cd519a60b3415586350af616542cd8a7b01de115479685291e8a34342f68f408c6b164c12d80250439028e079859304b6009430482671e76028c10d821d249e17e41a082348147164c12d8025043603cc2f782611e6e099c79d86090bd23cfc2c980af0146096c0128cd519a60aac17a867508aa08742bd85a10c6a08447274635913e3d322f4c0f30b26335466986351e8217a43a38f488bd3009c01288fb0b3a17a4155874a8e8f096c007826110063cda31ac0f30b26096c01283d90c6a0aac3b68f3b05e61d1c3f5917b0bf2493c10e47eb804e16741df84511efe03d23b6c2ab01e6164c0138cd519a6099c7a4859d0bd61d2e53d83be8e8f18d42c982f30556009c19680f508a2455a385c8bd1e9118d62c9825b0c23009410d40f38b26096c01280f30435170e6ca8f4081e7164c0798f49257a099c1a08f3a81e7096c012823d04b6007c2c980270032009466a8cd3055a03cc10e859b8b2a166a079c0270642164c12d80db001e03bc22a80f308a23cb41fb8f2f1e8218b42bd859d1e7e1c2c2948f448b833dd422a85288b27007c79a800f05d5163e2f4937c878f0d6c7a242119e6203641ad8f450352003c03083c71e9210a4251801d242e3cf49228f330c8a15ec1088f3503aa09942c78f3f100635948ab826d0a5611dc1078f3b0e8e) (q (ReplayFast.packedGroup 6 0x4a679b8f391e62393c79a81211e5a097402c86e5000e003c6dd81371e8a133c1be81a9103a071a090c2d30ffd047e05d80d702a903d605b80f481773ce400780bb04ea007c05f40f58b1618aa078c3cf07923cf479f80e986ce209205dc63908763cdc00785371e8a3cc40d480bb1e6a216c03080631c9e2ccc79640bb801e029613c93ea80e33d1c31c8cd519a603641378437007a00fe06c90e6807b10dc281843a803f018432040118a5e073a005cf311c9e029405680af002201940058f351e6e278c31e8f39035a019c79f841f1e82029405780651e6a02ec0598cd519a60b5c8e58f33052a094c6f1914f080e10e2008c00f1a7a00f2005c00b014a02b40578007001e01940338f351e7e278c3ff88d5083e00441668f3b1e8201cc37c801f069a1cfc9b18f2f0642073c2958070807b3cc47278f3700160294056800f007e3cd40748f3b01ea0b34078852b0a6e464c38e81cf0c56000c39e859d0b1649fc79f85e7007903c61668f311c9e002c056800f19aa334c293852501e211dc34f84db089a4d8c79781250e3e1c948ea875f02ce0c843df823f19f103d6727800b023e3d1c2c58d4881e3003c66a8cd301ea149a074cf311c9e00fc79a800f0016335466980e90a4e03c407ac6e71e82107c79f859d153e0872078c00f0a4e11dc00580a5000e4d8c7978071064220041a6915d05da0bd437c8f1881d3047416c403f8016029405680af001e1ffc46a82cd1e760d34190803f26c63cbc038852b2326073c6e680a38e7e15ec5cd4071815a149c48a847709b6058c400403f801e02fc0038cd519a60cac00f8f41083e3cfc01f8527122a123c24984e70b3219d49f385e3280500fe8c9923f1b9a212c2cc401f8dce48fc103400b84f209ec79a88d51e75001e007801f004e001c79680711e7e00fc797800b084e109420f8f491e8a3d0427683ef0dce3cc40c8827904de09ec79a8f371e760d6c46a8e4e801700fc79780071e5a028c06d801f00163d14090812901d23d2407a894b1e6220e479b40e980e23cfc0748f350b0604a42ca8121000e3cb405180f101e504a609080e91e6a01c479f80071e5a028c09482751e92160c10a822282531b940ac4121800e3cb40388f3f08fa3d0c0058f4508ee003c41f40e984e2002c7a28595007e3cbc0388f3f000e3cb405180db003e00940078f31017e069406b8e4f01d211dc23e8f430a6e148c2768f4100f61c3a074c00b1e8a00fc79780711e7e001c79680a301b6057c074807b078a3d0479e84ed2289002e0388f3f01b6001c796812111b21c9c3c8800b1e6a06cc23f80a302521bbc93b41298dca3cdc13585948243002c79a82cd004a312a005c0071e5a002c16b81ab1e75002e0908f3700e23cfc0948f490b0609a40038f2d036611fc05180db0b2a002c93b41ab82423cdc0038f2d05a63db2094c1211e6e001c79681b300e23cfc23f80a301b609bc2ca815f01eb00fc7978027004a01ec07a8f408243001c79681b300e23cfc23f80a301b61b9479881291e92057c012807b1e8204842f68d5e82531b940038f2d036601c479f847f0146049e2c180f2824300fc79780711e7e001c79680db06420cb479d82d711b21df492a40f58bda08f40b983f681e74a4c62383b4807f01c479f80071e5a028c03c83e51e6e1b9401f8f45084a2a3201fc21f1e760f9400f825b007e3d24079800702ae2c940388f3f01ea107c7a08ed70b4e18e43ca40f5843e3cec1f28f37024e007c00786e5017e001c79681ab00f2055c02d80a301b6009c00c92dd23aa0484166834d06420ab40b380f509b604a2090c3e50241087e1f2821f1e6d0f9601f8f49003e003c69e425b800e3cb46698cd5001e055c592803f1e923cdc093825b059a03cc79a82d71e76125c7a2801f017e1b940d580a300f2016c1f292dd23aa036c0079403069a17b419085c2892f007c05f802700320094a018edf069a3a042e043e5824e00fc7a480711e7e007c007841f017e3d042f6940284b73cdc09380f31e6a01c479f80071e5a087c79d81211e16393c3ff8f3082433cdc3728120843f049c0798f35000e3cb400f800f017e035c72788d51e61049e19f803f81e63cd40038f2d007e087c79b86e5024e0b5c111c2731e75087e134803f8b2a01c479f842701e63cd40038f2d035601e402d80a3255a477410f8f37092e00fc74d8e4e843f001c79680f31e6a049c1698f3905ae06b61a78f3a824f01c40938f3e81e7009407981ad0dca0f8c79b41ad82ae03cc0d6802501de04820d6c0711e7e001c00f8025001e109c2128f491e8a09e411180bf055603d422a812988a22a92079c15700e23cfc003801f004a003c07982770b2a086c16682ab01ea11542288121084a02fc5528f4481e703cc7a381290dca3cdc10881ac825303cc7a3858b1f2601c479f8f49024f109c090c0071e5a01e40d580db01464922079c15700e23cfc0038f2d003e003c2d6812104f2165405f80f301b2035c79886f31e6e48ac6bd82cd023d04865928cdb0b4219bc07a4071800e3cb403880f1834a3cc2038c0071e5a03c40938f3505a63ce416b8f3b00e20d3c79b4071800e3cb40388e4f025215ec05180db004e1b945cd915d0241049e7c980f080e303c416680071e5a009c00c8025041a128c05b821b22ae458479a8451093e0b4c0384123989e) (ReplayFast.packedGroup 6 0x4a479a825d08ee085479684951e8a1b3c0da80471c9e016443591cc82cf018c79f8067001e4d92070c00f00c63cfc033803f02523cd412e86e5008e393c0b380e10359059e05680631e7e011c727803f0dca001c00782df026e123424a8f431e8a10a47a4807107a603d439e80111e61018e003800f035602b40b3806308ee0b7c09b41ab82523cd409380471c9e00fc12e81ab0dca1b841e48f431de23cc20d5c1291e6a049c01f825d008e393c3728007001e059c0318477026e0b3477741278b06071a031c16700c6049c20f84251e8206ac7a24127807e04a479a825d0dca03ce0798127038f16040388f488357011c727800f017e06ac1e28f5f1ba210d20d5c03f02523cd412e80471c9e1b94478833e82cf00fc0948f3504ba011c72786e51e5a059c2bd81ab1e9201c40908425001506ae0238e4f007e04a479a8f2d04ba1b9400788f1084e049c1e4847708fe3c847a14167807e04a479a825d008e393c372805902ce3d242c1842710be3d820b3cf2d007e04a479a80471c9e01c42c083cb10be307440d800b80163d12094c065001e300a01fcf3702523d1c66a8cd3007d00f621b803d22a5057e0238e4f0e0a3cc2094c12902be003c2bf85811e923cfc1378bd682bf057c42e815f00ce019403185ad178a059c0d5869d0e8906ae0af80651e6a018c79681ab285e3ce20d5c15f069e059e0238e4f00ca3cd40318ed51e76098c070412982523cd20b1c1e10439057e0078d7682430f2c370406d94fe3cea023c0d7008e3d2403083ae808f01b47a380470af615f47688f3e81df3ab425140b984c24982023c06d1e8e011c79f91b11e7a0f0c8d880d700da3d1c920855b13ee29744fc4047801e011c79a80b91e6e03546c740b9808e3cd405c820d1e8902e60368f470c620b3c7988061001e02e479d827701ae02fa05cc4290d9e203430c87990ead011e0368f47059e3cc41068f45035202e479d80ef1e6e1b943188047101903be030800f01aa35da05cc42900da3d1c798800f0f063cdc13683b8808f017403080070eb61d5c9429289041e50247a081d31e660dbc023802a80eb04840ba406d82be3cb42d6924500e23d241ad8f4501723cdc90b82110c8a01d479e8f3f08fe03bc24e8f43029e0f0403688d7170d03be0af8f2d06b63d1405c8f3700ea3cfc23f85ad00e2084432285d31e92133c5118a1d0c1e287a05cc0ef0b5a01c47a4815f01ae128c00e91571ec602e2077c4c30dca16b40388f4902be3cb4798835b1e8a10a40d28f3f229211fc00d8049178e3cf4762835d1e6a0ed42bd80ef17e1057e78685ad00e23d240af80d706b63d14214816308ee3cc4030800f0a5e06ac03a8f3702ce1ce43e885190d9e06b69b28f3a80eb0844756807483573cc40af835b1e8a14bc2d680711e9210a40b184771e7e45240248f3d28160f043c6873f0f82059c2608f370d46084459f41678dca073a0b1cf3103520f1a0afcd511e7e001c007813719e604fc7a18f3106b63d140d4852f08f2057c79b86e5039e1cf492f8ee882bf16b40388f49248a3ccc90b8843190505660d48f308253003c4aa41218642495208fc11f1e5a0b9c6a4411f8de6047c79d922b19aa334c0d88d49059a0ba416e812508ee11f477c411f85c2352207ac6e51b65038679681b119b902ee993915910c60dcc2e7863f0be102961e483cf04fd01b67a18f491e6602942bd80bb1c9e00cc0708f3f084e0f2407a8f370dca30740368f350de648141d9847d1e2a313a07accd519a6036401fc645086e00f4134803e81c33d0c05d8e4f0af6003c2c88f352812485437980e111ca3cda070c6e50e0102ee8a480d70422484c798801d1e6e04f479e82610dca3cb41ad81a51e8a10a423d8bc728163cfc2c891570173038479a40a59e863d2405286451e6e098437280b91c9e452406b92131e62007409e8f3d228e3cb479f81a508fa109c1e0835d061502e63228f370dca3d24130863f1e8602e479f80bb264e17c205dc55322b102967a18f33017602947279213086e173c2fb80f18a8e15da052cf311e8602ec0198f49019201ac37c87c1014a3cfc1e480c900d2003c23180f11aee3cda078c00f04c223c424240bb9e92030406c80d71e6e393c13087010df21f040528f3f01730f2447883ac814b452c8ac83bd264e3cf41f4847710c60f3c21985cd0a561a8c2604071814a035c72780711e6e3d1c31c80b901ea3cd412e86e5017615ec2c48f3f01e23d0c35785d5023e1b841e28f3d0ada3ccc0ea820f242a1bcc380411f86fa3d14005811e81e33d1c2c48f3f0af6029406b8e4f00e23cdc31c80f51e6a097479886e501e22e6c60e873f015a048205dc0a51e8e18e478840a5801e02940388f3704ba3d1c05c8f310dca18e405d8f430d5e10ec2e985370af616247a28f3f06fa06a4079847f023f050479640bb9e8e02e40388f370176393c79883070dca18e407880730df21cfc08f41218a66073a08fc6e5001e10ec427852b017e09ec1b840bba2920524909801d1e8604f479e88251e5a0d6c79f849d078211f44f840a5814a3cd205ccf3900e23cdc7a38639001e02ec05980b701ae3cc472780f51e6a047c0908f2d025202e40d48ee31e8902e612e86e501723cf401a8e088173097437282cd23963ccc0ec800700aa29c40158f4106ce3cfc20f80b91ddd)))) (q (q (ReplayFast.packedGroup 6 0x96e2fb876484470d0415392f481e317d4078421f95fa308a109c1eb04231f6c3b184bd0abd083e1bc80f70e9d083618b938e840f293c0f0c6d114a1074e3698a52838f1a8c76c41ad85360e8a0d5c5b1232905ae0ba817b037613c20afc15f02ca28120b3c02500522a6c44d839a82cb280c0af837f13ed057e4448a0282b70c64162415988424daa025c19b00960662094c0590dd9049e1c28b7a824b0a7c57d8a64824717fc715412181ca05da08fc04b160103d6025809880d703d403584d5099230d2035c0f50a0e01ac26a8be880d703d403584d5176d01ae08f80f509f6140403584a70242135462a8c8507ba14442218941234d01ae08f80f508ce13ec280812109aa3154288806b1db20e044988c7c82431354638411f81ea135464541018db22f4a07ac6d90a0228da079c67d13022b3433a40e1917231c205cc51d02d502ce2fb9444815f17f489a40ad90e60d04075938d0609029e2f98da722d25052052c6b92655028e30f80be813726041644075871e1022039c29f061e4bd2038c679246901b6147835080d70f7455e8d6e80cf036421d406389924bea023c0f92836118201fc6030aed004e0ab92b8802304049a5400f8ce2198c17e400d81a2013404d913d24c9002e20689648013033405c40078372065a002c40b09a1000e205809c800300041668005024500060028f35001a3cb40238e4f000200fc0608007001e019c79b826104be000c7a48f3b1e7e01c40ef83cb00e6002477a86f280130cb49b9935102fa13fc760400580023d7401f40038002097c79d82611e92097479a80af015600fc06080471c9e001c66a8cd30b3a358c17682f5133e11dc78c8f790de500060008047000a3d0479880091e7e00347968e4f00163cd400186f3245648546ab932708ee15ec7b28800800b003479680470846108400240039e62002c79a800d1e5a011c727803f0002002479f80c100d6004c0018f3d229649e42bd847717364574400400b801600fc05b8f01008e393c01f80c10e021bec3af80671e6e002c00080091e7e00fc0608d491ac616447a4848b1e8d002e00082cd00163cd40068f2d007e011c72780d91e621ffc79b400b859a002479f80ad001a3cb401f80c1008e393c0058f330e02004492186f326c61d7c0ef922b024a11dc3918f470e1600fc06c8f371e62002479f8631085220347a28ed31e75002e01f80b700123cfc0eb800d008e08742ce8f491f3e0532004c00d1e5a011c2138425000b002c7a4400180da00240008f35000a0034796803f0182011c7278059239a000c01992491e660b340314005807e001c007807b00f23d0479781df065a4dcc9a8817d09d23b02000c00d1e5a00fc06080671e6e000437c86fb0e7e1d7c7988285034a33a2000c03f0182011c727806b00da0004002406d801a43c2002c0671e6e0034796803f0182011c7278059066a49848e6864b0de64a14002847700e6083c1d5857b077a3cfa004c03f0182011c727800d1e5a3cec0d8800928c63cd2031c1d7007e02dc10d4013808e393c01a815e8013313c0048f3a802348f48f58700801300fc7ac801100f23cbc00482cd001a3cb40d880471c9e001c0078f31247a4b14392817f0f0201d2008c2cd001a3cb40d8803f0182011c7278059066a498439c9237001a3cb40d8803f0182011c7278059000e003c06c8f311e6e35ec5e48f2f1eae232a006c03f01b2018c0068f3f091a3d0c79b806d1e6a09740238e4f007e0304009801101460292009c0471c9e3cdc07a873d0023018c0068f3f092a3d142468f43007e030479881a90021003679b806d1e6a09740318477014e1bcc9029215001a049c10780130761003605386f31e6e01b479a825d00c611dc0238e4f07923d0c0938489001a3d12053c0471c9e3cdc0368f3500c611dc01f80c1014e3d142448f43079201ca053c25d084a056401f80c101e501b6031803f016e3354669813100da3cfc248849927f901b60318131007e030405b80471c9e01b437987011e0101b6031813108ee00fc06080b7008e393c902806d1dc2050443681651e863ccc7a08701023e15ec1d98bab084e3cf47a485ed133501b6902806302623cdc23b80471c9e01b47a28425014e09847bb8f48814f00fc05b800d0af60882006c425240a00fc06080471c9e01641da800d02b20cd2036c047000e36ea031c03f018202dc05980471c9e001c0078cd519a604dc16f80631e7e019c79b806d1e6a0bcc17c82f11e763c64379877b014e3ccc0eb8f1d1e7a227c2bd9382814f0b340238e4f02b63e0c798406d80c63cfc09380671e6e09740238e4f00c63cfc003800f026e0b7c166803f0182227c37082131dde048479e8ee1242a029c7a38f390de63ca4798406781b200fa031c007001e04dc01f80c10166011c7278cd519a603646728f3722ae0ef4175825f0a9e1a740368f34807f018c79f8067001e216c0318f3f001e019c01f9365035500fe0b38f4100f606b401f81291e6a097437281671e8201ec0238e4f00b203840318f3f0af6452c3948f3c835b038401f81291e6a09740238e4f0dca01647b041ab9e76069c798416780c63cfc993857b0252018c79f8067007e3d240b38f3b06de038479a825d0dca001c66a8cd31aae458423b82151e5a12440f2802b005a059c79d80631e7e355c070803f0dca) (ReplayFast.packedGroup 6 0x4aa20c5c4c509a106260c4845703152176282835906a650a49a381b9009710ac0cd804b263d216e3688a0090af0ec428985171709213e04a850b0335167e27d844705f2134c2cf84f712760fac4c5484b989e241a3a2c5030e89210e3688b1a9027204c99e483f8c4602fa296c52d249d0c9e14e8326907701340ff482f83ca08ea413c29903550c9e1ee844302ba0c9c271481b903626ba410c9fd0dae27fa40ecb490c6a49d240dc1eb134118d656281eb14e513ae284830b021e134c29d84eb03310346068809c85ab0b5431a481785aa216a229c2d508a518b616a862c8c570b54315458d85aa16320eec2d503b9124616a849089d30b54274481385aa4c8a04dc2d50135059e16a81668de30b54378480b85aa209a400c2d5115503ce16a80f2824b0b5409240a385aa028a3ffc2d51a791fce16a8ae28fdb0b5454047eb85aa4b6a3eac2d51d011f4616a8b788f830b5461d47a185aa29c2083c2d5020d1e6616a8c7282130b54084479385aa26020c8c2d5032119fe16a867e8f230b5448440ff85aa03fa32ac2d50ca91e3e16a889a8f1b0b546bb478385aa4d921f3c2d507cd0eee16a83ba8f030b548c9477d85aa350a3bdc2d51c891db616a894a8eb30b5467e474f85aa45fa3a5c2d5228502fe16a80be80570b54015444b85aa112a3a4c67d015d1d1e28286e3014a091a3a2c6052729096e17f825b004114b66ab85aa881f14b420747438c0a375239fc67d053e3caa397c3d908c51cb62a68a8a8e53142c61c47278b6227e238ed11922261374824471796fe22d45d0455585aa155238ace6916fd0e1e1c382d882f30cb40bc470f87064032385c1f30c06299a384c60107511c062fb83a98a064e520e8c5fd0bc5072e2fe93948143074405081ca85ab0ea4380885105a91c0642783070752135c77b46fb89f20292377c4fb26151bb604a85bd8c0a09622d3c3810df911c603f86fc822b27fc51e85b31489007e18c81152612007c9cc91a52672132407683591a96052a19cc6710cce19b433985a7163e336a00fc1150632007c08a9309267219cc238805508de141c18c82a511b60ce4015838b0b7a10ca374c5f104ea1efa2dec055285207f219cc2a3267104fe300838d0a0e1c22077c50908e9018606b91630672455c06b859d01de018409f8495025e363c32386c70bfa14ec21a40618b7a0ce48ab80d70b3a03bc0a784cd086a17f403084850c8d018606b8061043202fc1a486a48dc31b644fa469792d226e219cc5bd0d2e086419c80d50dc20a52372c5f116691b860308b790d9f0d241a946b58cf612bc720433986721a66022914886731a5c34c82f30b7a053c06b833922ad1a662de83568d2f16f4242835704ee1d0c10d45bda292006c90583130d2d15662de8559112e28ea34bc48506a91a061cd83970c02519a320d1b7094518fe17880f90985114e8998453024112f634284bc8c6b112c239462d95d22ca2315c49108e1186e368896c8c331b4436b8be688a71aec33a845508a600aa30bc31906ad184661986d118610c5e18b86992125182e20d92708bdf0eac64440df81be2c5401840ef9ec6164401480ef016e0872195c1b9065631122f5c64501b200f48ad45e9816a10ea200c40118bd179e28985111715178e33d8dc48baf06a40d9900a8b872efc4e245c1986216863698c3489ff06f41a941b7884e227a0cbc1b7032d0bae0cb819f09fe1d02018c0310e0906dea0681b685d30bac174459f89d620ec6bf846e87ab12ac8bb879307a9166e269846c8b33395c3378bea8b2f1114264846c8b1f1114264858e8b2b2bc4954458f88da452c23d458d888a018c264847b09220d9c23641358a3e04d22c5c4b9140115f64ba84b912c5156e013801d023515468ac88168a9f0d9c23d44e182ba1104192c4e106490dd68b48375094113a648484e88a5f2ae44ab80f916a9148e02a856d1b4114668b98de889d31a7c90e8eb889cf030c6fd44d1888a4cd2054c0c70151133e3f98a5289874e7415d44c18cce197c3368673171d03b60768c0882d705ac27b44bd8d0e1a0459744978f121a4c5a3449391723152248c105022600aa1adc25b06b502b615580ac8043155c01042478aae091a247c41f287d0e8e32d83a286f703641bd42af8c0a3082126c24d055d122e1278900890b035452b447d899a39fa23dc4c91c79060634d8c1e81bf060406f406580ca300a08cc5ff023111e62fa917088c717cc6d34439888a37ba0dbc1b723a510362808a84851317fc14443e98bf62db21f3c4d326490f9635d8adc878f0aa42a843b98b7e260a1d9c4ef13210ec65c18b950a2a2e320eec05103b90036128800c875f0cb405a80b70e822b9c0728ec0875b45a41b7915715ea10d21d1c6630ce219a44cf437d8d2e30f21b8c5ff1ce10d6e00b86050ec90cfe10e93870a9615ca190c5ff19650c3e34a8b990f7a519c13c886c8617134c5fe43058d2a4ca217fc60527cd0bf6322835885f3140459b42f58b8e5082178c0f908c1080602a8e8d04010bae1758c810c26321a175c60d0c1e31fa174cc85191a182c64542e789fa18041f3838908390b8603b8059018643a216fc69b09410b66283846c85af014c40542cf85062442156c545125d09fe2e5827e850b0a6c15d416385fe0c0413b816284ff17ec2b94271863609be16286670d69)) (q (ReplayFast.packedGroup 6 0x19ec1478bf30c423a0c19e92c71b36124458486c906520cb423380f30bb212cc25d8a1a867313242228507070e124403142f39606130c51880470cf617ec28093e71239086e91d8354830313344094047808e04d2079c6bd146224c402a85450cf21a6c353404781e606040238e888303130c518893100aa1a8c00a85fb00da16b45898e5b051e2fcc10d91b10c423a0c584872107ca0e5c8b98519258e06046048345029a19fc26c4047898628c449880550bf601b42d6804706724b7c0f8821b05e6188495a40478b5a01b426185fb1462011c0f8821b01e624c43518015113611cc330939510861b841d484f90da22e2c5d8896316962e541938b76896f2a2450042f3a4f21692023c0f3098628c42a285ad23660bcc02384b708561b445ce4047898628c449883790d4600542a285ad112e011a079c0f301f91046351895e81e7130c51881e90d46005403685ad0972226c0798e5b0da2288c4ed892b138a0a6414e40f3898617ec33c80f327ce1af4518893100aa1a8c00a92df03e20a84470882908221d248b981770a1b02f495a441188221432414c89b00da03cc2618a310b5a1a8c498805525be07c415088e126aa17ec10d91b10cf24f9c61084f9072e13641b385a50c7a20a40a645b985360a72079c4b91136130c518893100aa1a8c00a85fb0cf201b42d691b101e607c410d84730b7219841d49395072e45cc9e584f906ce05ec2d2863d10c220a42ecc6d10bb224aa2dcc4d9198a4e54208839706ce1694310863d067a4ea210dd1bd1cee086a079c06d09861a8c00a893106f228c444285450b5a46cc2dc80f29137130c518893100aa1a8c00a85fb0a8a19e403685ad0d36226c589828f17e61884741886d03022c2439087d486731af434d80550a8a19e496f81f106721a9e1b687d4808f1a8c36886d90d4e1b2c415804716bd227636886d9167918fe14d863e913716b426185450d3628c449880550cf201b45818897067210ac8f883971c2e46fc0c04897a36616e2079c889061203ca444c9c50daa26e2442c6d113b520062df8e948cab0c641a28654867319f42d68339076e1e4a3dec14706a504261c581088c6b0e2458545dd809a01440cf44c58ed63942239c5450f7a0d9c4c3446f88a211ba16ec38d161507863518edc83131dec29d406d80da04d636b81e0824b15d42bc866f031102d605a829481e71b444e28a191256011c4f5406d80da130c2fd85ad024a1404590813501e62c4c10cc44b042f124446d413580320e4c09a82dc81e701b421586a3098600544f6812501e6054209ac5ad164219e42b8866f0cd2198c23940f3886217ec2d68b210d3a24c4518854500aa086405f813522ae261c46382170c7a112c0fc8635247603ca09ac445098a04d2092c06d024a10ac0a884c30bf616b497e8b130cf224c42a282f306ce177449c88c6824b1a8c261801500da04940a8436b8862471a092c679126228c402a8801004e0e241b5836923664f2c0928205247621f61a783490ca920062a285ad0b7310ac17944e98cf21ae42a3889c85f70c4c1a4812d05f5086634e86210432168a237c69f16590bce2fd942d1c7215ca176c69f088a11ba16ec5ad0af215cc1c987ea83b715242a8406d80da054636885b9140101b626186a3126228c402a85450d3a15ec2fd82cd0b5a0544274806d1642261c3c88217248a1cbc31a802b014e14844b28e171982036c664915705e632f46868c9880db13a44988a3100aa1a742fd86790b5a0e5c97e917309b212bc1b387bd248a331454c812505da0b7403681da89d324c4518838d09b212bc9228cc507cb104452a415189d224c451880550d3a17ec2d683131002085c92283e51642054401543e594620c4c34e893100aa16b440085450bf619e41cb92fd076e4c1c19e87cd0a4a0bb41f244e9926228c402a83890f220c4c09892f509d20d2440ec42f017d137e2a184de8e8f1af43a3480b8a0219ec08784d309d603bc319893f033d1f9e27c86c883fb00a400e81fc8e4f1c9c51f4401880230da393c5b1148d0ee61dc8727077227da34cc14f0d32054a3e6c43501b20d5a3d1c44709f605ac07284f68ee71b6434b44c38da2130a237c67b0cea1b04237472f8cf61aec22386748e2b22bc91d46358cf6112c3f6426784ce0984866459f8a0e11242258491071e11d2268c527037613da261ca010b7e28fa254cded08dd11ce0ee847288af1b5c9694403869202fa14ec43f01f2130c22e41898d8e11b205cc44f1015012e410885b176e2c6402587a312c22d245db8ba1017206242cf8b9283130a7419b815d252a1ddc39a81891712145c221919083134ebc26284d101ee062205cc961053a0cdc5bf80b9158a1c5422b863508060aea22bc457060e50a222bc0b9158a0cdc61f84038ec21dbc70140b981722e4c27c86bb0cfa4e540578c61116a2dd419187750f4e100a05cc29d0d1a057422092950ee61ddc3f387cd0a7e150405c929e8097216c5db804b0f4502e65d4872f175d012e410885b1742012c275845680972edc5a4885d06322b14183850516320cdc05c881d02ae012a05cc6bb258e1b8c32e80b92505115e42d8b7f10422d2442e8319158a0c1c5c984a908ae10ac38b44a990b620845db8ba11692217418c8ac5060e141458c833701ee06640ab881d253a4b1a22bc4410952) (q (ReplayFast.packedGroup 6 0x47240e786a327320cac1a0857514ce0bdc3d086c709ee09121a0c1cf03da026c18c82cb02220b1402384c306820e5455f815f273241fc7ca8f0f0656381482444c386320d621a0c319058a0a8c33691c9008e1a8c33e8d6b064e4e643a2850301b2392a193c4af09b243d47929089214643142618635220a1bcc90a8bc285ef0c641658111058a0a8c2f3409b863207b416282cb0222356c8e481cf1a420bdc1ac866d0ce2026a122c24518ad0bde18c91c90d461832137c5b506b107b60f681f304a70c6437242458dae287c513892713ce0c9c50341ed839e011c6908ccd063219f4137815302aa0b0402881ed06b24e64455826d05ee388c8a688ab06320d640238d21199a07a43a282530e7e4e5427c869b11ee09120f6c31904de05540288859063207b4033861709860d041a3823c8a1b0fe4219426f839e0c641ac939904da453418c86a309b20d640238d210c51091602386d10b49073e0e783070d161434122870b060e0b14333867d0cda356c339882e848b073c183868b0596044432081cf0d1609bc18391c91ab6012c16580f70ab222ac2538245142d1b961ac939904da4532345c1cf060e0d641258ab4848b091451e4629999a19f412988608c1b136427f450d839e0c1c306850d0c4b0b2c02286408c1b073c183826f0baa14342e6409b8e12026c05a45cda392173445545e78f1e0e243e045cd858a19b426c83590e1231a2286c50d04de16d227fc15309fe2e922dac5d503e6344c136939882431ef41ac826d086617a406c9347052a230c15781208763215c1d885e7173916965c08ba316ee26245ca426f839e09bc18388b081db0b1c076814a8b0b173c0f985848b43173c0f985af0b0b09b4689455d93fa1b4c500450d839e0c1c1ac424391ae090a1dcd23b06a10c8e029805505950ba63698be8852f28241ee8a28848b0e0c2ae93de84872e9c5da41cf916a09bc0e7882127320c641ac826d0c5209bc1218297048a30542558c3512f2183444b8df7020604443848abf0fd62f047c5809b00fe2a1a122c31906b24e641378243052e09b4314827d1be20ee487b87090a8a183460a899d186a225c07b81110136091214bcedd05d212ac2d04243a7320c641ac826d0c5209bc4cc8c311822323444b843f09561a2c07b8103022237c41dc845d0f661eb43ef87510ede0a5c1218c78839f22d41378821116a0c8c253826f039e0ba42a28c59094e09bc9cc831906b209f444b80f7022205146588709182a026c12285a081370c6498b81f301362a6c6ad8d5e848b10fc22e87b30ea21b4c5f48aab00fe0912174cedd05d2161448d42e9887e16820e7c31906b214ac17486251bee41cc2868709039e0ff48d282cb03e602d20e7c111028a04ec55f8efb039e4092286c5b50b9a43e2191c4a704de4e6418c8359176626646188c11112e10fc07b81030222051422e8cb10f661eb43ef87510fd21dbc646868b10460a5c63c824316621ffa121c6f106320d649cc8c8d04da09f404d8aa704862d0c2d2832316d6356c28688028487308c0f482428b4b0c645a1832316d60a846ad88070a1a313c71385a50ad64e5204dc319262e180c0f9809b051a01c41cb83690c162a6c6ad86e4852f0e0c45e88a3052e07a40ad4823986232343458bb305d218946408efb1cde0eac1e8882284df0c641ac8bd509ae09bc6a588aa917b15044814823a1d61c6c87941cf819206947c581cf005e208a45ac3191163019c1ac43b985d20ee2455c31909864e6244bc3fd059611cc9328c769063135c41848838bd2491409b814a8fdb23445d840b586b20d4c9a3826d016916a635d889685ab16a41c685070c022bb4537804d05aa29f46d7408f821e023a185d35d0de21fb204dc09b03e64c5c162811106150b26283867b05fd026e0f986050592026c3388882813707cc164809b0ce2243244fc4c9088a0b6244dc4b9081d225e3018679283921c635d941c87770eec73980be9053489490b82588b3f29f42cf8e568ddf0e34377430b87121e4a077c2ef0e961c12047c505033e023c9a5830b09a64f84077478f8c0243446db4579a1a215e21dcc62521ed076e2a281da84b7142c12d41158772045224bc685092d1c16177878e8e031ae43804179837205e231ac0330e091526360887085df152431a40ed85de03b2021c6c1008601140cf480184ba36f23eac05923990cfe35e87d48253032c094430f8b8e0c3a135c26b067d05961fc816482cf006c0b34263819a3d2a10ac263042912fe8f084be822f17d44584107820e045a3d1c5ff17ed024e00e809300a629ba3a4c3f10f4518de21f86368d4f0e0c1c08b4c8d371b44256c69b171612b45c0469b896612e45f7464f8f320d522ecc1c1268d13d6128934c8987054c60480e382aa038c0a94401917e10020b8c171094a13d43398ade894b05c427b4473865606e499782c6889713fc1a981c10949045e16282cb022e1e4a1d4c1c1037a1272179c64f0ac1085e3688ab082a3146c17c412b8256076a079c0f9122d011e0a8804701e6130c30185ad16261514590890b0896085c1d440f381e60bcc9b643e58f464c3a1d4c0f30dc10cb630285e286531b445a240f3826a0bcc07980470a0217fc33d85ad02462fcc3648431067608143be82f881e716b440080470a8a0b7417985ff16422c4c49886a3002a) (ReplayFast.packedGroup 6 0x44c08287eb0a260de42c486d11256282c51584651359162636889ea88cb057439942df8da22712092c6d7000e1a8c2e984d3086e049406b837918c603dc50389d71382249c4d493b1239e335a10cc6d70a02001c24986790d4603c46a385f507160e4c9f382f909a608648d88c6301ee11942c48a3111c610dc1f3813905be05444e085950da220842598c328b2b16544f345898d7219e42e984f502a21f7216fc52d05be2a922c2c0f912a5139e36c8bce874f0e9c4be416182c2139a2b5c3a705e226da2aac69f0cea128417182048a5b16248b488628a3f05043cd40f581ea02dc11e45138aea15dc2fd85d289eb18e48a28862898312e41d344938b5a351c02344738b5a0a8c2ac4325866e057419244538b762942225d40110c5106e2649302880f24a4504807f13550ff636b8bce85d7153429642a595f2043418c9309054a0d641a982eb009a13d21ddc5ff07750fb61ee8cd883ef07dc2ea42d58dde0b52193c1ed0e2d0b2e7b58f871cc63df47a788d51f190b1e84590c71e4e40e487088d5220d041e2fb8106858b15543974253817a08da0fecbaf16ea0f745c94101a64e4564014810081c3094c0fe80e084a743ec77e83c921f9087e4968ba483fb0f3c1e08efe8203154c08041f196fa2e5c62e41ed83da301c1bf838317b107b61c083831775073635c8d22832f1aec3f341078d72178a080c5f314b617c2077c02709f60fb40b540e19e060f14880409ba596310a039c6cd0da20402033c8b901c2124c2888c34800f0c640f68006801b47d4250400780e60c6404d818100e6073418c80072852001c039810d269610ca003c07312b20c641ac80730632001c083801d004e0034077810d10de052c27a8196801b01cc18c80070cfa019c165856b029600340cb4067821a01ca003c4c300e62be40f8806703fa01cc18c82c10f2601343a7800706a507ce5fd837f179507c6344807283970e041c18bb880e70c6404d80732782072c33682c503e60c640f881ca83e707cca14831c83970c641ac81cb051601cc18c809b06a613341b5815283970c641ac807304a61d1463440738136214418c81cb00e650a40f8c6bd0cda0b1435c891c80e707c418c81cb0cda0b1416386bb0cd6026c18e801f00e604c4081821f0692054c29287e5076e1d2a0f8c319039619b4162809b080e07c435d86610d7219ac1fe9167064e086a203c09b10a20c640e5866d058a101c35e80b4880f07cc18ec5d506390ff61028cc1247646f438641cb813621440e543419422144c507432b9606133a0e5c31903960d62193c44b0e9d072e18c8ed9064e17f4147828b03960dec20383530caa079a193c09b10a23b64261829308690c8e36c8b1c8347068c0d28c9d23b2326218ec55919990c6e28f874e86230a5c525430d8f324932000cc891d3e0f146ae8001061a060c7d640b995d602e4015430d9f6e0f147dc40ed804e0e6a04dc09b063203b49cb82ca8137043404d40ed81360434076409b803e026a151c61d1096118a150c965040a48348e18b6284e31874396426f8da228fa121c6d117cd07c6932835882b7090c3f641218a0e107204dc121013504462f9811081370c6404d81f102b6356c1519429046726f41ac41f186320d641a9865526dd044613785f0813707c4611809b0632056c9848d5b0546044411982711a8e15642618d6b064e1c049cc8395157e057c239831084e307c411985d5063217320e9c13503a6293a119c1f1261204440ad82a3054a199c18c809b0d6609c43de82330b9e03c43d08dcd10c508ce0f8930904e21ef418e826d0632056c33386b3054619c46ad809b0466355c2c485f10bf208d2119c1f1261209c43de831d02b60a8c6118d690632199c359867101361ae433e85eb0b5507c62618233061a0c641fe810303e203bc6344233861a026c18c823283e30c640f841f79aae162443141f181361ae4186831b03e207dc2b283230ba61f04150832b09fd0a861fe82a10cfa2bec34e845310e50cae33e809b06360c8c35c856b10c21362191c31b0b8e16bc2c2831c86370c3404d85d5063608ca18ec31b06b10c3618c936f06b10c06029839a827709740e1409b863207b409d8319013619f41868c23058a199c151831d06b213fc6b5830109b10c4683f90491f2a381478740ed863203b41a9430d8632026ca14916f06a50c06215864310c21aec1f988ae84df101c21a4245a54e292a0e7ca010da227fa09dc31902760d620e1c0cb038504ee322809a82430c640f6409b8632026c31281cf0137026c0908319062213fa04dc09b18cd048609083191ab6308c05a812104de056c15186710cce19b418c8d5b0cfa091409d426f8242056c333831901361acc633413b8baa026c41841218136319c090831902760c8c04d867d0ada173c2ea839b09ae009c137829f0582220a137c6952556388a09dc09b18ce04ec090c31909ae5084359866702424d1209dc31904de04ec2b583190f3e16841ac413b865617542e786950276135c18c8301233a0a840904301863217542e78695016a04ee18c93db053e0c3409d8300865707cc2ea84d71169091601f8603048a1b2217bc6d70da22aa2122cb35009e106c30591f1016e13020f6c1cf0c49026e04d83190c4a026c0e7c319272d026e04d831903da0b2c08882c505460a9433886731ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac093828705431b641fe428783560a84093812d03d20a1c14c830905be1b649e38bcc85bf07ec114c22f04520cf41a692c6850f06ac0938322835706ac093812d0c3216fc2d880470b5a07ec5f9861d16e506ae0d581270c3106ae093828703560a84093812d03d21d7414c86d1278e2f8a0d5c12d0be606ac23181fb091608a41908431017e00741f792c709f2065c28e929d0db906ae09382870542049c09681e90eba0a640d586d117b90a8609386d115a9049e150812d024e07ea150c6d107761b440968369054207a436c889d1cc21d9c3ef8a590ac50a8609682df026a07ec1358501051e048c2ff8bf70cd60a842cd42df825a07a416f8a1886d31b4436c8af7025a07a435181fb06d209ac4df93ab0fbe205402b826b025a0a3c71085ff02461aa45fb84a70cd60a8499a40f581ea2cd2208c5171d690f961c2845e850f26c418489c8825b2c0c09a803f04de00fc1f2808f060e04b41439429081e2a8c0af86d1125627ac5df84ad0c7e2862096caa305f2134c34c8131025a0ca449d8528850f0a1c1f2440f8262133434c43e9909a26ea0a8c4d302a22f6c8d8821e87cb11d404743bb938a0c244ed42a592b20a92077c44701dd0ebe013846e870f11dc24b436d88920e1a0c4c6bb0d72459c10289150d820704294848703110b9635c86e882571514095423d8cee1ad2119c3af02f1072e36c81ca842f0f1470941e1833e03943a04125811202b2067c4b90249023e01f80cf011e049e368836c811f2c0c067803f024e023c11981e10da2282c50c8a4d13661f843da858b0479049e36880cf024e085c4f58135125617fc08c8bf7024621a4637815d1455085e280867b0c6604d2093c23303c21b4410b8a0b1256286452680f91366049c26287e285bf0acc1c285630fc61dac73082e50b0a0af20f0cb03019e078409a828f258e0b7c11483490775078610b86d1019e09ac4958a1903c204921b6c5ad0e4e011c1b6861d17e50db62298a3e86d32b1c5708e21113509ae33d826a85bf0244282835906aa08bc139929d069a4b0c6c4426b8d7217e499b40cf8da22b6c0678c2304661b4413582b786260f9a143cc2305bd09ae03689c5177e09ac5de82870fc61dac9518aa316a10a1e424856284d727145df806d04d6104436c8385035a2a8c5af426b86d227145df806d06da084c408826b0fc61dac15b864d050e1aa21b6c06d15060e140d68aa314d90da64e2806d06d22ef44b6812509722dda1b4c06d177e0b943b387df04d709ac2b142e5a5460af4551852e850f129c1898812847b0e1422d840e84671b4401f8a3e83e70c4c7b840cf807e08f406786a3008e153423940cf9606001c01f81f30d46033c36889ad147e282c4ed89c5177e08cc1c081ce83e71b4450c89ad147e282c4ed89c5070a07cc9d994368467158c37e87e304661dac56c426b870a3062067c4d3019d08f601f86d1147e291c4ed823d000e271211ecbbf104d08ce4a2807f15a9033e0878813019e318a0f9c9ad147e2b644e241cb839607ca067c0cf028648fa10ec4b91db9058e099816284331114264862a83ef110c5fa410987ca4c3c5ed83690e9102b6284898c807f1a8c01f8015026900fe10c82e503ee00fc3518109043a180c14782870af2174c1c98e591626198c11e80ad0fd50876003803f03ee0b940848b03062614042c78aa101b210dc49985fb0c8a0ca413582fa82130b94634810905ca19144d34109843a1a8c76c8109043a001c28c82e5007e1a8c14992130465087609a81091536001c28c82e505260a2c909821d0bf607dc33c819712ca22bc33c85fb10c20552178c58f09f60bc2194c4d305f20f9429442f1888a132434f8131159d0b96908803e85b71b4436c86e1096630aa119c15509b204c40a541f7960608cc0fb84a70bea1ae433c808b01e2001c0848359242e14640aa41f783ee08ce35c86790bea4cda0fbc1f70bea03c435c867901160bc41838359051a351c90b8197007e0b6c1178547000e1a8c28c85d30d3a14b41728f8483ef19e401f85f505e20c1c351823315421ae404580f11a8e174c54d917308961a7424981f706521cb2119cabb154208ca172c349107e16ac47f814a85b7151c07886b90cf204640279429258e0fa416d82e506d9124e57a8c6b02e9112e2e98a9b08960ca6311823485e317d435c86790116124c10b86d11256049450c4217800e0b7a084c313007d03ce4858108807f04d43518015110a00fc003830905bd00fe079803f01f903ce07984b90652210a092c0f905e103ce10b8329024a28c424980f305e203e44a4837f128d0bc69d08e970d5103ce17888110d52193434180f312990bc63d782f11231085e003821706530ca400387f9000e0ca43aa800706521a1c09285fb092619e42c486a910221ebc4d889af06fe065c2b54589800e12e447643298926078436886870d5220443b18c3f12550786368858a824b1b5c194803f024a0782289c4f9099a4c52092c0070dae1c6436b8c8f09261a1c61f876b10321aa425c936c807f2c0c2808679024a180c03881970d7219a40ca803f040a20a48e18c4f04e649c44578720824b049423ac00708cb0b7c1848884824b049410cca3102690496280812509a610c410c92130946044c23a4219824a17ec33c850127ce134c003821912660f943518c6301ee) (ReplayFast.packedGroup 6 0x19ec33e817116ca3a4c215842f00ca1e3440b85270bfa191c32d86770ba225dc24a878a82e3063427e8171044e20720c6c18d0bfa13f435d84ed0d92197c56f8331085e1e0a0c6c2af09fa1aec2fe818d09e10abe11782af00450b1e1e3830706050b06189840e82430fdc09040138a1602540094267a726128c00c80451812053a125c79f18a20c3c02a8ddc83c727a43ec81e3138508ce3b987d8845b0fec1b141cd901a098c3ab41b789a214820c1c4951aad05660c1815883470b04488419d84820582092c18723122e7a070cd311a5e1b22060cd0f2545002e1e3800b07d1004e009819c816f12aca1540878cd2243430180871cb215c420a80c10946485c05b87208183101405cc2050e2a46fc96a80a9878e32c2043c6c10d761ae435e801107f208fc95e808703de092c2b6824f249a357c910891f07b2459c9228d6124b632e46378cad19223344213803b0dee02a2043c6bd0d724af433686690cc219ac30183091052105412c8405115d00f60d18ca080230f6c9a5884f01ca11e400880950a16180c33c803d063e37542e5845f077100f604a83db2696213c072847905ce07d40f781cd002215b492285650cf2180c00a8ae508320dbc42783b326960394285809502fe0fe411f85d30af6117c3ca84ad011600f42f486e701821c1c119832f045a0d5c05c8137189e04942578e5305960b1c03b808704ce1bfc0db83b10852038422581a7066906de8908f23036e4452256c6bd1d9646b222fc28d0fa200f40dc86a500950f6e2858679012a180c9a5884f01ca042c3f585770a921b220e6c50b0cf207321afc0a5160e1b221a8cbf3045e2a3a107d3af041e062a19bc5050232177419043098cf215dc35f86748543288418489b482b30d7c1fd815904371e14041420983f61f646d8415b8bba07e2025c01d00521af435c91490096056c15086bb0d720074013802907b21e846b08cb90786477c66686450435056e014815b04120c0e6b48d6b06a1082600e914904121ae435e80290542334465486bb0cd2198435c83d922ce35842d585831481082635c86bd0052357a0adc6b90d7a00a46af881f009600748a486bb0cd2198435c802700520824457870d22ce1e846b085ab19720f0c0ad4209803a452440f804b0d721af40148cad0542334465486bb0cd2198435c801d004e00a41ec91670f4235842d58cb908be056e1e08ccd06063312025c01d229200a40258c4b0d761ae40ad856916624d641028d2d0411056e33486610d721af40148cd102b616ac1b782a1a49a0812025c02907b6012c2d686bf0d721af40148d5f0c8d012e42d801d22921af4150804b199a17244e3801d229227e435e89dd0d7227ec5008613066e2d645478cb485431aec35e84c1172600544b082a10959130633085cb0d6233340a486b2895b19a42378c6e892f07043c14493862a2a8213cc5450b8e1a544c3886d04f2455c5cc448b902207a49d64195a29e2c12078c0f1258e46cc1f740f18bf606548a280f088f307d40f7802a86ef17ec1bb84792802151c4e886b909f629521bbc3f113360dda23ac6d5144511ce52289ff125217bc510446f8bf649148d8857688cb097442941d583aa200453a445f8c6215fc521440180aa013c59a422d8d7a08b211cc0170471026e04d8401185908d60ec823526de247430f85f30c8d116e56f852888a714fc2c3409b8802026a225d07b21060f1475f40ed803203b2129c25302ee2382224c38d1b6d0e4633c839080230bbc0088b13005607d438241638d3e1e440b1802a80d71b5403542f78d7613f43a1411b8d3e0bda087c505021e0e3454240e781ce046a208cab319ad0ff65108a53141228a42088a4a85d30ba45f242dd89fa0fac0b5413f827e152c16e413f85de124409f43918a16340a1c4c38907221e421e3c30706b20d4c367826d0eb10eee07c8a16873f1a743a98c2e86331b5450c42178632085a1a0c445078e163218ec34114310c6636d86d3146d0bde1558b2a85bf0e0c56442a59aae49e420e42a38aa61542150c15d169104866d7812084e3145c5ae422d854e0c2a10ec4631aae09c210bc28714a1074608a81bb8a9a0a8a092c14726950436093800b054a155c093800b021a0c64437810b26964802005c2df08ca002a056d1f706a5002e0dd867b024e0494005825b09d5002e0dd81270cf6049428581cd042e06ec0928127038e17f40e88e2b227e081408780ad0016102210bc127024a142c0dd810f253a06620eec22903b906ee0dd8b028217042c63a4213842e38920ddc2a1024e04943518557042608742858095033606ec3f9835504e6064210ed34b267a05142ea831d19be051c6fa421385421a8c109821d26d9084e150821305420d92109c22d1022084c17b42a188560492116c6d10d521a1c1508a68845300a47644125826a049c2ab82290cf614241b48633024a13ac21a422996060e7c093808f03d208a42ab85050bba0c8403e885b0da208b440883bb0d0e1aa425c85a717790eee2d38b22845b1f6c3b193ab168239844df4229824e0e7c04782290d72141437185dd045a494a1cfc55706d307ec047415182a20be2191cf810b063e6a16fc5bf10b5049e3688adb024e10ac09a42a183d60e7a093c557024d0a1e36a8a3283570e0c2604127800e06ac09382870542011c16f812c850f)) (q (ReplayFast.packedGroup 6 0x28040e791a3138e0a64346831f10a20c1435b89f113f216b42ae85cb13ee12dca14881b24ce10fc22189ef02a227ca078c1d10ab1038e2e385fb01e224c4071838b049505563e5833d258e0d441a6412fa85223cc18f8a34819f033c50840f18b9228c4177827881d7135450840e78db62782071c27928cd02ee1918fa28173332c055ce2d078a3862042c50305fd00ee551810c800319e42fd8197010a038c10180ab017600042d6800701720f1c01d40b9810a038c2d68203015602ec0008007137e25c401dc82d137e1b4460780cf1761000607184310c8a193c05c842b015600fc05d8b5b01c600ec1d08203031e02140738007000207bc9264001807e15b42e58283059e05ec00081ce81cf185407140bb81c6172c00a40b98156080c07185cb002a3a4407185cb002a10ac05582030b8a02e43d987a70fea186c05d86d1134a25f205dc37f12c6256c568895c817302e430d837f25c502e6368857d074d02ae10180e30b8a172c2158085148a02ac00a80b9132a25ac4b0897312f605cc1bf85e10fee1ea44d240b981c6172c05582030856171452280850172292c50b80bb06fe27fa05dc6130a860c4451485e1180a02ec3fb8185181502ee1ee87d70f86178205cc42b01c6172c50440ab81c6172c529403b8076038c2e293270406172c0c780e7085617ec33c8431077a02ec8ac85650052009c00e844f002a026405c88611a5602ac075814d025e12645eb8675057e03c411382b081d70b0c48840ab82aa054c0d18ebc8077038c073842b010a00ec1f98639032500ee071863901c6172c01d842b010a0cec32280ab0622435a055c085067600ec07185cb01ce10ac0558311223902ae0ac8059031e038c32280ab010a0cec101842b0b9600ec2e28a450b5a14ac0758311223e098450b886713fe292c504837f07aa02c430987d282b3063c07186450156021419d803b0406172c2d680e7085614ac75d8f171e363c4c77380eb04c207f414b807b1e2e2f844828c4d181a47f426e837f07aa05fc7528e5509963a64253849c8157069c75d80cd1dcd00ee07180e70076056431c8645032602ac0d3c0cb019241aa0c9c193084210a488f4193a23a108c89240ab8cf210ac0c78cbd007e05640c980e30c8a00ec02c85c501ce14ac055822d210a42f486d91bb2206069c13181f4815719e4215818f197a00fc0ac8193007614ac07380e30ada18e43228237006a18bc0d780ab01d6070c86d419380ee01ec03c8f9720962d6c561819304ad06be094820b04ca4372075c5fb0cf206a40d781b50366410483a900701d61d045798e988417016419a81290e72082c835422d8a5610ac01f80e30076056431c86450b8a08b46c291bb184908b602c90b920c6429c11690c0846f0164884910d219e41e488880cd045b06a4130928903eb1ce41054159810a0cea01dc0850676038c322818f1dce10ac01f818f1e263aec066803b197a07d201dc18f1d76039c78b81a901c615b47838203085614ac29d84310a0a2d8c72f803b045a056473e8ea500a23a6443f82c302a5080e07382f883f30dfc4f84173932a25ec1ee896a81c710ac2fd80e309a605cc2b98571037a0e5c00381f9285246ca0fcc1f50626012a0fac5fb074905ce2fd80e30cd20e92071c5fb01c606f433186b10bf6038c0de80e7003a15148ac8e9d0a761404282818f085605cc01f89a71d062ce40a68e9908e505ce2fd80e3003602140fa8172837b080c2b940e38bf6038c2b880e70a7614042158b170a0a10c40c78007153607e428c82370299038e0c780e70a761414280842b0bf62c5c218854b0a8a038c04281bd029a001c0fc823797e638d496341bd8ff62fcc54792c681c7038c0aa80071221063e073842b0bf619e40c781bd0ae6269c33486710cc6012417c91f0831f063c0dec4312481063e2e580e708de198c2fd85c5017619bc751853d085600fc5228085031e0ff2073c6790bf610c4215808507e614d48a785fb0cf208140e080e6831f294c3098a4a81e302ec8d9915881cf1e0c1af4071810e01c205dd15922960dcc2bb4085885619e437d85fb0a8e021405d80550ae200741f78aee8177151c2fd85770ae619e437d84f4810b4524042853901e1021607885010a0a08dc2e580bb031e151c04286b90cf20d5433f8007069206f435080e7029908de05d85470d7217ec33c8d470ae2191c2188007011603c428083550a32490471a8539029903c633c80a4817719141bb863d10c5021605d800701e20abc1f7822f010903c605d800710c608bc0784117868a0d52078c639022d02ee2a385fb055a08cc2b880070d7219e4218863910c602ec15780f1046e1e0a157c6790df50ab62a385fb055a15cc28984f4855b15b464a82330bf6452c35c867926de218421880bf07520d5211bc861075108ce4c9818e82e3291451083ab13fd008e0b885fd09fa1aec9ca80231ae207ea118c6790559008e27e85fd1ae2008a0c6c5c3147d01963ec8d9c80471aec27e85fd00ca0fac0b880230d92197c47082311a0e2b7c40e40238d7613b4364867d004505ce11b8a6319e101962fe84fd27ce05c42fe84fd0cba19f433d84a524f622a42788173031a1074215842f1bd201943c688170c8e149c23b865b0cee19f42e88977090e08cc68a80371b55063632e927b02e613f427888a9094a) (q (ReplayFast.packedGroup 6 0x129c03c807b00ee39e49688379016e217c8d386d5115902de33b879f0e5602dc41981730a1a226205bc7a5158221041ad88ba813f02743e487bb0f6221e443a8877088614443d280b7013e21ea059c09d0f921eec3d8888d111e222c22085110f4a02dc449809f931e217a04ec07900f64a7c89488c4810f000c03c807b11ea237442888d30886021c00389b907fe138c3d587cf13c21de4452408790a2234c221807900f6001c27189b90f9e1de445289e111f2124c443808710a2234a043c68d0d8e043c253807900f6110c28b84e50f921ec43dd84d50902228450883ab22ee2eb442f83790f3e23aa001c07900ee03bc33b810f0006001c04389b910a2135446988a114220ffc3d5887109fa20f445b92d10f8a2b02043c003000e19dc04380f310e21b54423408787fe1eac71584fd0206021c04bc6d51199021e08784a700f201dc07c92d10e621ec42309341001f21440fc88b28007001c00180e7000619dc00783ff10e2021c08189b8810f01e403b88a50eee1cd496886d3108d003e08780eb0db6000e07188c10cee17cc43880ff0006508446f8097010e1cac007885f02023254110809d10be01e403b80b3013e3d4494e87cc810f237c04b94210cee17cc438810f0d7601e403b86ad0376310442f810113da0274059809f1ea213bc04340b390be027403c80771eb6189c05d409f80ee15fc2c085ed1f39027603d80771bfa3dea04bd2f10cca297a001c0ff01ea19dc2f98871021e1abc2e486ab10be040400183eb013a18e421780b3012e19bc00c82dc813b01ec03b87530c723e847bd40038be621c435d807900ee000c0078087088e0e5404e815f1ea9027633785f3253a13bc2f8863b06ad021e3e587be801f0344043809c800717cc43886bb0ea6000c05e8349100a1efa001c753078e17cc03c8077013e10b4007880502ea0b940018f52813f01e403b84bf22f6115400d8175013e3d4a07fc10f05ee03fc357942881ff50840dd815481eb08ac2e588c9046608d417b815481c703d4460800700f201ec03b80ff137223e44f088ef107a22943ba87770fea1cd42f092b325a2217c4758a11153a0bd407140ff81fe1b5444a41038daa220207fc10f00f201dc36a8881108e22943bb873509aa4b4446640f58cee21c4079c00707fd03be48986d511e903a61e3810c810f47041ab4075868e100a027c203137101261b3893680570edc2e8402583b20962006c025099204c4027869f088a19ec981846d0d8200340f28490804b009423d84c9026201d46ec8c5b06ce12440158049029900962648131088a227c6ff838f00ea013c34f844508d2128475b836722b20e6401286bb159a09cc48a81c103210096222867b004a0c2a03ac04f00ea35b409884c903b501d626486c10cd2242c04386bb0d7a013c03a83c7088a19ec176846d12ca0814053855505c63adc0c489150382483408f80ff044a03ca053c6411961013e1068671009e029c30185711216062c23d80e912624e3417d82f081d3174c1db8790814f466402782ab05520a9c14f866d00ea1a7c222867b0992227c20d846d03ba1b1c07a404f809e0aa4155854f0055013e15482a700ea10e402a804f08020a2409040758bf2040c154867b0d3e01d4153919901de384419c86b9032901d62fc8e2b08f6040c0958671088a01d49d785f922d217c4053914b01d2118c1be8ed8814f11ec2fc81030ce21114095807522d217c49d7801d0d3e4c0c263882522b2029c76c412b82060aa4155802b0a9e106a08dc0cb04ba459423241038d7235b409884c9039d009601380250206124408d917301da04cc0958451055600941e38d9f02c504ce00c802504b6021c141411b804a009c248811b0257051c099869f184e114415580270032009407683af142613a40958a99067e087a08dc1e9028a046a0b1c2311525046e15581330236009c00c802509221a7c6138c130d022a4a0a2c2ab004a009c2288019078e0b5c0a28679196208c40b1425b8cf20e242b3862c8497347468f86c8846f1e241c38c3483af075c41d422d8d1e1a4c4e9422388ea286a087c31f021d087e9268acc84170e541cd804f0b79081e7508258835f1a5c36a818c8243104c21941139e2210da087d3932346460427f835901aa099a01fc03f0966216a084c19305f214a40d7898b021100fe34d82db056e129c16d869b05f2043401f8193141a0004087810918d614a201fc5010cf64f9c506803f0ade2f6c99a867308b5043e2cf810f06da0b541c6860102262f6c0904203a55227820fec301029507d64df8047275507be2c88d8483a30f1c18a8cb0807f166401f41058da6063a077c113020a03bc3c882c4831f29440c78286839f1534151400381a6000a0dac3130445056e1e384b080e3196444886bf0d822b5c0ad825114ee06e435d92b703fe01c435c8b06835f064c19441a780661f52006c44f0019068e0a19396831f063c10341938a0a305c556418f830a249c1038851063e2f544ea84d7060a287c4eb8665148629440c78a15087e064c28184f906b20d4c5038a2701b20ccc136851709c20a544f3822f1492365c26f419389ae2f5429d821f22921a6400c81bf026d063e28082f90952452410f4185863e135c40941738d7a096c1c889f682b31ae435d804b07e905460e7815109ae12da0a8c007135e) (ReplayFast.packedGroup 6 0x11e33d80330cee13642158679072a32dc1938151094e0e841de8d5701ea06bc2318307097a011c0d386a882cf0594663816707c106be0368133034f1e5c1eb416788ee325c07a81b300b601846558033028e327c64980cd04921c9491b875f23ba059c31c8ccf034310a4004416780c232ac019862f0d86191c0b3857b0c3a18842ce8ca704ba3a1c1408ca3047e4ad20b3cccb0cf219dc08a405f9976109402f8061195600cc33c86770cf610ac0a88395193e03ec65b81a919960d7431c8ccf001203ae92f80eb0769059607a86c50cee19ec0a08139198614ec6498121806e11dc25740d581aa324a07ac06106b103ae2bd85d081b3179451040d580c204e41ac40c384b2058a028c3cd07a2330a019c1e100a219e433b80330baa332c6d88e4100a6030a019c15101aa014403086790cee19ec06c80590baa37946d880cb006603ac0348e1902ca03d4168857b00c2379437986f5242a49a474388551b96341413b859d01a63a2c72680bf1c7609840d0928881eb01846f283bd26a64564993848d1c8e00a471d85d7152210840908dca81d701846f286790cf60e5420a83f9033a341206cc6790cee175466540d580c20d52061c15100c219e433d83cf0792382c6eb8395082a0fe40ce8cf68173018465583cf1ba502c60a8867b028a24f2029c6c50d8605440f29279142611dc029803701c102ae03080cb018633aa020c1dd196e0104651405180ca054442280b9108a054403086790cfa07846658de500b2079406581df03f608a411f915922ae11dc243848d1c8e354c0d980510b3a372c05584210f2a38ea055c25d01e901460d980611bca032c02c86c50cb6195c3618e4d0b4609842148051016203848ae824880cb015403086790cf61b0c33e81fb0452494c1ce8415004901860328061034e19e433b81150ab20a3c30e80471355019603086790cee21940558065199606bc24240ab80ca03ac32d865703b6059c4c38eb319950186032815101d619e433b867d00c2174408a8ccb1c9a035490b84a31c32006c00e83e3077e372c716858307822914720800b029237d2030c16700ca03ac33c865b0cae19dc361867d0b460ae46ab85f100c2332c2ac8047051e07ec3ec8ca280c30354251801d00c1019605580eb0cf2196c32b867d01b2059c8ab83bd005207e421b828f0c7a168c6b581cd00c907e605580eb02ce19dc33d815124f207940ef84d908561b14361824d054902ae0b381a702a219e433d8069072a0fe4055841502c23412055c6790cf60e541fc81a702a20f2c20a816119ed01a603480fb015507961e983cf1c31077e70983d11c81077601a80331b4502e605c80fb83ba03ec65d41dd87860f2c65b41a7847e059c06c86790cee19f41348295034e036413482950c7a059c075865b0cae0ae42d18d5703be4dc20d3c11503ba073407586770cf610ac32281a680a301447584065878e0c4c032828d00ea0d4a0d7c3c7062637d2075c1af01d619e433b867d0016056c51e81e502a20e0c0b38ccb242e38620f2c6790cee03ac33e800b03c906be07586790cee19f400581af03cb15643a7847d099d06be0ed81e5076e03ac0ad81510cf219dc33e800b147a0e0c0d7826d00d20c1c33d80d902ce471c0fe8e1883cb06bc0ed86c50cb6059c3bd874d0e220dea0d7cf8501d703ac0b3c6790cee3aa2075c0eb062603ac33c86771bea01b4032828f0ab1019633c86770cfa07ec03240eb8cf219f40f281fb01d6059c33b81e1035e1b443ec41e5851a059c3e8847d0875078633c86770ab103ae0b3867901d619dc52941bb870605420d7c6790cee17546d841678c8a0a3c149828b03b602fc33c867d03f611f40dd8167008e06bc6d8416782a219e433e828f03f6196c32b86770cf61f640ee863d0b4635ac242816719460f446d141dd8cf219dc33e820883b719dc0e9828f0cf219dc33e81fb0ba204546d8816382c61f620ecc42305c1073e0298da0828b12e40a240dd81ba047a0e6c00b06d107060f0819a837b194c10541a789b208f20cac42b025906460ba85cb0bf60c7c35980070cc606f496f827e82b332c41a78158811b0a4404641899abe026600d8099004905d6a14831f000204be09786d50db2294a0b9d2250231058e368818c82ab1b445aa414589762842099c135160604cc266813316060c4c21586491026491409641338db201b41e386d1026630ac34282db0d5104ce03b8001078e10ac1b4939910fa130a001c003039904ae00181a68253000c8fe4121800604a2004c003001101be001806e823f000c41c41038006192a080c0031cd502c600180b081ff000c93040f9800648c207ac00323a103ce2e880010ba503be1c082de81d7043422b40e789aa043a071c6d5145503469128206817703140c381a9121e00c205bc00b13b102ce1dd89c2813f0a841e389cc813b02f41a28169022e06640cd8c1b26e9025e99e831b0862193a043cc6b1b8d01ee04a923e802703dc009407995a6250c03f8a608007000c368886a80ef0c4ca1440038006219c007c4d7021d000e001808701de001c00786d511cd003e08784d507fe0c7c42884a70cee01e403d8077013a1f3c39b8779013e22940598097118a39e4968800f0eca20da04bc10f09aa025c2888443063e214408784d5013a1f3c3bc88a501661cdc3e487bb0f62)))) (q (q (ReplayFast.packedGroup 6 0x10ac09080d4806b00ac64b800902a2000c01986790cee19ec1ca8cb7078207b465d8e0d03061254231803e805700242538151006619e432b86770cf61b0c08e802b196e0f040288cbb199618e401a83bd095e1c8c175842b007e07b201ac061195600cc0a88009094e04740158cb700a2332c31c8ccf04c2016c001865708ee00d42958e7f0a3610ac64f8375019a069465f8423023e2e4409480db0082326a01ac00902a204740158cb70cf219dc33d81f10706327c2998a108057002425380330cf2195c33b867b0cba0e5421584af024212840e78c92801301841ac80091986000c33d8677006a32ec0a8802b0a6e13642448c97006603ec6658639199e109c0308cab04c211dc0a38c9f01ba324a015c6790cf6002433e8e851d1e018433c86770d8619f40618ca28013018433c867b001200ac01a8ddf1c260e546c0836707f233fc329819d1b5500d601a80028057002400180610cee19ec0158ddf090e14dc26c402b801205441e88003006619e433e802b07f210ac0238e41009a4c9c205857b0b2233fc6e181d51b5607ec11f8160809b000c0048151006600ac215804707a2390402684951a9a11dc31c8e43085e032c33c86771c66174421180030af616446e18215092e3802026c033000610ac362865d1aae06da023c6770cf6121c26c402b8006002401a802a808305fc0bb40358d8a197473384870a6e06da004c151000619e433b867b00120e5402c802303da14dc0e5402382a219e433d839500b201a400180330c5e01846e98537086a18e46c180d31c3a33d4130802f28a500260a880330c5e01840048069004600d41e28dd70c7238bc13081c28047054402c80690cf6000c01980610cee374c7058537019618e426c8e1d08ee122413084271a8a2e446b380611ba600cc31c8e1d04c218bc01180410385008e0308dd3006618e470e82610196000c317867b0cfa008c67a804d238a08fc04a828110fe1d6c692927f0dbd008e36286c300fa1b9c20e400987f2018433c867b0cfa00246eb841519ee058411f824104023692004c033085619dc33d86790d8603b40a883cb0012000c26c8489006601842178405082a02ac01186471bca354c71d877d083e381c12f81b1025601946d840238cf619e40768009000600cc32f804700462b7c2924047806618e420a84050006011c29280bd00c21b0c032825903cd011e20a80ab080a19dc33d84d908ee19e407686c507f2018432e84db02d605fc0238ddb19f600bc041870324fe0b440328da8808f19e433b841f06c2123c075879c80130fe4001803300c21b1432b865d1bbe10ac2028415019638cc67f802f036e128462984db004605ac247817f0435000e01986c50cf2195c33b867b0cba011c0a8805f0006002424d8059072a101421584f11606019a02cc213079e0f24705400980061b1429d8008805719e433d839502be384a004c0090006017c0a880f5008e00cc36286790cf6197402c80c906de13c406f8e130056026c1c1831c80570024019804702a2000c02c80bb01ea032433c86770055037e0a886570cee19ec32e83cf095e048406f849e8193054405d862f0cae19748ab9159093e164406483cf0242037e09c8d248193384c6e18035027502ee0f281de80b3000c02f804700c219e433d8395082a0d9c1808653037a00c40588cff1a5202ec6c540319b56048468a400980060544023803300c219e433d8ddf07920f4c05c8dd71bca0e541b3852308b210ac0de80b0800719ec33c800301ea197432b867700660e54215851f06ce1054202914b08c6368400d8061037a03b436284f10cbe051c0cf82530475000e07a805f008e00cc0018009085619e433d815e80130544023803301ea017c00183d10cee19ec26c814108ee051c004805900c235e46c88d371a22032c31c81b30492364c91b8261085203fa004c0f50cee19ec0a384d908ee197432b851f02820544023803300be000c1e880610d8a1b0c06481a90012342c68d80e10c7234cc1308429025604040818d15059a07bc68b400980be06a433b867b09b211dc07a814102a2011c019800307a2016403080310de649fc91582491a7e354c31c81a11aa9000e03086790cee19ec33e8dd31b06000c1fc842b09b2050423b81471a8a34945cf871f22ba49a437c88cf05a2342467a8da303ae36e2001cd83035201846e980cb0cee19ec00184d9028210d423b81471a8a034c6928cf50a620492001c009000610a42108e1d1c1e4c9c30e816c8007360c004843100c2374c02c862f02ce38740018df904f602fc0dc8d67075a383c26e80df028e34920b3c1a900c2374c06586790cfa09840958da3045213348ab40099b0606a40308dd302a201640348e0b0c72109470e8009246e05046a2847f028e0924692405f81ea011c01981671a9e017c0a08e3e80bf01846f08151008e19e433d83cf07920f4c70a8e291c8e0e5420a852307f2017c68041679b1a06940308de102ce391c31c8e4904c218bc0d38e15006a070a0d3c0611bc2098433c867b072a101420a8e3703b234020b3c0611bc2054433c867b07960f447148e151b020d9c1ca8d010ca60fe402f41218cee19ec0904165895600da02fc19d1b59011e36286570cee19ec32e8165008e330c24f853b095d011e663816502ce325c33b867b09b2011c65d847f00bd) (ReplayFast.packedGroup 6 0x17a061c013147900ce009803280f3004c03c40b3802602ca05ec013046d02ee00981708173004c0f140b580262912058c01305d102be00984068157004c19340a980262d5a052c0131781028600989288137004c55b409580262aba049c013164d02460098a34811f004c529408d80262dba045c013186902260098b4e810f004c535408580262c42040c013161901f600989e880f7004c4ce407580262822038c013150d01b60098a6080d3004c4ec405b80262542028c013142d0086009802112de28f201dc5b302a100d600985c08063111c00440278a06010a00dc01b00a1004e36c801311e609bc0008134802703a40868013011e009c036813310221f6c0f480230ac5009e36b803b004e016c01880350073006c1b840358026090a018c0270026016c093812d00da04cc0f488110fb64eac0188bdf04d6139a018c013004e016c091800700621b445a840318012049c09988110f8e009c02d800d002600c456a8acb04e224d2018c013024e04b42458132804f04340a8813310221d8c0368013000e023c0f4803b16e203bc95186a68027016c086806d00d20acc0a8807500261af401a803900b2009c018403980261af4038403580b60b24009c01309fa016c30286bb0069004e03a8069021a04cc40887710ec6203c02d800900f6004c03e80390a821b4476d899680fb01f4368810d00b60034511407d821a04cc40887af02a200240d580fc80f7043402d807d001a277c042808101ee043403e806900da04cc40887db27ba0de42a0945900f60b6436c84d313c1021603a89e4810304340368133102201d43ed8081010a01f403a840913ca1504086805b001a277c03dc66b087a01a4159810d026620443b1880f00b61a1437582b50db201ec0274085821a01b4099881100ea1f6c9d586d116d102061bc93dd13c901f6086813310221ebc0a880090356055203ac10d02662044036806900ea07a410840758d72016c03a8119082e01f203ac6b900e3016c03d81c680d3001c03486b900b601ec3fc4069821a04cc40887f10fb6205402d8605137e07d40f48365023202342ed860925422fcc1ec8417006e01d4102405b800e2c0c08683c7026a155c2158368807f13c400440398d0a07da017c37f02a1006e00886b90d761b04004802f00361bb4908835506b24a7448a83f30332050c3fe401b805e1aec00486b90072025401f805b0036477c3fe405b805e489401c403f805e00e404a922523b24a5c0a583070626056201cc6c10d7e1ae435e8b3515ae066a017c6c10cda2be4017825100e2066a017c6c10d761af41aa824f0381006e35d86bd07e608141a780a90bb100460c980110036057c008819300360e5400381850a0a14ac11f817f00b615642ea907f1c36028401a873d0e7649fc934803f247e3e540628081007200bc84e81a31e1d00fe70d9225007e0954787909d05a24352008c5050c0605d400885a90086021c044843680b7016c19b92251971017e51e830700be204c0c981812852006c03484a71412292c50b85590c6e288202fc085147a022c253805f03a5022e1838812810b0c1c1e3885d0169020e255815080fb17f401a401b800e006a03dc6050a0600d2037c1eb0579004e00992a88007000c1a0406980060242033c003032d01960018c7a80c3000c045405f80061d1a02dc0030dc5016600180ae80a7000c05240518006337a026c00315e5011e0018632808b000c430404380064f9a020c003225d00fe0018256806f000c6f3403580061b22019cb0d05362dba018c6a30db21b2c067882a8037000c28280910c0a006c03d8cdf012a213c0cb809315ae07fc59a402d8b5a03c2015c10f03a2010c8dc40298b6e0542013c0030bfe0254113850b054e1af4897881d004a05a41a5859280470e040a8401b80060212005c38505e60f92004c0091452043c26b80e3144900263688a2a8007000c00491b10015002607a80030286009c0a88009094e01848a4813d244a00b400d8d9919c600c469d8d151ae6031c2958165030e072200dc0f50006050c03086c3244a1b140cf802704b2002433c86770cfa1f640ca80b0801719e433b88450ab203d4001814302a2002436286790cee19ec3618e1901c20f0401180371c5a07b423b9225054900260308003001204f41ac40098006035c92281510006018436286790d8619f491284a32426096400d8045001605240048dab19fe00a46c5400b8d86018412c86790cee19f401583c70016056c4ec8a3d0fb20b1c387402b8d86018412c86c50cf219f46ce824b19de35f4014c19f0389002600181490011009e7558002804712cc01b4009828634a2001c003006618bc33c86770cfa0544004802b079e0f4c011804100a606fc24a8d391c1a060c8ab87230172118c0148027003a36e4929803f026e368c4e18a3d059a07ac08d4023806a00240a8802b079e00cc2158022808300d4004815100560f4c1e784a7006619e433d842b00a60e5431c80b91a8a38746c180cb034a01041de8d5722ae1c8c2bd8e0f005205340a98db924de108c0378da2808300240a8802b079e19e433d8035006610ac1ca8d450006360c0d280b907a6014c31c8e1d04c2032c253865708ee146c1ba8e0f0846040c080812b1b720b340f78da2806b00240a8867b0cee051425a402b801200cc0158c97006a)) (q (ReplayFast.packedGroup 6 0xd541a1878103a5000e00480010656000c004832b0a020072001c00309a60be404c810880030134004832b0a02001400581d30002030c00a80110bbe014c122854102c6004c00c80cd00f20fb473a401380120c1c1f340118656074c00a800b0002004c221800500220024001801f08c608740b183d90d3a008401987612316253c271807b02ba0232010c4430102026c3f780950a2e0c9200fc32b03a6002c0008013088600141228163114e000406185410012000c00c83c7017a01146e0803280330004061842b106a008c03a401590160022009c32b0012000c0098071002a0024001800b134614040028001018607ac00c80a90bbe014c052809f048a008c41a40198012000c00589a30002030c0f58005050a1d9c3fa850100a6091421593a30149005600480030069004e0048003011600e40204011809a004c06780108027004400480030ba6004c224801507461c6c2ba40138ba600440058009000646cc1df8013002b02d401485d30012000c03f80bb0226449a009c13f001100460e98115016a002c004802502c6030c29f855f0fc61dac03780050655002e00f80098656074c00080090022002a004c1d30856002c0e985050002001c01c8009060e004c0cc81570171004e0058009028e14140e98001000e00e400481fb02c6050c0558395194a4264763803701964272005c1d30856074c0008007007207ec0b1800501560e547e08e5d015e3dca004c1d3019e0cac0e98039000e004c0288005114e002403e829b0186058c00580d300e9004e00388a703a600e402880d90656000400281630026020c00a4013800200e48da83590022004c13e80c100f9005621f88a70142117414e87b705321dac02a82bc801b11749ce804e8013003400880150bf6000c76e800d002200542fd8021002e1b1c00482450c021c4428780b107ba00ba004c05f010a01dc004400d83a60cac00685fd004d00360e9832b036a00640068075000246d400280c3000607ac016829901260e1401e402d818607ac002800300160aec40487670ea2259a005c38505762d4c3b487b50015006600386bd000601b43f78e6500ae1b2c0028059001a39d406684110fad003603380188007016c0068049018600fc00191b500d200b4122801f114e0a64107832a80b70034026c03903a500fe003800d03a600fc8cc800d0092030c0018025009a062c1bc91b5000a030c0b185630fc21f8c3d4876b00c21bf466b807911d2016a030c78711d239d2026ca9700e601344c2802308e100fe283803f0826165a01fc5070086141c00680490186000c44f806306f203dc01f803908562a5c365804d286e01145b0404d8d963b640f58039152d0126068803f801a074a019c2bb053201a2006c4c7021d000e70883130582000c2cb806b0d9e031a001c4c9001a0c4c0988393029e11ac001400d800e083400681fb007e00cc03585090d3e11140da8d7f017e488c24f80e508ce106a01fc0330a0e0034284803f2796397420d403f8066142428089850066140402480c3007e07ac3654049801a2a5a01fc0330a0e0034035804910e60f1c01f81f280930f1c0ae8313208d00ce18b803305823b62001c3c7014e000a019c1b500c600342cb847b06f2012421580910d962a5c06183c703d61b54019808d035a25fc2d68115073e0912010c0110bea005600a86bd00c23b6200ac01500230cac282804d0042004400ec05303a500462828011010e01dc0448673016e0fc400e8afe811301dc53c40878186004412384a70d7a01843038505267a025c04e80c8804300442fb80208023004401c8ed8805f00bc8ed92bb134901be0b180c3236a229c03782bb0532015203fc18f0c1e023a037c1eb276a01ba020c6d30c2100fe043807f011100660428710800b03540028007001e02cc0504005830a074c07b85050332055c0088001000a00641ac8355060e10c429b8799000e043c05c40198a0a0664145876c800b141402980f70332004491f8a95000a006401f804123e6081201fc505000e03dc91f8011152a00640298005086200040cc815706b20d5418381b90f32031401f866513aa02e206ac0f718da1032069c42b065500a6014818e81a30644067c0010655033673a80010046030a065c3d302a1032626d8528818f136c29240c589b605f205fc4db02f500262798008816f13dc00440998a3a0022042c51b001101de0b7800880d713ec004406789f2002202fc44d0011017635d800880ab0f1c05b40038006163a023c3ab02a1011614d8299010900f65a987d70ac21edc3288712807304bc21592c7025e004414785ff086209cc1b5803901320c3201cc5ff025e004401e8067004a001c35c8045007203cc0a684630ab60fba01ec5ff025e019c0048011004a05440ba80c3051e2fcc215843101560e5413a80bf06aa045c0bc849703122fb430e80b50b661c7201cc00702ea3a840b9402580ee048c01285010f46014c12292c700960024147862f047e4834627922507ee32b46548cc104ba01741ef926d007a03e2012d2c7024600e4003828f02ea17fc02f80c5008e0d1404880d1018e034c08c802506420d641148d3524de015410c813700d60532063c28f024600e496380c50bbe10d2062c0092382245421a832d1122483492b92250ff9017e9638107045e09cc3bf40138026) (q (ReplayFast.packedGroup 4 0x1b54523804709060b4c36d818f032228fc01d8452800b00040038003001e005c008810f094e28bc0028a11146e10fc22e87ad0d2228b40c88104800f0004001800f021e129c00380130016001450889cf087e0f1c249800c8017000400980170012004408784a70006002c4e589db13a624641168515008e373c736400b8002002c24983c70012004400a86d512562cec4f5401580060c62005c00900061da43da800b06320004008810f094e0052005c001001e002a009c00110a227342498012802f0004395800f042d001600280090022000c73d8a10802b45d473681bb1245004e00088510002004ca148191001e000400380090022043c25380030446005436a8a1113c21a5c2dc8920802b0024008892b13d60a6c0008011021e129c0038003031a0a7450c40138002003c4584009801200540098432802b00041a9835904da006c394800f0471002600080150a1631940159181021600241ac401585fa0004007942123020d6413694290d66198c149877f002e0d1402980a302210026000831f021e1afc02591b90011004e007800080230004003800f1111002e0c88216801300043d58dd50bb2002402e8dbf0ff900260dc80ac8007039c000c32b001214040018043000200c402e84d308da104c03280090656000c00082f90132) (ReplayFast.packedGroup 2 0x20c7c0008851001e088c0018005063200140048011000e39b46734007800200140038693002e0024008810f094e1eb43db87b90ed6002c61f892b124a14540238bf8801700043d687b90f661fa421f8005000e1a4c00b810f094e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36170 : (runProg 6 (evenMask 217) (s36170,get4 s36170 0) p36170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h85 h94 h96 h100 h103 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s36170 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,Z7184,(R u1 Z4 1)⟩,⟨Z915,(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),Z915,Z915⟩,⟨(R (R Z1949 u46 46) u54 54),Z5772,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6586,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z268,(R Z4311 u127 127),(R Z7468 u80 80),Z268⟩,⟨(R Z1205 u20 20),Z5275,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2210,Z5866,Z2210,Z2210⟩,⟨(R u57 Z3019 57),Z6744,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4706 u127 127),Z7778,(R u76 Z467 76)⟩,⟨Z1391,(R Z5411 u127 127),Z1391,Z1391⟩,⟨(R u126 Z2386 126),Z6090,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3373,Z6850,Z3373,Z3373⟩⟩,⟨⟨Z653,Z5038,Z653,Z653⟩,⟨Z1724,(R (R Z5671 u100 100) u127 127),Z1724,Z1724⟩,⟨Z2623,(R Z6316 u80 80),Z2623,Z2623⟩,⟨Z3611,Z6969,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,Z7250,(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R (R Z5163 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5795 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2858,Z6630,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z304 7),(R Z4487 u100 100),Z7554,(R u7 Z304 7)⟩,⟨(R u121 Z1268 121),(R Z5306 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,(R Z5972 u80 80),Z2239,Z2239⟩,⟨(R Z3069 u127 127),Z6768,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4914 u20 20) u84 84),Z7827,(R Z515 u12 12)⟩,⟨Z1447,Z5462,Z1447,Z1447⟩,⟨(R (R Z2448 u103 103) u127 127),Z6134,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3425,Z6873,Z3425,Z3425⟩⟩,⟨⟨Z705,(R (R (R Z5061 u20 20) u84 84) u100 100),Z705,Z705⟩,⟨Z1765,(R Z5696 u100 100),Z1765,Z1765⟩,⟨Z2660,Z6368,Z2660,Z2660⟩,⟨Z3670,Z7026,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4099,(R Z7300 u80 80),(R u1 Z45 1)⟩,⟨Z1088,(R (R Z5183 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z5825,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2917,Z6694,Z2917,Z2917⟩⟩,⟨⟨Z334,Z4547,Z7617,Z334⟩,⟨Z1322,(R Z5356 u100 100),Z1322,Z1322⟩,⟨(R Z2267 u12 12),Z6008,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3198 126),(R Z6790 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4949,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u96 Z1580 96),(R Z5505 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u57 Z2512 57),Z6192,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3473,Z6895,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5085 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,Z5723,Z1820,Z1820⟩,⟨Z2683,Z6428,Z2683,Z2683⟩,⟨Z3729,Z7087,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4178 u20 20) u84 84),(R Z7415 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),Z5206,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5844,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2954 121),Z6725,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4635,Z7729,(R u1 Z398 1)⟩,⟨Z1372,(R Z5381 u127 127),Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6044 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3318,Z6829,Z3318,Z3318⟩⟩,⟨⟨Z618,(R Z5000 u100 100),Z618,Z618⟩,⟨(R u1 Z1672 1),Z5574,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6252,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3563,(R Z6935 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5108 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z5748,Z1893,Z1893⟩,⟨(R (R Z2745 u21 21) u61 61),Z6522,(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩,⟨Z3782,Z7149,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R Z7198 u80 80),(R u1 Z12 1)⟩,⟨Z932,(R (R Z5146 u20 20) u84 84),Z932,Z932⟩,⟨(R u104 Z1953 104),(R Z5778 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2825,Z6600,Z2825,Z2825⟩⟩,⟨⟨Z287,(R Z4366 u127 127),(R Z7484 u80 80),Z287⟩,⟨Z1212,Z5285,Z1212,Z1212⟩,⟨Z2222,(R Z5870 u127 127),Z2222,Z2222⟩,⟨(R u57 Z3029 57),Z6748,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z473,Z4715,Z7797,Z473⟩,⟨Z1398,Z5415,Z1398,Z1398⟩,⟨(R u126 Z2393 126),Z6100,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3380,Z6857,Z3380,Z3380⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5043,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,(R Z5678 u100 100),Z1744,Z1744⟩,⟨Z2645,(R Z6328 u80 80),Z2645,Z2645⟩,⟨Z3644,Z6989,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3939,Z7266,(R u65 Z33 65)⟩,⟨(R u85 Z1053 85),(R (R Z5170 u20 20) u84 84),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u7 Z1997 7),Z5800,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6642,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4506 u100 100),Z7584,(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),(R Z5311 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z5980,Z2243,Z2243⟩,⟨(R Z3095 u58 58),Z6775,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4919 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u85 Z1484 85),(R Z5472 u127 127),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6154,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3441,Z6881,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5070 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,(R Z5700 u100 100),Z1771,Z1771⟩,⟨Z2664,Z6378,Z2664,Z2664⟩,⟨Z3677,Z7051,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4123 u20 20) u84 84),Z7375,(R u65 Z65 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5187 u20 20) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),(R Z5831 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),Z6706,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4575,Z7689,(R u7 Z339 7)⟩,⟨(R Z1339 u94 94),Z5363,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2272 76),Z6020,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6799,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4955,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u96 Z1585 96),(R Z5530 u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2541 121),Z6208,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,Z6900,Z3505,Z3505⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5091 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1827,(R Z5731 u127 127),Z1827,Z1827⟩,⟨Z2697,Z6440,Z2697,Z2697⟩,⟨Z3737,Z7100,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4186 u20 20) u84 84) u127 127),(R Z7436 u80 80),Z141⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5221 u127 127),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2177,Z5848,Z2177,Z2177⟩,⟨(R u121 Z2958 121),Z6730,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4650,Z7746,(R u65 Z422 65)⟩,⟨Z1376,Z5394,Z1376,Z1376⟩,⟨Z2330,Z6052,Z2330,Z2330⟩,⟨Z3322,Z6833,Z3322,Z3322⟩⟩,⟨⟨Z628,Z5006,Z628,Z628⟩,⟨(R u65 Z1692 65),(R Z5583 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,Z6268,Z2598,Z2598⟩,⟨Z3569,(R Z6940 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z864,(R (R Z5113 u20 20) u84 84),Z864,Z864⟩,⟨Z1903,(R Z5752 u127 127),Z1903,Z1903⟩,⟨Z2757,Z6530,Z2757,Z2757⟩,⟨Z3789,Z7154,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,Z7211,(R u1 Z16 1)⟩,⟨(R Z941 u20 20),(R (R Z5150 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1961 104),Z5786,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2831,Z6608,Z2831,Z2831⟩⟩,⟨⟨Z291,Z4395,Z7518,Z291⟩,⟨Z1224,Z5294,Z1224,Z1224⟩,⟨Z2230,Z5956,Z2230,Z2230⟩,⟨(R u57 Z3033 57),Z6754,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4730 u127 127),Z7802,(R u76 Z480 76)⟩,⟨Z1424,Z5429,Z1424,Z1424⟩,⟨Z2402,(R Z6110 u80 80),Z2402,Z2402⟩,⟨Z3386,Z6862,Z3386,Z3386⟩⟩,⟨⟨Z685,Z5048,Z685,Z685⟩,⟨Z1757,(R Z5684 u100 100),Z1757,Z1757⟩,⟨Z2649,(R Z6342 u80 80),Z2649,Z2649⟩,⟨Z3651,Z7009,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4062,Z7274,(R u1 Z37 1)⟩,⟨(R u85 Z1060 85),(R (R Z5174 u20 20) u84 84),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u104 Z2076 104),Z5814,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2885,Z6652,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z317 7),Z4515,Z7608,(R u7 Z317 7)⟩,⟨Z1282,(R Z5326 u127 127),Z1282,Z1282⟩,⟨Z2248,Z5992,Z2248,Z2248⟩,⟨(R Z3118 u128 128),(R Z6780 u80 80),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z529 76),Z4935,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1496 u94 94),Z5481,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u64 Z2464 64),Z6164,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3454,(R Z6886 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5077 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1789,(R (R Z5704 u100 100) u127 127),Z1789,Z1789⟩,⟨Z2668,Z6394,Z2668,Z2668⟩,⟨Z3710,Z7064,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4147 u20 20) u84 84),Z7387,(R u65 Z69 65)⟩,⟨Z1114,(R (R (R Z5191 u20 20) u84 84) u127 127),Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z5835,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2946 57),Z6714,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4594,Z7708,(R u71 Z363 71)⟩,⟨Z1347,Z5368,Z1347,Z1347⟩,⟨Z2280,Z6028,Z2280,Z2280⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6809,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4964,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5541 u127 127),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u121 Z2548 121),Z6224,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,Z6919,Z3531,Z3531⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R Z5096 u20 20) u84 84),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1834,Z5736,Z1834,Z1834⟩,⟨(R (R Z2716 u84 84) u100 100),Z6500,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3750,Z7121,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4243,(R Z7446 u80 80),(R (R Z165 u12 12) u20 20)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5252 u100 100),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2186,(R Z5852 u127 127),Z2186,Z2186⟩,⟨(R u121 Z2962 121),Z6734,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4663,Z7752,(R u65 Z430 65)⟩,⟨Z1381,Z5399,Z1381,Z1381⟩,⟨Z2342,Z6066,Z2342,Z2342⟩,⟨Z3341,Z6840,Z3341,Z3341⟩⟩,⟨⟨Z641,Z5018,Z641,Z641⟩,⟨(R u65 Z1700 65),(R Z5656 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z6292,Z2607,Z2607⟩,⟨Z3591,Z6949,Z3591,Z3591⟩⟩,⟨⟨Z899,(R (R (R Z5129 u20 20) u84 84) u100 100),Z899,Z899⟩,⟨(R (R Z1920 u69 69) u103 103),Z5761,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2766,Z6556,Z2766,Z2766⟩,⟨Z3803,Z7160,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,Z7240,(R u65 Z21 65)⟩,⟨Z961,(R (R (R Z5156 u20 20) u84 84) u127 127),Z961,Z961⟩,⟨(R u104 Z1966 104),Z5790,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2850,Z6622,Z2850,Z2850⟩⟩,⟨⟨(R Z295 u69 69),(R Z4471 u100 100),Z7542,(R Z295 u69 69)⟩,⟨(R u57 Z1239 57),Z5298,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,Z5964,Z2235,Z2235⟩,⟨(R u121 Z3048 121),Z6760,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z485,(R (R Z4906 u20 20) u84 84),Z7815,Z485⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5452 u100 100),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2426,Z6120,Z2426,Z2426⟩,⟨Z3413,Z6867,Z3413,Z3413⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5054,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1761 u100 100),(R Z5690 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2656,Z6358,Z2656,Z2656⟩,⟨Z3661,Z7018,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4090,Z7289,(R u1 Z41 1)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z5178 u20 20) u84 84),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u104 (R Z2080 u103 103) 104),Z5819,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u104 Z2910 104),Z6664,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u71 Z327 71),Z4530,Z7612,(R u71 Z327 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5339 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2256,Z6000,Z2256,Z2256⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6785 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4943,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1574 u32 32),Z5491,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u104 Z2491 104),(R Z6176 u80 80),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3469,Z6891,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5081 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5710,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2674,Z6418,Z2674,Z2674⟩,⟨Z3716,(R Z7075 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4166 u20 20) u84 84),(R Z7402 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u94 94),Z5198,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,Z5839,Z2151,Z2151⟩,⟨(R u121 Z2950 121),Z6720,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4618 u127 127),Z7714,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1361,Z5376,Z1361,Z1361⟩,⟨(R Z2289 u100 100),Z6036,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6814,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z603,(R Z4991 u100 100),Z603,Z603⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z5558 u127 127),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2563,(R Z6234 u80 80),Z2563,Z2563⟩,⟨Z3546,Z6928,Z3546,Z3546⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R Z5100 u20 20) u84 84),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1871,Z5741,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6508,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3775,Z7138,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4279,(R Z7461 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z5262,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z5860,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6739,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z459,(R Z4671 u127 127),Z7768,Z459⟩,⟨Z1387,Z5403,Z1387,Z1387⟩,⟨(R u126 Z2377 126),Z6076,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,Z6846,Z3355,Z3355⟩⟩,⟨⟨(R Z649 u69 69),Z5027,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1712,(R Z5663 u100 100),Z1712,Z1712⟩,⟨Z2612,(R Z6306 u80 80),Z2612,Z2612⟩,⟨Z3596,Z6964,Z3596,Z3596⟩⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5133 u20 20) u84 84) u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1924,(R Z5767 u127 127),Z1924,Z1924⟩,⟨(R u126 Z2807 126),Z6570,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3809,Z7170,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,Z7186,(R u1 Z5 1)⟩,⟨(R Z916 u84 84),(R (R Z5138 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5773 u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z6588,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,Z4330,(R Z7470 u80 80),Z269⟩,⟨(R Z1206 u32 32),(R Z5276 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2213,(R Z5867 u127 127),Z2213,Z2213⟩,⟨(R u57 Z3020 57),Z6745,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z469 76),Z4711,Z7779,(R u76 Z469 76)⟩,⟨Z1392,Z5412,Z1392,Z1392⟩,⟨(R u126 Z2388 126),Z6092,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,Z6852,Z3375,Z3375⟩⟩,⟨⟨Z654,Z5039,Z654,Z654⟩,⟨Z1726,(R Z5672 u100 100),Z1726,Z1726⟩,⟨Z2632,(R Z6318 u80 80),Z2632,Z2632⟩,⟨Z3613,Z6983,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3887,Z7253,(R u65 Z27 65)⟩,⟨Z969,(R (R (R Z5164 u20 20) u84 84) u127 127),Z969,Z969⟩,⟨(R u7 Z1993 7),Z5796,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z6632,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z305 7),(R Z4490 u100 100),Z7562,(R u7 Z305 7)⟩,⟨(R u121 Z1270 121),Z5308,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z5974,Z2240,Z2240⟩,⟨Z3071,Z6769,Z3071,Z3071⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4915 u20 20) u84 84),Z7828,(R Z517 u12 12)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R Z5463 u127 127),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R Z2449 u103 103),Z6136,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3427,Z6878,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5063 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1767,(R (R Z5697 u100 100) u127 127),Z1767,Z1767⟩,⟨Z2661,Z6370,Z2661,Z2661⟩,⟨Z3671,Z7036,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R Z7303 u80 80),(R u65 Z62 65)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R Z5184 u20 20) u84 84),(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z5827 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2920 104),Z6698,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z335 7),Z4554,Z7621,(R u7 Z335 7)⟩,⟨Z1328,(R Z5357 u100 100),Z1328,Z1328⟩,⟨(R Z2268 u12 12),Z6014,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3204 126),(R Z6791 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4950,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u96 Z1581 96),Z5506,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 Z2518 57),Z6200,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,Z6897,Z3498,Z3498⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5086 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1821,(R Z5724 u127 127),Z1821,Z1821⟩,⟨(R Z2689 u20 20),Z6434,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3732,Z7089,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4179 u20 20) u84 84),(R Z7416 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5207 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z5845,Z2164,Z2164⟩,⟨(R u121 Z2955 121),Z6727,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4642,Z7741,(R u65 Z415 65)⟩,⟨Z1373,Z5388,Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),Z6046,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3319,Z6830,Z3319,Z3319⟩⟩,⟨⟨Z620,(R (R Z5001 u100 100) u127 127),Z620,Z620⟩,⟨(R u1 Z1674 1),(R Z5576 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6256,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3564,(R Z6936 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5110 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R Z5749 u127 127),Z1894,Z1894⟩,⟨Z2746,Z6524,Z2746,Z2746⟩,⟨Z3783,Z7150,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3841,(R Z7200 u80 80),(R u1 Z13 1)⟩,⟨Z935,(R (R (R Z5147 u20 20) u84 84) u127 127),Z935,Z935⟩,⟨(R u104 Z1954 104),(R Z5782 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2826,Z6602,Z2826,Z2826⟩⟩,⟨⟨Z288,(R Z4375 u100 100),(R Z7485 u80 80),Z288⟩,⟨(R u96 Z1217 96),Z5290,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2223,(R Z5871 u127 127),Z2223,Z2223⟩,⟨(R u57 Z3030 57),(R Z6749 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4722,Z7799,(R u76 Z477 76)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R Z5416 u127 127),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨(R u126 Z2394 126),Z6102,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,Z6859,Z3382,Z3382⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5044,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1746,(R (R Z5679 u100 100) u127 127),Z1746,Z1746⟩,⟨Z2646,(R Z6334 u80 80),Z2646,Z2646⟩,⟨Z3645,Z7000,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3947,Z7268,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1054 85),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u104 Z2070 104),(R Z5801 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6644,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4510 u100 100) u127 127),Z7589,(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),(R Z5312 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,Z5986,Z2244,Z2244⟩,⟨Z3105,Z6777,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z523 76),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1485,Z5474,Z1485,Z1485⟩,⟨Z2454,Z6158,Z2454,Z2454⟩,⟨Z3443,Z6883,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5071 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R (R Z5701 u100 100) u127 127),Z1773,Z1773⟩,⟨Z2665,Z6386,Z2665,Z2665⟩,⟨Z3679,Z7058,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4127 u20 20) u84 84),Z7377,(R u65 Z66 65)⟩,⟨(R u85 Z1103 85),(R (R Z5188 u20 20) u84 84),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u121 Z2119 121),Z5832,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),Z6708,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4582,Z7690,(R u7 Z340 7)⟩,⟨(R Z1340 u94 94),Z5364,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2274,Z6022,Z2274,Z2274⟩,⟨(R u64 Z3219 64),Z6800,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4958,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1591,(R (R Z5531 u100 100) u127 127),Z1591,Z1591⟩,⟨(R u121 Z2542 121),Z6212,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,Z6909,Z3506,Z3506⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R (R Z5092 u20 20) u84 84),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1828,Z5732,Z1828,Z1828⟩,⟨Z2703,Z6442,Z2703,Z2703⟩,⟨Z3738,Z7105,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7437 u80 80),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1161 71),Z5233,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,(R Z5849 u127 127),Z2180,Z2180⟩,⟨(R u121 Z2959 121),Z6731,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4651,Z7747,(R u65 Z424 65)⟩,⟨Z1377,Z5395,Z1377,Z1377⟩,⟨Z2334,Z6058,Z2334,Z2334⟩,⟨Z3323,Z6835,Z3323,Z3323⟩⟩,⟨⟨Z629,Z5010,Z629,Z629⟩,⟨(R u65 Z1694 65),Z5584,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,Z6272,Z2599,Z2599⟩,⟨Z3570,(R Z6942 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z882,(R (R (R Z5114 u20 20) u84 84) u127 127),Z882,Z882⟩,⟨Z1905,Z5754,Z1905,Z1905⟩,⟨(R u85 Z2758 85),Z6532,(R u85 Z2758 85),(R u85 Z2758 85)⟩,⟨Z3799,Z7155,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,Z7219,(R u1 Z17 1)⟩,⟨(R Z942 u20 20),(R (R Z5151 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1962 104),(R Z5787 u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2836,Z6614,Z2836,Z2836⟩⟩,⟨⟨Z292,Z4399,Z7523,Z292⟩,⟨(R u96 Z1228 96),Z5295,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2232,Z5958,Z2232,Z2232⟩,⟨(R u57 Z3034 57),Z6756,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4731 u127 127),Z7806,(R u76 Z481 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5443 u100 100),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2404,(R Z6112 u80 80),Z2404,Z2404⟩,⟨Z3388,Z6863,Z3388,Z3388⟩⟩,⟨⟨Z687,(R Z5050 u127 127),Z687,Z687⟩,⟨Z1758,(R Z5685 u100 100),Z1758,Z1758⟩,⟨Z2651,(R Z6346 u80 80),Z2651,Z2651⟩,⟨Z3653,Z7013,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4075 u100 100),Z7275,(R u1 Z38 1)⟩,⟨(R u85 Z1067 85),(R (R Z5175 u20 20) u84 84),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5815 u127 127),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u64 Z2887 64),Z6658,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4519,Z7609,(R u71 Z319 71)⟩,⟨Z1288,Z5333,Z1288,Z1288⟩,⟨Z2250,Z5994,Z2250,Z2250⟩,⟨(R Z3119 u128 128),(R Z6782 u80 80),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z535,(R Z4936 u127 127),Z535,Z535⟩,⟨Z1553,Z5484,Z1553,Z1553⟩,⟨(R u64 Z2473 64),Z6166,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3455,Z6887,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5078 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R Z5705 u100 100),Z1790,Z1790⟩,⟨Z2669,Z6400,Z2669,Z2669⟩,⟨Z3712,Z7065,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4150 u20 20) u84 84),Z7393,(R u65 Z70 65)⟩,⟨Z1115,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1115,Z1115⟩,⟨(R u121 Z2126 121),(R Z5836 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z6715,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4595,Z7709,(R u104 (R u71 Z364 71) 104)⟩,⟨Z1349,Z5371,Z1349,Z1349⟩,⟨(R u76 Z2281 76),Z6030,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6810,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4965 u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5548,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u121 Z2550 121),Z6226,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3533,Z6922,Z3533,Z3533⟩⟩,⟨⟨Z811,(R (R Z5097 u20 20) u84 84),Z811,Z811⟩,⟨Z1838,(R Z5737 u127 127),Z1838,Z1838⟩,⟨(R (R Z2717 u84 84) u100 100),Z6502,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3754,Z7126,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4251 u127 127),(R Z7452 u80 80),(R (R Z166 u12 12) u20 20)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5256 u100 100),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2187,(R Z5856 u127 127),Z2187,Z2187⟩,⟨(R u121 Z2963 121),Z6735,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4666,Z7753,(R u65 Z431 65)⟩,⟨Z1384,Z5400,Z1384,Z1384⟩,⟨Z2344,Z6068,Z2344,Z2344⟩,⟨Z3351,Z6841,Z3351,Z3351⟩⟩,⟨⟨Z644,Z5019,Z644,Z644⟩,⟨(R u65 Z1701 65),(R Z5658 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2608,(R Z6294 u80 80),Z2608,Z2608⟩,⟨Z3593,Z6951,Z3593,Z3593⟩⟩,⟨⟨Z908,(R (R (R Z5130 u20 20) u84 84) u100 100),Z908,Z908⟩,⟨(R (R Z1921 u69 69) u103 103),Z5764,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u126 Z2800 126),Z6560,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3805,Z7161,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z7241,(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R Z5158 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,Z5792,Z1968,Z1968⟩,⟨Z2851,Z6624,Z2851,Z2851⟩⟩,⟨⟨(R Z296 u69 69),(R Z4474 u100 100),Z7543,(R Z296 u69 69)⟩,⟨(R u57 Z1242 57),Z5301,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,Z5966,Z2236,Z2236⟩,⟨(R u121 Z3058 121),Z6761,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z491,(R (R (R Z4909 u20 20) u84 84) u100 100),Z7819,Z491⟩,⟨(R u96 Z1433 96),(R (R Z5453 u100 100) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2428,Z6126,Z2428,Z2428⟩,⟨Z3415,Z6868,Z3415,Z3415⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5055 u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1762 u100 100),(R Z5691 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2657,Z6360,Z2657,Z2657⟩,⟨Z3663,Z7020,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4094,(R Z7293 u80 80),(R u1 Z42 1)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5180 u20 20) u84 84),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z5820,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z2911,Z6666,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z328 71),Z4531,Z7614,(R u71 Z328 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5352 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2259,Z6002,Z2259,Z2259⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6786 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4945,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1576 u32 32),Z5492,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6178,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3470,Z6892,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5082 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5715,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2677,Z6420,Z2677,Z2677⟩,⟨Z3719,(R Z7078 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4167 u20 20) u84 84),(R Z7404 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z5201,Z1129,Z1129⟩,⟨(R (R Z2157 u46 46) u58 58),Z5840,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2951 121),Z6721,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,Z4622,Z7715,Z387⟩,⟨Z1368,Z5378,Z1368,Z1368⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6815,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z606,(R Z4994 u100 100),Z606,Z606⟩,⟨Z1659,Z5569,Z1659,Z1659⟩,⟨Z2576,(R Z6236 u80 80),Z2576,Z2576⟩,⟨Z3547,Z6930,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R Z5742 u127 127),Z1876,Z1876⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z6510,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,⟨Z3776,Z7145,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4291,(R Z7464 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),Z5263,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z5861 u127 127),Z2196,Z2196⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6740,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4679,Z7769,(R Z461 u12 12)⟩,⟨Z1388,Z5406,Z1388,Z1388⟩,⟨(R u126 Z2380 126),Z6078,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3357,Z6847,Z3357,Z3357⟩⟩,⟨⟨(R Z650 u69 69),Z5034,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1713,(R Z5665 u100 100),Z1713,Z1713⟩,⟨Z2613,(R Z6308 u80 80),Z2613,Z2613⟩,⟨Z3606,Z6965,Z3606,Z3606⟩⟩,⟨⟨(R Z912 u84 84),(R (R (R Z5134 u20 20) u84 84) u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1931,Z5768,Z1931,Z1931⟩,⟨(R u126 Z2809 126),Z6572,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3818,Z7172,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z7194 u80 80),(R u1 Z6 1)⟩,⟨Z917,(R (R Z5142 u20 20) u84 84),Z917,Z917⟩,⟨(R u104 Z1951 104),Z5776,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2818 126),Z6592,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,Z4342,(R Z7471 u80 80),Z270⟩,⟨(R (R Z1207 u20 20) u32 32),Z5279,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2217,(R Z5868 u127 127),Z2217,Z2217⟩,⟨(R u57 Z3021 57),Z6746,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4713,Z7792,(R u76 Z470 76)⟩,⟨Z1393,Z5413,Z1393,Z1393⟩,⟨(R u126 Z2390 126),Z6094,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,Z6853,Z3376,Z3376⟩⟩,⟨⟨Z657,Z5040,Z657,Z657⟩,⟨Z1729,(R Z5673 u100 100),Z1729,Z1729⟩,⟨Z2634,(R Z6322 u80 80),Z2634,Z2634⟩,⟨Z3620,Z6984,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3931,Z7256,(R u65 Z31 65)⟩,⟨(R u85 Z1050 85),(R (R Z5165 u20 20) u84 84),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u7 Z1995 7),Z5798,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6638,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4499 u100 100),Z7580,(R u7 Z306 7)⟩,⟨(R u121 Z1271 121),(R Z5309 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z5976,Z2241,Z2241⟩,⟨(R u64 Z3077 64),Z6772,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4916 u20 20) u84 84),Z7831,(R Z518 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5466,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6138,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3428,Z6879,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5066 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1768,(R Z5698 u100 100),Z1768,Z1768⟩,⟨Z2662,Z6374,Z2662,Z2662⟩,⟨Z3674,Z7045,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R Z7305 u80 80),(R u65 Z63 65)⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R Z5185 u20 20) u84 84),(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨(R u121 Z2112 121),Z5828,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u104 Z2923 104),Z6700,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u7 Z336 7),Z4555,Z7628,(R u7 Z336 7)⟩,⟨(R Z1336 u94 94),(R Z5361 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2269,Z6016,Z2269,Z2269⟩,⟨(R u126 Z3205 126),Z6795,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4951 u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 Z1582 96),(R Z5507 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2535 121),Z6202,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,Z6898,Z3501,Z3501⟩⟩,⟨⟨Z773,(R (R (R Z5087 u20 20) u84 84) u127 127),Z773,Z773⟩,⟨Z1822,Z5725,Z1822,Z1822⟩,⟨Z2693,Z6436,Z2693,Z2693⟩,⟨Z3733,Z7092,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4182 u20 20) u84 84),(R Z7419 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),Z5215,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,(R Z5846 u127 127),Z2171,Z2171⟩,⟨(R u121 Z2956 121),Z6728,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4646 u127 127),Z7744,(R u65 Z418 65)⟩,⟨Z1374,(R Z5389 u127 127),Z1374,Z1374⟩,⟨(R Z2321 u61 61),Z6048,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3320,Z6831,Z3320,Z3320⟩⟩,⟨⟨Z621,Z5003,Z621,Z621⟩,⟨(R u1 Z1675 1),Z5578,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2590,Z6260,Z2590,Z2590⟩,⟨Z3566,(R Z6938 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R Z5111 u20 20) u84 84),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1897,Z5750,Z1897,Z1897⟩,⟨(R u85 Z2749 85),Z6526,(R u85 Z2749 85),(R u85 Z2749 85)⟩,⟨Z3786,Z7151,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z7207,(R u1 Z14 1)⟩,⟨(R Z938 u20 20),(R (R Z5148 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1957,Z5784,Z1957,Z1957⟩,⟨Z2827,Z6604,Z2827,Z2827⟩⟩,⟨⟨Z289,Z4383,Z7493,Z289⟩,⟨(R u96 Z1222 96),(R Z5291 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,(R Z5872 u127 127),Z2224,Z2224⟩,⟨(R u57 Z3031 57),Z6750,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4726 u127 127),Z7800,(R u76 Z478 76)⟩,⟨(R u96 Z1421 96),(R Z5417 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2396,Z6104,Z2396,Z2396⟩,⟨Z3384,Z6860,Z3384,Z3384⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5045,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1755,(R Z5680 u100 100),Z1755,Z1755⟩,⟨Z2647,(R Z6338 u80 80),Z2647,Z2647⟩,⟨Z3647,Z7005,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,(R Z3971 u127 127),Z7269,Z35⟩,⟨(R u85 Z1056 85),(R (R Z5172 u20 20) u84 84),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u104 Z2071 104),(R Z5806 u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6646,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4511 u100 100) u127 127),Z7590,(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),Z5320,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,Z5988,Z2245,Z2245⟩,⟨Z3107,Z6778,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z525 76),Z4931,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u85 Z1487 85),Z5479,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u64 Z2460 64),Z6160,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3445,Z6884,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R Z5702 u100 100),Z1787,Z1787⟩,⟨Z2666,Z6390,Z2666,Z2666⟩,⟨Z3707,Z7060,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4130 u20 20) u84 84),Z7379,(R u65 Z67 65)⟩,⟨(R u85 Z1105 85),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u121 Z2121 121),Z5833,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2941 57),Z6710,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4587 u127 127),Z7701,(R u7 Z342 7)⟩,⟨Z1341,Z5366,Z1341,Z1341⟩,⟨(R u76 Z2275 76),Z6024,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u64 Z3221 64),Z6807,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4961,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1605 u127 127),Z5532,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2544 121),Z6218,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3527,Z6910,Z3527,Z3527⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z5093 u20 20) u84 84),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1832,Z5734,Z1832,Z1832⟩,⟨(R Z2713 u100 100),Z6444,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3739,Z7106,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4211,(R Z7440 u80 80),(R Z163 u12 12)⟩,⟨(R u71 Z1163 71),(R Z5234 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2183,Z5850,Z2183,Z2183⟩,⟨(R u121 Z2960 121),Z6732,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4654,Z7750,(R u65 Z427 65)⟩,⟨Z1378,(R Z5396 u127 127),Z1378,Z1378⟩,⟨Z2336,Z6060,Z2336,Z2336⟩,⟨Z3324,Z6837,Z3324,Z3324⟩⟩,⟨⟨Z632,(R Z5011 u127 127),Z632,Z632⟩,⟨(R u65 Z1695 65),(R Z5585 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,Z6280,Z2602,Z2602⟩,⟨Z3585,(R Z6943 u80 80),Z3585,Z3585⟩⟩,⟨⟨Z895,(R (R (R Z5127 u20 20) u84 84) u100 100),Z895,Z895⟩,⟨Z1914,Z5759,Z1914,Z1914⟩,⟨(R u85 Z2761 85),Z6542,(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨Z3800,Z7156,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,Z7220,(R u1 Z18 1)⟩,⟨Z943,(R (R Z5154 u20 20) u84 84),Z943,Z943⟩,⟨(R u104 Z1963 104),(R Z5788 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2839,Z6618,Z2839,Z2839⟩⟩,⟨⟨Z293,(R Z4419 u127 127),Z7533,Z293⟩,⟨(R Z1231 u84 84),Z5296,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2233,Z5960,Z2233,Z2233⟩,⟨(R u121 Z3046 121),Z6757,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4904 u20 20) u84 84),Z7812,(R u76 Z482 76)⟩,⟨(R u96 Z1427 96),(R Z5444 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2407,Z6114,Z2407,Z2407⟩,⟨Z3390,Z6865,Z3390,Z3390⟩⟩,⟨⟨Z696,Z5052,Z696,Z696⟩,⟨(R Z1759 u100 100),(R (R Z5686 u100 100) u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2652,(R Z6348 u80 80),Z2652,Z2652⟩,⟨Z3656,Z7014,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4086,Z7276,(R u1 Z39 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5176 u20 20) u84 84),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z5816 u127 127),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u64 Z2896 64),Z6660,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4523,Z7610,(R u71 Z320 71)⟩,⟨Z1296,Z5337,Z1296,Z1296⟩,⟨Z2253,Z5996,Z2253,Z2253⟩,⟨(R Z3120 u128 128),(R Z6783 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z538,Z4941,Z538,Z538⟩,⟨Z1564,(R Z5487 u127 127),Z1564,Z1564⟩,⟨(R u104 Z2482 104),Z6172,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3456,Z6888,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5079 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R (R Z5706 u100 100) u127 127),Z1791,Z1791⟩,⟨Z2671,Z6408,Z2671,Z2671⟩,⟨Z3713,(R Z7072 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4154 u20 20) u84 84),(R Z7398 u80 80),(R u65 Z71 65)⟩,⟨Z1118,(R Z5196 u100 100),Z1118,Z1118⟩,⟨(R u121 Z2128 121),(R Z5837 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6716 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4602,Z7710,(R u71 Z366 71)⟩,⟨Z1355,(R Z5372 u127 127),Z1355,Z1355⟩,⟨(R u76 Z2284 76),Z6032,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6811,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4975,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z5550 u127 127),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R u121 Z2551 121),Z6230,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3534,Z6924,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5098 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u40 40),Z5738,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2718 u84 84) u100 100),Z6504,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3756,Z7133,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4267 u100 100),(R Z7454 u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5257 u100 100) u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2188,Z5858,Z2188,Z2188⟩,⟨(R u121 Z2964 121),Z6737,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z436,Z4667,Z7764,Z436⟩,⟨Z1385,Z5401,Z1385,Z1385⟩,⟨Z2345,Z6070,Z2345,Z2345⟩,⟨Z3352,Z6844,Z3352,Z3352⟩⟩,⟨⟨(R Z646 u69 69),(R Z5020 u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1703 65),(R Z5661 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,(R Z6296 u80 80),Z2610,Z2610⟩,⟨Z3594,Z6953,Z3594,Z3594⟩⟩,⟨⟨Z909,(R (R (R Z5131 u20 20) u84 84) u100 100),Z909,Z909⟩,⟨(R Z1922 u69 69),Z5765,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2803 126),Z6562,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3806,Z7167,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z7244,(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z5160 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,Z5793,Z1975,Z1975⟩,⟨Z2852,Z6626,Z2852,Z2852⟩⟩,⟨⟨(R Z297 u69 69),(R Z4478 u100 100),Z7544,(R Z297 u69 69)⟩,⟨(R u57 Z1248 57),(R Z5302 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z5968,Z2237,Z2237⟩,⟨(R u121 Z3059 121),Z6762,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,(R (R Z4911 u20 20) u84 84),Z7820,Z493⟩,⟨(R u76 Z1436 76),Z5457,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2431,Z6130,Z2431,Z2431⟩,⟨Z3422,Z6870,Z3422,Z3422⟩⟩,⟨⟨(R Z703 u94 94),(R Z5056 u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1763,(R (R Z5692 u100 100) u127 127),Z1763,Z1763⟩,⟨Z2658,Z6362,Z2658,Z2658⟩,⟨Z3665,Z7021,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4095,(R Z7297 u80 80),(R u1 Z43 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5181 u20 20) u84 84),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z2083,Z5821,Z2083,Z2083⟩,⟨(R u104 Z2914 104),Z6672,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z330 71),Z4539,Z7615,(R u71 Z330 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5353 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2264 u12 12),Z6004,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6787 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4946,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1577 u32 32),(R Z5493 u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2507,Z6184,Z2507,Z2507⟩,⟨Z3471,Z6893,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5083 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5716 u127 127),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2678,Z6422,Z2678,Z2678⟩,⟨Z3721,(R Z7079 u80 80),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4170 u20 20) u84 84),(R Z7405 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z5202,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5841,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z6723,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4623,Z7717,(R u1 Z389 1)⟩,⟨Z1369,Z5379,Z1369,Z1369⟩,⟨Z2310,Z6040,Z2310,Z2310⟩,⟨(R u64 (R Z3289 u32 32) 64),Z6816,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨Z609,(R Z4997 u100 100),Z609,Z609⟩,⟨(R u1 Z1663 1),Z5570,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6240,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3548,(R Z6932 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z5746 u127 127),Z1879,Z1879⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z6512,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,⟨Z3778,Z7146,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z247,Z4306,(R Z7465 u80 80),Z247⟩,⟨Z1182,(R Z5267 u127 127),Z1182,Z1182⟩,⟨Z2198,(R Z5862 u127 127),Z2198,Z2198⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6741,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4683,Z7772,(R Z462 u12 12)⟩,⟨Z1389,(R Z5407 u127 127),Z1389,Z1389⟩,⟨(R u126 Z2382 126),Z6080,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,Z6848,Z3359,Z3359⟩⟩,⟨⟨(R Z651 u69 69),(R Z5035 u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1714,(R Z5666 u100 100),Z1714,Z1714⟩,⟨Z2619,(R Z6310 u80 80),Z2619,Z2619⟩,⟨Z3609,Z6967,Z3609,Z3609⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5135 u20 20) u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5770,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6576,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3823,Z7180,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3837,(R Z7195 u80 80),(R u1 Z7 1)⟩,⟨Z928,(R (R Z5145 u20 20) u84 84),Z928,Z928⟩,⟨(R u104 Z1952 104),Z5777,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2821,Z6594,Z2821,Z2821⟩⟩,⟨⟨Z271,Z4343,(R Z7472 u80 80),Z271⟩,⟨(R u96 Z1210 96),Z5283,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2220,Z5869,Z2220,Z2220⟩,⟨(R u57 Z3022 57),Z6747,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z472,Z4714,Z7793,Z472⟩,⟨Z1394,(R Z5414 u127 127),Z1394,Z1394⟩,⟨(R u126 Z2391 126),Z6098,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,Z6856,Z3378,Z3378⟩⟩,⟨⟨Z663,(R Z5041 u127 127),Z663,Z663⟩,⟨Z1743,(R Z5677 u100 100),Z1743,Z1743⟩,⟨Z2637,(R Z6324 u80 80),Z2637,Z2637⟩,⟨Z3642,Z6988,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3935,Z7265,(R u65 Z32 65)⟩,⟨(R u85 Z1051 85),(R (R Z5169 u20 20) u84 84),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u7 Z1996 7),Z5799,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2874 u103 103),Z6640,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4503 u100 100),Z7581,(R u7 Z308 7)⟩,⟨(R u121 Z1274 121),Z5310,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z5978,Z2242,Z2242⟩,⟨(R u64 Z3089 64),Z6773,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z519,(R (R Z4918 u20 20) u84 84),Z7832,Z519⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),Z5471,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6142,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3430,Z6880,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5068 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1770,(R Z5699 u100 100),Z1770,Z1770⟩,⟨Z2663,Z6376,Z2663,Z2663⟩,⟨Z3675,Z7046,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4119 u127 127),Z7310,(R u65 Z64 65)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z5829,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2926 u128 128),Z6702,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4566,Z7629,(R u7 Z337 7)⟩,⟨(R Z1337 u94 94),(R (R Z5362 u100 100) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2271,Z6018,Z2271,Z2271⟩,⟨(R u126 Z3207 126),Z6798,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4954 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u96 Z1584 96),(R Z5508 u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2538 121),Z6206,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3503,Z6899,Z3503,Z3503⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R (R Z5090 u20 20) u84 84) u100 100),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1826,Z5730,Z1826,Z1826⟩,⟨Z2694,Z6438,Z2694,Z2694⟩,⟨Z3735,Z7099,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4183 u20 20) u84 84),(R Z7421 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),Z5220,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2173,Z5847,Z2173,Z2173⟩,⟨(R u121 Z2957 121),Z6729,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4647 u127 127),Z7745,(R u65 Z421 65)⟩,⟨Z1375,Z5390,Z1375,Z1375⟩,⟨Z2325,Z6050,Z2325,Z2325⟩,⟨Z3321,Z6832,Z3321,Z3321⟩⟩,⟨⟨Z625,Z5005,Z625,Z625⟩,⟨(R u65 Z1689 65),(R Z5580 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z6262,Z2596,Z2596⟩,⟨Z3568,(R Z6939 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R Z5112 u20 20) u84 84),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1902,(R Z5751 u127 127),Z1902,Z1902⟩,⟨(R u85 Z2755 85),Z6528,(R u85 Z2755 85),(R u85 Z2755 85)⟩,⟨Z3787,Z7152,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,Z7208,(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R (R Z5149 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1960,(R Z5785 u127 127),Z1960,Z1960⟩,⟨Z2830,Z6606,Z2830,Z2830⟩⟩,⟨⟨Z290,Z4387,Z7497,Z290⟩,⟨(R u96 Z1223 96),Z5292,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2226,Z5954,Z2226,Z2226⟩,⟨(R u57 Z3032 57),Z6753,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4727 u127 127),Z7801,(R u76 Z479 76)⟩,⟨(R u76 Z1423 76),Z5427,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2401,Z6108,Z2401,Z2401⟩,⟨Z3385,Z6861,Z3385,Z3385⟩⟩,⟨⟨Z683,(R Z5046 u127 127),Z683,Z683⟩,⟨Z1756,(R Z5683 u100 100),Z1756,Z1756⟩,⟨Z2648,(R Z6340 u80 80),Z2648,Z2648⟩,⟨Z3649,Z7006,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4050 u20 20) u84 84),Z7270,(R u1 Z36 1)⟩,⟨(R u85 Z1058 85),(R (R Z5173 u20 20) u84 84),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u104 Z2072 104),Z5812,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2878,Z6650,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z316 7),Z4514,Z7605,(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),Z5325,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,Z5990,Z2247,Z2247⟩,⟨Z3117,(R Z6779 u80 80),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z526 76),Z4932,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u85 Z1490 85),(R Z5480 u127 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2461,Z6162,Z2461,Z2461⟩,⟨Z3446,Z6885,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z5703 u100 100),Z1788,Z1788⟩,⟨Z2667,Z6392,Z2667,Z2667⟩,⟨Z3708,Z7061,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7381,(R u65 Z68 65)⟩,⟨(R u85 Z1108 85),(R (R Z5190 u20 20) u84 84),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u121 Z2123 121),(R Z5834 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2945 57),Z6713,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4590,Z7705,(R u71 Z361 71)⟩,⟨Z1346,Z5367,Z1346,Z1346⟩,⟨(R u76 Z2278 76),Z6026,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3231,Z6808,Z3231,Z3231⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4962,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u96 Z1637 96),Z5540,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2547 121),Z6222,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3530,Z6913,Z3530,Z3530⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5095 u20 20) u84 84),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1833,Z5735,Z1833,Z1833⟩,⟨(R (R Z2715 u84 84) u100 100),Z6448,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3741,Z7120,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4239,(R Z7442 u80 80),(R Z164 u20 20)⟩,⟨(R u71 Z1165 71),(R Z5247 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2185,(R Z5851 u127 127),Z2185,Z2185⟩,⟨(R u121 Z2961 121),(R Z6733 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4659,Z7751,(R u65 Z428 65)⟩,⟨Z1379,Z5397,Z1379,Z1379⟩,⟨Z2339,Z6062,Z2339,Z2339⟩,⟨Z3326,Z6839,Z3326,Z3326⟩⟩,⟨⟨Z635,Z5014,Z635,Z635⟩,⟨(R u65 Z1698 65),(R Z5586 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6284,Z2605,Z2605⟩,⟨Z3589,(R Z6944 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z897,(R (R (R Z5128 u20 20) u84 84) u100 100),Z897,Z897⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5760 u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u85 Z2764 85),Z6544,(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨Z3801,Z7157,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,Z7223,(R u65 Z19 65)⟩,⟨Z958,(R (R Z5155 u20 20) u84 84),Z958,Z958⟩,⟨(R u104 Z1965 104),Z5789,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2848,Z6620,Z2848,Z2848⟩⟩,⟨⟨(R Z294 u69 69),(R Z4470 u100 100),Z7540,(R Z294 u69 69)⟩,⟨Z1235,(R Z5297 u127 127),Z1235,Z1235⟩,⟨Z2234,Z5962,Z2234,Z2234⟩,⟨(R u121 Z3047 121),Z6758,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z483,(R (R Z4905 u20 20) u84 84),Z7813,Z483⟩,⟨(R u76 Z1430 76),(R Z5447 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2413,Z6118,Z2413,Z2413⟩,⟨Z3412,Z6866,Z3412,Z3412⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5053 u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1760 u100 100),(R Z5687 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2655,Z6352,Z2655,Z2655⟩,⟨Z3658,Z7016,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4087,Z7288,(R u1 Z40 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z5817,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u104 Z2907 104),Z6662,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z321 71),Z4527,Z7611,(R u71 Z321 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5338,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2254,Z5998,Z2254,Z2254⟩,⟨(R Z3123 u128 128),(R Z6784 u80 80),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z545,Z4942,Z545,Z545⟩,⟨Z1566,Z5488,Z1566,Z1566⟩,⟨(R u104 Z2485 104),(R Z6174 u80 80),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3458,Z6890,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5080 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,(R (R Z5707 u100 100) u127 127),Z1805,Z1805⟩,⟨Z2672,Z6416,Z2672,Z2672⟩,⟨Z3715,(R Z7074 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4162 u20 20) u84 84),(R Z7400 u80 80),Z88⟩,⟨Z1121,Z5197,Z1121,Z1121⟩,⟨Z2136,Z5838,Z2136,Z2136⟩,⟨(R u121 Z2949 121),Z6718,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4614,Z7712,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1358,Z5375,Z1358,Z1358⟩,⟨(R u76 Z2287 76),Z6034,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6812,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z599,(R Z4978 u127 127),Z599,Z599⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5557,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2560,Z6232,Z2560,Z2560⟩,⟨Z3545,Z6925,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5099 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1843 u40 40),Z5739,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2719,Z6506,Z2719,Z2719⟩,⟨Z3763,Z7137,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4275,(R Z7459 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z5261,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z5859 u127 127),Z2189,Z2189⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6738,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,(R Z4670 u127 127),Z7765,Z440⟩,⟨Z1386,(R Z5402 u127 127),Z1386,Z1386⟩,⟨Z2346,Z6074,Z2346,Z2346⟩,⟨Z3353,Z6845,Z3353,Z3353⟩⟩,⟨⟨(R Z647 u69 69),Z5026,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1704 65),(R (R Z5662 u100 100) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,(R Z6300 u80 80),Z2611,Z2611⟩,⟨Z3595,Z6963,Z3595,Z3595⟩⟩,⟨⟨Z910,(R (R (R Z5132 u20 20) u84 84) u100 100),Z910,Z910⟩,⟨(R (R Z1923 u69 69) u103 103),Z5766,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u126 Z2806 126),Z6568,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3808,Z7168,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,Z7249,(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R Z5162 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),Z5794,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2855,Z6628,Z2855,Z2855⟩⟩,⟨⟨(R Z298 u69 69),(R Z4486 u100 100),Z7548,(R Z298 u69 69)⟩,⟨(R u121 Z1265 121),Z5305,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,(R Z5970 u80 80),Z2238,Z2238⟩,⟨(R u121 Z3060 121),(R Z6764 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4913 u20 20) u84 84),Z7822,(R Z514 u12 12)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5458,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2434,Z6132,Z2434,Z2434⟩,⟨Z3424,Z6872,Z3424,Z3424⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5057 u20 20) u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1764 u100 100),(R Z5694 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2659,Z6364,Z2659,Z2659⟩,⟨Z3668,Z7025,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4098,(R Z7299 u80 80),(R u1 Z44 1)⟩,⟨Z1076,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R Z5822 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u104 Z2916 104),Z6690,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4543,Z7616,(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1316,(R Z5354 u100 100),Z1316,Z1316⟩,⟨(R Z2265 u12 12),Z6006,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u126 Z3197 126),(R Z6789 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z581 76),Z4947,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1578 u32 32),(R Z5502 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2509 57),Z6190,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3472,Z6894,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5084 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u103 103),Z5719,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2680,Z6424,Z2680,Z2680⟩,⟨Z3727,(R Z7080 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4171 u20 20) u84 84),(R Z7412 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),Z5203,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5842 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),Z6724,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4630,Z7719,(R u1 Z392 1)⟩,⟨Z1370,Z5380,Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6042 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3317,Z6817,Z3317,Z3317⟩⟩,⟨⟨Z615,(R Z4998 u100 100),Z615,Z615⟩,⟨(R u1 Z1666 1),(R Z5571 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6244,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3550,(R Z6933 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z5106 u20 20) u84 84),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1885,Z5747,Z1885,Z1885⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z6518,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,⟨Z3780,Z7148,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z267,(R Z4310 u127 127),(R Z7466 u80 80),Z267⟩,⟨(R (R Z1203 u20 20) u32 32),Z5270,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2207,Z5864,Z2207,Z2207⟩,⟨Z3018,Z6742,Z3018,Z3018⟩⟩,⟨⟨(R Z464 u12 12),(R Z4691 u127 127),Z7773,(R Z464 u12 12)⟩,⟨Z1390,Z5409,Z1390,Z1390⟩,⟨(R u126 Z2384 126),Z6086,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3372,Z6849,Z3372,Z3372⟩⟩,⟨⟨Z652,Z5036,Z652,Z652⟩,⟨Z1723,(R Z5670 u100 100),Z1723,Z1723⟩,⟨Z2620,(R Z6312 u80 80),Z2620,Z2620⟩,⟨Z3610,Z6968,Z3610,Z3610⟩⟩,⟨⟨(R Z914 u84 84),(R (R (R Z5136 u20 20) u84 84) u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5771,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 Z2813 126),Z6580,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3824,Z7181,Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36170 ok36170)
