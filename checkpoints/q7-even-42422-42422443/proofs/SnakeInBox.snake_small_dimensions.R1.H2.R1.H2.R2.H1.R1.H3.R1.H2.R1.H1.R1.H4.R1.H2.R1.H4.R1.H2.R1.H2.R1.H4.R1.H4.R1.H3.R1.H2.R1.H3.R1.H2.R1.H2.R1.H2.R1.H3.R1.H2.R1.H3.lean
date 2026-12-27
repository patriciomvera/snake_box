import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s12454 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1098979476296319124) (lf 1657395039200723048) (lf 864791188308672556)) (node (lf 1187981) (lf 96718788228421268288241696) (lf 16846315739) (lf 1004413776705437704)) (node (lf 121506572181645) (lf 6241820693) (lf 3178821) (lf 8559955857719852957704)) (node (lf 57728185999397) (lf 1892581) (lf 810733700471226396) (lf 8560280123490093989908))) (node (node (lf 11074117765) (lf 66524279136309) (lf 16309182643) (lf 123151745450028)) (node (lf 83418980840616371454885892) (lf 8486466157489772093634) (lf 974959) (lf 1004400583371014164)) (node (lf 1564827) (lf 136354475983048) (lf 3473761) (lf 7305676339897124077576)) (node (lf 16040452267) (lf 1908965) (lf 102258474057768) (lf 828752495416639524))) (node (node (lf 9731907717) (lf 1116998273120780468) (lf 8121147479) (lf 9150512901047276126260)) (node (lf 14429905047) (lf 1053962173398212802) (lf 8658067521) (lf 122607492366386)) (node (lf 1843361) (lf 6241869853) (lf 3449251) (lf 6125057699778824273932)) (node (lf 8929061901273685835922) (lf 1908841) (lf 98963563118632) (lf 1044926379994873894))) (node (node (lf 1171471) (lf 35738221977645) (lf 16712130793) (lf 864793388674187322)) (node (lf 14698127515) (lf 15101141137) (lf 3457297) (lf 1004423676739420234)) (node (lf 125355399856260) (lf 778331) (lf 85767544438812) (lf 9003001976861882023948)) (node (lf 64325255864341) (lf 16846250187) (lf 136347495596072) (lf 9003002001051137835064)))) (node (node (node (lf 1204359) (lf 101717107957927) (lf 202318730371176) (lf 102260219002924)) (node (lf 5570207763) (lf 17248559289) (lf 2072701) (lf 1004392886252634124)) (node (lf 990879889489084556) (lf 14430134471) (lf 3342661) (lf 6567779555349635563528)) (node (lf 102816082649227) (lf 1876131) (lf 9297969746852769595420) (lf 6567788577942053109796))) (node (node (lf 2617319431) (lf 35737953542185) (lf 112434676557187077582389332) (lf 819754093865517108)) (node (lf 10537312389) (lf 8486466157489704943750) (lf 2105567) (lf 1044957719029415956)) (node (lf 8191210140627507527822) (lf 120410684874907) (lf 3211625) (lf 7305739390291907379208)) (node (lf 12953444497) (lf 1876133) (lf 117653515894824) (lf 990882084149493796))) (node (node (lf 11476885643) (lf 138001260044443) (lf 16712130791) (lf 1116991671688134708)) (node (lf 12416360585) (lf 761931) (lf 8657969217) (lf 122607895019576)) (node (lf 303139) (lf 8389402717) (lf 3416479) (lf 6789149493632830849036)) (node (lf 64325255864371) (lf 66527500509225) (lf 1116992771199516712) (lf 8560181056392919564330))) (node (node (lf 11745239183) (lf 68723839311917) (lf 136905641238713) (lf 9150485886046581620800)) (node (lf 14698111115) (lf 15034073232) (lf 3490077) (lf 1044957723861254236)) (node (lf 100617059360903) (lf 1827035) (lf 837755296490553372) (lf 7748371182666264117268)) (node (lf 64324987297813) (lf 16913350884) (lf 810743593928343596) (lf 8560280153176907939914)))) (node (node (node (lf 73733) (lf 135801968418983) (lf 16577896691) (lf 105558753935404)) (node (lf 14161191059) (lf 1728707) (lf 139105067245789) (lf 122604942229516)) (node (lf 188431) (lf 9076798001593970114710) (lf 3408215) (lf 8117306057544056471560)) (node (lf 1053944578863022218) (lf 1925315) (lf 9298023790048298139676) (lf 8560036937906308562980))) (node (node (lf 13355835527) (lf 11511308765289750364200) (lf 139104933028083) (lf 7379562419573154644020)) (node (lf 5838921751) (lf 7047028745) (lf 2023663) (lf 122606552842276)) (node (lf 4362346513) (lf 9224371956933029675162) (lf 3441009) (lf 990866690986704904)) (node (lf 1466419) (lf 16040927463) (lf 136347495268392) (lf 8117513238520078680100))) (node (node (lf 1946296333) (lf 35738222026805) (lf 16577781975) (lf 1008905280094470196)) (node (lf 1515657) (lf 12322920488879339945998) (lf 17249050817) (lf 1099000916973879352)) (node (lf 1400995) (lf 139103322218715) (lf 6641530507245635469328) (lf 7453313345080875483148)) (node (lf 29140480991253) (lf 1117020816129425608) (lf 105560632983592) (lf 9003056040948131495986))) (node (node (lf 13892706439) (lf 68723570810909) (lf 16712016057) (lf 1008916275210747976)) (node (lf 33537050976269) (lf 981902380672499858) (lf 3326245) (lf 6124949611188743929864)) (node (lf 1035927981061849222) (lf 1585337444088922204) (lf 963856087935975452) (lf 801722101559345172)) (node (lf 99517816152213) (lf 7584211023) (lf 927840484519739436) (lf 9003056064037875679324)))) (node (node (node (lf 303109) (lf 9076653868811560468630) (lf 16577880275) (lf 1135012667535654956)) (node (lf 14161240211) (lf 47834058006599) (lf 17249050845) (lf 1004423672578670604)) (node (lf 1564833) (lf 2040023) (lf 3318163) (lf 6789149491433807593480)) (node (lf 33538124849165) (lf 7047258149) (lf 1008892084881096732) (lf 6789203550022498926628))) (node (node (lf 7305658333200028598407) (lf 16711622839) (lf 1135043461982863588) (lf 9298023803242437673012)) (node (lf 1761431) (lf 1646729) (lf 1958079) (lf 1099000915631702052)) (node (lf 10805813393) (lf 53332555817045) (lf 3539313) (lf 8560280116893024223240)) (node (lf 6863008549520194945170) (lf 16040911015) (lf 900818886352863272) (lf 9003056033251550101540))) (node (node (lf 86321394720901) (lf 33539064504365) (lf 66528306077753) (lf 864791189650931766)) (node (lf 6107389979) (lf 8781650092016033906830) (lf 3482023) (lf 1004413780866187334)) (node (lf 88255274414891845003001860) (lf 123160135155868) (lf 85764860084252) (lf 8560181039900245147660)) (node (lf 33538930286613) (lf 2056427) (lf 113255335444520) (lf 8560181064089500958776))) (node (node (lf 79724190736521) (lf 1581247) (lf 16980599027) (lf 1004379691844468744)) (node (lf 85837127663781805736280076) (lf 6241820755) (lf 3350935) (lf 8559919828922833928200)) (node (lf 31338833174537) (lf 1585337444088922144) (lf 1116978477548273692) (lf 1098959680723976212)) (node (lf 134702591025317) (lf 16040911055) (lf 1008905279020367916) (lf 134702591025317))))) (node (node (node (node (lf 1138821) (lf 1098977826827436180) (lf 202317723713640) (lf 900819985864507436)) (node (lf 1187977) (lf 11806492703664705601568) (lf 16846250203) (lf 1004418174752014344)) (node (lf 720662262378037388) (lf 7852433429) (lf 3195205) (lf 9002677715489687502856)) (node (lf 57727112224777) (lf 1925349) (lf 8043591149838238384156) (lf 9003001981259928535060))) (node (node (lf 11074183301) (lf 35737953558569) (lf 68727597867093) (lf 136347495825452)) (node (lf 10182981059645553156100) (lf 7896134315035445444742) (lf 2105595) (lf 1004403881905946644)) (node (lf 1826971) (lf 104576584825608357357961242) (lf 3490145) (lf 8560054936911655288840)) (node (lf 16040452263) (lf 16443580645) (lf 105557411594280) (lf 8117396144929766834212))) (node (node (lf 11476770955) (lf 102816351084699) (lf 8121147447) (lf 981883680853753908)) (node (lf 1237141) (lf 981897982089117834) (lf 8658034801) (lf 1004418177570586674)) (node (lf 12953329809) (lf 68725718605853) (lf 3187075) (lf 6789140486433576091660)) (node (lf 1482805) (lf 66528037642313) (lf 1116991671687872552) (lf 8560280133385698639910))) (node (node (lf 5301985295) (lf 35738221977629) (lf 16712130745) (lf 8043645209526441345082)) (node (lf 12550627475) (lf 15034073288) (lf 3293461) (lf 1044957722653294666)) (node (lf 1026919682161262724) (lf 778327) (lf 1008892084880736284) (lf 6567779561946705330196)) (node (lf 33538661720085) (lf 16846250155) (lf 138546787287080) (lf 1044943972181000252)))) (node (node (node (lf 1204363) (lf 101717107957911) (lf 1990771) (lf 981886979388424236)) (node (lf 10134659219) (lf 1153027620231119008) (lf 14020102025499227422780) (lf 1004393985764278284)) (node (lf 990878240020267148) (lf 16577650899) (lf 3391821) (lf 6789140484234552836104)) (node (lf 837765199679471754) (lf 1925351) (lf 7084387479601361141788) (lf 6789149506826970382372))) (node (node (lf 4764803079) (lf 66524816023605) (lf 112434676557187077582389300) (lf 9150404814656219037748)) (node (lf 12147990677) (lf 1646665) (lf 2056439) (lf 1099000914557960212)) (node (lf 1318945) (lf 138003407855771) (lf 3342697) (lf 8117396129536604045320)) (node (lf 1573038) (lf 16443547813) (lf 119852807585832) (lf 1044925280483246116))) (node (node (lf 13624369291) (lf 1126004372998078634) (lf 16712130743) (lf 9150548929844295155764)) (node (lf 1220745) (lf 614413) (lf 8657838145) (lf 1004411580903374904)) (node (lf 417827) (lf 6510321693) (lf 3383707) (lf 8560036924712169029644)) (node (lf 33538661834789) (lf 108807751456828358694338600) (lf 900825483422728232) (lf 828760191998033970))) (node (node (lf 13892722831) (lf 68723839311901) (lf 16712114361) (lf 1116998268757901376)) (node (lf 14698373275) (lf 15034024080) (lf 3195173) (lf 1099005867393450088)) (node (lf 819750800901554310) (lf 1827031) (lf 864776894657429532) (lf 8560027921910960783380)) (node (lf 101716973740197) (lf 1917156) (lf 819754091852234796) (lf 8560280157574954451026)))) (node (node (node (lf 2483134469) (lf 7010591510958326464662) (lf 16846332147) (lf 981890277923356716)) (node (lf 12013723795) (lf 696393) (lf 16980599005) (lf 1004411577950584844)) (node (lf 1319067) (lf 15101255881) (lf 3424599) (lf 8560027915313891016712)) (node (lf 33538124898341) (lf 1925283) (lf 900805693018800156) (lf 9002758795676143108132))) (node (node (lf 11208417415) (lf 106115288719541) (lf 139104664576181) (lf 864790090139303988)) (node (lf 1237139) (lf 1646791) (lf 2023647) (lf 1004411579561197604)) (node (lf 6509830161) (lf 9224371956933029609626) (lf 3457393) (lf 1044909887320457224)) (node (lf 32439284441139) (lf 15638257863) (lf 819754091852234792) (lf 9002956954059747770404))) (node (node (lf 3020038157) (lf 35738222026797) (lf 16577650871) (lf 9150593965840568942644)) (node (lf 828750302433935496) (lf 12322920488879339913230) (lf 17249018049) (lf 122609640030268)) (node (lf 1466531) (lf 139103053766813) (lf 810727101253877776) (lf 8117396131735627300876)) (node (lf 64324987412517) (lf 136355080093896) (lf 1116998268757737512) (lf 990893079265771576))) (node (node (lf 13892968591) (lf 68723570745373) (lf 9445854497302812360888) (lf 9150593976835685220424)) (node (lf 51129237020685) (lf 1089988771729391762) (lf 3359023) (lf 630578718649188360)) (node (lf 31338833174565) (lf 1585320401457348640) (lf 981870486713892892) (lf 9002812830075578630164)) (node (lf 134702322573477) (lf 7584210991) (lf 98961684070444) (lf 134702322573477)))) (node (node (node (lf 9463472261) (lf 1515577) (lf 16577880243) (lf 1008916274136809516)) (node (lf 14161436819) (lf 118211393167559) (lf 16980549853) (lf 1044957718492545036)) (node (lf 1826977) (lf 1843401) (lf 3375457) (lf 747672308961034248)) (node (lf 11142328850567594852366) (lf 958565) (lf 8265123215508996046876) (lf 801730897652367396))) (node (node (lf 9740061023700435124228) (lf 12953526453) (lf 1135043461982863540) (lf 8265042163909842763828)) (node (lf 12282159251) (lf 15638012041) (lf 9445859000902036996286) (lf 1004418176765280294)) (node (lf 12953329821) (lf 6510321755) (lf 3277173) (lf 9003001974662858768392)) (node (lf 8929061901273753084066) (lf 16577781959) (lf 98961684070440) (lf 8560054953404329705510))) (node (node (lf 79174300680324) (lf 33539064438813) (lf 13872528070710259515448) (lf 9150449851752004452406)) (node (lf 10537361555) (lf 15101190345) (lf 3211529) (lf 1004418178912763974)) (node (lf 88255274414894044026257412) (lf 1135030266232520860) (lf 810733698323644444) (lf 8117513225325939146764)) (node (lf 64325524332597) (lf 1925323) (lf 117653516222504) (lf 8117477220718175928376))) (node (node (lf 9731956877) (lf 1564859) (lf 16980599019) (lf 1004392885984198664)) (node (lf 86322065875085) (lf 7852433491) (lf 3506497) (lf 666607515668217864)) (node (lf 57728185999399) (lf 1843421) (lf 1134992876326191132) (lf 8117513229723985657876)) (node (lf 134702322458773) (lf 16040911023) (lf 98963563118636) (lf 134702322458773))))) (node (node (node (node (lf 1204357) (lf 1098979476296204436) (lf 202318730371182) (lf 1116992771199516716)) (node (lf 1319057) (lf 11806492703664705568800) (lf 16846119099) (lf 1099000913752653832)) (node (lf 8117288054694580748428) (lf 12618104422856248672278) (lf 3260741) (lf 6125057697579801018376)) (node (lf 57728185999369) (lf 1990885) (lf 8264952078723155656732) (lf 9003056024455457079316))) (node (node (lf 738671712145571973) (lf 66524816023607) (lf 66528305913909) (lf 9150395804158429397038)) (node (lf 10537312403) (lf 8486430125394151096454) (lf 2105591) (lf 122605479100436)) (node (lf 1564823) (lf 121510733373595) (lf 3514795) (lf 9002812823478508863496)) (node (lf 16040452239) (lf 15638241445) (lf 109955994976296) (lf 8560118002699601379364))) (node (node (lf 11476787339) (lf 138001260109995) (lf 7986667575) (lf 1008905279020630068)) (node (lf 1515671) (lf 1053955576127045770) (lf 8658034785) (lf 1044957721042681906)) (node (lf 15100813457) (lf 6510321749) (lf 3219847) (lf 8117306059743079727116)) (node (lf 33538930286643) (lf 66528037642281) (lf 1135006070465789992) (lf 828755793951522858))) (node (node (lf 9731956875) (lf 68723839311925) (lf 17249018101) (lf 8265006138411358617658)) (node (lf 14698111123) (lf 123159128375440) (lf 3326229) (lf 1099000918181838922)) (node (lf 1026919682161262724) (lf 778319) (lf 810733698323677212) (lf 6789140490831622602772)) (node (lf 64325524299813) (lf 15772246187) (lf 123152819290152) (lf 990907372917112892)))) (node (node (node (lf 7158066364012550996100) (lf 135802102669491) (lf 7852679251) (lf 1008908577555300396)) (node (lf 10403094675) (lf 1630403) (lf 14020102025498824769596) (lf 1004400582834143244)) (node (lf 990879889489035404) (lf 14430134423) (lf 3359055) (lf 738665109706276872)) (node (lf 1053944579064422562) (lf 1990887) (lf 7379535384781250838556) (lf 747687702123823140))) (node (node (lf 13355786375) (lf 66524279119913) (lf 112434528969722038816768052) (lf 7084387492795500675124)) (node (lf 12147925125) (lf 7047028807) (lf 2056431) (lf 1004400584444756004)) (node (lf 4362346525) (lf 138003407790235) (lf 3285391) (lf 8560117987306438590472)) (node (lf 1425552) (lf 7047274567) (lf 123151745122344) (lf 1098968476816998436))) (node (node (lf 13624500363) (lf 1126004372998078618) (lf 16577880279) (lf 8265123228703135580212)) (node (lf 1515669) (lf 761869) (lf 17249050873) (lf 1004413779926663224)) (node (lf 1351843) (lf 68725987057693) (lf 702640709391581200) (lf 8117333081340843999244)) (node (lf 33538661834773) (lf 136355080093924) (lf 105558753935400) (lf 9002839868166017318962))) (node (node (lf 11745222795) (lf 33538661785629) (lf 17249018089) (lf 1116998268758130752)) (node (lf 8043618171440365453450) (lf 50033618231379) (lf 3260709) (lf 5460866824533992112136)) (node (lf 1035927981531652258) (lf 1827023) (lf 900805692213264412) (lf 9002749779680795328532)) (node (lf 101716973740181) (lf 2064618) (lf 837768490630152236) (lf 9003002015344788996178)))) (node (node (node (lf 106501) (lf 9076653869361651925142) (lf 16443662547) (lf 1008911876090232876)) (node (lf 14161207443) (lf 1459221260487163908) (lf 17249050869) (lf 1004413776973873164)) (node (lf 1319063) (lf 1843415) (lf 3359067) (lf 9002749773083725561864)) (node (lf 24741897609229) (lf 8929278100447367282850) (lf 8043681221830785957916) (lf 8117333094534983532580))) (node (node (lf 13355901063) (lf 12416639157) (lf 139104933028069) (lf 864790092018352180)) (node (lf 1237127) (lf 15638012103) (lf 2023615) (lf 1004413778584485924)) (node (lf 6510092321) (lf 9224371956382669815962) (lf 3482023) (lf 8117513223126915891208)) (node (lf 92487031319405306755432466) (lf 15638257831) (lf 837768490630152232) (lf 8560280132286187012132))) (node (node (lf 3020136461) (lf 35738222026781) (lf 9150697582724241866934) (lf 1116991671688364084)) (node (lf 1269787) (lf 13893198023) (lf 17248821441) (lf 127558314950716)) (node (lf 1351717) (lf 139103322218653) (lf 810727101253910544) (lf 8560117989505461846028)) (node (lf 64324987412501) (lf 136355080077512) (lf 109956800512040) (lf 1044936275599523896))) (node (node (lf 1187857) (lf 532543) (lf 8389615707) (lf 1008926169741606996)) (node (lf 51131384569877) (lf 1089990970752647314) (lf 3162419) (lf 7305541231908302716936)) (node (lf 22542605918217) (lf 12987084341976450695200) (lf 1008892084880769052) (lf 828743699323617300)) (node (lf 134702322573461) (lf 7449731119) (lf 963869282075574316) (lf 134702322573461)))) (node (node (node (lf 11074084997) (lf 35737953558581) (lf 16846315731) (lf 109958679560236)) (node (lf 1220629) (lf 118211393151111) (lf 1153060609606975708) (lf 1099000914021089292)) (node (lf 1269911) (lf 2040033) (lf 3408225) (lf 8117315064743311228936)) (node (lf 11142328850567594819598) (lf 7852564517) (lf 98959536521256) (lf 8560090981101837107236))) (node (node (lf 9740205152082650513412) (lf 16711622837) (lf 1117027414004498612) (lf 900818889037381684)) (node (lf 12282159239) (lf 1663051) (lf 8658067569) (lf 1099000915765919782)) (node (lf 1319057) (lf 68725987057755) (lf 3309941) (lf 7748299120674179547148)) (node (lf 8929043885775664726162) (lf 16577781927) (lf 981883680853491752) (lf 8117396146029278461990))) (node (node (lf 85771571798154) (lf 68723570860077) (lf 13872528070710259417144) (lf 1116992771199762486)) (node (lf 10537361547) (lf 13893181585) (lf 3293449) (lf 1099000917913403462)) (node (lf 98967120789636) (lf 138553499295900) (lf 864776894657396764) (lf 9002956940865608237068)) (node (lf 31339638464533) (lf 1925291) (lf 123151745450024) (lf 8560235107285029503032))) (node (node (lf 1187983) (lf 1564855) (lf 16980599003) (lf 1004393985495842824)) (node (lf 121506572230805) (lf 5704933397) (lf 3522881) (lf 7748299118475156291592)) (node (lf 57727112241161) (lf 2105569) (lf 6862999529118679597084) (lf 8560235087493820203028)) (node (lf 828761849185206420) (lf 16040714415) (lf 1116991671687872556) (lf 828761849185206420))))) (node (node (node (node (lf 1138823) (lf 1499191) (lf 1657395039200723048) (lf 900822184887795756)) (node (lf 3422724115) (lf 12953526433) (lf 9298289549712696230074) (lf 1004384090159480844)) (node (lf 990879889489084564) (lf 12618104422856248573974) (lf 3293509) (lf 6272631650169745866760)) (node (lf 32438747504683) (lf 1876163) (lf 9150395794262824747036) (lf 6272640672762163413028))) (node (node (lf 1105927) (lf 66524279136297) (lf 68727329169461) (lf 7084369478396991160372)) (node (lf 12147925139) (lf 8486466154191170060422) (lf 2105583) (lf 1004411578487455764)) (node (lf 1826967) (lf 138003542139035) (lf 3539297) (lf 828737102253850632)) (node (lf 8781505959233624260750) (lf 2007269) (lf 113254932512808) (lf 9002839860469435924516))) (node (node (lf 13624270987) (lf 138001260109979) (lf 16712130803) (lf 98963563380788)) (node (lf 1319061) (lf 1053962173196812426) (lf 8657969249) (lf 1099000916571226162)) (node (lf 15101075617) (lf 53332555767837) (lf 3391869) (lf 8560027917512914272268)) (node (lf 31339638579237) (lf 62129453998121) (lf 864791188308672552) (lf 990885382684377130))) (node (node (lf 9731956871) (lf 35738221912093) (lf 16712114409) (lf 900825486107148352)) (node (lf 12550627467) (lf 13826064528) (lf 3391773) (lf 1044957723190165586)) (node (lf 30239724216359) (lf 1843423) (lf 819740897712635932) (lf 738671706776043540)) (node (lf 64325524299797) (lf 16913350884) (lf 1117015860944044072) (lf 1098999263142838332)))) (node (node (node (lf 2483101701) (lf 135802102669479) (lf 7852679219) (lf 900825483422728236)) (node (lf 12013707411) (lf 1663171) (lf 16980599029) (lf 1004403881369075724)) (node (lf 270351) (lf 16577650887) (lf 3490127) (lf 7305649318299359805448)) (node (lf 1053937981793255562) (lf 1990891) (lf 7379562406379015110684) (lf 8117315080136474017828))) (node (node (lf 11208351879) (lf 66524816023593) (lf 112434676543674628493180980) (lf 9150422829054728552500)) (node (lf 810733704834072708) (lf 4899528713) (lf 2056415) (lf 1004403882979688484)) (node (lf 6509830173) (lf 9224371956933029675210) (lf 3375473) (lf 891787497708158984)) (node (lf 1573008) (lf 7047274535) (lf 7516553256) (lf 8560181053094384680996))) (node (node (lf 1155085) (lf 1126004372998013082) (lf 16577880247) (lf 9150566944242804670516)) (node (lf 1515681) (lf 182525104832524) (lf 17249050849) (lf 1004418177973239864)) (node (lf 1368227) (lf 6241820701) (lf 702640709660016656) (lf 828739301277106188)) (node (lf 64325524299827) (lf 128108541542600) (lf 1008911876090232872) (lf 1098976173398392882))) (node (node (lf 11745222791) (lf 68723570810925) (lf 17249018041) (lf 981894675970031688)) (node (lf 1286173) (lf 1089990970954113218) (lf 3309861) (lf 6051162634893771505672)) (node (lf 1035923583015338118) (lf 1843297) (lf 85767544471580) (lf 8560036929110215540756)) (node (lf 134702591025331) (lf 2064612) (lf 864790088797028396) (lf 9003056058540317540434)))) (node (node (node (lf 172037) (lf 9076653869361651826838) (lf 16443662515) (lf 1116998268757737516)) (node (lf 12013756563) (lf 1630279) (lf 141304224719069) (lf 1004418175020449804)) (node (lf 1319055) (lf 1761481) (lf 3391835) (lf 6272640657369000624136)) (node (lf 33538124898317) (lf 860261) (lf 981870486714220572) (lf 8560054952304818077732))) (node (node (lf 13356032135) (lf 12953526455) (lf 139104664461493) (lf 9150449850652492824628)) (node (lf 1499287) (lf 1908937) (lf 1958111) (lf 1004418176631062564)) (node (lf 1319069) (lf 1810525) (lf 3506545) (lf 9002956938666584981512)) (node (lf 102816619602099) (lf 16040911047) (lf 864790088797028392) (lf 9003001990056021557284))) (node (node (lf 86321394720907) (lf 68723839311931) (lf 2039929) (lf 9298276004821570879540)) (node (lf 6107144219) (lf 16040714439) (lf 3219847) (lf 134155384815676)) (node (lf 88255274378863047984037892) (lf 138553499295962) (lf 9150395787665754980368) (lf 990868890009960460)) (node (lf 33538930286629) (lf 1958123) (lf 1008916274136809512) (lf 1098979471933276216))) (node (node (lf 1224996691971784716) (lf 516143) (lf 8255135803) (lf 1117015860944175200)) (node (lf 51131384569869) (lf 8929206034056095482002) (lf 3277113) (lf 8117197971152999383048)) (node (lf 57727112241189) (lf 12987084341976450695200) (lf 85769423519772) (lf 9002839851673342902292)) (node (lf 101716973625493) (lf 16040943791) (lf 981883680853491756) (lf 101716973625493)))) (node (node (node (lf 10000375941) (lf 31339772813353) (lf 16846315699) (lf 1117002666804314156)) (node (lf 10182981059645083369476) (lf 127008023044231) (lf 1056879) (lf 1004392886789505044)) (node (lf 1269903) (lf 2040009) (lf 3440993) (lf 8560036922513145774088)) (node (lf 11745452199) (lf 827429) (lf 100059182366760) (lf 9002812838871671652388))) (node (node (lf 9731907719) (lf 16711688377) (lf 1135043461982748852) (lf 9150485879449511854132)) (node (lf 14429642887) (lf 6107553867) (lf 8658067553) (lf 1004403883919212594)) (node (lf 1581217) (lf 6241869909) (lf 3424633) (lf 9002677717688710758412)) (node (lf 8929061900174174208146) (lf 15503777959) (lf 1008905279020367912) (lf 8560118003799113007142))) (node (node (lf 85771571798148) (lf 68723570860061) (lf 16712130805) (lf 7379562422871689527354)) (node (lf 12550643867) (lf 15101190289) (lf 3326217) (lf 1004418179181199434)) (node (lf 125356406513826) (lf 794719) (lf 900805692213231644) (lf 8560280119092047478796)) (node (lf 64325255864357) (lf 16040943819) (lf 7516880936) (lf 8560280143281303289912))) (node (node (lf 88520417976457) (lf 1564847) (lf 16980598971) (lf 1004403881100640264)) (node (lf 121506840682645) (lf 7852499029) (lf 3547567) (lf 8117233999950018412552)) (node (lf 31338833158153) (lf 1843361) (lf 7084360458003596869660) (lf 9002956945263654748180)) (node (lf 1098979476296319140) (lf 1076488969238724782) (lf 1135006070465789996) (lf 1098979476296319140))))))
set_option maxRecDepth 524288 in
private def p12454 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18ac0c380c10c5e03ac094412b8caa194c2638297059e04ac09781350b0e18dc04081a907da18941f98377880a14dc2918370859f195432984c7052e0ddc2c3813901020fb41af85210a5a101420183f10c820b74167450b81b60374006437786ee18dc1a5881686ef131c14b814306ee161c04081a90c4a0fcc20285370a460d7c1f6c337067614ca1bbc4c706960d7c290852d03521fe431242cf8c7e0f1c2e14297852e0b3c16d86490c7d0b3e14b82bd86360b9a14dc0df10010a5e32982e905d606b403983fd0bfa1954380855700a6131c09983770a3e147429085130a160fb429682cf00ee101415e811109420b6414b829b060e192a32bc62f0cae0d543ff444d862a192a1fac44d09750b4615f83f505a1106e20d84ba82b30fd40ac481d80460592299c5330211205e40b82670bf9206e25881a6831b0f740c6481981520294006454985c20b7c31f85490c81151e2a38404902713c42844811890a0cd2402c0b70429127e1d4815e88130efc14644038812127c20146498526192239dc4c905051c061a286488ccb04d426582830a9713ec29183788a930fc414c82d28a8f14ec1bc454185be195432083c707e2101a29dc5230a6d145e28b851c8a6b008c1d281648a6703843274525813a034a287c39b0e010ed61d083b489ff12fc1a6835e89d7026c21081be86cb000400480ae82a7054c4084361874e1992142c27d100903661b080d884eb004439d41b5802e13aa0cdc2750509056613b819a829305240ac415b8292056a0a5c14b03690a0613a828085a30d9416844fd89fe13f2274c52509d113e6292850e89e313e427844df89f2137a296c5350a65144e2a085128a2f15242a345158a92145a285c5490a1514362a5851489ef152c28643758a5a14ea1b1c52d09ed0c161b18304860f0d8c18342d386ca0b4a1afc35f06e90dc61af837086e70d7c1b9461386d2184a23bc13508ed1bde13d86f6851709e4145480784f6201a331c2911025196e11d880286ef04cc1bb460d8996196a279c28f09e50cbe2108662829b053430641a784fe069a0afc14d02bd0b661b682d8831705440c5418f82a2063a0c6c15103190bde1b4832e85870a3c16142c1851e0b0210bc27d042d086613e821885df0a44177424b84f6092a0b8c14f02e105b60a7816c832305440c841b982a606e20dec15303790bc614882f6854f0a44178416b829e05aa146c28d054d0c461b58310842709f4109421584fa08520e0c153038106ee0a981ba837f054c0df42a9851a0aa2152c28d05490a8614682a085470a3415142c5851e0b12163c28f058d0bd614882f4866b0da419a433186d20cc2199c36906651fd614787f48dff0a3437f402187520082407c291101d1ff60a887fc82c70eac0b1410d82a6043230ac27d0c291cc606f81028e0310b429ec2950a0e14f204fc087013d138e271853c8c2703a430946ff806e0efc154406f80de01b4006447786be132c1ba42f385220bca191c135102d036606c847705da0c8a37dc13d01a51bde23f824a86f30d7c1bc46f386d60d9c19046ed8a3e14fe2a0853e879b1ccc37c80f10e0103ce07983cd01ea03dc37643cd8dfe03c437b43b5876a0f32079c6fb0de603cc3984161875205823f6c1a303551cd63c182fd0fd9027e00b809f0e6a0a52179c42101360bca40bc35f09960dd43308282849b09ec12641138226047406948158236049c069481381220bd2408c1c1001a0624073824e901f0da41b582ee901b0ef41dc84ba901704dc069480985220244179480788fe0932145c4d10515146614882f289bb146426e4805816e085a401c279027e0a2a127c27b049d200613d847f049d1ffe06f81088ffb0f9402681908ff70e5c1e5473b85620e5c14a45078a32141a271c51909c51cd628484e589f2139226cc73505f61cea26ac3bf09b1051e13c84d5028e0a2a3fcc3f308090dde1af84c706ed058e0a681fb02c5150e146836d06d60aa227ac54309e91fde0a681f702c7008c0b14665872a10c41f3466381360bda32dc2750cb513ce07080dd0585139e2a584f288f314742a484e680bf11ec23c839480bb0174001805e82df053c0b744d9829e13620cec2790515059e1f981670339198627d85238a4a148a010c02102c1196e09a82848a8b0da413d848509750436210809b0379042e0858113021913ae0ea8303010e028226dc4eb0a8a136a015c02b0079185622980c10429184e23e83308c1b0e940af460b88c211b425d408d851e0f9402682c48117023404581288a530db41fe82d889c3054c0fa87f689af135c294415d829a05720b0c14d02c105960a6816487df14841f6c53509c102f61f7838307d902ee05e80bb0019172605a80b30019136601b8170850709d4141443f8a4213642998404887710fc1c2843a8b8f171c115821d045217222e3c5c70cb6087c2e945c7844208b42e346098c260984128860b0c1a0ce430446138cc2198c12c861306721852331c6650672198a330c61104b219823fbc08f082e06f23edc2cd05961f6a3fac0dd01c20b1a3f0c117023e04223e6c7e103ca1e8a0abc14902ad07263cc87cd03921eb40e387ce8f331e640ed81c503ae1e7a0e4c1c903be1e6a3e6c7f50f331f340e781e50f311f363d381cb0f991fd63d087cb03a61f5a3f9c02f006604a2140c1350501) (ReplayFast.packedGroup 6 0xb0e17f83030f010b0640687f302e10afe0918121083606fa14ac36d00d604a213ac04b064a0b1a021c043032103e609780f88413082435681e30d8108260e881cd0d6107ee1048240820304041ac41f586d60db435d86ff0db5071e1e0802c836b027440a419d803214720adc15b038e075c360415b8d92072c35f402d8026027c016402980521172064c013013e1a1a050c3a70879027e1b6836701020ba2027c10101410056009802300421a1a009c3cb009e06d400980150046032404886b7002e0e5c358809f033a1ae428282fb081a0dd40ad842d04de10a20adc45902af033435740c9813e066400b83970122067436b850506ea033400b839701221b4c13a86c8802706d4027801300460afa047c3dd0321008e0118160802702441b3836903f6004c00b8399011e067428484f102ae06040c186d101921a12047c013002e0e64047819d0a1213c40ad81f183ca07d20cec017033a0b2c36f82fb0dc906761b3836d05960a540ce82ab01060b92047c08f057e0ea40f842bf85961ad213ac40d03be148a0cec6df0d021b9417d8274811f005c04780cd03390a4609a84cb0336198423b419d802e049c25484b3042e138423982c10952046c0c0859f0b6208940ce85a2811f02241b5836d0dfe0a4415f8181011e0b0616586cc811f07b425781230412093c04742bf80260e641b5836902ae16ac2d484ef0a0e0afc36f86d905da0ab414a42bf86d216ac1b682bf0b4d0a46254811b033e0b3c003816b041206740d5404f809e06d20fec36b06da1af437f86dc83eb074c36041f385961b820dac2cb036907ae263843f06e506d616686e082b70e64009815a81df0e7c0fa40a386d60da4153880f00120e342a140878702147a00bc36b06d2005c3738291065e024440781f70d8a1aa420586eb03fa07541b3836906060d5c1ac848901de0e6c21784e30369005e0f5869b06ce0da416086eb081a07cc374835706b2122407781010daa0e6c17d86a903ce005c04380a28583027c0fec1f30dd107ee24d835683e70f2c16486e2813f126c04f41eb87960b2c371404f809e05161b3811b02460da40a2415586d60da41b682c30582002c1c782f081eb105c0df40a186ce0da41ac409f86ce0da41ab408986d60da4312408789c610ba01ec12f06be14ec203402d8d3600b41cb8691010e027c01e8687002e07f414a850309ae0eb422b801703fa0a5428484e501121a740f385ba81130e9c21d843d0936105420b86990d2e1a3407a8089039a028201ec09f0d3605541d3803d00322074344403d81221a5c043802d072e00f426f85090a560a541d682f908ae122c34c415581221a5c34d8087005a0e5c34e815505f60a5428484df007902461b583690121055604f80190d12032e1d4881c813f027c00880170cf2032c343409f83861a6c043802d072e07ac3478155052a142428184f109ae05241d6868908b21a740fd81f30d0e027c34641558d3600b41cb81fd0d0e0dac1b481550d1207ec053869d054e0bec34b41fd86060bf434e869703ef1054407415583860dac0aa814909de137401e868703fa0bf4179869683d70d9c08d812306d20f2c2f280cd0d3205160818358810f1a4401683970bfa1a3c31580870d12060c0688678812302441534087838607dc0fc81eb0d0e1a7434680170606103c04382950a02142428284f509ca0512315c62b0cf2060c24f86888c5717f4068868e8c4b0a4419745fd830206143448679003b00740b0403d86d60db40658679005600f434980290dfe1a2a1e5c36906da0ebe1ed82c0805b0dac1b682ab05620ab433c8693005a0a8a1d6c39706d60db41d686930dfe1a2c1d783cb05560ac4151802d0cf1179616482cd0d29170e24280eb049d102601b840888b71bb422d4587812a14622abc47d05ed15261ee83ea8a83067c16742c587b60b1229fc3e5058d14e61bd82e2819f033c062812884ef0d5c070835c84bf04dc081409988a602620fac01902b5052e0fa8276828b0dd40a581b504be10ba02dc00b00b504b609681448a67020402e43d1856e0f42297c00700b5148e17d84590859147e1c583e688730e9c21c838f07cd1476095814889ff0dec17544fb81560d6227bc37b06b913a613f82790355139e04d84210381136e1118558894309ec13f818c8917126c21d43ad855a0eb43fd4475882a198a20dc41f0835117601e833189b60522032c0eb090a0cc2020c06500ce003201fc0dd01b6010401f800c889b04cc1bc44018a3e148429f852d08ba128420044058786179204cc0c10621025604c809502510fbe16c82e282a7025c0a943ed84f6037c09443d581be093a0f8c1f110390f4e0e1808f03910b4602182cf87ba063a14bc0df100d09de20b843c830f0f4c1c083d480ef0fbc03b4167825e13fa0afc4750915023e04781b882bb0eac0af400382ba057c0018383031d05661d1843c828b0a0c07c84e909f504ae4098294821f02e41884063852e195409582e10c7e018c31b84c9028a043c27b852f0a82170a0a2c297010219540318637099204ac16f864107e205142fe84050a7213f439d826704d2094c32b8586821f043c32a8297025615242264063852e04ac16f864105c218fc0a283670caa09e40d4807d0c4a170c2fe827700c60f1c20185370a5e13e4273854905a2059c0ac864b0c9e)) (q (ReplayFast.packedGroup 6 0x66e2608256826b04d40cd4397873e0e5a0b3c27302cd0e6620a839884a30d3c29541b384a208740d9458d816e08620f5c13503d51446294858d0ddd095e12b81308727144406c438987120e4c1f5463788fa12721fbc3f7034d18be18484088c57067c0d545e388be119425d42818bba15842e682810bc5189e15782ad0e65165e39482ad0e59111615782b10fb102c622280b08b1f12b424e458785621f2228bc7db0ea511de17d87e485db12ac24e412d845e0a4206bc0d70682099c09640b185da02c21f9c75b05f61d820afc4bf04d211dc28b815e807b0fcc01e453d88fe1272246c1230975074e1cf848c80ef04cc03b835e83a3074c0e845298b0e060c2c744f182760a2a1c8c3f109e10e1e1c3839107d510d60398528883b107417743ed826e0fb21ecc3d903ca07421ecc3d90eda073c3b143d9839a079c3cf42d58932124c25d42c585aa0b1219dc33b06960d142cb43d787ae0f6425d4431886210d41ca406d84fe01b40258128885f14f4217419d873e0672021c3dd00851896113862688bb02dc22e40c188a603021d2c3a50fed106616a805a85eb106417a41d383a607940f4877083a318940e881e30f9d18963bc81cb0ee517f622585fc8a030d1c14844e589a61402271c4e50c2906ce0d987ca87eb0dac1fa43ad88360702096c0550259062e0b6816b07160eb2022c18b008a138a306c22f0c190e6e1ed82c6872f0e5c1cd45158a16040a226c0b704fa114c25784bb043208d412382be83e7027c34c83cb03e5066e22686610335144628a851087f709fc1fd84ba8c270ecc15040e581d203921f3c3a707cd181e07584850499140611f8802851f0a3c1d3850081cb0394006460181d62042240c48109060e5229fc3d907b60bda280c3db0729132e1c583ea884709f422584ba877f013429f405b806e0efa002c00500b50dce21182b106e50efe1df82a488471c4c156870e8667108c1994419883a106425d441385f61ec2208c413082212ea224c4cb0a01111e2248447072917f611c8284889b131c2264537877612ea298c38102c901be05480a504fe01bc09480dd1031144e1c58170880f0f0c2e0428390360862098c131050504461f884c30786101c29885370a26044227cc0b701a5044627c81108bcb04fc1454501826a140201ec4c7007912be22984ae82df0efc0b745cf87fa06aa2d4c17b03021e3a2b1c7bd0fbe05dc3d1452b86820d2c33a4085810602121e6c7ef05fa1e12079c0f30a561db2079c2fb06061da2078c0f301e203dc0c1858681e3147c1e6858f01e21dac0ba876e86ef131c1bb454b8b52152c0c181750f850ee61dc816c8abb06dc37b43b187620e941e745098b4616c4112859e896f173c2b182670b5910de2e585a504ce157a1ffc135025e1572042c325010a12b42538425086e12740d5829987fa14e20a9c6f5055a1be2056c61105221882053c6130589021616e8425053201a41d4843707120e1c1c282b3097212dc25880850a12054c10280c3015a04a40338217014e039c1ff81fe8b570bfc17c873682a703340a945a98e3a1c440bb873882a710941d48081004a0b741598509010a0a640348437070e0e1425c84ad096e08d4062812900ce054c101458f8e8e05d43a5414382860a2a291c5230dde065c38345238b1a0654291458d8de205dc37c45878e8e05f43a0454b8f6a05f43c74509877214240d18143035504ae2e486fa81df03bc1cf801902550e6e1cd87b88a8f08bc11386008a870bec287417982f2150c389870502f61c2a2a1c543030205cc38f45438a861cb20bcc547030a05e40bf87908a8f151c3c5817d0f49151e0c181750f7d150e0bb871880230044287453b8a761bf417d87028a770c0c17e87368a570bf43d945238e4605dc38b451f8a3e1ccc38681770e35147e28f87ab02fa1e3228fc17503061f0207cc12f01f114761d883a1079d043e08783208a13068c0d5816d04660a2a283c50702fa060c3c345078f2e05d43dd409b8842026a12ac2550b1e183c12d865e84ab141c13382550c0d141e2b682530b19141606980b906410a9e04a82a68a070bec3bd419b8992066a280c54b0c1913d6157875889e3131c2a343ff87fe0702272c4eb013110ce21982028137026c17a44d78156202a220c29d00710ffe25c84b70126135a033c06700710c1e1db82a085330e041c183fe8223110414c8111060d138e0248128814f1724053800c85af0edc16b40a7814e034a26fc38d071e0ffa23cc14b0429116e22d856504aa17b222dc26304a215a2213c3d707d110961eb83ea84e309c42b54373855e1eba1b8c3c3079216ba182c4c5084a0d1418240f981f20dca199c42700c50c1622d83708183030410c40b181620c1207cc47901f10a061a6826b05010cc619982f701ca1462169c4c706f1044608882d280770cc401d44d7812e04a225ec0eb01c60bd2257c0c1042d123600c8148865f11c40c34167869a059c28b832e88bb00cc0b8416f806e05ba22cc2c30f0910b62168605043a185a214c13508510b5e16b8037054910fe18a82a0885b08841158600850311dc33082808853132c2a58280875b001c0c7439983ee161a197c4bd09190afe04b82be8503132c140409d813a0052192c4d10cb502be04580ae85e7105c0f7843c85e300d415142e5876e0a92018c0310251) (q (ReplayFast.packedGroup 6 0xaee3a787a1032a1f1215ac7c70eae06543d440e981d2039c24340bb84fa02ec0068015012e0862153c72b0fbe060c3d141b7836e0a9a158c34b068a15820bbc1770e8500ee13d80148063171c018400f801e00ea137c5cb0cca175a0f9c5cb0892175a018c03100c608bc31241258072123208cc26104da09bc2c8407f8232049406940798092064201fc3a107d5006e03c807f003600fc02b81f2855f043c1f440f98696015407c42ad88120fba008c011051904e6019816a820b04e4082415382a60ac427a42a9899a0222153c23510090a96010817084af083c00b4129860204a2118c12906061cd2104c3f508a2095a0afc33d02bd081e1c7819083fb0bf4181875c83ef00a428c41f58e7e0bec39e4127824e0a920f9c395002907c60c8838f038107a61f0801683c3118c237801683ab07542c3872083ab0ab41578722818f030c0638014839b189c0e641d388aa02ba0e8c4ab094611ca0e6c7e305621cba0e3c7d703d21dd20e2c1e10f5906d621685eb0bde089403141b189020bda0cec02b037905d6195812082cb09240c8415b88fa03b2071c0e30019012e02582c682ab094c332414984fa02dc00a409b8b86026a034c13d00d200520a2c1d10a2a1d9a07dc23509ad00ce019802f0029013e02780fb002904a609482f905fe1dfa094c5030f0500c62e385b300c608942db4011802200c2093c0110725046e00885e280db0044036410f80220f5a067c01105e9032600883ec815f004416a40a38022182a04fc011019d01160088044813b00441d6409580220fea048c011054d01be008806e8117004420840898022108a027c011015d00b600882c08057004420d402980220252010c01110190066008808a802f004425d40158252004600882b90051004e1c68385079d0046010804f038e005c0108011003202740098173076a19f2009c021002600ac0088015033a0b2c0ad81550d01004e010852f0025006622b802b0042004404e821b102a0244341802d08ce1a140ad840d0031004e009804f813e19e2015c2ab00530d9c1b682e2804300a41558021013a00440bf800f04360054254836706d612cc190845708e60ad423c839d029213b41ba83630462081c008839d013a086c40a8015079607cc093836706d20d5c1ac848909ae0294215840b037a14da014c021013a00440bf800f002a074c27784dd005200ac0a24029802a0274008817f033a0da41b383cb03e60d5c244804f060600540e984ef09ba0e7c0078029005607d404880a30d4d013e2068342804314bc0164011813a086c093811b0a4a032422b80210cf6005434f8165009e005c15a84670d661ae404482fb055e0042064c02106ce12cc0648017056a05d434f8091021d05d604e821b0369032604e821b024e046c069804f80420f04009804f0d11027604e802d090a11c4016404f8796013c0f94019803203220b2c6b701221a7a0a2c01503fa0e7c014409d824e046c29280210d5e19fc1b3836b013a0c8415b802c8053003c0ba8028813b1a8c04886cf001e005422b802d08ce0ad436886cb081a0abc2a140218042051429a809c80430084093811b01a60f2c0f9836706d213ea0adc68505f61a0a0a2c8150043103c01083cb028a07ca0abc2b7030d04061c6843c819300542878684802b00b40ab8101002a032423483a302b60bcc356415b82ae0e8c00a84690192070c20b82f303c6033435041578202055c35c86d703c61aac066801482af040400a81570d6207a406686a482af04040f281e702ad040601681c3029900560ad81c302021b4436481e503ce1abc3518535002905660058190820300b415d83a302b603240e286be8193056c0ac81cf039a072c08080c90b0a1a8a080c6ab0d7207c404e40c9819211a424240c9879607cc1b38369002a032400981010d1105660d8815b038605640ea86c904121b5c01681f707560d9c259846902ca0004154810f856e043a0acc1b102b107c636883a50d71055e0ad815682b3056c36486a502b207c435883a5002905660ac86a5079607cc1b3836900260404348415982b61b240e18469074605641c683d082b7070c0ad814d005911e634282af0db9105e21e84170d810716233814a82b7071410d8127096600b41d18467057611e40ad41c5838a1ae40ed86b0838b077c0eb86d682b7086c270815b0d5a07143584035806a0d3419e858285530dac1b683b305511726000817083e307c436b81cb0d8d103e1d2809c856b0dac1b682b50c250226206840f0d6e0224356458582c61aba15dc1270236119c37982bb01a514de205840d081e203c361452f88ce121615b86f282af055c34f442f871e0e141f543cb85920f2c166809f0d290f96000852e86870e7c00c82fb085d063e2e181c0821b03ac24285c3049a063c0868600806b16141a1864c806300d4018418f809a0f940c7452b826e044c08145158f5a07543cd450b819a13c2226c137023a040c218c05700b20e52091c12308990ede25884a708e50e4e1db853681630e4c0584387870e10c2240c387090103961c380e489830e1c28a448d870e142a223c387088d01be1c3806e82570e1c095403f870e00fa020c387008110561c3881886c30e1c1b0405f870e017a05dc38701750e561c385c8801b0e1c0064257870e0e520bbc74902ee1d52090c1210919) (ReplayFast.packedGroup 6 0x1de03b85ba812b0e1c2238094834b033407f810a82ff05fc39c81810e21067e12381c703b6075c3db419788720f9c232845f021d013e1e981c4803f007c0274193836a04e208bc5810c66099c08b41838326065c15a41598656109a0abc26d04a609642c5413f8bfe15941a685f8800b001405e8325035d04d62b585750aee04d42a7412f877e067a090c159002d001605e8005035e03342f240618ab6167412d85b4800b055c24f800504c210bc05e831b062e048403181af04f204fc2f281ad0436034411b845500c201dc07982ef03ee069413240f383fa03cc0c1853a80ef19142c08647025e13140e5406180ba156c2df859d0aa616ec1ca834f098a01dc0fa806103ed048624f8261085e02f40a281c505d203140d784d1046e115409041398be617bc2fc85010ac9048613c81ad050e0ff40398120822b094c31682d50bdd035e26783510c6d012e2c085f30c8e18cc32184c901ad011e02985508087012c023839a800b04541f28261017a0c6c0028297035e010c2788237035a05c409c4005817a0c6c002842f037a06fc05b829b01920db41684115822a02f428581ae822b040c08a80c904be037404780bd06a6012c18d81af035a13c411b81ec83bb0fac1ce80010a25064e0c982b4816317b42fa85f30bee02c42f5419f875e0e6c1fe819f000e05c20ecc677089219b20e3c7a903be1f9a0e2c1c703ba07640e2876683b3076c0ec876c838f071c0f187a703ce1d92104c4a5041103be17d80ef02fe0a9a123c7cd0fa507760ee81d703be1de2117c5ab09b108ae04981b882d705ac28f402f89aa10d40174227861a0c2c178422184f606e2105c2df087d04ee09d813681df03bc38841cf839e19bc1a08592839f0cfc1a78594839708ac1bc40e7867608bc073417d80d614e208bc63308521912081c11f022e040a0b7c20b041a04861238121002905ae11381cb039e08843c4817d0f3900be0b7816b077200bc16c432b894e163a04ec09301390bb625282ec8607163412040a7814e0eba13bc49b0871089e28f81cb044d03fe1ae8277019a097a07ec0ff01fa0052123c015048e092a112c5810682190a058c33f0161079611283028397072c0f2872503061f4217dc4d90606060c17d430388261eda17dc7f105f61faa17fc4770fcd039e19d80e6813708d404d820285970f1420142458ebe0b2c3f4422f867e0d3c2cd422b878a0caa0f6c21d05d104e61c982e8813707b404d8128823b05bc0b6813907720ef408e811f012e0c42114c2b7065d089e38a87b902fa1e4a112c2ff05f21eca110c715039e1c22104c4ab096212d4104404b87b6012a01dc03b037908761c984d50869026e04d84e680df05a403741b38452089a037c0b700de202a0c2c4151015056e0b6802108fe13a40b6816b02720084003800902b505fe0bf81850f6905560e481b30b6a16dc0aa85be83fb0f3418182fb0ef905661f1824502b20272084c109044a08ac10e865c83eb07f40fa4109844a1964110866a817f02fc084422580c618cc1128628844f168c2d8822b0b39087e117821f00c6089c2f54125888a165a05fc7e1024901c605f80710881011e02380148073047c01c43ad801200ca111c2230a11085e1e3862280b7016c10b43ab812606f21d2c13f07470a2c05e41b38b46167c2ce81b30b4109be21b826e87430e24218439f89ca06ba117c5b10b3e08842ce401187660042114c229045e17ba10fc22d043e1812178c0970029085e25782a105e20eec10b439d8a9210940d3439580aa014c2a6439387fa067e03981a68317067c0c54033800e03b4019438f848603b21c5c1af071606aa1c6c5c307aa0d621c5c07d034d0e1627881ae86eb0e9c217843c838f071c3d0424b812606fa071c24b049a0624071436d80e60ba2128c669078a199a05dc4050bcd002e00580ba81cf09442cc400b8016039c00a414587b2051208ac11d02290d0e1ed82748463039419a40cf8b9a11242ee40938126033a094c12904610b263ed851705921d42180c34306010dae2d2861f078a187210cc3a7021e123c1f440e78432039c07a41bb8b6e11242df41758c761124318409782ea00a201dc097012600ec0dd436980c60da42dc83c50c790da61e4840683d307a4163426589a209920f4c3df03d1022604482a484e709cc133863886cf0f8c0b2434387920d0c336430186861742161c45905860c043f8403f869600fa1b1c4cd09390d5e04280ae86a70d4c085434b87160e0c1e74343878e0f0c2e94263874e125408783ea84c30e042654115822a040a09bc389098101be09b806e84a7094c22d41198232098a129c26104a509fe1c4844c80d309fc03440fb816e03ea19ec4d10a79070620f81c08657130c20041eb87e207aa0f1c1e303ca1dda17ec421097a13aa067c097002901061c48040805300a406742718c3e183c11286028413082400b426b8bfe09ac2f7426384c609c430c42f58c361124307422f845a185c114c229045e018a135c26b0ac9099623e801684c70994131857a85e70bcc17a87ab02fe1cca17ac181030a1c32179c7d50f42060c39342238a8e185c1118604804313a401041998bf211242f741978e8a065c3ca41938332064c3a64269823215fc134858885ab096c2bf42c18a3e148c28381970a51070612380970381094e12982670af9)))) (q (q (ReplayFast.packedGroup 6 0x1a605e803900c213a403e80c7000601a418c84cd076e1024239803305d901a601c802300c213a403e80c70186000c09e832105c601a40a181ab086a010c075832900ca026403bc125032a088a034c3210c5e106416b830f015e155c073818303da0912032c25505e609ba030c00300ca018405e4065895e17f419040618006179401c806306ca032c00181ab07160e4c17280610a3a0eda030c18703aa05e41374039800604f40698061063e00e4130845c807300e405e8063864a02141c54039817a04f406980b3022613e403e80630352069c01884ad049e06e424f81f5057600e2031c5e503550186001803f027a141406983b700c2134c266838b010e1172030c13d0a0a07441db80d3016a13a403e8089034e085a02fc1570871012e1c08100806b0bfc01a404588fa0cc201ec2ed042a092c2e180e7033e060c2f885f90bde07ac2fd403989f207140c940358c421994308403386860fba003c007053e0b14076805f05ed002e13882f4801304642fc813f064617ba001c4e900fa027c004804900060dec1be808f017a152412483a709390026001837b06fa01f418e8315019a0b7c274813d001208ec11b81a9033a0dd421780bd093e035c0fb833d028a04a4058822503050026274807d013e000c1bd837d019a0c7418a813d085e02f41308009046a02140e5838b01ae12740b8847f0759002605e842f093e0284195849d009611fc15f400389d20314066813d000608d411d81ab00fa01a4004800b00660e9c2a44033840600861d4854880170124049824303e10026001823b00fa06ac11a800902c20ea40ee4009801204f4001807d046a08f427480cd04ee080c1ac842f0126063a004c003047608d400481f902c20ea40008159071609840b8400984760e2403e8235047a13a4066813d0042002c0f78439092a123c1d3808508661bdc1c5801703960a941048227001214fc019400b80fa08ec11a84e9019a086c09e82030126026c217800b0159008611d838900fa08d411e84e9019a04f40c1803503de10e424a848f074e0214219838b039600840738227051e06c201ac18300fa08d427480cd027a080c049842f0017063c0734003801608fc001848b0006002c0d4823709d2031409e8035008a04341ac4035893e13a403e809f01aa08a4001833700160a240d4823f046e033409e84f700721bdc0a2803502b60b042ad85bf00c203e201ac0630aca17ec2f485f90b3a0f1401e4003801608fc1ba800b051206a411b813d0006056c043816c8007002c0d4823709d2031409e8065008a043419e8003047e033403e8229013e075c0a280350b76156c2e2859d0b8216fc199816680cb127c005823f019a086c03e8229007205140318077037a152c28f82c101e2159201cc237027a10bc01d400b893e03140d58069001600e418f829908c613a40f08327015e0d6a01cc00b03560e240628069027a01f427480cd048200e421d84970922030404b81a100920194091808b064210f41598383004a019c07181908183068c12b4097827a0a0c049838d01e900e6120800b066e03140d58069027a08a403e84e9019a086c01c862b00ca0514060830300c606ec09c8117041a113c1e281f703f901960248243040e092a01cc24100fa06ac27480390346083c05784f680730e241fb81a707260a0c13a84ad05fa14e4159802500720d62005c0c5035601a409e807d012e11ac120800b0c560194181844f0141002e04b846b048210ec0d580c5027a01f427480cd01ca0acc01281bf0712069c03384b10015039604b846b048210ec0d581c707260b8a04bc0c5035601a427480f3012e0684024836703c1025e079831f047211bc2318319018a06ac034813d045201f427480cd0436009407281a303c2025c0e08129028a045c09c40e584660e24034813d034e019c19580e50232024428f81cd02521752079c0c5035601a409e822900fa033410d824101e606843158065028a0c0c0dd84a505da00d40ed81b480cb01240f182fd00c903ce066813d043608a406281ab00d20904012838900fa13a410f8317045607ec0b4814501ca06ec09c8117012203ca115c1a7065602f210fc2410356086c190821f03f605141b481390586045a10fc0c1034e0bf419581290232147c14041278642049c10483108097035c24e8145083a04a4025419d812606720ebc2430455046608c81d704d5085e09e83a3035506761d584df033907b60f6836b06e2085a04ec21101390756092821f032b0dcc0ea819502a5091e0b48066846710240d38393060d08c621a82e2844310ec0abc42f039504560ab811483c709f40a4809303c5079e0f38562841b18d4148865083c701241c7406580ca1ff40c8848305ed07660ec8449060209420ecc20d03c60762106c3c9078a19c205dc449017507d60a2824d022907b62d883710b49079e3da81730f85078e1e38672801709f40054039866a00e411841df8b6e0c8c2df41db8a8a083430341d784e609a20e5c26108aa098a0e3c27d037f083c131419d84420672002c005047e06ba0b5c23b035d03de0738182806b152c288851f02d600d407b8588836b152c288851f02d603dc2be856504ba1622002c4e9035a06bc0da8004837b16742ad85bf068e060a0dac3a705660e2405e8261085e098c147843505d20c4c21e823308a9) (ReplayFast.packedGroup 6 0x15cc19c80d9063215c2006c56b0002153c2bd8119033606dc2b4400b8016000417383fd000206b2005c00b063615d2005c00b063e15e2005c56f068a00242b5812d0ab100262bb8001001215ec2ac83250aca08b42f282370ace110c182856e8013153c1a484bf02660d7c290852d0ab20b2c2728578800f127c000816a80070dec094400189d2000c09e800b00b20004055800680030004001800b00ae01641c4801b025500060008009065d002e041807d000200240c384e5000611c418c831d08c211b429580c701ba03840d580110466004a004c2b70003020c0004007814a0052000c081001a000c00380a9014a002c03e80010156033406180c7001e032406e80e101ea002423a821302c605e401c8003087613c402580310416033c00c87df05f21f72009c1e90461002e0008003000e029405480ab001a04f406680c3001e058c03e80c701920e2405f800b063a004a005c38901c210ec27881ab0c5601bc0ea803104420c5400581750306182415d401380420b8a007c04101f9000600380c3019a000c055800d027a000418a82e300d60a5406480dd01c20e240c2829d00e2138c021802e8003000c00680070186007c06680ab027a01f406380c901ba03841c481850122009c0098001064207441b180bc8003102403a831d05be000402d839702f2013c00780168027000c00380a9027a02ac03e83890186031c006801f019a02fc009831d05be051c27980348027000c00680070186007c09e80a900fa0e2405f80c701c203340218012803f05f407e401380260c82003c007001a000c295810b04be13940d580df01c20374237846304720c740d2853903d2173c10e81e108f601e2003c00d000604f400381130a0a0dec0824007801a007c00180fb04be0374085837b020608ec09e8731034a02140478007006500660ec801903e5007e006800302160dec190813d0a72007c11b81a9051204740388137093e009200fc00302160dec0d2800d0a720c8412084530b9e02ba006c31f001900561d0801e801b000c09e802d015600341d08022801b0b74016807d000602a409e800d0566030c00a80fd071213cc05f803709e202f201bc00301560e2401ac1ab00de00c4164402d801a000c09e827f01a5007e020801e804701ec00f400d819a0204006823b05c2000c18b802d03560e2407d802500fa0acc062809f091a019c0d1810b00460692006c02d004a000c0068237035209fc09d82b300ce09840b6400d80fa000c09e81ab048202dc0a4838901ba036c00682b3048d00b6001831705c2127c07d810b01fe0214011c42f04c2074a00bc0170ba90086232845f021e0d840cb83f9091e046a000c2a30542000429840198602076405d400381060204001400f845e003c0f240178bb617842ef81110bb100260a780370019001e12084d500c5000e00482b700060c740c3400380120adc003807d0006061c230846d09ca004627481ab0696031c0d0804902ca005a001c009056e001c0a8807d000604f427c80d3022601fc28280b90022119c230846d00320b8c012812b009a13942e782d880330ec40a6812104010026003807d000604f4004831505be0c741be837b011a12840108549017a10bc1d38045004600b400c80c7009203b4124849c805b011417784f90252081408482c8804706a419e818c8013001c03e800309d20f7401a80c30046031c02482cf0a8206440d48179049203ac12182130a920d641d381c903fe00b41b180090b7a16fc2e2815f0b6d00d600183a5000604f400384f90316054403e81ab00421524217802502f20e9c102812b007606240aa402d83fe0724034401386320c7c1db82ac800f001c18d831d030e001c18e8003062a01f409e802d09d20e64009816309f2017a009c31b06f60c7416f8315074e10e42178261014e10f40e5820b008a004c0a3855d04aa0bcc2d281cf030500b6003837b063a0c6c16f8003062a01f409e84e9017a10bc13081f70416029c022802d0046127c0b084f90b92018a016c013006a00b42d24035839e00d2016c5d50abe073c02a83f28027054c0ca81ed059a0912003c013000e0adc2338186800f004c274807d000604f401c8439092a123c14581ab000e008c0ae84f9022600b40314007887209dc1d3813d000e0b7418b8399085e0fac044853f01ce00d4030400787120a2c2478495074e141419080c30032031c0a586f70c2a019403b832109aa0c24003839307ee049a01cc3a709d2119422f8219055e043c1c484e5012a06aa01ac17f054d004e01c80130006030c15582dd056e0c7c18b80bd09d201f409e806d004610bc40481430356068c043803d038607fc045842f014e0114073803501de12dc2d385af07fe0e4201ec261085e008c1b28061036605c41798199007a1e64249838d0495021e0a1842f1012008c09e808703fe0224045c49309320d5c1c6809c8113029c02280f6810f0984217802306ca05c401e8337092602bc1c68211022a072417981de80db04f403180cb02f20a2c1c584b1095a0cac142838d009e01a601881ba80c3169c2d685af07e20ac41bb401389d201f401c80c700c201a40c3801306960c64204806d09ca06ac3f680a301d20b8c21a832d058d01b60c38319081213a403e80c7027a00640618003028606ac3f680a308fa11fc076806d0461)) (q (ReplayFast.packedGroup 3 0x5cc0c0874a802f1d1c0bd8740801b13a4006401589d200a2002c0010009004e05e80810a660044175800507090036015800c80230d54009810b01020af4009837f06aa041c08f82db02160b7c00a826100220f9416c831505190056009837f06aa0f6c3fa810680270334278800a802312c425c82630655003e2b185a903cd00360b7803a801700040d740098ade00242ba8293063615b2004c577001615e4000854f02660b4c29384fd0ab21834004856a801700042a7813305a6149c27e851b0a1a0dbc005856709ca15ac26d81348017131c225800b09ca00042a7856b001a04c2005c00b055211fc23e856f0ad2) (q (ReplayFast.packedGroup 2 0xdd400282e700220174130803f0282133c00381ad01ae0ff4039812f002a003401780030b76002400785108027000400282ea8013002400980550aa9004e02880128013011c004400d838600340e24017817a00042f281ae801b00340a2401380a60022007c01d01a2020c15c801309fe003c1668177002e) (ReplayFast.packedGroup 0 0x1700020e7c00580cd046e000405e801302d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12454 : (runProg 6 (evenMask 217) (s12454,get4 s12454 0) p12454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h34 h38 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s12454 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z1337 u94 94),(R (R Z2880 u40 40) u54 54),(R Z5341 u86 86)⟩,⟨(R u104 (R u88 Z395 88) 104),Z1629,(R u127 Z3162 127),Z6000⟩,⟨Z715,(R u34 Z2154 34),Z3632,Z6745⟩,⟨Z985,(R u113 Z2525 113),(R Z5108 u106 106),Z7167⟩⟩,⟨⟨(R u65 Z67 65),Z1398,(R u113 Z2958 113),(R (R Z5399 u86 86) u106 106)⟩,⟨Z484,Z1812,(R u63 Z3241 63),Z6120⟩,⟨(R u79 Z749 79),(R u108 (R Z2289 u106 106) 108),Z3761,Z6784⟩,⟨(R u88 Z1159 88),(R u118 (R u113 Z2568 113) 118),(R (R Z5196 u84 84) u86 86),(R Z7227 u94 94)⟩⟩,⟨⟨(R u76 Z178 76),(R Z1442 u84 84),(R u63 Z3024 63),Z5564⟩,⟨(R u79 Z557 79),(R Z1918 u102 102),(R u63 Z3268 63),(R Z6408 u94 94)⟩,⟨(R u79 (R u76 Z791 76) 79),(R u38 Z2357 38),Z3861,Z6901⟩,⟨Z1287,Z2647,(R (R Z5232 u84 84) u120 120),(R Z7350 u94 94)⟩⟩,⟨⟨Z300,Z1511,(R u108 Z3105 108),(R Z5656 u106 106)⟩,⟨(R u79 Z648 79),(R u104 Z2074 104),Z3395,Z6616⟩,⟨(R (R Z913 u84 84) u86 86),(R u63 (R u15 Z2417 15) 63),(R (R Z5066 u84 84) u106 106),Z7033⟩,⟨Z1304,(R u113 Z2743 113),(R (R Z5296 u84 84) u106 106),Z7684⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1369,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z5356 u86 86) u106 106)⟩,⟨(R u1 Z415 1),(R u88 Z1650 88),Z3177,Z6036⟩,⟨(R Z721 u94 94),(R u108 Z2217 108),Z3641,Z6751⟩,⟨Z1063,(R u113 Z2529 113),Z5114,Z7175⟩⟩,⟨⟨(R u1 Z91 1),Z1405,Z2986,(R Z5514 u106 106)⟩,⟨(R u76 Z496 76),Z1817,(R u127 Z3251 127),Z6160⟩,⟨(R u79 Z757 79),Z2339,Z3794,Z6820⟩,⟨(R u88 Z1216 88),(R u118 (R u113 Z2574 113) 118),(R (R Z5202 u84 84) u86 86),(R Z7244 u94 94)⟩⟩,⟨⟨(R u65 Z237 65),Z1493,(R u127 Z3049 127),(R Z5570 u106 106)⟩,⟨(R u76 Z605 76),(R u38 (R u34 Z1929 34) 38),(R u63 Z3273 63),(R Z6452 u94 94)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u38 Z2362 38),Z3875,Z6920⟩,⟨Z1292,Z2667,(R Z5245 u84 84),Z7458⟩⟩,⟨⟨(R u79 Z334 79),Z1515,Z3112,Z5715⟩,⟨(R u79 Z659 79),(R (R u104 (R Z2080 u102 102) 104) u120 120),Z3456,Z6692⟩,⟨Z960,(R u127 (R u79 Z2443 79) 127),(R Z5076 u86 86),Z7047⟩,⟨Z1308,(R (R u118 (R Z2801 u86 86) 118) u120 120),(R Z5313 u86 86),Z7812⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z1382,(R u113 Z2940 113),(R (R Z5366 u86 86) u106 106)⟩,⟨(R u65 Z441 65),(R u113 (R u65 Z1705 65) 113),Z3209,(R Z6060 u94 94)⟩,⟨(R u15 Z735 15),Z2241,Z3718,Z6760⟩,⟨(R Z1074 u86 86),(R u113 Z2535 113),Z5147,Z7185⟩⟩,⟨⟨(R u65 Z127 65),(R Z1418 u12 12),Z2992,Z5532⟩,⟨(R u15 Z531 15),(R u34 Z1834 34),(R u127 Z3257 127),(R Z6192 u94 94)⟩,⟨(R u15 Z766 15),Z2344,Z3828,(R Z6835 u94 94)⟩,⟨Z1235,(R u113 Z2621 113),(R (R Z5206 u84 84) u86 86),Z7279⟩⟩,⟨⟨(R u38 Z262 38),Z1501,(R u127 Z3061 127),(R Z5581 u120 120)⟩,⟨(R u108 (R u76 Z611 76) 108),(R Z2001 u40 40),(R u127 Z3294 127),Z6492⟩,⟨(R u113 (R u65 Z856 65) 113),Z2377,Z4754,Z6974⟩,⟨Z1296,(R Z2697 u84 84),(R (R Z5265 u84 84) u120 120),Z7631⟩⟩,⟨⟨(R u79 Z344 79),Z1519,(R u108 Z3117 108),(R Z5783 u120 120)⟩,⟨Z688,(R Z2131 u106 106),Z3496,Z6715⟩,⟨(R Z967 u84 84),(R (R Z2475 u40 40) u44 44),(R Z5082 u86 86),(R Z7096 u94 94)⟩,⟨Z1322,(R u63 Z2814 63),(R Z5332 u86 86),Z7850⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z1393,(R u113 Z2952 113),(R Z5372 u86 86)⟩,⟨(R u65 Z450 65),Z1770,(R u118 Z3217 118),Z6088⟩,⟨(R u79 Z745 79),(R u108 (R u76 Z2278 76) 108),Z3756,Z6767⟩,⟨Z1093,(R u49 Z2545 49),(R Z5174 u106 106),Z7215⟩⟩,⟨⟨Z139,(R u76 Z1430 76),(R Z3012 u106 106),Z5541⟩,⟨(R u79 (R u76 Z545 76) 79),(R u108 (R u104 Z1862 104) 108),(R u127 Z3261 127),Z6232⟩,⟨(R u79 Z786 79),Z2349,Z3832,Z6878⟩,⟨Z1282,(R u113 Z2633 113),(R Z5225 u84 84),Z7291⟩⟩,⟨⟨Z284,Z1505,Z3086,(R Z5601 u106 106)⟩,⟨(R u15 Z634 15),Z2029,Z3335,Z6572⟩,⟨Z888,(R (R Z2396 u102 102) u106 106),(R (R Z5057 u84 84) u86 86),Z7006⟩,⟨Z1300,(R u118 (R u113 Z2731 113) 118),(R (R Z5285 u84 84) u106 106),Z7657⟩⟩,⟨⟨Z380,(R u127 (R u79 Z1589 79) 127),(R u127 Z3151 127),Z5956⟩,⟨Z695,(R u34 Z2141 34),Z3613,Z6728⟩,⟨Z978,(R (R Z2479 u40 40) u44 44),(R Z5086 u86 86),(R Z7127 u94 94)⟩,⟨Z1329,(R u127 Z2849 127),(R Z5336 u86 86),Z1329⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z1339 u94 94),(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z5342 u86 86)⟩,⟨(R u104 (R u88 Z398 88) 104),(R Z1630 u24 24),(R u127 Z3164 127),Z6008⟩,⟨(R Z718 u94 94),(R u34 Z2156 34),Z3633,Z6747⟩,⟨Z986,(R u113 Z2526 113),Z5110,Z7169⟩⟩,⟨⟨(R u65 Z69 65),Z1399,Z2977,(R (R Z5415 u86 86) u120 120)⟩,⟨(R Z485 u12 12),Z1813,(R u127 Z3248 127),Z6124⟩,⟨(R u79 Z750 79),Z2318,Z3762,Z6790⟩,⟨(R u88 Z1162 88),(R u113 Z2569 113),(R (R Z5197 u84 84) u86 86),Z7234⟩⟩,⟨⟨(R u65 Z226 65),Z1490,(R u63 Z3025 63),(R Z5567 u106 106)⟩,⟨(R u108 (R u76 Z595 76) 108),(R Z1919 u102 102),(R u63 Z3269 63),Z6428⟩,⟨(R u79 Z792 79),Z2358,Z3866,Z6905⟩,⟨Z1288,Z2664,(R Z5233 u84 84),Z7392⟩⟩,⟨⟨(R u15 Z320 15),Z1512,(R u108 Z3107 108),Z5658⟩,⟨(R u79 Z656 79),(R (R u104 (R Z2077 u102 102) 104) u120 120),Z3418,Z6620⟩,⟨(R Z914 u84 84),(R u63 (R u15 Z2420 15) 63),(R Z5069 u84 84),Z7040⟩,⟨Z1305,(R u113 Z2744 113),(R (R Z5297 u84 84) u106 106),(R Z7702 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1370,Z2912,(R Z5358 u86 86)⟩,⟨(R u65 Z434 65),(R Z1655 u94 94),(R Z3201 u54 54),Z6040⟩,⟨(R Z722 u94 94),(R u108 Z2218 108),Z3672,Z6752⟩,⟨(R Z1070 u86 86),(R u113 Z2530 113),Z5127,Z7176⟩⟩,⟨⟨(R u1 Z92 1),Z1407,Z2987,Z5519⟩,⟨(R u76 Z497 76),Z1818,(R u127 Z3253 127),Z6168⟩,⟨Z758,Z2340,Z3800,Z6825⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R u113 Z2576 113),(R (R Z5203 u84 84) u86 86),(R Z7245 u94 94)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1495 u94 94),(R u127 Z3051 127),Z5575⟩,⟨(R u108 (R u76 Z606 76) 108),(R u38 (R u34 Z1931 34) 38),(R u63 Z3274 63),Z6460⟩,⟨(R u49 (R u1 Z831 1) 49),(R u38 Z2363 38),Z3881,Z6929⟩,⟨Z1293,Z2671,(R Z5258 u84 84),(R Z7567 u94 94)⟩⟩,⟨⟨(R u79 Z335 79),Z1516,(R u108 Z3113 108),(R Z5736 u106 106)⟩,⟨(R u79 Z660 79),(R (R u104 (R Z2082 u102 102) 104) u120 120),Z3489,Z6708⟩,⟨(R Z964 u84 84),(R u127 (R u79 Z2446 79) 127),(R Z5077 u86 86),Z7050⟩,⟨Z1316,(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),(R Z5327 u86 86),Z7837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1388,(R u113 Z2943 113),(R Z5368 u86 86)⟩,⟨(R u65 Z446 65),(R u38 (R u34 Z1723 34) 38),(R u118 Z3211 118),Z6068⟩,⟨(R u79 Z742 79),(R u108 Z2273 108),Z3719,Z6761⟩,⟨Z1081,(R u113 Z2536 113),(R Z5150 u106 106),Z7187⟩⟩,⟨⟨(R u65 Z128 65),Z1421,Z2998,(R Z5535 u106 106)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u108 (R u104 Z1849 104) 108),(R u127 Z3258 127),Z6200⟩,⟨(R u15 Z767 15),Z2345,Z3829,(R Z6836 u94 94)⟩,⟨Z1236,(R u113 Z2623 113),(R Z5222 u84 84),Z7282⟩⟩,⟨⟨(R u38 Z263 38),Z1502,(R u127 Z3063 127),Z5582⟩,⟨(R u76 Z612 76),(R Z2002 u40 40),(R u127 Z3297 127),(R Z6512 u94 94)⟩,⟨(R u113 (R u65 Z857 65) 113),Z2384,(R Z4770 u84 84),Z6978⟩,⟨Z1297,(R (R Z2698 u84 84) u120 120),(R Z5266 u84 84),(R Z7639 u94 94)⟩⟩,⟨⟨(R u79 Z346 79),Z1520,Z3119,Z5784⟩,⟨Z689,(R Z2133 u106 106),Z3536,(R Z6720 u94 94)⟩,⟨Z972,(R (R Z2476 u40 40) u44 44),(R Z5083 u86 86),Z7106⟩,⟨Z1323,(R u63 Z2815 63),(R (R Z5333 u86 86) u106 106),Z1323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1394,(R u113 Z2953 113),(R Z5378 u86 86)⟩,⟨(R u65 Z452 65),Z1796,(R u118 Z3220 118),Z6092⟩,⟨(R u79 Z746 79),(R u108 (R u76 Z2286 76) 108),Z3758,(R Z6768 u94 94)⟩,⟨(R Z1153 u24 24),(R u49 (R u34 Z2549 34) 49),Z5183,(R Z7216 u94 94)⟩⟩,⟨⟨(R Z162 u12 12),(R u76 Z1432 76),(R Z3014 u106 106),Z5547⟩,⟨(R u79 Z550 79),(R u108 Z1864 108),(R u127 Z3263 127),Z6272⟩,⟨(R u79 Z787 79),(R u38 Z2350 38),Z3847,Z6880⟩,⟨Z1283,(R u113 Z2634 113),(R (R Z5228 u84 84) u106 106),Z7304⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z1508,(R Z3094 u44 44),Z5606⟩,⟨(R u79 Z645 79),(R u104 Z2061 104),Z3352,Z6580⟩,⟨Z889,(R Z2397 u106 106),(R Z5059 u84 84),Z7023⟩,⟨Z1301,(R u118 (R u113 Z2732 113) 118),(R (R Z5292 u84 84) u106 106),Z7663⟩⟩,⟨⟨(R u104 Z383 104),(R u127 (R u79 Z1595 79) 127),(R u127 Z3152 127),Z5964⟩,⟨Z702,(R u34 Z2144 34),Z3618,(R Z6737 u94 94)⟩,⟨Z979,(R u108 (R u104 Z2491 104) 108),(R Z5087 u86 86),Z7159⟩,⟨Z1334,(R u127 Z2850 127),(R (R Z5337 u86 86) u120 120),Z1334⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1340 u94 94),(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z5350 u86 86)⟩,⟨(R u104 (R u88 Z399 88) 104),(R Z1631 u24 24),(R u127 Z3166 127),Z6028⟩,⟨Z719,(R Z2212 u44 44),Z3637,Z6748⟩,⟨Z990,(R u113 Z2527 113),Z5111,Z7171⟩⟩,⟨⟨(R Z87 u98 98),Z1401,Z2981,Z5429⟩,⟨(R u76 Z486 76),Z1814,(R u127 Z3249 127),(R Z6128 u94 94)⟩,⟨(R u79 Z752 79),Z2330,Z3763,Z6817⟩,⟨(R u88 Z1165 88),(R u113 Z2571 113),(R (R Z5198 u84 84) u86 86),Z7235⟩⟩,⟨⟨(R u65 Z232 65),Z1491,(R u63 Z3037 63),(R Z5568 u106 106)⟩,⟨(R u108 (R u76 Z601 76) 108),(R Z1920 u102 102),(R u63 Z3270 63),Z6440⟩,⟨(R u79 Z793 79),(R u38 Z2359 38),Z3868,Z6913⟩,⟨Z1289,Z2665,(R Z5234 u84 84),(R Z7423 u94 94)⟩⟩,⟨⟨(R u79 Z328 79),Z1513,(R u108 Z3109 108),Z5659⟩,⟨(R u79 Z657 79),(R u104 (R Z2078 u102 102) 104),Z3420,Z6628⟩,⟨(R Z915 u86 86),(R u63 (R u15 Z2421 15) 63),(R Z5074 u86 86),Z7041⟩,⟨Z1306,(R u113 Z2745 113),(R (R Z5307 u84 84) u120 120),(R Z7719 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1371,(R u49 Z2920 49),(R Z5359 u86 86)⟩,⟨(R u65 Z437 65),(R u113 (R u65 Z1701 65) 113),(R Z3203 u54 54),Z6052⟩,⟨(R Z723 u94 94),(R u108 Z2219 108),Z3680,(R Z6753 u94 94)⟩,⟨(R Z1071 u86 86),(R u113 Z2531 113),Z5128,(R Z7177 u94 94)⟩⟩,⟨⟨(R u65 Z118 65),Z1409,Z2989,Z5521⟩,⟨(R u76 Z499 76),(R u34 Z1821 34),(R u127 Z3254 127),Z6184⟩,⟨(R u15 Z761 15),Z2341,Z3823,Z6826⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R u49 Z2597 49),(R (R Z5204 u84 84) u86 86),(R Z7247 u94 94)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1496 u94 94),(R u127 Z3056 127),Z5577⟩,⟨(R u108 (R u76 Z607 76) 108),(R u38 (R u34 Z1942 34) 38),(R u127 Z3291 127),Z6464⟩,⟨(R u113 (R u65 Z847 65) 113),Z2364,(R Z4751 u84 84),Z6942⟩,⟨Z1294,(R (R Z2695 u84 84) u120 120),(R (R Z5261 u84 84) u106 106),Z7577⟩⟩,⟨⟨(R u79 Z340 79),Z1517,(R u108 Z3114 108),(R Z5750 u120 120)⟩,⟨Z669,Z2084,Z3493,Z6713⟩,⟨(R Z965 u84 84),(R u127 (R u79 Z2447 79) 127),(R Z5078 u86 86),Z7052⟩,⟨Z1317,(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R Z5328 u86 86),Z7839⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z1390,(R u113 Z2946 113),(R Z5369 u86 86)⟩,⟨(R u65 Z447 65),(R u34 (R Z1736 u33 33) 34),(R u118 Z3214 118),Z6072⟩,⟨(R u79 Z743 79),(R u108 (R u76 Z2275 76) 108),Z3733,Z6763⟩,⟨Z1082,(R u113 Z2540 113),Z5152,Z7198⟩⟩,⟨⟨(R u65 Z129 65),(R u76 Z1423 76),Z3002,(R Z5539 u120 120)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u108 Z1852 108),(R u127 Z3259 127),Z6204⟩,⟨(R u15 Z768 15),Z2347,Z3830,Z6870⟩,⟨Z1260,(R u113 Z2624 113),(R Z5223 u84 84),Z7287⟩⟩,⟨⟨(R u38 Z267 38),Z1503,Z3068,(R Z5584 u120 120)⟩,⟨Z618,(R u104 Z2004 104),(R u127 Z3300 127),(R Z6524 u94 94)⟩,⟨Z864,Z2390,(R Z4785 u86 86),Z6979⟩,⟨Z1298,(R (R Z2699 u84 84) u120 120),(R (R Z5270 u84 84) u106 106),(R Z7640 u94 94)⟩⟩,⟨⟨Z353,(R u63 (R u15 Z1563 15) 63),(R u63 Z3127 63),(R Z5843 u106 106)⟩,⟨Z690,(R Z2134 u106 106),Z3553,Z6722⟩,⟨Z973,(R Z2477 u44 44),(R Z5084 u86 86),(R Z7107 u94 94)⟩,⟨Z1324,(R u63 Z2826 63),(R Z5334 u86 86),Z1324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1395,(R u113 Z2955 113),(R (R Z5379 u86 86) u120 120)⟩,⟨Z459,Z1809,(R Z3226 u94 94),Z6100⟩,⟨(R u79 Z747 79),(R u108 (R u76 Z2287 76) 108),Z3759,Z6775⟩,⟨(R Z1154 u24 24),(R u49 Z2550 49),(R (R Z5194 u84 84) u86 86),Z7224⟩⟩,⟨⟨(R Z165 u12 12),(R u76 Z1436 76),(R Z3015 u106 106),(R Z5548 u120 120)⟩,⟨(R u79 Z555 79),Z1871,(R u63 Z3266 63),Z6292⟩,⟨(R u79 (R u76 Z789 76) 79),Z2351,Z3848,Z6895⟩,⟨Z1285,(R u113 Z2635 113),(R Z5230 u84 84),Z7339⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z1509,(R Z3096 u44 44),(R Z5636 u106 106)⟩,⟨(R u79 Z646 79),(R u104 Z2063 104),Z3357,Z6600⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z2400 u102 102) u106 106),(R Z5062 u84 84),Z7026⟩,⟨Z1302,(R u118 (R u113 Z2733 113) 118),(R (R Z5294 u84 84) u106 106),Z7675⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R u127 (R u79 Z1598 79) 127),(R u127 Z3153 127),Z5968⟩,⟨Z704,(R u34 Z2145 34),Z3619,Z6742⟩,⟨Z980,(R u108 (R u104 Z2497 104) 108),Z5103,Z7160⟩,⟨(R Z1335 u94 94),(R u127 Z2852 127),(R Z5338 u86 86),(R Z1335 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1341,(R (R Z2884 u24 24) u40 40),(R Z5353 u86 86)⟩,⟨(R u1 Z414 1),(R u88 Z1649 88),Z3175,Z6032⟩,⟨(R Z720 u94 94),(R Z2214 u44 44),Z3639,Z6749⟩,⟨Z1025,(R u113 Z2528 113),Z5113,Z7173⟩⟩,⟨⟨Z88,Z1403,Z2984,Z5510⟩,⟨(R u76 Z488 76),Z1815,(R u127 Z3250 127),Z6136⟩,⟨(R u79 Z753 79),Z2331,Z3764,(R Z6818 u94 94)⟩,⟨Z1181,(R u118 (R u113 Z2572 113) 118),(R (R Z5200 u84 84) u86 86),Z7237⟩⟩,⟨⟨(R u65 Z233 65),Z1492,(R u127 Z3045 127),(R (R Z5569 u106 106) u120 120)⟩,⟨(R u108 (R u76 Z604 76) 108),(R Z1922 u102 102),(R u63 Z3272 63),Z6448⟩,⟨(R u79 Z794 79),Z2361,Z3874,Z6914⟩,⟨Z1290,Z2666,(R Z5236 u84 84),(R Z7440 u94 94)⟩⟩,⟨⟨(R u79 Z331 79),Z1514,(R u108 Z3111 108),(R Z5714 u120 120)⟩,⟨(R u79 Z658 79),(R (R u104 (R Z2079 u102 102) 104) u120 120),Z3452,Z6664⟩,⟨Z922,(R u127 (R u79 Z2437 79) 127),(R Z5075 u86 86),(R Z7042 u94 94)⟩,⟨Z1307,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R Z5308 u84 84),(R Z7729 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1376,(R u49 Z2921 49),(R Z5363 u86 86)⟩,⟨(R u65 Z440 65),(R u113 (R u65 Z1704 65) 113),(R u118 Z3208 118),Z6056⟩,⟨(R u15 Z728 15),(R u108 Z2223 108),Z3686,Z6755⟩,⟨(R Z1072 u86 86),(R u113 Z2534 113),Z5138,Z7184⟩⟩,⟨⟨(R u65 Z126 65),Z1412,Z2990,Z5530⟩,⟨(R Z510 u106 106),(R u34 Z1822 34),(R u127 Z3255 127),Z6188⟩,⟨(R u15 Z762 15),Z2342,Z3826,(R Z6830 u94 94)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R u49 Z2598 49),(R (R (R Z5205 u84 84) u86 86) u120 120),Z7262⟩⟩,⟨⟨Z247,(R Z1497 u94 94),(R u127 Z3057 127),Z5579⟩,⟨(R u108 (R u76 Z610 76) 108),(R (R (R u38 Z1948 38) u40 40) u54 54),(R u127 Z3293 127),Z6472⟩,⟨(R u113 (R u65 Z853 65) 113),(R u38 Z2366 38),(R Z4752 u86 86),(R Z6971 u94 94)⟩,⟨Z1295,(R (R Z2696 u84 84) u120 120),(R Z5264 u84 84),(R Z7587 u94 94)⟩⟩,⟨⟨(R u79 Z343 79),Z1518,(R u108 Z3116 108),(R Z5769 u106 106)⟩,⟨Z671,(R Z2130 u106 106),Z3495,Z6714⟩,⟨(R Z966 u84 84),Z2454,(R (R Z5081 u86 86) u106 106),Z7065⟩,⟨Z1318,(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R Z5329 u86 86),Z7841⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z1392,(R u113 Z2947 113),(R Z5371 u86 86)⟩,⟨(R u65 Z449 65),Z1765,Z3215,Z6080⟩,⟨(R u79 Z744 79),(R u108 (R u76 Z2277 76) 108),Z3735,Z6764⟩,⟨Z1084,(R u49 (R u34 Z2544 34) 49),(R Z5173 u106 106),Z7199⟩⟩,⟨⟨(R u65 Z130 65),(R u76 Z1426 76),Z3009,Z5540⟩,⟨(R u79 (R u76 Z544 76) 79),(R u108 (R u104 Z1861 104) 108),(R u127 Z3260 127),Z6212⟩,⟨(R u79 (R u76 Z785 76) 79),Z2348,Z3831,Z6873⟩,⟨Z1262,(R u113 Z2632 113),(R Z5224 u84 84),Z7289⟩⟩,⟨⟨Z275,Z1504,Z3071,Z5586⟩,⟨(R u15 Z622 15),(R u104 Z2009 104),Z3320,(R Z6532 u94 94)⟩,⟨Z887,(R (R Z2395 u102 102) u106 106),Z4824,(R Z6988 u94 94)⟩,⟨Z1299,(R u118 (R u113 Z2727 113) 118),(R Z5273 u84 84),(R Z7642 u94 94)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R u63 (R u15 Z1573 15) 63),(R u63 Z3140 63),(R Z5869 u120 120)⟩,⟨Z691,Z2135,Z3585,Z6727⟩,⟨Z974,(R Z2478 u40 40),(R (R Z5085 u86 86) u120 120),Z7117⟩,⟨Z1328,(R u127 Z2847 127),(R Z5335 u86 86),Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1396,(R u113 Z2956 113),(R Z5380 u86 86)⟩,⟨(R Z483 u12 12),Z1811,(R u63 Z3234 63),Z6104⟩,⟨(R u79 Z748 79),(R u108 (R u76 Z2288 76) 108),Z3760,Z6776⟩,⟨(R u88 Z1156 88),(R u49 (R u34 Z2551 34) 49),(R (R Z5195 u84 84) u86 86),Z7226⟩⟩,⟨⟨(R u76 Z172 76),(R u76 Z1439 76),(R Z3017 u106 106),Z5549⟩,⟨(R u79 Z556 79),(R u38 Z1873 38),(R u63 Z3267 63),Z6404⟩,⟨(R u79 (R u76 Z790 76) 79),(R u38 Z2353 38),Z3860,Z6900⟩,⟨Z1286,(R u113 Z2636 113),(R Z5231 u84 84),Z7340⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z1510,(R u108 Z3100 108),Z5653⟩,⟨(R u79 Z647 79),(R u104 Z2065 104),Z3359,Z6608⟩,⟨(R (R Z912 u84 84) u86 86),(R u63 (R u15 Z2411 15) 63),(R Z5063 u84 84),Z7031⟩,⟨Z1303,(R u113 Z2738 113),(R (R (R Z5295 u84 84) u106 106) u120 120),Z7682⟩⟩,⟨⟨Z390,(R u127 (R u79 Z1599 79) 127),(R u127 Z3154 127),Z5984⟩,⟨Z710,(R u34 Z2153 34),Z3620,Z6744⟩,⟨Z984,(R u108 (R u104 Z2498 104) 108),Z5104,Z7162⟩,⟨(R Z1336 u94 94),(R Z2855 u120 120),(R Z5339 u86 86),(R Z1336 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12454 ok12454)
