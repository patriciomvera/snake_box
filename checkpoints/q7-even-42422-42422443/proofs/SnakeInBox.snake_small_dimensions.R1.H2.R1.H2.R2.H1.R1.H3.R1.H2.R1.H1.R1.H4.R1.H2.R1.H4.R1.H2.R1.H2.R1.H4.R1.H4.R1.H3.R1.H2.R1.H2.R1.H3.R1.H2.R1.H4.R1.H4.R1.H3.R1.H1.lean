import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s26295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (node (lf 1564823) (lf 6862972507520915324956) (lf 1564823) (lf 1564823)) (node (lf 1044949476048404616) (lf 936852082962071612) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 16846332147)) (node (node (lf 92919001391241) (lf 92367298560035) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044936279962468488) (lf 7084369475098456277038) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15101206735) (lf 97865662087176) (lf 15101206735) (lf 15101206735)) (lf 14020102025499227553884)) (node (node (lf 3422773267) (lf 6198790635077291409424) (lf 3422773267) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 1116998269026631744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1099005862360186900) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490065)) (node (node (lf 3959660571) (lf 1008885489690476560) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 1004410480183771174) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274535) (lf 120959835799626) (lf 7047274535) (lf 7047274535)) (lf 3162443))) (node (node (node (lf 872488965) (lf 927848735286345744) (lf 872488965) (lf 872488965)) (node (lf 10805813401) (lf 864776898684125212) (lf 10805813401) (lf 10805813401)) (node (lf 14027415693) (lf 1062972120760156228) (lf 14027415693) (lf 14027415693)) (lf 8121147507)) (node (node (lf 1155085) (lf 1116999921649516590) (lf 1155085) (lf 1155085)) (node (lf 15906201741) (lf 9150449847353957941294) (lf 15906201741) (lf 15906201741)) (node (lf 1089990970954113218) (lf 1098992667415150600) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2105583)) (node (node (lf 1946361877) (lf 7895909104260166680592) (lf 1946361877) (lf 1946361877)) (node (lf 3825541145) (lf 1564767) (lf 3825541145) (lf 3825541145)) (node (lf 123160135155868) (lf 120957688315946) (lf 123160135155868) (lf 123160135155868)) (lf 3522847)) (node (node (lf 15944730714125) (lf 7084306412609045069848) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288241696) (lf 12819300408) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257833) (lf 129757942218856) (lf 15638257833) (lf 15638257833)) (lf 3490135))) (node (node (node (lf 2617319431) (lf 878304192119652376) (lf 2617319431) (lf 2617319431)) (node (lf 30239724216359) (lf 8043564134837543878696) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611341) (lf 1004423676739420234) (lf 15906611341) (lf 15906611341)) (lf 1693423836756623464)) (node (node (lf 1140973579) (lf 107214866972730) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664227982) (lf 8265069186607118663734) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12617996332616565440534) (lf 16375709708) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 8658067521)) (node (node (lf 5838675991) (lf 7084333429808762830864) (lf 5838675991) (lf 5838675991)) (node (lf 136901614182553) (lf 1062954524547579912) (lf 136901614182553) (lf 136901614182553)) (node (lf 15101305041) (lf 107764488110136) (lf 15101305041) (lf 15101305041)) (lf 3522863)) (node (node (lf 88521223348365) (lf 8264961083723387158552) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 14765514844) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 1098999267974676540) (lf 1941613) (lf 1941613)) (lf 3228003))) (node (node (node (lf 13745036271621) (lf 927848736091652124) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035923583082487942) (lf 8043645199630836695080) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858300615) (lf 1062964968028889170) (lf 114912858300615) (lf 114912858300615)) (lf 9445854497302812360888)) (node (node (lf 44531361898509) (lf 963883583041880142) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094107699) (lf 1008908579434659898) (lf 4094107699) (lf 4094107699)) (node (lf 136354475983000) (lf 114359142055956) (lf 136354475983000) (lf 136354475983000)) (lf 3293443)) (node (node (lf 10330428900450345598996) (lf 7600923328666862616592) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150620029098) (lf 846758100181942292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1089999768121016514) (lf 16376102972) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3408193)) (node (node (lf 221199) (lf 8043744270026546003992) (lf 221199) (lf 221199)) (node (lf 14027382981) (lf 1044940128856637490) (lf 14027382981) (lf 14027382981)) (node (lf 1076488969238724782) (lf 1099008065007353930) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 9150368772665060474908) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519692063694914) (lf 1004411581708681284) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16577880243)) (node (node (lf 6198790635083801870468) (lf 819750794189783086) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736881380117200906) (lf 819750798014988334) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 111059801817096) (lf 1728595) (lf 1728595)) (lf 1056891)) (node (node (lf 12013707411) (lf 7600743184681767469072) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8265123242996786741326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 114360350015526) (lf 53332555816989) (lf 53332555816989)) (lf 3424537)) (node (node (lf 6107389979) (lf 6715317487938654404632) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 1004423674323501094) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 115462680232016) (lf 16040911047) (lf 16040911047)) (lf 3342667))) (node (node (node (lf 4630618117) (lf 1116999919636250640) (lf 4630618117) (lf 4630618117)) (node (lf 10805780625) (lf 8043744272225569259548) (lf 10805780625) (lf 10805780625)) (node (lf 15906611403) (lf 1004417079401119814) (lf 15906611403) (lf 15906611403)) (lf 7986896951)) (node (node (lf 1206973497100812292) (lf 927848737836482614) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15906349197) (lf 8265123225404600696878) (lf 15906349197) (lf 15906349197)) (node (lf 8929206034056095482002) (lf 81373255860236) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2056431)) (node (node (lf 86321931657363) (lf 6420223621556246741008) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023593) (lf 1004403881100640264) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 1098989371161919530) (lf 778327) (lf 778327)) (lf 3309863)) (node (node (lf 51129237020685) (lf 9150341748868272947224) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231151800) (lf 13153894463) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8255283307) (lf 1098992670233722930) (lf 8255283307) (lf 8255283307)) (lf 3490139))) (node (node (node (lf 10134560903) (lf 963877532842246168) (lf 10134560903) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 7084369471799921393704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472298791052) (lf 134155385520202) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 13872528070710259417144)) (node (node (lf 5301985295) (lf 963875879145439267) (lf 5301985295) (lf 5301985295)) (node (lf 7718002739) (lf 9150593966940080570422) (lf 7718002739) (lf 7718002739)) (node (lf 16577650887) (lf 1098989369148653580) (lf 16577650887) (lf 16577650887)) (lf 1056865)) (node (node (lf 10268893319) (lf 783705508321542160) (lf 10268893319) (lf 10268893319)) (node (lf 1116994424628641944) (lf 9396019212) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 942115) (lf 115461069619256) (lf 942115) (lf 942115)) (lf 3424565)) (node (node (lf 121508719730837) (lf 8264979098121896673304) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613957) (lf 15571083368) (lf 1613957) (lf 1613957)) (node (lf 1941739) (lf 1098989372906750020) (lf 1941739) (lf 1941739)) (lf 3211625))) (node (node (node (lf 9739988966106397196292) (lf 1116999920441557020) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31338833174537) (lf 8265069178910537269288) (lf 31338833174537) (lf 31338833174537)) (node (lf 8191291231262545068174) (lf 134155385585746) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8389615675)) (node (node (lf 10035389073414974177288) (lf 113262784905294) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 169328817668146) (lf 8265069192104676802624) (lf 169328817668146) (lf 169328817668146)) (node (lf 104576584825608357357961290) (lf 129752305074196) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178761)) (node (node (lf 10268893333) (lf 9150449830861283524624) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 1004411578487455764) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 115461874925636) (lf 15906709733) (lf 15906709733)) (lf 3522881)) (node (node (lf 778263) (lf 9150593950447406153752) (lf 778263) (lf 778263)) (node (lf 14027382921) (lf 882806688410271800) (lf 14027382921) (lf 14027382921)) (node (lf 13577380159482921549904) (lf 1099005866520936530) (lf 13577380159482921549904) (lf 13577380159482921549904)) (lf 3506553)))) (node (node (node (node (lf 1597573) (lf 878287698908119056) (lf 1597573) (lf 1597573)) (node (lf 4362346525) (lf 8264979100320919928860) (lf 4362346525) (lf 4362346525)) (node (lf 14698537163) (lf 945863680263340100) (lf 14698537163) (lf 14698537163)) (lf 9224480056519836713138)) (node (node (lf 2885902347) (lf 864786790262095907) (lf 2885902347) (lf 2885902347)) (node (lf 12550758539) (lf 8043618181331607306286) (lf 12550758539) (lf 12550758539)) (node (lf 6107586579) (lf 127552476479496) (lf 6107586579) (lf 6107586579)) (lf 1007735)) (node (node (lf 12013756563) (lf 9150269686876188377104) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 1117005965608026190) (lf 3825655833) (lf 3825655833)) (node (lf 8389402717) (lf 16375922726) (lf 8389402717) (lf 8389402717)) (lf 3391773)) (node (node (lf 14698127515) (lf 7895909108658213191704) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 14966669354) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 16376266832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162451))) (node (node (node (lf 1122437) (lf 878287699444989976) (lf 1122437) (lf 1122437)) (node (lf 15101075617) (lf 9150593952646429409308) (lf 15101075617) (lf 15101075617)) (node (lf 15906513093) (lf 1062958376529264710) (lf 15906513093) (lf 15906513093)) (lf 16712130775)) (node (node (lf 10537246859) (lf 1116999922186387510) (lf 10537246859) (lf 10537246859)) (node (lf 11142328850567594852390) (lf 1008901982364893230) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6241689621) (lf 101164465455116) (lf 6241689621) (lf 6241689621)) (lf 1958111)) (node (node (lf 85772108734610) (lf 7600815242275805528080) (lf 85772108734610) (lf 85772108734610)) (node (lf 106115288719513) (lf 1004411577682149384) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827031) (lf 107764085456946) (lf 1827031) (lf 1827031)) (lf 3195179)) (node (node (lf 85837127537679366701088780) (lf 7084333434206809341976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 13289119814) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 1098986073566511160) (lf 7181262891) (lf 7181262891)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 107212585271320) (lf 13355835527) (lf 13355835527)) (node (lf 127005338443943) (lf 7084387486198430908456) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523139655) (lf 1004423677142073424) (lf 44535523139655) (lf 44535523139655)) (lf 16712130745)) (node (node (lf 13892722831) (lf 1008911876090257472) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 8043645209526441345082) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101255833) (lf 91269397528596) (lf 15101255833) (lf 15101255833)) (lf 17249018049)) (node (node (lf 14429642899) (lf 8264961079325340647440) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 1004418175020449804) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 107764756545596) (lf 1990885) (lf 1990885)) (lf 3522871)) (node (node (lf 8117414157133615939724) (lf 8043645190834743672856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736546106338197510) (lf 1999039) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 909391) (lf 1099005865581412420) (lf 909391) (lf 909391)) (lf 3375473))) (node (node (node (lf 9740061028098951421956) (lf 878304193193394216) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1333122668064743462) (lf 963862687556223016) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1712209) (lf 134155385667676) (lf 1712209) (lf 1712209)) (lf 16846315739)) (node (node (lf 720655664502898824) (lf 117660831416406) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 8265105220901695832128) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 8117414150532183326740) (lf 121510733439179) (lf 121510733439179)) (lf 3326217)) (node (node (lf 101715094446217) (lf 8265069165716397735952) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124061) (lf 990873288258060308) (lf 4094124061) (lf 4094124061)) (node (lf 16443613413) (lf 16376168516) (lf 16443613413) (lf 16443613413)) (lf 3227973)) (node (node (lf 1319063) (lf 6862945485923151052828) (lf 1319063) (lf 1319063)) (node (lf 15638077637) (lf 936849883938816056) (lf 15638077637) (lf 15638077637)) (lf 1657395038865129552) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 878304191582781456) (lf 1204363) (lf 1204363)) (node (lf 6509830169) (lf 7896071240443822080028) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 1044942878508122180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 136355885498596)) (node (node (lf 13624270987) (lf 981891932828155950) (lf 13624270987) (lf 13624270987)) (node (lf 1400973) (lf 7600923345159537033262) (lf 1400973) (lf 1400973)) (node (lf 133605361377491) (lf 1098986070345285640) (lf 133605361377491) (lf 133605361377491)) (lf 974943)) (node (node (lf 1220629) (lf 6715317483540607893520) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 1008923972597448790) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 103365502009386) (lf 15101305051) (lf 15101305051)) (lf 3359007)) (node (node (lf 14698111115) (lf 702645113075236888) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 1004423674591936554) (lf 1564847) (lf 1564847)) (node (lf 8121032805) (lf 16376283218) (lf 8121032805) (lf 8121032805)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 819738699561877528) (lf 13221666949) (lf 13221666949)) (node (lf 1384581) (lf 6862972514117985091624) (lf 1384581) (lf 1384581)) (node (lf 15906513037) (lf 936859779543466058) (lf 15906513037) (lf 15906513037)) (lf 16577781975)) (node (node (lf 10537246853) (lf 963877535123947578) (lf 10537246853) (lf 10537246853)) (node (lf 131403384971431) (lf 7896071254737473241142) (lf 131403384971431) (lf 131403384971431)) (node (lf 186923151294484) (lf 114358605185036) (lf 186923151294484) (lf 186923151294484)) (lf 2105473)) (node (node (lf 1237015) (lf 9150341744470226436112) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 1004418174752014344) (lf 136901614297241) (lf 136901614297241)) (node (lf 12986944728738600452128) (lf 127555295051826) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3408175)) (node (node (lf 85837127663781805736230924) (lf 9150368770466037219352) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 13960208464) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 1098986073834946620) (lf 16040943787) (lf 16040943787)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 878301993364799516) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 9150422822457658785832) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 1062972121565462608) (lf 43435743043599) (lf 43435743043599)) (lf 136905641238713)) (node (node (lf 13892706439) (lf 1116999922857476160) (lf 13892706439) (lf 13892706439)) (node (lf 133053390700723) (lf 8265105217603160948794) (lf 133053390700723) (lf 133053390700723)) (node (lf 2040033) (lf 101165002326036) (lf 2040033) (lf 2040033)) (lf 3187075)) (node (node (lf 1253401) (lf 7896044212248988041232) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 1004393986301149204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 115461338054716) (lf 1892547) (lf 1892547)) (lf 3506491)) (node (node (lf 270359) (lf 7896134288639582126104) (lf 270359) (lf 270359)) (node (lf 13893165191) (lf 882810542271004722) (lf 13893165191) (lf 13893165191)) (node (lf 16040943791) (lf 1098999268645765190) (lf 16040943791) (lf 16040943791)) (lf 3506545))) (node (node (node (lf 9731907717) (lf 1008898681950502947) (lf 9731907717) (lf 9731907717)) (node (lf 101716168335497) (lf 9150593959243499175976) (lf 101716168335497) (lf 101716168335497)) (node (lf 6510223377) (lf 1098955284019249160) (lf 6510223377) (lf 6510223377)) (lf 16846119099)) (node (node (lf 936836693155217544) (lf 1117015865977405536) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 65424633159703) (lf 9150566950839874437184) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675210) (lf 1098989369685524500) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326221)) (node (node (lf 12416393353) (lf 963849493416689680) (lf 12416393353) (lf 12416393353)) (node (lf 8389140541) (lf 134153237594132) (lf 8389140541) (lf 8389140541)) (node (lf 1876165) (lf 127556637229126) (lf 1876165) (lf 1876165)) (lf 3211591)) (node (node (lf 1269911) (lf 8264898035527627112476) (lf 1269911) (lf 1269911)) (node (lf 15637979273) (lf 1044940129259290680) (lf 15637979273) (lf 15637979273)) (lf 8255332435) (lf 3506557))))) (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 1826967) (lf 7084333436405832597532) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 1044940129527726140) (lf 1663051) (lf 1663051)) (lf 16443662547)) (node (node (lf 10268844169) (lf 92367298781224) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 7600878309163263246382) (lf 1400875) (lf 1400875)) (node (lf 1843409) (lf 101164197019656) (lf 1843409) (lf 1843409)) (lf 14020102025499227422780)) (node (node (lf 5570453523) (lf 6715299469142098378768) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 8043744299713359953998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 101166210285606) (lf 1810525) (lf 1810525)) (lf 3522833)) (node (node (lf 6107144219) (lf 1116971880747565072) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 1004411579695415334) (lf 12685107357) (lf 12685107357)) (node (lf 7986798631) (lf 127556905664586) (lf 7986798631) (lf 7986798631)) (lf 3195211))) (node (node (node (lf 1409359877) (lf 963877532305375248) (lf 1409359877) (lf 1409359877)) (node (lf 10805813393) (lf 7896134290838605381660) (lf 10805813393) (lf 10805813393)) (node (lf 14832722117) (lf 134153573490756) (lf 14832722117) (lf 14832722117)) (lf 8121147479)) (node (node (lf 15944059559947) (lf 107214061666350) (lf 15944059559947) (lf 15944059559947)) (node (lf 1548429) (lf 864786794288775214) (lf 1548429) (lf 1548429)) (node (lf 981902380672499858) (lf 8117513223126915891208) (lf 981902380672499858) (lf 981902380672499858)) (lf 2105567)) (node (node (lf 1677893637) (lf 8264843985735028801552) (lf 1677893637) (lf 1677893637)) (node (lf 8120639529) (lf 105015977697340) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 127554758180906) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 33537051025421) (lf 7600815246673852039192) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705601568) (lf 14966784056) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241449) (lf 16376463464) (lf 15638241449) (lf 15638241449)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 864774695634100248) (lf 4764803079) (lf 4764803079)) (node (lf 30239724199943) (lf 8264925063722461151272) (lf 30239724199943) (lf 30239724199943)) (node (lf 1062970472298791108) (lf 1062960575552520266) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 13872528070710259417144)) (node (node (lf 1140973575) (lf 927847081589604387) (lf 1140973575) (lf 1140973575)) (node (lf 1466419) (lf 8265105215404137693238) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 1098981672567144460) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1056889)) (node (node (lf 3691175955) (lf 8043564121643404345360) (lf 3691175955) (lf 3691175955)) (node (lf 864792845495894168) (lf 1062972116733624328) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9445746397716005126304) (lf 108863999754296) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162419)) (node (node (lf 121506840682645) (lf 9150404799263056248856) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 14967079004) (lf 1613893) (lf 1613893)) (node (lf 8389501035) (lf 8707908141265799938108) (lf 8389501035) (lf 8389501035)) (lf 3309923))) (node (node (node (lf 22541129293829) (lf 963877533110681628) (lf 22541129293829) (lf 22541129293829)) (node (lf 1035927981128999046) (lf 8265006128515753967656) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131405532717199) (lf 1062972121699680338) (lf 131405532717199) (lf 131405532717199)) (lf 2056315)) (node (node (lf 18143082815497) (lf 981897981551394894) (lf 18143082815497) (lf 18143082815497)) (node (lf 3825623061) (lf 1116994970491748410) (lf 3825623061) (lf 3825623061)) (node (lf 1794139) (lf 115458653700116) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 10330428896601853558792) (lf 7896071233846752313360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 882786897200971796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 108864805060676) (lf 7315726437) (lf 7315726437)) (lf 3440961)) (node (node (lf 516123) (lf 8265105198911463276568) (lf 516123) (lf 516123)) (node (lf 1630405) (lf 1044932977064927282) (lf 1630405) (lf 1630405)) (node (lf 7449976937) (lf 1098993771758633040) (lf 7449976937) (lf 7449976937)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 107215269134371) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 783712105391308828) (lf 1318945) (lf 1318945)) (node (lf 12175256455500754599946) (lf 909834883244310596) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16846315731)) (node (node (lf 1138699) (lf 878301994572759086) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 7084387489496965791790) (lf 12550791339) (lf 12550791339)) (node (lf 6107619411) (lf 114358336749576) (lf 6107619411) (lf 6107619411)) (lf 1056887)) (node (node (lf 14161191059) (lf 7895891089861657165840) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 981897976786665550) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 115459861659686) (lf 8389369947) (lf 8389369947)) (lf 3490073)) (node (node (lf 10537361555) (lf 6862891440528599253016) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 1062972118746890278) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 120960238452816) (lf 16040911015) (lf 16040911015)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 107212048400400) (lf 4630683653) (lf 4630683653)) (node (lf 12953329817) (lf 8265105201110486532124) (lf 12953329817) (lf 12953329817)) (node (lf 14832722061) (lf 1004418178912763974) (lf 14832722061) (lf 14832722061)) (lf 7986667575)) (node (node (lf 1206980094371930122) (lf 963877534855512118) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 129754989936780) (lf 9150566940944269787182) (lf 129754989936780) (lf 129754989936780)) (node (lf 6241804357) (lf 1098959682334261260) (lf 6241804357) (lf 6241804357)) (lf 2023663)) (node (node (lf 86321931657349) (lf 6715371526736136437776) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023577) (lf 846751503112175624) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 1098999266766716970) (lf 778319) (lf 778319)) (lf 3326247)) (node (node (lf 51131384569877) (lf 756688308603781144) (lf 51131384569877) (lf 51131384569877)) (node (lf 9445602264933595545760) (lf 13154902084) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742795) (lf 1098999267303587890) (lf 7315742795) (lf 7315742795)) (lf 3539291))) (node (node (node (lf 11208302727) (lf 981891931351760920) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 8264961092519480180776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970471896088716) (lf 945870277333106768) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1693423836756508728)) (node (node (lf 9731956875) (lf 963877535526600768) (lf 9731956875) (lf 9731956875)) (node (lf 63225878437907) (lf 1008906380411404342) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798001593970114710) (lf 1098992667683586060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056833)) (node (node (lf 12282175639) (lf 6863008529720864587792) (lf 12282175639) (lf 12282175639)) (node (lf 9150449853405433495704) (lf 14966423564) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 106994141370981130044981282) (lf 127555697705016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359031)) (node (node (lf 6936696433977169445004) (lf 837753101896597528) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630279) (lf 15839256684) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 1098992671441682500) (lf 1941733) (lf 1941733)) (lf 3309929))) (node (node (node (lf 9740061023700435124228) (lf 107212853706780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57728185999399) (lf 9150512894450206359592) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297806) (lf 1044956066809110620) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8255332443)) (node (node (lf 10035389081661512728588) (lf 981902379597906006) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1387141674337452052) (lf 9150512907644345892928) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 104575551798932480008470554) (lf 16375775252) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3211529)) (node (node (lf 12416393367) (lf 864770301614358544) (lf 12416393367) (lf 12416393367)) (node (lf 4362575931) (lf 936830092729516052) (lf 4362575931) (lf 4362575931)) (node (lf 16443580645) (lf 120959433146436) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 778255) (lf 1008889887736987672) (lf 778255) (lf 778255)) (node (lf 1908935) (lf 1004410481391730744) (lf 1908935) (lf 1908935)) (node (lf 1657385143260479568) (lf 1099005867192025180) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3539321)))) (node (node (node (node (lf 1138823) (lf 878294295977984016) (lf 1138823) (lf 1138823)) (node (lf 6509830173) (lf 9150422815860589019164) (lf 6509830173) (lf 6509830173)) (node (lf 15772278987) (lf 1004418178778546244) (lf 15772278987) (lf 15772278987)) (lf 136355885498596)) (node (node (lf 5033517067) (lf 864786790463569966) (lf 5033517067) (lf 5033517067)) (node (lf 15772115115) (lf 8264979110216524578862) (lf 15772115115) (lf 15772115115)) (node (lf 63227757748243) (lf 129751499767816) (lf 63227757748243) (lf 63227757748243)) (lf 1007727)) (node (node (lf 14161240211) (lf 684626316519211024) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 8265123247394833252438) (lf 8120639543) (lf 8120639543)) (node (lf 6510321693) (lf 1098986072358551590) (lf 6510321693) (lf 6510321693)) (lf 3473693)) (node (node (lf 12550627475) (lf 8043483061248158040088) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 1004410480452206634) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 120960372670546) (lf 1908841) (lf 1908841)) (lf 3195219))) (node (node (node (lf 10000375941) (lf 756688302966595608) (lf 10000375941) (lf 10000375941)) (node (lf 319523) (lf 1008892086760243228) (lf 319523) (lf 319523)) (node (lf 14027366541) (lf 1062972120894373958) (lf 14027366541) (lf 14027366541)) (lf 16712130743)) (node (node (lf 10537279629) (lf 107214598537270) (lf 10537279629) (lf 10537279629)) (node (lf 11142328850567594852366) (lf 1116988373421981742) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 186923151409220) (lf 103363488743436) (lf 186923151409220) (lf 186923151409220)) (lf 1958079)) (node (node (lf 83572884127876) (lf 7895963147455695224848) (lf 83572884127876) (lf 83572884127876)) (node (lf 136902151184567) (lf 1004413776705437704) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 114361155321906) (lf 1827023) (lf 1827023)) (lf 3244331)) (node (node (lf 85837127663781805736280084) (lf 7600842268271616311320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 13557555274) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 1098992670636376120) (lf 16846266603) (lf 16846266603)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 756690501989851164) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 7600896320263237877800) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028331806795) (lf 1044949469739343952) (lf 61028331806795) (lf 61028331806795)) (lf 141303956283625)) (node (node (lf 11745222795) (lf 1008913531800387648) (lf 11745222795) (lf 11745222795)) (node (lf 133602945163411) (lf 8265006138411358617658) (lf 133602945163411) (lf 133602945163411)) (node (lf 2040023) (lf 1098969578475929620) (lf 2040023) (lf 2040023)) (lf 17248821441)) (node (node (lf 12282159239) (lf 9150404794865009737744) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 1004423672578670604) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 108864268189756) (lf 1876163) (lf 1876163)) (lf 3359035)) (node (node (lf 8117414155484147122316) (lf 8265006119719660945432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736550504384708614) (lf 1998943) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 909359) (lf 1099008064604700740) (lf 909359) (lf 909359)) (lf 3441009))) (node (node (node (lf 92919001325703) (lf 864783491727163427) (lf 92919001325703) (lf 92919001325703)) (node (lf 12416524455) (lf 8265123222106065813544) (lf 12416524455) (lf 12416524455)) (node (lf 6510223439) (lf 1062977068226936936) (lf 6510223439) (lf 6510223439)) (lf 16846315707)) (node (node (lf 7674566190327676371080) (lf 1008926176385433690) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772796967) (lf 9150548936441364922432) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 1098981673104015380) (lf 138003542139091) (lf 138003542139091)) (lf 3178765)) (node (node (lf 10268876937) (lf 9150512881256066826256) (lf 10268876937) (lf 10268876937)) (node (lf 8389107771) (lf 1004423673115541524) (lf 8389107771) (lf 8389107771)) (node (lf 1941733) (lf 111063962566726) (lf 1941733) (lf 1941733)) (lf 3293509)) (node (node (lf 1319055) (lf 7084306414808068325404) (lf 1319055) (lf 1319055)) (node (lf 14027366537) (lf 1004417078461595704) (lf 14027366537) (lf 14027366537)) (lf 1990771) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 864770297587589136) (lf 1597579) (lf 1597579)) (node (lf 4362346513) (lf 8043645193033766928412) (lf 4362346513) (lf 4362346513)) (node (lf 14027415749) (lf 1044942872669577284) (lf 14027415749) (lf 14027415749)) (lf 16443654372)) (node (node (lf 11476885643) (lf 1008901980485435427) (lf 11476885643) (lf 11476885643)) (node (lf 1941675) (lf 7896071250339426730030) (lf 1941675) (lf 1941675)) (node (lf 120410953375891) (lf 1098987169856929800) (lf 120410953375891) (lf 120410953375891)) (lf 115457138689183988937637950)) (node (node (lf 1677893651) (lf 6862891436130552741904) (lf 1677893651) (lf 1677893651)) (node (lf 4362543145) (lf 9150593986731289870426) (lf 4362543145) (lf 4362543145)) (node (lf 123709890977949) (lf 107763548586026) (lf 123709890977949) (lf 123709890977949)) (lf 3408159)) (node (node (lf 14698373275) (lf 6420223625954293252120) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 1062954526829281322) (lf 1581121) (lf 1581121)) (node (lf 7047258153) (lf 127558113624156) (lf 7047258153) (lf 7047258153)) (lf 3359063))) (node (node (node (lf 1613957) (lf 878301993096364056) (lf 1613957) (lf 1613957)) (node (lf 1876137) (lf 7084333443002902364200) (lf 1876137) (lf 1876137)) (node (lf 15906611397) (lf 1004417079669555274) (lf 15906611397) (lf 15906611397)) (lf 16577781943)) (node (node (lf 1155205) (lf 981891933633462330) (lf 1155205) (lf 1155205)) (node (lf 855780147877691534) (lf 8265006136212335362102) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 120955675049996) (lf 1761367) (lf 1761367)) (lf 8658067577)) (node (node (lf 1677910035) (lf 756683910557270032) (lf 1677910035) (lf 1677910035)) (node (lf 106115288604825) (lf 990866691188293640) (lf 106115288604825) (lf 106115288604825)) (node (lf 12987084341976450695200) (lf 129754318340146) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3440943)) (node (node (lf 86322065875085) (lf 783709906368053272) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 14966980688) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 7748542341442337062972) (lf 16846250187) (lf 16846250187)) (lf 3539297))) (node (node (node (lf 1122313) (lf 878304192388087836) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 837761897989619752) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929465414) (lf 134155385569360) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16712114361)) (node (node (lf 13892968591) (lf 105561438289955) (lf 13892968591) (lf 13892968591)) (node (lf 133053122240658) (lf 8265123232001670463546) (lf 133053122240658) (lf 133053122240658)) (node (lf 1843353) (lf 103364025614356) (lf 1843353) (lf 1843353)) (lf 3195139)) (node (node (lf 13745439023113) (lf 8264979093723850162192) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124557991190806554) (lf 1004396185324437524) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990891) (lf 120958896275516) (lf 1990891) (lf 1990891)) (lf 3522875)) (node (node (lf 270351) (lf 8043708241229526974488) (lf 270351) (lf 270351)) (node (lf 15503909063) (lf 882803389875388466) (lf 15503909063) (lf 15503909063)) (node (lf 16040911055) (lf 1099008064738918470) (lf 16040911055) (lf 16040911055)) (lf 3539313))) (node (node (node (lf 92919001325701) (lf 1008898681950724136) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416524425) (lf 1008898683830009896) (lf 12416524425) (lf 12416524425)) (node (lf 1712335) (lf 81372987424776) (lf 1712335) (lf 1712335)) (lf 68727732019261)) (node (node (lf 1543675923) (lf 123158389555296) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 981890280205271104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191345281055680184474) (lf 1098992668220456980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375377)) (node (node (lf 6789122479188201341064) (lf 8265123208911926280208) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311901) (lf 134155385077780) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 129755660517446) (lf 1892455) (lf 1892455)) (lf 3227975)) (node (node (lf 1269903) (lf 9150341751067296202780) (lf 1269903) (lf 1269903)) (node (lf 1908945) (lf 134155385372728) (lf 1908945) (lf 1908945)) (lf 8255332403) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 1564815) (lf 7600842270470639566876) (lf 1564815) (lf 1564815)) (node (lf 58829979639883) (lf 1062952873400983612) (lf 58829979639883) (lf 58829979639883)) (lf 16443662515)) (node (node (lf 11342585993) (lf 107213659013160) (lf 11342585993) (lf 11342585993)) (node (lf 58827831894059) (lf 8264961095818015064110) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712273) (lf 103363220307976) (lf 1712273) (lf 1712273)) (lf 114852675792889672121417788)) (node (node (lf 10134659219) (lf 6862873421732043227152) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8265105228598277226574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 103365233573926) (lf 6510321755) (lf 6510321755)) (lf 3375385)) (node (node (lf 3959644179) (lf 6198808653873847435288) (lf 3959644179) (lf 3959644179)) (node (lf 12953559197) (lf 1004417077253636134) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 129755928952906) (lf 6912794663) (lf 6912794663)) (lf 3244363))) (node (node (node (lf 4630585349) (lf 981891930814890000) (lf 4630585349) (lf 4630585349)) (node (lf 12953329821) (lf 8265069172313467502620) (lf 12953329821) (lf 12953329821)) (node (lf 15906463941) (lf 134155385471044) (lf 15906463941) (lf 15906463941)) (lf 8121147447)) (node (node (lf 15944059559941) (lf 878304194132918326) (lf 15944059559941) (lf 15944059559941)) (node (lf 1941693) (lf 8265069182209072152622) (lf 1941693) (lf 1941693)) (node (lf 1089988771729391762) (lf 1098993766926794760) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2105535)) (node (node (lf 204821) (lf 9150287701274697891856) (lf 204821) (lf 204821)) (node (lf 8120639513) (lf 1004393985495842824) (lf 8120639513) (lf 8120639513)) (node (lf 794719) (lf 129753781469226) (lf 794719) (lf 794719)) (lf 3211559)) (node (node (lf 18143888187405) (lf 8043537104443686584344) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705568800) (lf 12819333180) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016041) (lf 16376496236) (lf 16712016041) (lf 16712016041)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 878307490654584856) (lf 4765048839) (lf 4765048839)) (node (lf 56628540203047) (lf 9150368779262130241576) (lf 56628540203047) (lf 56628540203047)) (node (lf 990906280788394124) (lf 1062960569982378058) (lf 990906280788394124) (lf 990906280788394124)) (lf 1693423836756623416)) (node (node (lf 3154255887) (lf 927847081589628992) (lf 3154255887) (lf 3154255887)) (node (lf 3959873587) (lf 8265123229802647207990) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248573974) (lf 1098986070613721100) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8658034785)) (node (node (lf 5838921751) (lf 8264925050528321617936) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120780456) (lf 134155384979464) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 876645) (lf 111063023042616) (lf 876645) (lf 876645)) (lf 3375413)) (node (node (lf 103914386137229) (lf 819738703387082776) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459221259480481796) (lf 15570821224) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8389501029) (lf 7453376426261984362564) (lf 8389501029) (lf 8389501029)) (lf 3342691))) (node (node (node (lf 22541666230281) (lf 981891931620196380) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981531652230) (lf 9150449844055423057960) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131405532684431) (lf 134154512121919) (lf 131405532684431) (lf 131405532684431)) (lf 8389615731)) (node (node (lf 44531361882121) (lf 1008919579315667022) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094058517) (lf 7896134310629814681664) (lf 4094058517) (lf 4094058517)) (node (lf 51133398278219) (lf 120956211920916) (lf 51133398278219) (lf 51133398278219)) (lf 3326211)) (node (node (lf 10330428900450345598984) (lf 8043645186436697161744) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150619963546) (lf 1004410478975811604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 111063828348996) (lf 7047258181) (lf 7047258181)) (lf 3473729)) (node (node (lf 778267) (lf 8265123213309972791320) (lf 778267) (lf 778267)) (node (lf 1712327) (lf 1062947375842844722) (lf 1712327) (lf 1712327)) (node (lf 8657936489) (lf 1098999269316853840) (lf 8657936489) (lf 8657936489)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 136352529055779) (lf 1138821) (lf 1138821)) (node (lf 2214830105) (lf 8264961085922410414108) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 1004413780731969604) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16846315699)) (node (node (lf 2885787659) (lf 837765192095219747) (lf 2885787659) (lf 2885787659)) (node (lf 11745452171) (lf 7600896323561772761134) (lf 11745452171) (lf 11745452171)) (node (lf 5839151123) (lf 115457848393736) (lf 5839151123) (lf 5839151123)) (lf 1056879)) (node (node (lf 12013723795) (lf 8043465042451602014224) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 9150593980134220103758) (lf 4362543159) (lf 4362543159)) (node (lf 6241869853) (lf 127554489745446) (lf 6241869853) (lf 6241869853)) (lf 3522841)) (node (node (lf 10537361547) (lf 7084252369413516525592) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 134155385225254) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 127557308317776) (lf 16577781927) (lf 16577781927)) (lf 3457359))) (node (node (node (lf 9463472261) (lf 702645107102547992) (lf 9463472261) (lf 9463472261)) (node (lf 12953329809) (lf 8265123215508996046876) (lf 12953329809) (lf 12953329809)) (node (lf 15906463885) (lf 990900776048754758) (lf 15906463885) (lf 15906463885)) (lf 16712130803)) (node (node (lf 1206980094170578948) (lf 981891933365026870) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1433647) (lf 981880384600621102) (lf 1433647) (lf 1433647)) (node (lf 6241804309) (lf 91268860657676) (lf 6241804309) (lf 6241804309)) (lf 2023647)) (node (node (lf 702645114753925252) (lf 6862945479326081286160) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279021593) (lf 882780300131205128) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 101167015591986) (lf 1843423) (lf 1843423)) (lf 3522857)) (node (node (lf 51131384569869) (lf 6715398552731947221016) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 13154115652) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742763) (lf 8117414170323392626744) (lf 7315742763) (lf 7315742763)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 100617059377319) (lf 9150404808059149271080) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970472298741900) (lf 1004418179583852624) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 136905775554793)) (node (node (lf 9731956871) (lf 981891934036115520) (lf 9731956871) (lf 9731956871)) (node (lf 92487031319406406267060242) (lf 1116992771468492854) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1843415) (lf 1098993767195230220) (lf 1843415) (lf 1843415)) (lf 8657838145)) (node (node (lf 14429659287) (lf 7084369458605781860368) (lf 14429659287) (lf 14429659287)) (node (lf 1116998273120665752) (lf 1004403881369075724) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1892581) (lf 129754720993336) (lf 1892581) (lf 1892581)) (lf 3424567)) (node (node (lf 8117288054694580748428) (lf 7600923333064909127704) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504854511682) (lf 15839518828) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 1098993770953326660) (lf 1957999) (lf 1957999)) (lf 3178861))) (node (node (node (lf 9740061028098481635332) (lf 837761893560287267) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 8265105207707556298792) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125265038) (lf 1062970465587028060) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8255332411)) (node (node (lf 10035389081661512728584) (lf 1008923977362178134) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 169328817618964) (lf 927847084676726848) (lf 169328817618964) (lf 169328817618964)) (node (lf 104576584825608357357961242) (lf 7305712375291212873748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227913)) (node (node (lf 88520954912905) (lf 7896134284241535614992) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738222026781) (lf 1004417076045676564) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241477) (lf 127556503011396) (lf 15638241477) (lf 15638241477)) (lf 3178821)) (node (node (lf 86441664369572614215221262) (lf 6420223628153316507676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630345) (lf 891813887665029176) (lf 1630345) (lf 1630345)) (node (lf 1657395038999380048) (lf 1099008066215313500) (lf 1657395038999380048) (lf 1657395038999380048)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 878297594512916496) (lf 1204359) (lf 1204359)) (node (lf 2214797329) (lf 837755300919853084) (lf 2214797329) (lf 2214797329)) (node (lf 13893197963) (lf 990899676537126980) (lf 13893197963) (lf 13893197963)) (lf 136355885498596)) (node (node (lf 11476770955) (lf 878307492130979886) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064422538) (lf 9150422825756193669166) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 63228026183699) (lf 16375676936) (lf 63228026183699) (lf 63228026183699)) (lf 1007711)) (node (node (lf 14161436819) (lf 6198808649475800924176) (lf 14161436819) (lf 14161436819)) (node (lf 31339772715033) (lf 9150566962934502342742) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057693) (lf 1098993768940060710) (lf 68725987057693) (lf 68725987057693)) (lf 3490077)) (node (node (lf 14698111123) (lf 8264843990133075312664) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 1004413778987139114) (lf 1564859) (lf 1564859)) (node (lf 8121032807) (lf 127557442535506) (lf 8121032807) (lf 8121032807)) (lf 3375445))) (node (node (node (lf 1155205) (lf 756688304778575896) (lf 1155205) (lf 1155205)) (node (lf 352291) (lf 1116978477817331740) (lf 352291) (lf 352291)) (node (lf 15906611409) (lf 134153706717247) (lf 15906611409) (lf 15906611409)) (lf 16577880279)) (node (node (lf 10537279629) (lf 878307492936286266) (lf 10537279629) (lf 10537279629)) (node (lf 11142328850567594819598) (lf 7084387493895012302902) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1531274456344330260) (lf 107761535320076) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 1827007)) (node (node (lf 85771907383428) (lf 8043537100045640073232) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107875993) (lf 936823495659749384) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843297) (lf 115460666966066) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 85837127663781805736280076) (lf 8043564126041450856472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 13556768842) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 1098993770148020280) (lf 15906726091) (lf 15906726091)) (lf 3473761))) (node (node (node (lf 13355901063) (lf 756690503801831452) (lf 13355901063) (lf 13355901063)) (node (lf 127005875314855) (lf 7896044225443127574568) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028331806791) (lf 1062963874087403600) (lf 61028331806791) (lf 61028331806791)) (lf 17249018101)) (node (node (lf 13892706443) (lf 1116998268757737507) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 9150449853951027707962) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761433) (lf 93468420816916) (lf 1761433) (lf 1761433)) (lf 141303889002688)) (node (node (lf 14429642887) (lf 819734305340571664) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 1062972117002059788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925351) (lf 111063291478076) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 8117414157133615890572) (lf 9150449835259330035736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14430101703) (lf 1999071) (lf 14430101703) (lf 14430101703)) (node (lf 7449731119) (lf 1098992671575900230) (lf 7449731119) (lf 7449731119)) (lf 3457393))) (node (node (node (lf 10268778631) (lf 864783491928686632) (lf 10268778631) (lf 10268778631)) (node (lf 11342766217) (lf 9150566937645734903848) (lf 11342766217) (lf 11342766217)) (node (lf 53331750412305) (lf 134156258107500) (lf 53331750412305) (lf 53331750412305)) (lf 16846250203)) (node (node (lf 936828446616682632) (lf 1117012567442522202) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424633258023) (lf 963875881695756352) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 1098986071150592020) (lf 138003542139083) (lf 138003542139083)) (lf 3244301)) (node (node (lf 12416393365) (lf 927820696397660176) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 1044916484390510612) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 114362497499206) (lf 16443547845) (lf 16443547845)) (lf 3342661)) (node (node (lf 1564833) (lf 7895963154052764991516) (lf 1564833) (lf 1564833)) (node (lf 1908933) (lf 1004418177973239864) (lf 1908933) (lf 1908933)) (lf 7986896979) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 864770297789153296) (lf 1597587) (lf 1597587)) (node (lf 6509830161) (lf 8265006121918684200988) (lf 6509830161) (lf 6509830161)) (node (lf 14832771275) (lf 1062957277017636932) (lf 14832771275) (lf 14832771275)) (lf 16645005540)) (node (node (lf 13624500363) (lf 1008901980485607470) (lf 13624500363) (lf 13624500363)) (node (lf 12684976269) (lf 8043645202929371578414) (lf 12684976269) (lf 12684976269)) (node (lf 133605092909203) (lf 1098989368880218120) (lf 133605092909203) (lf 133605092909203)) (lf 2105595)) (node (node (lf 1946329107) (lf 7084252365015470014480) (lf 1946329107) (lf 1946329107)) (node (lf 4362543129) (lf 1008926171620704346) (lf 4362543129) (lf 4362543129)) (node (lf 14832853149) (lf 114360618450986) (lf 14832853149) (lf 14832853149)) (lf 3440927)) (node (node (lf 8043618171440365453450) (lf 6715371531134182948888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 12819251250) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8121032745) (lf 129757136912476) (lf 8121032745) (lf 8121032745)) (lf 3408215))) (node (node (node (lf 1105927) (lf 837753097467224088) (lf 1105927) (lf 1105927)) (node (lf 15302197380) (lf 7600842277067709333544) (lf 15302197380) (lf 15302197380)) (node (lf 14832672909) (lf 945866978798223434) (lf 14832672909) (lf 14832672909)) (lf 16577650871)) (node (node (lf 1286285) (lf 1008913531397734458) (lf 1286285) (lf 1286285)) (node (lf 1071961176664260774) (lf 9150449851752004452406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426781003847) (lf 127552744914956) (lf 65426781003847) (lf 65426781003847)) (lf 1056893)) (node (node (lf 1677910023) (lf 6715398548333900709904) (lf 1677910023) (lf 1677910023)) (node (lf 136902151184553) (lf 1004423672310235144) (lf 136902151184553) (lf 136902151184553)) (node (lf 106390194929471084095471648) (lf 16376021042) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3457327)) (node (node (lf 103914386186389) (lf 6863008534118911098904) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 14094426194) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 1098992670904811580) (lf 15772246187) (lf 15772246187)) (lf 3162467))) (node (node (node (lf 13745036271623) (lf 864776894657355804) (lf 13745036271623) (lf 13745036271623)) (node (lf 819750800968704134) (lf 7600923341861002149928) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 100949364644900102929465358) (lf 990907373118521426) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17249018041)) (node (node (lf 7600842263877932630150) (lf 105561438314560) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133053390676114) (lf 9150566947541339553850) (lf 133053390676114) (lf 133053390676114)) (node (lf 16711950489) (lf 107762072190996) (lf 16711950489) (lf 16711950489)) (lf 3219847)) (node (node (lf 31337759285257) (lf 9150422809263519252496) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 12819005460) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 127555966140476) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 778273) (lf 8265069170114444247064) (lf 778273) (lf 778273)) (node (lf 14430036103) (lf 936846585403932722) (lf 14430036103) (lf 14430036103)) (node (lf 16040911023) (lf 1098992671844335690) (lf 16040911023) (lf 16040911023)) (lf 3252619))) (node (node (node (lf 10268778629) (lf 1116985074618007587) (lf 10268778629) (lf 10268778629)) (node (lf 15637881001) (lf 1116985074887098408) (lf 15637881001) (lf 15637881001)) (node (lf 15101206735) (lf 1098959682065825800) (lf 15101206735) (lf 15101206735)) (lf 70926889492573)) (node (node (lf 5570207763) (lf 136352529088632) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 9150593972437638709312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1098993767732101140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440913)) (node (node (lf 1269787) (lf 981863891926204432) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 12819152934) (lf 8389107741) (lf 8389107741)) (node (lf 7986815079) (lf 16376184902) (lf 7986815079) (lf 7986815079)) (lf 3293511)) (node (node (lf 1826971) (lf 756690507627036700) (lf 1826971) (lf 1826971)) (node (lf 1712265) (lf 882810542942093372) (lf 1712265) (lf 1712265)) (lf 7718199347) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 1826959) (lf 8264925057125391384604) (lf 1826959) (lf 1826959)) (node (lf 50033081278475) (lf 891820484734795844) (lf 50033081278475) (lf 50033081278475)) (lf 16577880275)) (node (node (lf 11342651529) (lf 819750793317302307) (lf 11342651529) (lf 11342651529)) (node (lf 10994736874783047434250) (lf 9150404811357684154414) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101206673) (lf 107761266884616) (lf 15101206673) (lf 15101206673)) (lf 14020102025498287898684)) (node (node (lf 10403094675) (lf 7084234350616960499728) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 9150548944137946316878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 107763280150566) (lf 68725987057755) (lf 68725987057755)) (lf 3408153)) (node (node (lf 6107127827) (lf 6420169582758764707864) (lf 6107127827) (lf 6107127827)) (node (lf 105565801365660) (lf 1004418176765280294) (lf 105565801365660) (lf 105565801365660)) (node (lf 15638257831) (lf 16376217674) (lf 15638257831) (lf 15638257831)) (lf 3293515))) (node (node (node (lf 1409392645) (lf 1008913528579162128) (lf 1409392645) (lf 1409392645)) (node (lf 15100813469) (lf 9150512887853136592924) (lf 15100813469) (lf 15100813469)) (node (lf 13624713357) (lf 936857580520210502) (lf 13624713357) (lf 13624713357)) (lf 7986896983)) (node (node (lf 9887580933094851559428) (lf 878307492667850806) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1941645) (lf 8265105211006091182126) (lf 1941645) (lf 1941645)) (node (lf 1089990970752647314) (lf 1098999264485015560) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2056439)) (node (node (lf 237589) (lf 702640715028725776) (lf 237589) (lf 237589)) (node (lf 35737953443865) (lf 12818907144) (lf 35737953443865) (lf 35737953443865)) (node (lf 778331) (lf 16375955498) (lf 778331) (lf 778331)) (lf 3227943)) (node (node (lf 33537050976269) (lf 8264898033328603856920) (lf 33537050976269) (lf 33537050976269)) (node (lf 869299194305118368) (lf 14966816828) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1117020816129425576) (lf 8117414167024857743410) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440987))) (node (node (node (lf 9597689991) (lf 927848735823216664) (lf 9597689991) (lf 9597689991)) (node (lf 88858040197222780681601030) (lf 783718702461075496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963874826322060) (lf 1062972121162809418) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1693419988264484920)) (node (node (lf 5301739535) (lf 927848738507571264) (lf 5301739535) (lf 5301739535)) (node (lf 3959840787) (lf 981884782647132214) (lf 3959840787) (lf 3959840787)) (node (lf 14430134471) (lf 1098987170125365260) (lf 14430134471) (lf 14430134471)) (lf 8658034753)) (node (node (lf 10268893331) (lf 9150368766067990708240) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780440) (lf 12818939916) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 876647) (lf 114361557975096) (lf 876647) (lf 876647)) (lf 3391797)) (node (node (lf 121506572181645) (lf 7084387477402337886232) (lf 121506572181645) (lf 121506572181645)) (node (lf 1876165) (lf 15570108511) (lf 1876165) (lf 1876165)) (node (lf 1639378441399517284) (lf 1098987173883461700) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178857))) (node (node (node (lf 79790579942186610048679940) (lf 1008913529384468508) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 864783495753891880) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297862) (lf 134154513014866) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8389615707)) (node (node (lf 10035172900632860393480) (lf 1117005970372755534) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4094107669) (lf 8043708263219759530048) (lf 4094107669) (lf 4094107669)) (node (lf 67626072694859) (lf 127553281785876) (lf 67626072694859) (lf 67626072694859)) (lf 3350935)) (node (node (lf 10330428900450345582600) (lf 8265006115321614434320) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9224227823600260169882) (lf 891794096455729172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 114362363281476) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 188431) (lf 981868289972715544) (lf 188431) (lf 188431)) (node (lf 15638077639) (lf 882810542673657912) (lf 15638077639) (lf 15638077639)) (node (lf 7315726417) (lf 1098999269451071570) (lf 7315726417) (lf 7315726417)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 878285499884830736) (lf 1204357) (lf 1204357)) (node (lf 2214830097) (lf 7084387479601361141788) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 936856481008582724) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16309182643)) (node (node (lf 5033271307) (lf 837765192699297838) (lf 5033271307) (lf 5033271307)) (node (lf 15772016811) (lf 7896044228741662457902) (lf 15772016811) (lf 15772016811)) (node (lf 7718264915) (lf 120955406614536) (lf 7718264915) (lf 7718264915)) (lf 1056863)) (node (node (lf 14161207443) (lf 8264825971336519286800) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 1008919574550937678) (lf 3825655849) (lf 3825655849)) (node (lf 68725718605853) (lf 129753513033766) (lf 68725718605853) (lf 68725718605853)) (lf 3375389)) (node (node (lf 12550643867) (lf 7600761203478323494936) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 12819185706) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 129756331606096) (lf 15503777959) (lf 15503777959)) (lf 3490127))) (node (node (node (lf 10000343173) (lf 702645109250031640) (lf 10000343173) (lf 10000343173)) (node (lf 15100813457) (lf 981870488995971100) (lf 15100813457) (lf 15100813457)) (node (lf 14832771269) (lf 1004423676470984774) (lf 14832771269) (lf 14832771269)) (lf 16712130791)) (node (node (lf 1206980094371930116) (lf 1008913531129298998) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 61026049810471) (lf 9150593962542034059310) (lf 61026049810471) (lf 61026049810471)) (node (lf 5570600981) (lf 97865930522636) (lf 5570600981) (lf 5570600981)) (lf 2023615)) (node (node (lf 702645114753925252) (lf 7084306408210998558736) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115288719529) (lf 1004410478170505224) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 103366038880306) (lf 1827035) (lf 1827035)) (lf 3162411)) (node (node (lf 85835946946058649289785356) (lf 6862972505321892069400) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231119008) (lf 14966882372) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255266891) (lf 1098981675519934520) (lf 8255266891) (lf 8255266891)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 1116999920173121560) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 819747499480105000) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 990906273606893648) (lf 1695823) (lf 1695823)) (lf 16712130805)) (node (node (lf 11745239183) (lf 1008911876090232867) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 7600923351756606799930) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711950551) (lf 1099005861823315980) (lf 16711950551) (lf 16711950551)) (lf 17249018081)) (node (node (lf 12282159251) (lf 7896026197850478526480) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 846753702135431180) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 16376070200) (lf 1925349) (lf 1925349)) (lf 3506487)) (node (node (lf 8117414157133615939732) (lf 7896071238244798824472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027664488512300269574) (lf 1998911) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 909415) (lf 1098999268511547460) (lf 909415) (lf 909415)) (lf 3244397))) (node (node (node (lf 9740061028098951421958) (lf 837761894164414504) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 57728185999369) (lf 9150548923247225389096) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 1062972122370768988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8255135803)) (node (node (lf 10035389081661512712200) (lf 1117010368419266646) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 169328817668116) (lf 8043744292016778559552) (lf 169328817668116) (lf 169328817668116)) (node (lf 104576584825608357357895706) (lf 1098976175545794580) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293449)) (node (node (lf 10805780629) (lf 8043708236831480463376) (lf 10805780629) (lf 10805780629)) (node (lf 68723839311931) (lf 945837291984273428) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908965) (lf 129755526299716) (lf 1908965) (lf 1908965)) (lf 3195205)) (node (node (lf 1319067) (lf 6715371533333206204444) (lf 1319067) (lf 1319067)) (node (lf 1712325) (lf 1004411580903374904) (lf 1712325) (lf 1712325)) (node (lf 1657395038999347280) (lf 1099008067020619880) (lf 1657395038999347280) (lf 1657395038999347280)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 878301992559493136) (lf 1597575) (lf 1597575)) (node (lf 4362346521) (lf 7600923335263932383260) (lf 4362346521) (lf 4362346521)) (node (lf 14698504331) (lf 1004423676336767044) (lf 14698504331) (lf 14698504331)) (lf 16645005554)) (node (node (lf 11476787339) (lf 927848737299611694) (lf 11476787339) (lf 11476787339)) (node (lf 1548459) (lf 837765196524503086) (lf 1548459) (lf 1548459)) (node (lf 102158438020456222074355730) (lf 1098981672298709000) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 974959)) (node (node (lf 7748434236364146507923) (lf 6420169578360718196752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 9150593984532266614870) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369885) (lf 101166478721066) (lf 8389369885) (lf 8389369885)) (lf 3522845)) (node (node (lf 12550627467) (lf 9150287705672744402968) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 1004418177033715754) (lf 1564855) (lf 1564855)) (node (lf 7047274537) (lf 129756465823826) (lf 7047274537) (lf 7047274537)) (lf 3391829))) (node (node (node (lf 1220741) (lf 819738698689306648) (lf 1220741) (lf 1220741)) (node (lf 417827) (lf 6715398561528040243240) (lf 417827) (lf 417827)) (node (lf 14832771213) (lf 134155385487430) (lf 14832771213) (lf 14832771213)) (lf 16577880247)) (node (node (lf 1187981) (lf 927848738104918074) (lf 1187981) (lf 1187981)) (node (lf 96218744414351) (lf 8264979114614571089974) (lf 96218744414351) (lf 96218744414351)) (node (lf 186923151409172) (lf 108861046964236) (lf 186923151409172) (lf 186923151409172)) (lf 9445859000902036996286)) (node (node (lf 85772108734596) (lf 8264898028930557345808) (lf 85772108734596) (lf 85772108734596)) (node (lf 136901614297257) (lf 1004417075240370184) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695248) (lf 120958225186866) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3359023)) (node (node (lf 85837127663780156267462668) (lf 8264925054926368129048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 14966931530) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 1098999267706241080) (lf 16040943819) (lf 16040943819)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 783712100156727324) (lf 13356032135) (lf 13356032135)) (node (lf 127004935774343) (lf 8264979106917989695528) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028197556295) (lf 1062963868517261392) (lf 61028197556295) (lf 61028197556295)) (lf 16712114409)) (node (node (lf 11745222791) (lf 1116998268757762112) (lf 11745222791) (lf 11745222791)) (node (lf 102266796662930) (lf 864793391358541882) (lf 102266796662930) (lf 102266796662930)) (node (lf 16711868569) (lf 97866467393556) (lf 16711868569) (lf 16711868569)) (lf 3162371)) (node (node (lf 14429905047) (lf 7084387473004291375120) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 134155385012236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 114361826410556) (lf 1990887) (lf 1990887)) (lf 3440955)) (node (node (lf 270363) (lf 864774699660869656) (lf 270363) (lf 270363)) (node (lf 15503843527) (lf 846774592856358962) (lf 15503843527) (lf 15503843527)) (node (lf 16040943823) (lf 1098993771087544390) (lf 16040943823) (lf 16040943823)) (lf 3482023))) (node (node (node (lf 11342520455) (lf 878307491728326696) (lf 11342520455) (lf 11342520455)) (node (lf 15637749927) (lf 981877086065737768) (lf 15637749927) (lf 15637749927)) (node (lf 5436465169) (lf 76974940848136) (lf 5436465169) (lf 5436465169)) (lf 16846250171)) (node (node (lf 936836693155233932) (lf 119859854671962) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 65424633258007) (lf 8265123235300205346880) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733373595) (lf 1098987170662236180) (lf 121510733373595) (lf 121510733373595)) (lf 3293453)) (node (node (lf 12416458905) (lf 8265105194513416765456) (lf 12416458905) (lf 12416458905)) (node (lf 4362575901) (lf 1062930883168428052) (lf 4362575901) (lf 4362575901)) (node (lf 2007269) (lf 115462009143366) (lf 2007269) (lf 2007269)) (lf 3162439)) (node (node (lf 1826977) (lf 8043537106642709839900) (lf 1826977) (lf 1826977)) (node (lf 1613961) (lf 1004423675531460664) (lf 1613961) (lf 1613961)) (lf 7986896947) (lf 3441021)))) (node (node (node (node (lf 873778601320824964) (lf 878307490117713936) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 6510092321) (lf 9150449837458353291292) (lf 6510092321) (lf 6510092321)) (node (lf 15906513099) (lf 1062957271447494724) (lf 15906513099) (lf 15906513099)) (lf 2023543)) (node (node (lf 7453250302387237781643) (lf 1008913530592428078) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906349227) (lf 8265006131814288850990) (lf 15906349227) (lf 15906349227)) (node (lf 133605361344659) (lf 8117504215927661133832) (lf 133605361344659) (lf 133605361344659)) (lf 2105591)) (node (node (lf 1946361877) (lf 7600761199080276983824) (lf 1946361877) (lf 1946361877)) (node (lf 8120705081) (lf 1117015861212676192) (lf 8120705081) (lf 8120705081)) (node (lf 15101304989) (lf 115460130095146) (lf 15101304989) (lf 15101304989)) (lf 3490079)) (node (node (lf 1286173) (lf 6862945483724127797272) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 14966734898) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196222757368004648) (lf 16376365148) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424599))) (node (node (node (lf 1543577607) (lf 837753098071392280) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 7895990182247599030312) (lf 1368103) (lf 1368103)) (node (lf 15906414733) (lf 1004418179181199434) (lf 15906414733) (lf 15906414733)) (lf 2039929)) (node (node (lf 1171471) (lf 1116999922454822970) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 864791192335286326) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672326) (lf 129751768203276) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8658067553)) (node (node (lf 3691192343) (lf 6862972500923845558288) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184537) (lf 1044909887320743944) (lf 136902151184537) (lf 136902151184537)) (node (lf 12987084341976450596896) (lf 103366441533496) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3506479)) (node (node (lf 121506572230805) (lf 7084369463003828371480) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 14966997074) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 1098993770416455740) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195235))) (node (node (node (lf 22541129293831) (lf 878307490923020316) (lf 22541129293831) (lf 22541129293831)) (node (lf 1035927981531660455) (lf 7896071247040891846696) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 100949364644900102929432590) (lf 1004423677276291154) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16712016057)) (node (node (lf 9346855575561) (lf 107215269625920) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376620322962) (lf 9150593969139103825978) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 2039961) (lf 108861583835156) (lf 2039961) (lf 2039961)) (lf 3227907)) (node (node (lf 10330320810210796666888) (lf 837748703850086416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7010609527555859234970) (lf 14966489108) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 129754989428796) (lf 1990851) (lf 1990851)) (lf 3375425)) (node (node (lf 221207) (lf 927825094444171288) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 990889780932476978) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 1098999268914200650) (lf 16040714415) (lf 16040714415)) (lf 3375481))) (node (node (node (lf 11342520453) (lf 1116985074618228776) (lf 11342520453) (lf 11342520453)) (node (lf 15637749897) (lf 6863008546213539004462) (lf 15637749897) (lf 15637749897)) (node (lf 14027448465) (lf 91268592222216) (lf 14027448465) (lf 14027448465)) (lf 68726792364093)) (node (node (lf 3422740499) (lf 5756068777307456864272) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669491) (lf 1008911877969543232) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 1098999265290321940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457297)) (node (node (lf 1946378259) (lf 9150593946049359642640) (lf 1946378259) (lf 1946378259)) (node (lf 12953559227) (lf 1004403883113906214) (lf 12953559227) (lf 12953559227)) (node (lf 7047274567) (lf 114362765934666) (lf 7047274567) (lf 7047274567)) (lf 3342663)) (node (node (lf 1237135) (lf 6715398554930970476572) (lf 1237135) (lf 1237135)) (node (lf 1908873) (lf 891816086688284732) (lf 1908873) (lf 1908873)) (lf 16577896691) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p26295 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ade13a8eb6875f08c41d74eb387823aca73ec21d1cf9395e3668e569d0f16c47434e81845a3a02254c60f095139561c68e54857b0e6415e446f8a6611ba27cc52f09f110661df841888d314cc23444678a66119a236c53308d90c0e1cb8302860f0e5c1834309872e0c22250c3c109410d9e1ca836686c30e541b0435f872a0d7a251c3c10945132e29884ca86030e5c1804305872e0c12703c3951c0d0f7e1de83de894f0f0425343a987260ea21d5c39307550e9e1c983a68a0314bc28044fd8a5e13f227dc52f09f513fe29784fe8a8714b42a14ee5877a3b9276fc3391dbd3aa61e08ea89e0315dc7394e43872e390a77fc1611dfb1ecc384c7e50e113bee24280f48e371c6c0f64ef98ad6169c77bc5570c291e863dc87a08e9b1f943a64ef585160d7a779c06519053bc60c781ca9ddf097412f800b1ddb153411e4eeb844a0eb2774c22b07593b9e0278ee304c13b9602b858f07bd3b8e06b80d3003d3b862ac801704c13b7e1cb863302960c1276ec5250d9a14ea76dcce51ab6069c65d44a58782129276cc5131d753b5e00582629dab06040d94ed38d8a14a4766848b0f461e943ff87f50f5e1e7429d81d909853b4636285131d8a3b3e10987bb03661c5e3b587169d77087c75d4ecd831219bc24584ec8a7f149429f4ecb872e052c1804ec98426144c29286c50a761904763c7b30fc71f943f14ec58a4a084c289853a9d87161c2d34d1599fe373c2578de6894b183c2524d13831a02c40e54cd399a634542578d129d832dec63484af18493afe6798dbf095e36e275ecd7119d612bc6cc44a5822a129275dc5250d9a14ec72c83a289d7060c24584ea86c70e541b14eb983de07e40bd4eb78062012c0444eb583ee080c0bd4eb38216129a758c011002e0222757c01501113ab6298852d09c13aae02582629d5314bc29884a08b1b16342c586b69d4f08840bd4ea58782042c2524ea387821292717c57f0086167c03687cb0ddf1eb43774dc99afa361c2288d909997331c66484511995371e6e38dc908a2372a39bc58704bd1b9e71787368b07031415a42f58b0617dc17a854b04961b9c3e24365872a0d92750c18f03a13a7e35d86829d3b088c05980f685830e641604e9b872608941d34e919d223a5274cc5650b3d3a5e15e85dd8bba17642b04e95846a023414443af8da60eba749c273060a0992748c72f0de53a3e64180e519613a3601b812c9d171af43414d079a0e09b46b64e21876e16c47108e869d130e54300860506c13a1e11a809305111dce3d687729c1315e401d823c8e6715dc30a47278b1e382237fc127036518a61c986d304620eaa0a1c479043a1b2429285d3072203141a787af0f6a1ffc3eb87190e6e1ff437f87d51d060ad407580ed0bda17bc14185810082023401085ad0ac60a2439a87330f5a1f7437087c10e4e00242a5824b028618a40f6869b02fa198c1b24e858da608c41d64e838ba60e4406282b29d03033c07b4e7f8d820e8273ec5250d9211e429e4e7b845a0eb273cc3b30ace0f1273bc08d1c9139d61de85330a620f7a3a1c093050d03e63f6874281eb03e40f980f49ce700dc11e44a9822a12a217ec38f05f939c601283c500d239be375876e9caf0e2c72b4e6d804a0f12735c3bd00a2036c1ef42d3803e382c16983049cd31ffc39b41b18a4a14f40d88e678f621c463fa87109ccb0e4c3688333075d398e1c983ae9cc308b407c4e5f8ba617ba72ec5d304820ad2235c53301b611aa72dc525043e395c29e8e598ece1ede3dc87b69caf087c1d24e558cde06241ab4e538a5e0e5433c86b69ca3183c08a82da9c9f033c722c22d01e107562ff85610c5e18620e9c1d303de07523f7c54b1c8a171a375c7ef0dd539360b08e4b8f361ffc3824e49804203940544e478db21db2722c7cd0fda1ef23b8c3c50b8e1dc43e7c7dd0f9d390e31e815706091e063c087ed0ed93906306867905b9194e3c087ed0de5193632686530d6d38fe0d480ae9c7b050431181650c9238ee38587b90fd104de0f981f105821aac1834131826e003c0984e3980a6098a71bc5ab0b8d38d62b085e10c021ada719c107020a0822235c5df08d50afe1cc82be9c4b14cc2ef846e800b00140018e248e5714cc23546e78dce1caa3bec7ad0ef938c634d85ef0ffa38be3ff87d08eef1fb43c046d98db21dda716c7770fda1f1a397c7ed0e5d38ae3bc87829c4716b47114e29829a0822713c00500021f262bf83d08dbb1b743e447798dba1de2712c5ab0819388e3e685c69c43103470fc6e30e6938762e387810fda1f3270dc6bd0bdd1c963f787248f0f32cc1528cbe85770e6415d46e38dc61e1a70cc7250fde1cc270bc6c30c891c8e3f687229c2b1f743994e13821604d2708c0ef1c1f1ed4706c7d70dfd05560a88155003d382e0a9814f003d051e0a48147003d0eb61c983ac9c13015c1314e07870208941d64e058ea61ffc3f843a387160e8a30ec10905b5185e30e85510c2d380e701831f061a0c6c5264e039c062af41878a649c070c4c1918a489c0338047018325062626fa701ce01157a0c444ea4e01863e0c3418e89c29bff042430282da9bfb07c40fc81d09b6736f46d982e11b5137ee0f981fb03a136d62558db48d4b1a9434e818f06c537e6084801f0abe0b726fbcd5f1beb179c6ae4df3806604d26f8c21f0741) (q (ReplayFast.packedGroup 6 0x400620890008e0f049c67f41af8e0e06ba802c1450c563a5a801c6d30a85400634e86a11fff13fc0fd872a9ffb049c67d4add8cd2199c56e4f2181da3c840d94ffb865e398c34f86a11fd13fe61bf8e849fef1fec0da4ff58e2a1d627b8c1810cd23dc40da47198e121c627f9c17502613fc62b283c49fdf1fec3414f058a2a3c127f6c1fb09fd3fae36e87be9fcf093415e82bb0d563f9a7d7c45f08ba15fc7d7840e9fd309341608fe783fe0c1a7f2c18506ad3e861bf8fa09e4b036c7924fe381521be43ba4fe18eea0f127c0c28900821b8439a411d823a3e027efc7850dbd3f762cf8fdb8dba1dba149c67705260d9277ac02f1dea007a7ecc17509c13f5e1ea84669fab3bd40444fd39e2e3c0a7e8c3d908d13f3e0c8851b03a13cee10f8f3a9f9b1e7c3d94fcb8f4a1ec27e4c3a3036a1c543b34fc7818e03aa749c5d1018e3a4a7e2c56f04fa39ca7d0cfa505160eb40f781f31f413f0e13a82ba9f3f06047cf4fc18ba6397437385ec9f7f062c0c6801e9f3f0dd47cf4fbd832207427ddc23f060d1f463e885ec9f733e8c73e4fb78c6a1ada304c6090d6d3ed62ea82b29f671a841604fb18ece1edc29f4faf8dc61c7a7d6c5ff0c313eae1bd86c107453ea628a8fa78d7e14f27d2c28b0d3a1a841b281fb1ee93e8e3da87d51c1a1ebc73480c50ba6397c2c1826d01d93e867ba86a906c93e7e33483589c5314c47144f9d8d820e8c3428f9b8fba1d827ccc12b0252007a7cbc6d31f093b4e28f82270da63b4a7adc1911eb53cd679a85ec9f2b17042254f5788f63d5a7c9c53f1dfa059278cc6c91e3239f27c8c40308b93e3e707853e9f1b07fc0bd4f8b9c160c1a7c4c0c908bd3e1e33c85009f0b08ac19d8e629f0704840b04f8182fe06ca7bfc62b1efb05142624081810208a40784f7b88f23cea7bcc14b06093ce62e88f389eef0e8c7a480ea85ab19cc0c982d506cd3dd614582be8e371c4438d4f738832111a7b8c6850ff71c5c3fd4f6f836a3c840754f6d82960c1a7b5c04b04c13da678c853c9ecf161c1304f6582820592787c2271e1d3d8e2e8845c9ec3060c2878f5f8cce13ba7aec75d0ff13d6e20884fe9e83084c7a04f4d816a088c7a64f59882a027a7abc41108d53d56113851f1da53d4e1ea84688d1b04840d945f182be1c343d545eb8be21a342f54f51842614f27a7c6cb07453d3606880f69e97121407b4f498e021d9a7a3c0cf057d3d1636683a29e8700c411e4f419cfa3cfe73381b49e7b1edc39f4f3b8d9a0e8c72c853c9e73031c22e47db8ed21f6a79bc0311e111c1e38887069e6b3c9c29f4f3386160592798c70b0ecd3cbe0c186671e5b122c2764f2b8ba217ba794c53d1e4f1edc3ec4f258bbe0afa791c5d505691c0e07687030bdd3c8670687129e3f0dfc16e4f1d8cce13b278dc7dd0ff93c663428f178fba1ec278ace7d1e27383c0764f11890a3a021d7c393075d3c3e28f85429e1b1dcc38f4f0b806e3c262b7823c9e0f1f043d74ef5808e01241044ed38906150a766c5690b4d384623c8e111cf93a5e0f687c49d2703ac2f687038e061f6a73fc013011139c62b48ec29cdb031c0764e618d7e14547814e5b890a398271fc75b0f75388608a860f05b937c66498567190d202600580150269201e05080f482870e540a148059d260982169c39705a51dc61d987709007188c76942f584660bd23ffc3991d2d06c610981b08feb0ecc73844eb8a4e13aa29dc6c50a751fce0138e3e8fdb0e2c72d47e5872a3bd23ebc5271d991f260498e208b070e442c147b9871639fa3d6c3b31cd91d0e2d88742826f07d409b47a9876a1f221d2c38b07490ace1c882b2851308d41444287846a0a1a29ec5250a790f361da83cc87a70ed41e9424b8466092a124c2330491091e1198246856b0e4415a440d876e103217dc38f05f50d561c6835485630e4415842cd846e0b323b5c38b1be10e861c583a0873f0e2c1cf439d87160e721e2c3b307890f3e1da83ce87a30ed41e844978772125a277c52709dd1176295845c89d3149c274471d8ed61c723b4c76b0ed11d6e3b5875a8ea31dac3a847418ed61d02396c76b0e591c363b5870c8e071dac38141ed8f7207b238ac7b90e291e3e3dc878e8ebb1ee43d447018f721c02385c7b90e1500263ae80088df31d7437c46f18eba1bc2370c7ad0dc11bde3d686f68fab1f5c3ea478d8fae1e3239ec7d70e791e663f287988e931f943a4479f8fca1e7a3eec7f50fe51e963fa87a48f2f1fd43cb47558fea1d523a3c7f50e8d1f063ff87c08dcb1ffc37247a38ffe1e8a3cdc7ff0f351e2e3ff878a8ea71ffc3a9474b8ffe1d2a3c2c7dd0f091bd63ee86f48f7b1fb43de46d78fda1b5a3c8c7ed0f211a6e402869a9003202434d47fd90021a6a3e2c8070d351f0e401869a8f831ff434d454b8f82152a3dfc7bf0a951ef63de854a8e431f142a5471f8f86152a0f6c71f03d91c7639081ec8e331c740f646e58e3207b2004c6e500111b8637080088dbf1b7c00446db8db6002236bc6d700113c1610985250a7a1ec43fa87f30cd21a0a1adc38d06b50d5e1c6835686b30e341ac44ed8a4e13b225fc529097d130e29484c2898314a426044c58a52131222dc52b08b5117e295845e88170edc205440f876e103a204c3b708113c0e292853a8a6f149429b45398a4a14e276ec21f1db9) (ReplayFast.packedGroup 6 0x25b2880c0450b0a0f4287fc5310a5e128c75480150aae39d236fc6df0f0a42324b6c5310a5e14cc4b6848b12dd43f67638648a1f7042401b8132a1f3072409850f78282086435f90f59dfe3c0a71ec32d1c7943ce2d584e508111dc62b38770a1db43b4878c1c921df14b42978520a1db16f405082aa8b7b14bc299809d813a16f420c50eb821243a630282dca1cf11cc4f249db8a5e14cc24589daa18714c429790c2a1cb00e409950e3821204ca870c6050c35437e0fb81fd039a0a8c0e74fb581923ed286ec4df0c2d436e29685310a66276423989e2a1b3434c29e40a780d2029c86bc6f50dd9435636484791cfa434e79385eea1a31bd436f4f9b9f361a0a867c2671e0143362b98e72a19718fc30b50c98a6214bc8624e8d82123a32863c6031d51431608584a2a1870f0425450c18ae63d0a343c6bf0d0d42fe33c819b06c942f6115833f1cc542ee29285110a7642e67638644a16f0cd41834249808a092284dc0e5015d02a604780a8a12f0644280508d811e3f22822c57f00860f427e4c5ab08190d2e2bf834a9c5716048124e278afe167a70ec63d208931ce04785ab1c3a1032633c291032e0d7a62ac395072607241c34c438d8e0e845d9cbb30c8930c67d586e50ebd308e2b586030cae186260ec2111f9130662b8861a8b8f16b42e34be18cb618625ecc65b0c2d2ece3b487ea97631b1c1d24b7d82ba26725bcd08d16822e6c5be8b79095e319a5cdc395072e422a5bec2c317b12d061ca839720291cde04784e5081d0d2e021845107a10976047840c800b2df412e834b17360d2c5f08005004a2c9a002cbe10e6e2df484b8c23000a109c2108400800b2df484b8bb317622d041a58005177210cc5d5400588a200147158e2697c309745be4b4186962d045be825d17372c9c0108b469683000c39b8b7d212e2d042198427087e31546218c7318621144713877b0f0a10342d8829917352d065be825d17c200941538b4097c32df412e8737212e307421c840086970d2c5f08c19175610fc5e54c1986961cdc60c8bc497c30d2c39b8be1178a2f2c60ccbab17cf179c1f78bb897c32f8414d8b8e97c32f841a58bab08622df412e826717ce2d1c593909d00d61bb437a90a497cf2df412e9097164e010c5d847359c56103237bc7350dee42225f0cb7d07320e5c777434b96fa09745938b7d072e0e6460c8c2316fa0f0c39b8be10f5a425c5d88be716fa0f0c39b8be10f5a1dd437890ad02b20d2a611c737178930661338eee86972df41e1873717c21eb43b786dd072e0e641a5909b1ddd0d2e1cb839320f62e84139863f06951cde5be8397073209dc39b4c038c063a8a5fec77d0e3d2fe613780250eea1dbc37886dd00da0c6474c4be78afe00941cb83930eea1dbc37886dd215a3a640ac863f1c012f865f08397073209cc7774be197ce30642b38c7317f2308c5f082e1054a300a5f3c3970732158c2b28c1d1dde09cc5f382a517fa0b845ec425d84ea097285ac1030dad42ce0a0903f216338ec0b050af89e21282856c04300d942060ac9080a157180c75250a98016005409950a7808605740364c23872a0e5c1cc82d905ae155c00a826497b30e541cb8c2321162f62852c08d0151428e2de809d052942867f5859ea13f09cc739509d81ca2ee284dc27317f142663bc86daa12f0e5c1cc90958b1e015c13243cd8afe0f32849c0930b62103a848c08f0159423e3018612a11b0e541cb81150c1e0b7a3a0c7411001422e30282d8a113023405650878ab6186a842c5ad1d29420e0e38df2a10318fc1a3507f8afe41f602183d2a0f715fc74c5079821604ca759c6031d6541de01890758aee08f2839c551001e08f212ec3970732012c12e50718ba617b2837c38d0cd21f0280dc1f303f6406a7bbc6cb04363dda306c49d099518263068608a0db19a4342506b88f611aa834c485088d419e28386670d7e084c7d4837d2021117610e80c708ba14fa832c22b074d418e2c98400a0c3066c33c84fca0271afc80940cd8196033400f4f499e920e9282fc18120bb19a41ab50038462400a82dc6bf0a0e14f282cc3850759415e10e84751f8d415619e904aa0a714540da50518282188c261504f8e9a1d5a826cf170d0d412e3688e629ee30dd47b850498f661ed43f187d50c921a5c2f44f3f9e7e3c0a795c59d1e55411e2e887c0a08b055c26550438cce3da2820c21902c940fe31186448317062c0e5410f8226043c1044f938d8a08647c9503d8cce142c745503b842e0de4360831d074140e61ca818f041140de0c783649d77144475d497392e611e423b8b0c92e725fc2398972a06b177c06d846c9eb303547ac5009828a40227eecfdd07893d1610f8f44a0670c344a950318c0a18623e8c7c10fa13ee635e821d08f214447dc502f841e11e436485131f7140b6063820f08ea3ea4707ce0f01d53a4e364821d1d2540ae0a2862b03da1d3c17e502981ae096416050278ae21852812c041049540362ef900ca0473c945755021823e08340d9501f8cce1a1280ec70b0e9d3fd67fa81b29c831a9c7208304829f053c180445d88ba1e363c687b49d4302f41c18ea0a03702f40e55019858a395280bc5110432404a80ac10905ad404e78190119e2e1a0a7b4c6bf1ed1403e1e083bf09f5403606d82c0a017079c07650098c560bf2803c0150259))) (q (ReplayFast.packedGroup 6 0x9cc25190731d511a8e2a8823c8953046410185310d5a14bc7608b8d078212a475486a3060a155c59847cb92da03cc4ed90c718262e1c2b2802b17b22dfc5fa811916723ad43e5496d81e6276c25784ad1702309460b8b7f17b20f2c2c9896d0ac6100421a8c20964b15dc5f0496d965e008c08c8eb517d61f2e756826f02ba18fc71740f387ee276c592896d07de03cc2f38b8481e714b4298811916f63ad4270863f07de25b486380f30786279c70482670b3e1f2c3778b45095a2cf421e8b370086008c856806b02ba3a3c5f94b3d97ee2d0c59e4b45a2222fd45a1c023214d2c962c98b428d471a8c29685310d5a2c925a1c1190d4614b429886ad171a2dec592ceb516c903ce08c820703ee07f4299856312da2d1463a843f0876109421881cd16ae31c462480f3164a316a4b6c20703ee431c5a88b53087a108c21d842f16aa2d0c6318c4712da31625a9c20703ee2cf462f8c6f087e10942188b53188231444b6c0f312d92d4686383c30232081c0fb81fd0a66140c256911118c60fbc21f8425189a03cc5a881cd187e2c9622880e50352247a4edc593091e2e445d789db16e62e624edc48f1706046459286a30a5a14c4356852f07de30a45bd8b5b1d6a057427090db0cc2431c5b6848b21ce276a5d7c593091e43fc5b684af07c62e66298853318112e5e084813497230fb45c84b938232123a5c8cb8316fe30ba5c5c1c502612dfe13a907693cf164c247857f0b0230bc4f38f27218e12bc5b649e78afe16041f18c2f13ce164c2474b7b84e638225b9c4af185e431c5b6c5310a662e1c7728c2a966309d475549e78afe431c61584af095a3c9c4f383ef087630a42f38b8a964b14c42998b311dca2c925b2c66109c12d6e298853317de3b945bf4b59806604ca3bfc6f10efd2d2e2888b0a891f2d7c5a5848f038e43ba5a5c0131695152e10e8e10891f123c009854b16960a8c5e68bc30cfe2e9a3e6c0bd0261152e24780130a962f222dec31d02c23cc41d0454b96962f345e182a30532158c5d38b910a962edc210910e8a9716b471b80930f9a1cbc3bb8e87081e0d442728b9f21862efa247c013054e2d2a009c48f00261094886852f0a6616d420c808b084a10a45e48baf1fe21dd437c82a5015a2e9c0d68bc28027123c5e48bcd0026152c2de8b5b0ac6108c5b280291725152e0098b7b17922f34009848f0b7a2d6c5b9854b16ca106c2f38b6c8a9715dc5ac85630a9617cc30d4013979a123c876801297270f140468029186520167ed8e98802730dc2de801317322e4c86484ab172d004e61b8baf1792432400985ad0ac60ecc01491150a9617cc35a84ab18d11ad62bb861a802716f45e486b50d62081c10186ad0a5e14cc2bd85810afe30bc2bb861b0ab6181420c80131cea2e0c15f88048a9700a41d985ad046a152c3f786f50a2e422288ac235006e2f24297853313ce31c42bb861b0be6156c2a584190dea445261bd117083630dc5e45119804238ba88bc579006e14bc299861b0c2e156c20c801909be04ca88ac0192112067c09a47478e8e0bba5c5c5310a6616042bf8b8aa2271dd437c90a4971307240b88130891f123c5c48029222610ec5d75113804200a48898c2107ee2d0a889cbc9221a008421783f7166d444660983f7167144360148bae98770fdc2234bbb88a244025c4cbbb091e2f245e6843b175e159461d8b889777123c5e48563176e179c5dd842f221a0f145d7510f8bce2eea886c08f186714b429787750df230ca790c20f1e4130de2f38c5a986702b40cf8520972b00bc7578132966f179c59b4b8b98663b945c54b898a5a14bc290819f015a4224047829b17292da63028c1892df087c36683a51cb23b7224ac6d7092a1ef2247c48f12de2dea5acc5310a6616042bf8b591dca2da24b7c48f0142081c29681f70a5e14cc5c4910d219231241f783e307ee03cc61b8c4d18562ce422880e512e214144b74c37891e443462483ef18b6028410381f707c60fdc61b80f312da2d12886c48f219231a45c4848f09563092884c475018e08747c780ec9e4f14c429985810afe30265c08ee5181130be2988533171a3b9461b4b89891e31c2599c44b07de11224f3c5310a6616042bf8b891dca30ba247c0a11792431c4f38b33076e023c7938c5f182e1594014844b088a44341e2876d0eee4424207848f09221ef436b857f221e30ba884c5b12211443e29885331dca2e241f480411679443611a910985362e62793cb33011e0284225844522123c9c25583fd221a2cbc010808f015a12ac37987770e6e16c414d8b929e4f431c6098565005244347935109811e431c272850d182615947f0c0291e4f02b461dc6f91fc1303679385ec9667431c61f8c41095630324f3c3ef0142431c10381f707ee03cc8848c3f188230ec59989e701ca14b4298848b0a0a25da884c0a1040e07dc1fb80f307c6431c8848c5f18a22cf44b68c2ea213028410381f707ee03cc1f190c70a5a14cc4f384e5189a2ce461580e508a214144b849e78142081c0fb83f701e6279c884510d8a5a14bc885c5130a2e2c724f3c3f70aea080c29686ad0a5e185c30d865b09be181418289e713ca2b141888bf301ca2ca24f3c52f0a66144458589e7158e11d41888bf2a21314b4297897b220f14444be5105945a1444517510382120b724b6c0e508a2) (q (ReplayFast.packedGroup 6 0x83448e518f823e463a55fc313157d2b463338ad0a3470f9470e51a195460dcc545519f843e14fa7e7c4791f9d46761c18362a337189432251998fba1a028cbc115094d46568ca8969064a241a8cac31d063e244282fc30d150d40ce819905f12d140ce18f9032976f1afc5db519386f20ddc493494f8c46253a8c8c3d900b1463e1628efca31b1aec57f518b86e22b527e9c5151fa54626148809e84f30c1413c8308a30f1b1c1d05185943a2b4c1ba8afe8b1316241ef517d890a45f28c1c0d108d1460610f8213043226322dcc5b9052945ee2a6917a85a72e141694a1586d60ddc1bc8a14a2ff274c1068a1ca2fb02dc07a517b8a9e17828bcc8fb1d0f0de474351778d661aa435886a122ed1cce302873286bb04441ae82d6a2ef1634132517591be231c465885f116a1aec2958623229945ce18c9142a2b707c48ad47b986561ee28b0c13f227d1d1e333850f030645823a2c7470fc10ba63a282e8a25b1b1489651718782418447b516f8a0e29028b6ce05203145ae0a0862322d30c9489f51438d76450a78dc6671e35459e3508f54a2cb12643085163843a11d429f4edd8a223b7285cc5570ab617823dcc121042e0dec28b87b90ec61d9c3848715217145860d987fb8ff63a7a8afc13f0c4a42c20a9c3050606054c130515d827e1afc87a51518d7e047c28a9150a2b707fc07b51278a2e449a8a7c6bb0426453a8acc18106e21bfa87ac219024a144487a51578446034405a847f01ed455610c8c6ea2a73b1c323514f86fa453a8a8c20d1e061ecc3d887090e2242e685c8160a29f1454896d12d1e054536837866906ea452e3f88682a29314a46238667228f1e943fe4efd986e0dd40c08ff48baf176c2eb45398a26048429c8efd02bd45161189054a28704fc3129141841a44fe09290b0a27b093c02c4ffb8782183c2b04137865e3fec12681369dff08640908eff1d8944ee337818909d9192e092859d0d86058a323c64b0d16191a89cc191094d44de0c881cca2631b14898513584262472899c127096d44c68968536a25f11c429b512d8f661ec43f187dd0c8a1a4474f512b8912140280ed01d05f925b6312896ca253199c0c191278d0644963fd81b29fa73f4c8364edd86f23b720b3c12102cd448e0c8851d09fd434686880aca16342c43224e67823e399a890c6c50a7d447e3d98799096d44760ab83089ccf0df473346879fa61a1a88dc6c52099445e0a284c2a09b1454614837d20993b3e767853ca22b086410a8936a2231dfc0354f83841a3e0a887c04d08d1443635f85111e0543fe24584c29c97392c0b245e98d8617a25c1c019031a2e0a87bc13f17dd1b6e03586eb0db506be09f811f035d43be7988b72a1db1b2429f50e7827e058286dc6c90a6d06be10681af02c1430e0908a1c8e331c640b04e958e5e3a5285ec19b0326129a71dc1651c76191285dc3c7080109260ab83068373161412441b7845e121c07b4167836e075c0dc41638c961fa4385816703b2058a768c181024e3b4285cc1df0365399e28a8c291cce06e285bc4832005429e08f8cf2a1371afc6264e6b9dca39ac15d507380020f1282fc313129941661888a4892a7254c19283131205254e4a983111221414e498904388e624da815c3251361405e0cd8366a003015c13040d38cb60d3204ac0d301293fc609290f69f9f08747e74fdd8c4a31ba7edc2191f9f18947d8c6c5217214fa7d5c6e900d53ea61628bee9ef71aec3224f5b8c4a04fc74b4f37809601241844f2f8d8a3c9e10c853e9e0b087c7824095812a0aea726ceff0a7d131672684c49dbb3b7472c872a9e0b1b347d8872a9d8308b47314eb58b023842755c12502c118d61268634815f189432440ab815e000c0554ea9804a01ac737ce6f0f593a66763853e8bd317a432487e30fa53a4e06782ba9d0f0c7c6d74e7583de07ec0784e5d8446072a71bc7df0c8938ae2ef8b8c9c2315947ee4c758a5240aa169c55f05a531c601483c498df1aec85d4c638042426a62fc5072085117623a845c98b711dc7494c598426414a628c6bf202d1c1e28b8706989b0dcc7824b55843a2d52598c5091661312610e8f7a988f143479744eb8a1a13aa29dc5250a7531061c88e5c970b054c5c24c3f84da38aa31ac14b216d183631a860c986f0dd482f4c3384223eaa615c2271f9d30a61098fa88ed714747ad4743846a1d0a395c6cd0ed511f623e872a984b07bc0fd80f6984315943d64287811a16b41434c17806e072409a4c139c6604d2604c41501aa11a25fbc02f02e604ca5f9c22520b12fbe31282fc97c30e0c5e6c28b217d2ede29e878d08bd2ebe0c884fc972319c45c84b9983f207c40e64b918322126428e84fc971b16dc20c4b8780a208225c2c253060d2e0e09981cc970309fc79b46098c120b725bfc53301a208225b9c21702c12126424856096db084410d821711fd2d962928529162d2d6e093812513192d5e16282ea8baf175c2b0472b8a321044800854303de07cc27f86a90e552d5606284791c1e39f23f6c6cd0fd92d4e06384770ba2117a5a8c6d121792d1611283aa967b174486a4b3183062cc259cc21303652cde10e847520b52cc610981b4965f1b1481f49db8f761da472b496d8fc619123e5c79b0fbd12a62bb8273047903ce2c9848f01e6164c3e581190a6214bc2548ec1171a) (ReplayFast.packedGroup 6 0x2d12231c6010c062eba114c19b1f0e12945f2416d82da18fc30b8bd282db119434a81e503ba1a3c2948525162a2f1c515812702da0da48938b1882db2c5429484650a4a2f1c51581271636278c5b2852716262f4c2918be316462d848558ac31dbe118c084822902da37cc4bb8b2b01ca2d3a561c5270a4a14a45898ac31bfe2f5c1628ad9180b066c5f2c67906c5118e3198edf02961814881819b1f0e394c231820887570cfc1d54be386fa2c621d5c22b07552f1e58a84650a5214945e9852716262d9458d89e3163206445f18be5180a186c5e3837915e20cfc5a24c058a52149430286011dbe0d8c5618ad906e60b145eb4be588ca2c5429285291636278c5e98be306d22f1c30d86010a4a14a458a84650a4e1dac5894bc797a615d42b8856b17ca2f1c63084af183d2f8e29385250a522c4c0c88b6517a6180c252861b1dbe15c42b58be30cf2467258dc465162a14942948b190a522c542928465163628ac2938b13180a0dcc56c86790ed530162948b150a4a11945e98125163628ac2938b1317ca186c300876a97cb2f4c2ba85710ad62f1c60f8b77180a42ac0e48c61095631b25e3c5e7178d2f8e294852515b22b0c16c82c517c6179c5f24b1b8a52149434a81e503ba1a3c58d8b18962b119458a4b1b86fa3fba58ac5270a52136423e8b1488cb119471d84cd0a4e14942698b1a9c7711c4292868f03d20774293869917a6119426683d51c7613545e986990a4e07740f4868f0a4a279489f863f211e387271dc5750ad6100426a805b13ca0c9471d446588ca11c42088fd688cb134c35591d503fe1194265849b17a6180c1e0847108c6036406a90270c26007c2ba856b088e00b420051d588e248641ea91d49fdf145c7f7868ca43311c47a9922917a61a6429381dd03d21a3c2928471077e133426a84d307aa489c58d89e508da465c2eb85750ad6100402d92191c7548a65e986990a4e07740f4868f0a4a180c913c4cd09aa134c1ea89e51636387489fcac5063244fa911c3bf244548960ca801ea447104c2b0522188ce11a435581ff09953fb623384690d523fb290fc0b508893e1e0cd8f868ceb19c433a8560a43b134c586521b81a211b290cc30b0632390c56240038a56149c0014781805248543c083c4881714ac29385290a4a2c4c1ea8b0880071dec36c87850eda102c00183c4a42b14ac2939214a42f14ac29385ab08110f36295852907994856047840a96071334581418580860f3a048c72f01220a240c286d6a04b16ac207406b804201aa5fcc58100821db45fc8723204909c628a837b189109067a1854d1ed502be1208271015d484e3e0867b0bd938f610a80651c793fd60c08ff51f3d17fe30085ff0d6d484610d86c6a023199c28586809e471afc2888669202214da317c0c91e4518b6317862d0ac1483e2e884770bd9483614d8fe69767086c5d9520b86d23a12117c22f0da6398a846c3391ed93d26054865321192ece7a480ec8d8f188c3638bb307493cc679891daa40f1b249034c4187aa40d2373c59d0d86031472f86e7188148263618479240e1ecc3da87e30faa190434b85eea40f087423c853e80e30cac72b406f893e1402000c071000201ba2dac5b5083148160728cc09bd312ac6f45203825604a41cc8ee3041206347cc52018436478289ec073227947fe1df83bb08950e8e10d83a2a3fb142c2458de68e8314ac1c885d50e820ad28fdcf4901d547b60a5817aa3d747b46e84f77a3d6367a6c9c4b11ad135ae23b8f768e5b35ac6c984af19c909c63f5872d04e147e605e81d2a3ef37dc6ab51f581e62f2286cc6c9042643628f9c1a9035a336a567ca17159e0dd457651cd93e6299c1ba8a50a30b47348c251f18a26141450d51a594e629ec28789f893ef144c4fb4c718ace31c2401c50510054636362918ca1ef08548d25001863243da7c4c5d51f11092631e82488c1b163c800415182a2183224ac3b909293f061c88fc0a303460487651138052444c1e251ef809647728f6cde9095e34028f5cceb096235c28f4c32913d117a6312859d0bd130363648c0d21b52ae609f81411571479e09f814115853ca63648f290bd91f6e3ed91daa3cb387427051e39906352c1368d02a3c33d3c3edc7db23b1477e2558ca493ef14144fb51dd8b16098263ecc7d193212bc65251cf8bce324a8cbc60f232d45fe8e7917ea3031b24869515f8632457a8bfd18122fd043e08784a29673060c2848b38a3b71b2c1d251d98d9617b279ac6c91e693d1610f86cd0a7e39647a251d78f3e13028eac41108d1474e3ed8f4ea3a3188c25f51cfa302085c1088994a39b47341b7837b14214736570836d1465472e05b8446a3930a2c0c7838306c9471e33381830a1e13b2892d1250d0906de05b81b69c7f042c3084ae3985238fc7cf4a1395c60dbc1bd8a1295c728d41b68ae28f971f2c7bd4b578e922d5a895c17d22553a663628e99165d47168d3896aa38707e40ff809f028d2fbe5f781df06ad470633491bca37f19a41b9821f237b144480951bb9e2e3a7a8dcc4cb119546de1be896aa36b388470e51b3808a092a626c6c908f22a546268ab28d1b145c34651a7a34e24741ba8956a3630c948a851af87aa132a8d6c37106e628828c6c6c7231946ae06380c515491d1e1be8746a3530df457051a786de0dec48d51a5842e)))) (q (q (ReplayFast.packedGroup 6 0xf042818b3711a6087473e87af0f761e8c220885f0a3a472446688b5071a06243eb92450e39110622088de90ef1b5c374806c8883067c40f8503166e234c73e87b10fba1c44364821d07760efc220837d10ee233480f85c11e32111a220c441086e3dd259bd247118e11dc28f885f166e10dc7d24b3787760efc2a08b37088d44961de83c10c4a188c4538e1d1195420e92188cc8a8702f422342f7903e0bdc24185429ffb049c8934ac386ea060433486bd0a2e2b0a2a1d247118e11dc1dd83bf0a86110c223851f10be3e962af801d0aa6420c30d8ffc8a8749442e088df0d7a2cdc0508441017a0a84154885f057e07ec0f9900f0a8623347d2850f1ee222d259bc8df0d7a170492883bb077e111428185190a3e233442f81830cce0df4093912485ef207c59b9247118e11dc469821d05ee217c92488df18521ec43888f750b820df443b8c5f11993dd628a83bb077e0f047ba8446a493207c59b88d305ee3c62922c13923713c66469885f043a491c4638477077e0f0446f851518521ec43888f191eeb02848da88b51f0e23341be8b309e33234c42f88df043a0d6c1dd83bf08960df42908877877e0f047c391c111690d6e10e9247118e11dc1df83c10b8210d446f851506fa3c6462f866324910bde10e8877248e231c23b80c7248a0bdc2819243119a141c46f42f7817a1b2492388c70ba20eec1df853d0f5e1ec43ee82f70896147446f88cd0cce3a2c1b4837305560a2c45a42f78ea602f492388c70a56170421a88df248623343338c5f06d237ec7ba82c1057e22d41268283071a0624837835b114e0bdc3725245817a1b2410e847707760efc22384450b82140c28e88df0a7a23343d88667233141b628d9242a0c717047cac48308852cde92388c70ba2207c23b80c707760ef492688df0d7a3e5459b88d324a203b438087d90906418c2f74f95a49a099c922925309063e5281dc37520d93e561339245103e237c92388c711a63e5492a88cc9f2b08742e8847707760efc81d924310be40b428a80a11f2a3ca281dc3c1077e3e1c45a8669043a1af423b85030a3a14f442f87b106ea40ea92ac4df11b214142ce8b3ca4a70eec1de840109be2d92928c21509b62112926c81f04ce3ac492688dea49f1474921524d80b6491c4638b3709b6234a923c5df248d492e45a86671f0e233259bc0c708ee08740768e0d0f6a39f459b8c290a062334921885ea49313e44665247877a0efc06d846ea48b207c422806510ed490e0c8900ea4830eec1df923f8906111291ec6a10872150a712c0db1c493bae3528eeaa4770ccc1d45239866618cc18281f11cc9452e3338c470d761e8c8a5500d8e4e40328d2c221207144de110913693ef27dc8d2518987063bc20cbc197231148de4f889fd1c7627ba7b4c51504263da282cc31d20b148d61be91b0a4670dcc62f52318ae2434a917c5cb0b921582916c69f1cc548ae28886869efb13c42904e4b8c5605047258f7ca45307cc35082bea44f00640995225870a3a6a90cc479213547ce4eb8373138d47be1888a8695af0df456b51e18a421132890c27b20ed0a3e2ad828ea23b00ac1e24f4b816a3d2a827c21d224138e60a58e38a01318f488e4805900a308237bc6f721091efe11591ec851f0a3c3ff44f786e60b1480c904f2011124e02183b90db21b5c249907e891b010c2bf83b90042158c11a808d0b5a1efc38f87790dc2123483f419d89ee0672846c6332119475619d9064a36b06041ba81b487571b441d5519da36a390a843c54f210d283e50a91ad141d44fe05e81d0a1a7180c30d4eb389e23aca858c22b02f2398a7c8c7670f1e11dc2e880c71f22031c23b87670eca1c043ea80eb241e02842e084489f6f47d42ff474d8a623eda1aacf9f03022b8c3ac84710e2a03dc0508c5885f70b143d987af0e9a1d4c1ab835503be0a0c17d823f057942ae23b91e0836f033c0db503b8fba3a2a7fbc1570c7a390c184824d069903be1b186730c3503a607481db01dd3fbe1c7813f0e391e5e78184b90f2e1ec26b5c0c71ad53f8e29e8fcb09dd3f5e23d8c409e7f11d46144e538a9a155c30d4e3b86e60ba2232c6d108c937ce2e98def8d92481c23c90d289e713cc2504befa32e38725f2c6ab23de0c1a363c2170d8d2f8e22285b508992f5e2b385651bdd2f1e2aa854f0b4d2d962ac85530b4d2d86319830496af3efc0e54b4f842e086c48741aba3e632a40d58cb2965708d404686d696473f8c3d646878d7e1a1a58dc195022d0ba618982c50cd20ba43a5875317dd1d5e1628c37024e2d5c3ab4b158a2a084c8094b07a40e39648ed4b038a161f5a3cac48b0a1612dc3eb87a30f292b060f88e6294471e943ce49d984263cfa0b6c52b13b205b42938ac10a522c0a4eccac102da1a6429581dd03d21a3c29484710a32400c26684d909b62b9458389d906562c6c8588645144604643f582270322073c3b4836907392b0629485250a5605b458284d30a521494295816d160a2c545128ad917a61a640ee81e90d1e2c3430c860509aa27745608b1a833306649124b1b824242c2560c30b0632390c5604b1582da14ac2938525161214745e9816d0a56149c2928b090a522c1456c846309a6186256cc57717a52b0e7fb868282db05b45e986550c2d278e11683a692ef1da481d452388220f547f644658666) (q (ReplayFast.packedGroup 6 0x3902174d2470dfe3e841df83c1071e0ba40be8183030222ec46088b7108214045a88663117e0df435d86251d3e411c3f846ff8a4a14a429588e5108e134447042e99f42083c923880f0f761fac4258b510dfe0514477882716a2205c1ba82e911f23cfc47348ef918222fc3a7c3130c4a3dea37fc38f0dca07b4387874f0eb223bc460837d0dfd23be8b688fd06263ea2425c38f041e21444208375109607b43ac916c9097157c2a9855d0ab20ef41e08139028a2124265863105d2213a407c38f05e23e8410792470abe005c2a9855d0ab20ef41e0875b0e3a04e40a2880f04c6209c425884110923e7c26582830d560af2425cb5109aa22e471d88ee904f214426a88f0902f2d440a28e8506d2134445c82e911dd203e3ad8827102e203c8b68840901f0ef41e08f971f0a203c4764827877a0f0442888f1101e3e1240bc817108e210423a909a902f0ef41e08f8508f21a7c265909b1171203e34f84ca8eaf212c7c388408a1322bc70e88ec853f0a7c4138e8506d20ebc18586d317e63e8440888191056060428486bd1ffa08343ab880f0662205a14fc29f1022084c92388210a06174436484730a7a1ec43db871116ca20a43689247104214ac1de83c11f422d4440c880f071a060428487c50c3e3d0491d83ad102e07c431584cb10453d061b4902096cb1b24281829f1022084c923882108e614f43db85d10a560ef41e08fa110320e3428487c50c4a188c59cc8171c3a208a284c66910550a7e92388210a56140c1df83c1053e205c1c7850910521b1431285d108e6204c3d787c10cc6425c7ba48138d8a14da284c22520aa3e5214fc225053e3994414429f877a0f0470e88230c461b1409b8813248e208419184730b3a43f429b41af854206bc14f4315826e08f214fd24710422d9426c882708e60c5440b84df101e0a7c86d87b10e221b44732923b03de08941b4900f102220940908b38862b2d94284831516a2203a18ac81309b2209c09f831516a21b443648bf3101e3bfc408450996ca1b44923882120aa0cf45a89145041607bc11283a9101e209c807881106d21b2423988250306142408f8ece96cb491c4108f411eb62d927a0c829248e20847a0859d10263d6e09b8fa5104e3d6c7b84fa590521b0c2958817071e17443128fa50f821ebc2398f5b0a6d3e961df83c10cc613e47bac8250cce20aa7b8c55f003a154c1dd80110782136c30c81331a293d6e14f8f5a9e833d047add0b7104d3d062af8553053e18646f5429f8a2614144089243104906be150829f035d3ac636186c911f1316e71d88ae958738ec41d4713844a412a1adc8c111d223dc47e885111661744361838d031214ac063866f042a3d6a14fc01d00220e1414f91d5026647e214fc0bd17e61a841128385074e007400b8559002237ec0e982c104c60cc409941af8542491c14f80a11f42316c0d790b722ce1c4c1ad8f1918b23ac45a88ac29d632214758885100ca329a78cc55f0aa6186a62ccf7111f52b0e5b2888511fa16746cd435b88820d6a389cf75053a3e921adc20f06b646d445e902d116d0d6e10787130e2238343d88c291f8e23920d7cfa1014204dc1ad8e851f2e0ebc8a2836906162cc40c08ac310a206bc4594ac3841e2b0a598c8a5108222fc8a188c086b704dc1078fa10142491c8b3835b1e8222dc45280c71182149461487b10f761c44598836923aa3dd442088bb03063fba598cc5916623c627a0d24722ce3e8400e855f026e0b7c0c0909b06e246e42848f40a3730efc1e088b318be23dc7c2869d09f10d6e09b820f1f42028445e88af11f60d6c8da870f0ea645b61628c36a2cf11e423b88e4a0770c647ed4c5ba48e218414f83bb077e316c22180a1090621844339057203f38343da920698b702842e084392006316c433429f853e3e527d2c3bf0782403c27c81fb0d520afa7cac553002208f27bac3bf0782403c27c81ef0d3a0eb27b8c50911ed38f6361859d1c793c6645d817d201d2cde2e88f34853f04dc92383bb077e0a7c7d0844b11d221ac46088b30a56031c1078181054a2cda62fc2c510d600740088851025a047c66b4b37a3aa3a1442888fb1fde1eec903429f87760efc1e0844b088a1704238924106b62cdc80784f903de07ec34e86a9075a0a7c15f4b379f421af409b8b37041e317c47988bd115e0dd48b6903a98bf14f43d887dd207622ec1be8c5e966f219c42d8865043a48ca1adcfa106b51106220850f0a2a23ca220c8670a0e21921adc13706b6219c42d88590a0e38ec4328869201e07bc82a435b8a1e145447988bd115e403c71d81ef20aa23e217bc5170a22219a150c3bb077e207c17b86a908822cdc42f835b11a648fc40f82f70d52110459b885f06b6234c10783c1077e13e446680a111be1af42878f190b8248f415482a11ee207bc1b288b49e330efc17b86a908822cdc42f881f06b6234c1dd8f9486b70f041df84f9119a0d6c05088df0d9214241079247118e11dc0c1853d0f621c441be8c5886b70eec1df844b06b6111259bc3c1077e0bdc354844109f2233440f9247118e11dc2e686ab018e0eec05e91c9089622d446f85c1071a19bc0c486bd1e32234c10e8b369e33459c17b4b378a560ef41e0905b0a0e2edc62f87af06d21e8c3e08dfd09da12f48dc444185ee207c35486ab248e231c063852b077a) (ReplayFast.packedGroup 6 0x232e1ba8ed491530ef41e088a91c3a2382463c3bd07822ce245ac1e7017e08b405b8e45074e016c79948b1830e3c72455cf871181229e36283bd0782191459781b78c4a06da44ac8eb1c3a22b2438d1990f61110e58a9013043220c2154c3bb077e110c154844490bf1744855484587160e44040889e908323cc7c388bc904f1b2c2f7481f8ba2174c4729247113d205e36883ac90170de405a47198a3e21a2342c6670d821a0a318c18f06bd125e2948527092d185600e8011026916160a184791f4511fe36883a88883174c2e888e7248e228218ace6f00d90bee1c283aa844716148d941b791663874478412d877a0efc0db40b591be02d411182fb11a604b442f85030a0e420a05ac4410b820bec46983bb077e11c423c881f016a111a111c4410b8204b442f822305f6234c35f831508fe207c10e853d0f621f7434187b50faa38343d78e690102225406284410a4a04b442f83911016157c1dd83c10ba617142e18b551f723a0c2f7921301da160c0468581224a0084020851d100a422446686b51b9a1254379447f888217041dd83bf20d202d609680b510bd110617d88d30c2a140c220847f010222542e98c0c8c2b0bec469812d10be490c4668507088204b442f848507760efc90f447f877a0efc23884732306231a220c081112a174c40f8355843a11e479442fb825a217c14ec3bb077e147c05e923e844702f48ff412d862a020444a839107760efc09688d9224a1aec14e82fb11a611041ba847f0f821fc4111820f103e121c05b91cb088a170428186848447110409688d90d760c5414e8081112a0e4489282fb11a611fc3fe8755186e0b0c400818104460efc1e0871d02720d544658141028a21144538615119a146427c86a71ef20c2419a8ee08c2b020444a8391025a236489286bb062a0a7417d88d308fe2004220818104461c7430a8355069e067c28791748c2b0bec4698355119611041ba812d11b211f4466850f229511fe293852b119a11f4463444185f6234c220820d108a11fc26888ca88ff04b446c86bb053a020444a8391224a0f041df88b51f0e45244664441862a0f041df88b51f0e23340c1812d11b21aec8928081112a0e4414e852710020bec46982230e3a0d548a488ca86ab0ef41e08e1d09a2229c09f8844862b0efc1e0866924950bee14e812d11b21aec8928081112a0e441df83c10a4a084c28a8f030f5e1edc3e2906f24950a7604085d31129088e0408895077a0efc06280c9103e231c0dbc47f230504b626c88d304261afc1df83c1025a3e1c45a81af8302205a096c4d911a6233409684d3119504b628a82130d7e311c7e58f02810306bc111808110be0f041df812d1f0e23340c188df0cce06dc46986bf06fa084c7fe412d825a06de0db81ae825b06bc1118081116a237c42f9247118e234c239909a8103491c00e8011077a0f041168fa1010204b414e8e85075a0e9c368830b05f62184434883110ce11cc17482191c3a3a6443142fb845a0eb43508f470506157c2a986d10c2a3a147d0831505f6429c426431586fa0dc446042fb9f420bec46088bf2362210217dc22d019e0d5417d88fc853b08b400b8559062a415473282631d260a74788431580220074040812d0abe3e8416e9247077a0c544738869117e213c1c68181041a047c41388b1058a0c4409f8ced0a56157c2a98615077e33e422c8718862b154c1b48011003a02040968fa105f60c5417442fb8abe154c30a8fa1077a0f0417d88c110821aec0938325041a42cc5988e1d11710bee2af801d1f420b7441382fb1586214217dc181041a047c67782c5116619a435d8ffc85d3216c4358e3b10b102062af801d1f420b7406780170ab2203c04082631d260b043508e7b053a020c7274081819e3e148ea80810d420a747a342a188823164435429f87760efc24291ca844706bc11180cf1e9506be15081af05d218c447782f1053e140c92383bf078222ac28f8fa1070a48945f9830b0d3a1a84368909705f622148ea835a85f7491c17d8e3b18be475443842fb91f222fc56e8e7d06e60bea62fce3b108222dc45e84771fb52d961c08eea91df154c008823d053e23bc185833d067621a441886250d8608548b048ef853e491c43084770a060ebc43386c910d60ebc43388ef20aa0e9c4348369062644c2477c3af10ce08ac418813f062243d2455c2671f29212e10a806501d91c0e36187028c630ba41508631035d1c0e06384770ba21674381464b864a019432546ff844a4152318c5531f42140c14f863100220c52318c859116622941128ed317e60e141b983a7115e1b4423c830b226222c2174c2a1035e0a7c2819247077a0f041078fa105d21bfc42588271152229429580c706e6047c1c681810cd206cc38787150dca1fe409c81411d3e22ac45886310995212e2a98011062a22ca37fc2e91f420a7c923801d0abe0bc416f8159033e1bfc62f88c08dff083c28186ff116e14ac063837d06221c6c0c188bb0a32454445e471b827e0e3c38d90208dff083c281918e85d33e8414f924705d2031c47488b7108e2d4437f8e3b11cd0ba67d0829f0a060ba437f883b104f04dc7ca46ff841e157c00e8b5105ba1bfc40788b11166229435d88178cd20dd47fe480f84560cc40a5922d06091bfe00e83bf078205f40c181811176229428083310296))) (q (q (ReplayFast.packedGroup 6 0x12bc0db8481091604b20dbc51f0a0611c41dd83bd077e114461a8cf7038e111c2e081b708e623ca0dbc45302da139c245846f036e23ec47886c51e0e1852237c16d0d7640443f887c108e614221adc35b08de14742af85530c260eec1e08dcd06b611bc1df8471077a371c240848b0a3e04b607a812d11d222a447088e5053e1354423412d88e20ef41df83c1025a4884411847911d91206471851f025a23cc23c882488df0d6c22ac47107760efc38c435b85be11c42af85530c260d6c22a846f07760f046e78dcd09ca219428b917088df157c2a98613029a0eec46088bb0a16373a22ac55f0aa6184c0a683bb077a0efc1e08f871fda371c45b435b8abe154c30983bb07823734238855f0aa6184c0a683bb077a0efc1e08dc706b614847c388b7117a110e096847910310d6e1dd855f0aa6184c1df8471077a371c0a680f5003a004428c82e90886122c43284db025e0d6c3ab44438776157c00e85530aba1564008886309b604bc424835b824233d2174c3bd077e0f0425d922109a222a4474886122e6211a16fc55f0aa6184c1df8d86855305b423880f5077a0efc1e084e11c3a488415486bb05d2142447982df11c90ba607a86bb05d220ec456821920223c5c29d42e981ea1aec0b6814d0c4a0a7c423875705bf115478d9010853f189414f42a991f6214445986c50432457a14ec3bf1bbd071626d812e829b053414e814d06b603d424a855f0aa6184c1a7801d077600441de83c1026a0b741b982e91d7e38741c38863101e20c409284830f2a400c28c8864829b0d6c3348495069e03d42af801d029a219c17b91bf016a0b741b982e9101e110a0a6c35b029a490c0e288f30a16198a0e2c14d248603d41ad86bb0cd2157c2a98613069e007400d855d07760efc1e08511237e3454243808105be0a546d58d2b06a2370434181c50ff211143db912e853f0c648aa414d8a061474240848701ea0d6c35d8669071a0ef41e086630a4a46fc04080b508de187c312829f0996222c0c48139029a236410c8c511e060da43d987af0e121b9406288b5055111be281846f0a4a1aec334838d07760efc3e287c10f6e1fc429b868108e217042a1446fa37e02d404085030d7619a41de83bf07821734401922108de11c40ff853709961ecc3d8869f0fc61f747bd868306160da45a248038ba2174c44b466386b603d42438c5a8bdb142435d881f0f861f8c26a8f7b06322132240c48706b603d424088ed0a1223cc45783b114462c0a243c3bd0782387446680f506b61aec334838d090e23b428488f316061d7440f87c4890f0ef41e08e1d090312041ad866909c202f41b991bd043a087c41180b50106396a240c8cd06b603d41b988030c461aec33491bd0d06087410f87f1104a0204837812d11321754471435b892a03d41de83c110d60d6c70e88f1053a23ec401924f11ed0d6e07a838d092a21ac2f688b30cc623ec83688f709020d3c26d851f090e0d6c41544818a4e06dc1de83bf0782491c45185d30d861f143d083b111e212049104663892a21ac2f680f5036e0e3429286c5101a23dc282880311e218543d787c10ba223a49238662901b1254927886a8e3302f422246638ba6228a30ac53b0432135442845ed877e0f04331866f212e23da24ac55f0aa6184c1dd83c11d7a067c30a44418c46451c3eb43b18916445a154c66f0a4e0e3407a83bd077e0f0440185051046231c31282a90f821ebc409847108e6488441042a98ba2174c410924710290a7e1de83c10c46189444a422f9c5a389a07ac84f01ea23e4292880d07620eec1df8eb1088208bc47a85050e321ebc3da8e690f1638343ea82a910d21f0424a88a1053e20a410e8e8316aa41c40628df31f4616b405085c101da158c2be844708f6167c47387c71f121b643de84b58c4e41fa14fc2a90e321ed43ea844101ea3ac414f85ec892b03d438c8eb108820aa43da87d50bda203407a88f91d62110411788f50e321ecc3cc87af0f161ed470687d50f761da41548081248e239c24a8829053f170414f4495843e14148ed91d920ae031c5a9845d21aa03b42bf8405080e158c010804304de167c71788050f8e057424a84b490d308bc47a866711f9213e1c5839101022282154c0f511f211e4154471981ea23e411788f50a0a3ac49038537055320a4239812d11cd08be117924f10d108be07a88f911fa14441e083bf1f0e22fc334821306ea404a07ac483167202d459782a90e32146447a818311fa199c35e822f016e03d45988179041a213a59cc2a90e32084447e837b165e146447a86670a06120c1dd83bf239617047ce4b2f85521c6428c88f5030623f433386bd0a06120c1dd83bf1052083c59784470b822cc405a837b1f392cc69058ffc965f0aa438c8829041e146447a818311fa1af428180a1165e02d490582a90e32146447a818311fa199c35e8ffc965f0dec60e42a989060eec1df9003016a111447e82a9017a21a41bd85171ab5276e4ed919e95bb08647264811841a085440841b7877a0f0431181b691bf0cc446f4ac386f20c7c39548df8abe007446f48ef877e0f043e0906f0cce210246fc80f1e3e419246cc55f0aa615742ac83bd0782188c31288491c3a20ea469c21d1e2514261de83c10c46189428448cd8a52149c4754487890e0eec1df80b708891d5e1df83c10ead) (ReplayFast.packedGroup 6 0x441c23a8b4a915b050456e48ab84320c9474c47f78a2e1a0a154c7f90eba1fdc3cf82a88c5718ac88b48a9a06204246ff908d026508be83f826f045d229e7288f86914b1bcc84448a3828216f2268c18309a122868048346913f1b3c7aa44498822112244cc21d01d5225e36485ee912b146485b488b8c460c947bd449f8ce2127c5d7456b8ad6186a02ac055170d22163648f508b1b088475c81ca8b0f08fc2c6858723e921ae06c801e90d3079c0b24867843a46f2432c479043a3c52431c477208521865fe83d090bf1aac3508660873b049418e814121de0e7242dc03920f10ef61de80f480230044917428f80220a3a33ac0110ce90666008819890b300445ab485180223efa316c0110c59213e0089202909b00447c548498022470a2ebc0110bad033600880cc908f00447cc45dd80221772422c0111de921060088ee68fff00443ff41d58022075241dc0111c6920c60088e0a828f00440a341558022055200fc011003d158600885609057144434144e789ce111a414c4fd17c5198e109866287770dec1dd40178426005a413c5d3104d20960028fb6904709a45fc4821843e2c1a06bc0d72279207e366919e90331b4491d44f38c1613ca3dfc3310f7d205610f8b4e8483086c8ed419584ea0902037c19500dd20460b68b6a901b05b4607480b82da2cd2401c16d18a51f160b68c4e8f5305b45ee47a182da2fc23cac16d18ad1d5e0b68c388e9f05b4625471982da309a346c0111dc519ee1098ece8cc71afc7e94539841a14e230ac31312d9184e106868c85a718dc16945ed86fa45422afc20d1ccd157635f904c8ab30e3c63a455386d646b22a1c0d9232114267928e6a89cf113428e841889cb356c6ac84ab1aa11346287902089871f5483844959b4e0b8c678428586ae0a141ac448782da3002240ce0f0a7911be19e847e88ab08947de4285850a0bd2229c59d0bdd110e28a8f3a8783147c6fd43bf8436217a1deca230fad0eee287868487630c0c180869f15810cfe19f8616873f193c32a86b686b7159402284730f52391c1e242f78d823e6c1cf42e984da334a16dc50d221506ae0d58eda853b084c108820f12cd071610b8f3116e506de1fe801c829b1b344ed412d9c8213e207ac62b0761005e28991588023005c26f8010803b16941404011803a0eec00883c102663c6475e40b58716060c61840a78d7e3c0a040c31f2421006e0128314802f02d400b812d11f5005e096801701ea1aec05a81b70a56029c2af85530c2605341de83bf078222f442285091f0e23cc2859011038a1fc44778457053a377421a8de0802f02d40a683bf0782005c2858841077e0eec00b850320c5005e00b812d01ea1aec05a81b70a5605341df83c1117a21142848f8711e6199c34187f70fe21f8c4778f7b0baa227c18f8080802f03d405a81b70a5619ec00b812d108a22bc00d85ed09c1006e40580b507820efc0a688bd1f0e23cc07a8509108a1aec0db852b0736020444f85d50f8a1e841d884d511d9005e09683bd0782387405a81b7089e029c2af85530c26053400b801b077e22f447684e11f0e052c47991fd091614846348de3234a121406e8379010107166ec8dd5086a376a05ac0f5014e071428888130f761da43d987e3029a157c00e83bf07822b0c05a82e905b61d3c4528f87115a419c5b2885885d314d41de83c11c3a138407a80a7038a144440987bb0ed22b0c46f80b4838b14d4053855f0aa6184c0a680f5077a0efc1e088c11f0e23dc28288130f661f8c4538313063e0c8c19288b3016a22144288e1d23aa23c41c0848b0a42379a0dbc1c508f606da0e2c12d014e053407a83bf078223a445b88e50d763e1c29285111026238c3d987af0f621edc333879f0fc61e8c3ee9011038a22a416fc6230553122c150c4c303be3c720e2c6bb071e189432085e30f8906de09680a70abe154c309814d01ea0eec1df83c11b96378c25584af1bca33ec0db86bb038a22dc4728f871026238c29087b1038e1f7422385c120210716053855f0aa6184c07a83bb077a0efc1e0846908ce48840fd85cd0d421aa4270850102ea14840e381c9088e2d142e080b5181a45e20dbc3bd077e0f0446088e91f0e488447b848b11e104b624184db014e157c2a98613003a0eec00883c11b96378c25784ab19f6379428f812e814f11c42af85530c2603d416f835b014e06dc281812d095e0a8428c81c508a20ba426d86c3029a03d41de83bf0552238c4758757230620448b542a98abe154c2ae8559077a0efc24588f111c2218c424918310220df489441c5895e007400883bd038a33da150c35b025a12bc0db80a705be11c42af85530c26053407a801d077600441de83bf078214847c3885b117a110c45b845119ee04bc0b984d5080222e42c986231d9104b62af85530c2604b20dbc0a706b6157c2a98613036e0a841e082a91bcd0a860a683bf07820a8417b88aa85530d6c2af85530c2612ac6cf41b78abe154c309801d077600441e081b70956071468a41b7803a00441e08de70962071467e40a788aa157c2a98613014e04641e083bb1d7904b61e08d98814f0d6c1de855f0aa6184c1e0812d1bae31940cf851d0a3e140c16f847107760efc67e81c7199a111c04780290b820aa40ac8173194a039402180a6825b147428f835b05be157c2a9861301ea)) (q (ReplayFast.packedGroup 6 0x13c48f24d498c220042431cd4119b212bc6a446b1a0a6218c3584dab8bae11b26d3c30707fa456a6bbd00909c134ae560884c9a2f35e46868d8d1a46024c6c14cff801e3aba67ec60d19f3163c2844cf78e86387c8494cf583e2072a2a3c20d0a8d33c628b91328fef0df43fb42a98a160aa2415c6bf105533be10c8eaa816b084405a484f8d76457a307c221109d09e63078278851f153c14746a3806e1a8a676c2131cc119c623b8f3881af052406b406f8ce201ba03fc07f00ee007a2c3c23f0b0d2c8e29490048e37083438d4317804a2c8a057c317015d02d629380b499a71b0c824454986fa3ff2077c18f01dd124e2a48492812308d404845bd842e16f2652c6c31e55325e1b98f2298eb0dd47fa4c6f865a25a2634c00d1cfd30763028c1c98cb06048104c5f98b6274c1908a6298b70c7418d89a698b3463435f8b00979320c41824ba797922e9a351c6a32205315e01b8df88ce712b43398dcc98a70ca419389b897932f24193832d15f92e9e5318a790656269a4f4c9e913922e9c4f5452f8a5e0c7418689c0822304441044c4f9a0a09ac6ae4c4b949629ec53c8e3b14ad30e65198a0d1c76284261acab1150a2abc71d8a9298631aec3214ad794f60df44fc45538aa62b5a324c6230c9130be50a91cc90e31afc438853c8e9b1d34303466386ea198a613c42b09f93076301811698273b1c29d4c0f8d8a454c7624c0d8c1a1002253d19704f2129a345ce690c5d13160a082191dfe048434584c4980308fc12f8587800a161a1cec21707392ff668c8d571a0a354c0498d5497f70f6c1ee8aac8e8307e404f8830819303243a045b58852127c2da4bf995fe2bc48fe8af697eb144c28889fc97e329f44d58a6714e21b1e19586c6859b040c1664beb86420c6c19189d497bb345c6a38d031a8a024c6a14a2f8a0a28ba5eac54d1ded024e2d8809308a21cd45dd4bc9a3d2274a5e1ca7b1e8a299a5dfc9a1063e26a247ac50711e9016602c8850974f38ec4e04ba38aca158c6b74b9f842a248a5c9cac106092b6e56d844c970f14647b94b5796ae0c948f74b5796ae26e25b9ca570cd229ea5b5c6c30c912d7e0928127130d16fe35385be96af0c4c4d645bf8b7e2b025a7c679202d081610c912c81e307d410280f0969b390c2704b4b8032037259cc40109a61622339c4b1117114be29789d28b6716cc33985608e9b1d3431c856091d323a457e4b358c4a0c4c7d84b31843248aa433c21d10ce1a446374b2f8a162bda24ec49d09c12ca6282851115f52c762829106961708644834677806e2e5a1b3c2d506ce19dc2b04b078cea459256ec4af19992b6e7be8446958f08840e64ac5946a14445184ac18c7618dc2b04aad8cea13fe0cc84fe9447045c346465d8ca2197430349e78442072a4f2c16902de08224edc3a7075207cc7d9496d9cea397247ec4d30a1123ee13188511062082247cc6a70d3a198207bc22d01ed23de428820891e7042400f44c18cfe358225fc7b30f5e1e7c3d184bf09821a4447948f58cce029c3d987af0f3e1e8c26088f383be13b2478c047221d23be2ba90d291db049409388fe91d73a4485248e986262aea473c19909f923960fa820501ed238e33a84f891c30ed41dc8d7691bf429459586f291b316ec20c48cd8cea13fa463c4511e91230607b8c25022e033245fc1f31f1901c67978e5900e122f664b80e51b79014e029804f041122ee239890e897b009425e48b999fe33f42558cf48137026c10448b78b3a0cb432348b58cd222ce1ba8b148b7308940c783810395015615c85b88027004c02a48af80263f521cfc013073d228e00991a4821f004c087460980261822427c013109d17fe00985fe908b004c609483b802640e240fc01310891936009864c8feb004c41d46b7802638ca303c0130d6d082600982088a8f04848af42798aae181c18482791ed510362a3840c8d6311e4534465981ca1fd22d3c5510b4d07de32b861681e7196430b40138d620464009881f17f603cc0fb8bc881e7004c5fd80f30026431c5fa86170c7e228c1fb84af17d5228e11f89e70b26004c594826d100a2fac411c2811c11207e5ec8bd48d632d7c00988b71745123e005900680272f542478013173e1ab632b87328027004c5e182e305c22d7c8788ba68c6b240c1868906891f2f5424782e3173e14ce30286b48a6315bc13b8e728a5f0c4455d452d8aaa3daa25ec0e51645081e2d085608407208c6104013802614b429782db040614142858a32840714bc29682db220907f601f887683ef080c0fb86571d5a0ffc0bd407580ea007a009c0130a06437a009d0c90026142c10388b3177d004e10388b506d2140c101852d0a6207dc0fe86ad0a5e14cc5848b13017a3a841c281cd15b62bdc58e90c90cd21b04009830b063a0c3418d89e5158a29cc18283070c6a43ac11f8aa918d230bc06484bd0e81004e297852d163a1b0435881190a5e14b42988b13103e27940ba8b4d17f6195c009481f842e228a358c52d0a62185c7ec8bfa840f22d429785110a0a081c1c28afa840f141428888b506d214bc1038f05103e0c2c18d87af14ee39a4358830d158d1ac6299852f16161ac410186ad060e3fa411f862f1559081e10384711d3a22ba45bcfc5172522d628181f703fa44fa459c52d0a6214bc58c848b163922be282852f0a66) (ReplayFast.packedGroup 6 0x32ae519850b145931be2ce8cd298d3465c85f8e20989f08747d14a1194660dcc508474d924611dc51246af8d4e1aac357874c987740ac55040b981721632612c6750a012afe55f8b0095bb32ac56e8cc497ef04a409581bf0d1a27925f5c51713f12f964b585151239016602c81d09777259c18f897e975f025c4f248e991d20c3418f8ac8942732cc6ab80e51909051e5608f6c817302e405881471d4d026e04b809a8c9b113432684469203284c48040599bf601625caca6306f229ea5c6cfcd22192e2665480e519c12e1e4978f05126d2dfe8c991b712391d060ff874096af29441b98a66968b083c4874b1b843a084c47f40cd8fbe1902065c0cd0195284e509832718dd284e48383291221065601a8f08809301240ca464d882214822dfca130b7d15ae2b5864c95b711ec6eb4a4d9d1e351a517cac1060d24064808939065624ba4f4cac106051c0e03282150e0526761618e428943160440240cb819626a4189899c81970c940654195832a12822b5c6010ad5278e2e98f3493b71b445a249c3a0c2394460240cd86420c8c06649758bae119a478ca7908f224e246cc2db0a2228ba2dfd18b0b7d01e6830807891832b4c1b98afe917346ac5d948afa30a11e48d346738ce6260423b8b0e8ce711cc23c89748cbb2aec57b8af1077a2b4a304c473166d17fe2e985d1140916fe5098a1e8b6f177c2c444f587ae488a1b3c1f919e90bfe2358ee4808f13d46a540318062011c0168f08833b0664280404b88f222ea023c04b008d064e0c98366825f179c6ce40b78bce33a2023c031005a33fc02380bd025d011e02384d307ee33fc83b8f430aa202267518ebc808f3824023404d8d5616fa023c047009702dc018404787fa00c4016819d06920bfc91283af0112011c025804d0142016c2ff83a70752276c10581ef0d3a1a8423685b70c12254c5ab80c501ce1bec7068e690f6a3a0c903828315ae0d9419089e88c13352c6a386730d610bfe1fe82fe8b770b9469642ff977e06741a48031005a02240258d411a961594681804d1a86351c05e848f19b244743b686d91776351421684f485bb0b7485c8608833b00c405b8397006200b46348cff011220c402585bb033a0c04426869f0d560ea41bf8608833b0ff47a185510a9e00c414c9121005a02246348cff0b7617fc742804d0cba22e445782ff05ba42fc0ce48af808e013479b86ab08da22ba45cc8f1115f1ac46c8465d809a3a14025865d05fe0b7485f819d11e2345c6c886738b3a25ca0cec19d083119760258e851aed17fe15180308b770d345df90771a9d04460aa83ed0995043608681108b6f355c69f8c4f0d61024e6be8d111a4e024c6c3452d9a2a19cc45c430f861e269a250c99d061a2682187c30f130900c61fe8030861f267c84d89aa832b0c8482c40f78d6e04ca068ccdd0956338a066c30f1385032e1908311149901e65d7838680930c8418d830f137d00c661d8e0907fe01e425083af019603441f69035019a00c47a18eb7011215dc024804708da1a845f2885f0752254c1bf88e508f2312a066c0d1089e14b2065c07909420ebc5f585b70b76456c74089e31d8203dc34f80cb2182113487c80311e860654066922506fe153c2a88da708322b6c16c8b1a8b7701e41d78beb19fe1ac45fb832312e6134c860844d1bbe41dc75e45b780f2352c86084f489e334046e844a1894201e427890c11e86373c2bb8bbf10be0fb490d44f180f243047a1854f0aa215dc6e78bbf17d6134c22690af1d7a13c45fb44a180f20fb4250844f0b6e00c47a180890aee011c42f846c8b6f2efc296cd411962352c6a180290aca0f143b686d922023adc68144a180f216dc26c86b1094214b22dbc079177e14b68608dce89eb179c6a644f189e204c2250c3210636241c23b89cc84f3129c30d407997d609e42508e8100f21b4411680f701960e4c8ad8c2516fe19441fb83ed0b6e43047a1917b09e9129e85c85fe894301e426c827900f21b445f584a107ee10448608bf323c1128667f8c6904f201e41c98beb0cb60fdc2db8bf70b761062118c38508a906762708157094d01e613c8079033a034606880f6833b09e45f584a120063a1436982310339128667f807907da0d245f5841109c2055c31e84a680f30fdc1a4827907262fac29690031d0a1b4c11884cd171219748ad807901ee032c2148519170e23645c6855b0c0e128417f88c08cbb09e48018e8504621b4c5f5819d99fe31a41c98031115e2fcc1bf819c8a5b2fac32e82790692138407b80cb1d0201e48ad83ed0c7a132c066849b022a106429690088cbb0fb41fb834917d631a48608f43089a153c6e384188b7737847bb44f389463af2253d035094e132a13cce0906860e5c1a68beb09a62e542db90c104f23fcc5fb8f4d09e300642734279a2b6196c2268ebd072e13c427990af1bbe197413c80191c5516de2db85bb0cb937862788ebc972b0d34269865b17d633fc5ca90c1089a3af46efc4f1094530ee7a185771b212fae8608c3a977f2fac5df831d064a29926edc6d117e522ee45d89089a0334042588dea9baf403481a48e59bae368a27ac8e5089a111c90d860709ea106231dc63b1ed5375e1358d109b9f35346a385e71a95372e1558dcb2145033606680f69b9b11b435586a90c22175a6e5cc050139169e2ab85a69b8f))))) (q (q (q (ReplayFast.packedGroup 6 0x43140c88630877b257c4bc8955077a25f2331cd910ce635846938d871b920dcc3e446398a221e5a2f4cb1d12f5169e64a855da40a3642279c639002113260bc84c8833306646124089811213cc04390c089e70224264c27b00610216042808300611316495892d1c7624ea19fc6cf1e1d02be3ff82d505750226057865f011209f41528e8509b60d32044c0af067e197c1f58e711d9a169c5ea8fc505360a94784800f098a135404444c59a020d2216cc8a705b10b4616888308987375c4b344a180a2037219fc27d015d05ae0058f08815f05ac05782a51d09076e91b89fa815f0a948be82a7015d05863498f28815f05ac0b0822b015e0cfc0ba84d51a5a062c0c884f2815f05ac0b08ee90d421ae48ea83310756170418581db08e2100419f83cb0e4e135405784a105361e1c2648d9289432b5c6b040af88f21704250829b057a02bc4928983158a084c1be8686815f02bc8a787ca815f25544a4859d015d128648a8939229e24ea0edc16b02c2076c8ea83310756170418584a1098a130c518837d142605d421a833f1eed130e18583ab0662475477486b9098a130c264c59d067e368a261ca791496312c3128fa11ef6290c26187e6898b29ec5658b1f0dce369c7d08ab0894325fc2f48fa112a1076e0b5816106620c2c77486b923aa0eac2e081db0942087429f87b50faa41c42628c6f1e6a2cdc34984c906fa3da2264ca0915b6289a262c4c513f629143318fa114b113168a78fb10c4a27ba250c5c1043a14fc3da87d50f661f8c83884a118de2acc59b8adb1621128653e919b149d076e25084c503b6084c4928915123238ec7e0891b1f42245a262c53f0aba24946378914894324ec4c1892718de32b20b0c16b061612846a8847108020f2c26488190da20cf432d84d317e60eb410584c508f22484506811f23ce0584382879b160e0df466d4b0795963dfc58c4a0d93d6049c67949219bce28344908a2b00ca392a262c8ed098a248c6798980898b36a458385ed098a25e2583c913171a2c1a6d4c919124e457447f44c99aa212842648d4988e2100430b84e107aa131c35889730b3a47aa264cd5108e21004250816b065e13245f982250b721a7c34e86170316138416b83db098e3522264c16b065e3544238840109421322490c47913291f2e48c8927124218943e58f7e8993185c27084c7099214b2679c37d19e5132627083db0022131c21485211f0e13226a8cd51094236a421a865b1eed379e4f789fd130a45744fc4da98cb636426d3cc6f0b3a413c5088d5c9b2728c41be8b1e9aa312846a886171eed0aee34682ba9aa310d430b8d908993185c2648d170a4133f62888d9e894312840b58393006e04c41128dfb01ed28465088371235133e630a87b2894305ac21a840102622fcc34f869d0da2185c27084c707b600442508610995b084c29f4b4b94fa29e428a89fa92f72604285897a958b2b142898517163d256e4bf89519302254471d895a960f240c7bf890a8c8b1b1432245e9928a174c2f4416b82d6136c5834845901221145a58134960f0a945ec8b06981b136430b4b07854e2c1c606816a98cf089c28f8ea0981b13641a64b07847205ac58382270a3e23f647e91f8960f0a6c0b585c1090604c43c38ab98aa60d8475e42ff85fe10024b7c72d095a364a47ec133020e0742466c007062d05ae14d816a9143134c1a6416b854e3bec5ec816a8fb711a423380d923b905ae152816a8ca323f420046319d4a43142ab88cc8ae742542004561936e019452144a182ea43ea1afcdbd1b520b9467d43438aa60d8429641779b8233cc2588db882d70d7c0b58c691d7905ae1af85730b820c2c2e48f770a0610d420087871b221584318851d192a182c4b7816b0c7e194426984df06ce05dc13382730942241c4b58ff112c505de1a18cfd061105ae0b58273114205dc26a818b09e515862818521217e369a0b5c34d068a05ac26a8ac1061233e4606435f8ae60c2c7f981751ce600dc84f826702663784083810902160d7c450863f0ca2134c19b85c9160e182c36487db0802319c2b083d70ce63b746eb45618c161584308867515722c7464a84a181ca32b465e84a119692ae6305896f142a086478187b30e122ae46774c679ace363464584a11a111f6e30585c108e210d40e8820b0fb6278c8d048a1914213823c3ca130f0d20c66338830960f35746428d51094234123c3c7871aba321468c8d51011a159418b4a23960e2e920ffc2bb03f607fc51141cb83f607cc0e54de1857a1ffc15d86ab0d521a340848e3e9bbf0b6c46c8b2f2402248a583c393072a154a50ad1f306d60de44e54a0f8a862c1a2a9ca0f142a154a6ebc47308f225826e3c5150a1e2bdc58483bf12f5369e8c2847912de47126bbc47715d122ee45d847713b926964d589a50a0e269a2f0c5e10c0d21ae06a886a981b3b0c60647db86d605343ed8a92923f11cc48f4d578ba6174451e4d2d82ea279a68bc06f05ad070e0e181bf0411345600692269a0313848048c691c3917862c385e08bd3254449b85e912fd2c1e7ac801e899313842648520906320c418444c98b9613241ed8b07002133fe6f48dd09183477c64c460b91820de41b58ae086c342fc8cb836106be182c85e4cf5937e271c4e883bd139d1f6e2e987da99a7167472f4cb3832213ea597cb2f15fd) (q (ReplayFast.packedGroup 6 0x1262188088807b161c1324011807a437401e807711de10941e1801101aa02e423f8049241a0e642b885c105360a9c11c8f250876306472984311d12238c26c8093023204c46fd891f09a60afc7e1820b0b9a032c50985e91ab5032e30581170ce6144438240778022035405c8049241a00f414d82a704723c9426c92311832181403b81310266041c18a84d3019648c460c8e890c02169423f83990b8209d417f8471086a0e7c0e885cd0416139408bcf350c1501de05c80d508fe0a6c01e8011009208e460c8e890ae2169415392310c0a07fc13a824f00ee154c3008e5309b20e641cf86510b9a10d427a84951b5901de79281cb03a60afc21a8b388093004405c803d00ee012206ac6170079012601e80492462004405c829b054e00dc30b8c191ca6438c68a813102660b4c00a826509a6032e30b801d09b2306474485a508fe06dc1f6811708c613943058151019611e42f480d482a3350c6a58d411962340c6a3802906b5045e28184290a3a2f745fe860b019611e406ac8610779032e1708d32809300f405c8011009201de1fb8617087e0a6c253801c809300f430b8655002202e4843857103aa306430285a508fe394c918829b054e08e47448049072e2e4c16987f503f23d62024c04906ce072c0e9843508520b743e58077022d01262a98d3f19b60b8c697401181720a6c01e90770ae239cc86e80110e9a3064744860124620a9c7048617047a002c7298f25073213641cf86571672107c21a88e30125004601e8571047a002c7048e7320ee0a6c05c8e5304c2004430281531d12032c0248d3f0b763362065c47f244a18a477c80cb23c6352418781db023e336205ccbd90079024e8fc81ab0aa623646ad40758d761a0202cc68b0f5d013e099907907b100f6027803d1c11013e4bc90cd007b15ec0a8803d0876136c1538239053610942188093010e13541fa83e30502013c45f80b908d21c1c235404f9092475404985cb0b8205bc02c855700ea202409a8aad00320b544a88553009e163c6de40759092024c2e58dfb0b661f2c0948631196611a44a882d71b6619cc4b98e871bae2fe202cc23f000a172c008897504a2095c1e08844807b0a9c14d82390af605448ea8093010e172426a82d1007a03542b4827707d61f6c0b7816900b204d416a85531ac100f62bd82a705a2054426d84d50472024c04385cb07ca0fec20f847b050200f4511807501ae094455682db1b3d15ee049857a8b1f19cc27988af1b8e356a2bdc7db219a16442d2885f09b215ec2d0843f084a0f8c2c7829b0cc516862bd84df1a2a04c42d2885f11f216442e485cb017a18b46fe8dfb04720a6c099907912a20afc083810905ba20a430883ed1b5515ee26f81310b4a217c13385910c7e0fbc1fe81b704720a6c153813320f237f46fd801502122d8415f82650af620c46b888050b4116463ed85910b4a3c2a2c8c7db219a137c269885f11f217242e5862d026210ec21a85cb0a3a431411c8d150266041408489510c2200442c8878685b70b6c46c48258d861af451a44f58b8211c420f88e31bbd129e11f800507de0fd42b88617210e306421286550792181441284a701b213d48bb411780fe214408b4861942a0dcc1bc831115691c1636487970432205467a4205864a0812027ce25009d036606c8fd08dab02148be42858d220a122c2c6c90b09176e1078f6e8b6b0ed4430446d871e2c8a18ac0190b6901d64be846c807b021c11c826702b2088403a8631078200f46b88c95004a0c542b285a199fe366a168c15109b60b44290843b086a10a48ea8093010e135414d823901aa42fc1f582770aa62ff2168c43b086a054426d91d50daa024c04385cb0b92135403a897b02d204ac0df8129053603542d083eb0ad209dc2d982d1141e40546d989730ce63a1c26185db0e091c1e27987070ce5236646c8caa92fb05bc422497b87322fdc03a49518b9228bc16982550021247e6fd80f703a515a62b482068c6318c42a88ea48b6716cc81b459187da3adc2c847878b420a0412882dc8e9b0ea491483a68b1f11142b9c3e308cd13d6560895089e71d3423c891f0e990f0642881d082a30f0421f843b02a211b48728131020e089c0e8415187820f8c270846d21ca216c082815109e6132a236c0930fb50f6608284ca878325e42e58573090613340988d15017a089c1e0851f18563d545f184451d42431434f869d0d4211b427a83d918ae18422b9c979011215cc74d81308ae715cc4bc8e01006e02248718b4c8ae702246a743039b6a36c206ac5c10502100402b858f07be142400880d505a6099216ec5730501065e1bc8dae81ab10547ac80d5032e06342a9878685a30e5c6958ac105a2006460482dd060525e604487da92a31d04182492184322c6a460c33523d91876881861d0296228a0a9c5570c6e054a2eec5dd057d22f681482590d56213203ac2210172344c0c5807d00e91abe34f86ae914f087489a47db8fb6353a418c8c1194d1f6e67582e71ac1043608682d686db47148d3895f06da249a2edc4790c150f5e1eb85db08cd1f2e0c6809e8e0b22f466146e79a421f246c046cf88760222343c26d19a1024e04480931c1111ae3438c6906bd09ce235860d0fb5013e2338469009e45da049c08908621094139829b07c6024c6c8468799f6378c2568de48c63) (ReplayFast.packedGroup 6 0x323417ac60316490b1e0ba907883f332540fc8d10850f0a4400f417b80e605ea123c4370af5080e6c6857f1ae90806062889883eb049c4c240f1876e023c36f4093860643dc0494005840200145d08287178a1b540088be7179500160028bc507ea0802002c395072e00145ce908b17a10016002826b0b260c2c100823f072e0bcc0fa8347168e0fdc1f78281164e03c484e892a83eb0014179820316ba00141358593061607d2101c3f704030b1c5d0820316f22d1c5ce834705e907d611f820103ea0e5c1408b2702f62df2101c247000a0b1c5d08bab06a6080c593435397a20d4c7808bab0052091c00282c7174209ac2c083970726021c70083898c7e38421a9c2c717422f445cd8b9d05eb0b8c5ae42c7899200141238581175615941cb8393164e010413688052102006a157c6250c89091e1238bc5055e3f145d282af17422d042d042af974a2d7414382e71741091e1238bc5055e2e6c5e842af973a2d7414382e317410a1e13e8352848f00141a38bc5168e0a945e5856f1ce6099c5a08b9d1f8a2e841798297171e2e045938041048e2eac2b383b30b5a0bd404684bd00522c841b486b3058e2f440718557055e2f02123c247050d0b1e47582c711bd0d4e1cb83930cbe0d12157c005055e08cc1ca8389072e0e4c1ec8ab506a60b1c71886d70cfa388a2f4c4c71805171e23786168b7b32fc0728d8e8b7741d400790e88b6703cc6d245a381460174004450d88f640d2229c41d1eed01a607280210de21be403480071c910ee66ab8f34862f174c15a41b98d86114a0d2c043037100fe0468567097a0ecc2d681a5034200843b887ad062e1af43b680df0e5e0a1c2e985ef0fb207b407d803f1655091e70c824683270ee40c943ad8a1a0eb22abcc550aad0f4628883d083a307440b8c53502e1095e109825681730edc05c4589843e14d48bf8083114d0d0e1b483428b0b08742c2456b96522cba2abc56b0c2d1406333850709d108c628e80bd046110363d78e690f760e4438e82b502723eea1e8c219014d0d9e1c786bb0c4a1a6a1a8c0391c25081e2d18206860708341078211120d0b6664880e51b1906d610e8f8f03690b4e192801a8577159415d42bd800e3aa20dcc08f004203940dc8faa8577233475441d59ca20b647c38d168383010c84c907e837707ec0f981cc83731ddc36c804308a210341e8415582aa0b4a0c9c237216904461b38d9e82170c0c6db40958b760a8c04a91d50f99025604a87cc815f356c69b83511a4102560ba80bd026202f405780950b7600cc30b8b971012394c76f8265010e0072058c567003502be1518d61006616cc2de409585323c9415685bb0476099c15180330162378414787ff11520af415d80950c0607542ab8015020e06ec20c80af1a7e34bc68c8d551a0a1d0c17987310e4a06e41238d53008216240888c84815f02c414c85bb047600cc05785c6816316ec14c823b054e0a8c13b87cd04a23c941338033016204d45cb810b0326070431f84d71dca23842a98d2f1abe34646ae8d591aa608dc2d685630bfa15fc7f58e26838302c4019813504a22e5c0c985530c2e35820ddc675184e1402058c3470376070405888470026035a2e5ce9b1bb60d222ddc7cd02ea16ec1518f010b9316f46b045c7817a154a2decd4f05c234f22ddc0330b6702f45cb44c18d3e1a9c35584c0868f2f440fb834722420a8c1cb8dff174a2e842d0c2e117390d1e002823f1e020a0413382a705320e5c6ff8233072600cc5e28b9d171e2f2c2d085810ac616b40ac9079068e2ef431f83b90bfa42822d0cf0104ce0a9c0028bc5164e2f2c02085630bce2ee4219801b17550b2e26f8e0284ab19b41658fe4828f09540a34591806e15dc87184df2061163e05e84e68ae7108c2b94441871a19bc29384408b0f0504106850d075a04842f8404d8e820134183457b886a0aaa0b5c27702d63d9a033d0d700cd15c60728e7721ae01aa2b4c6d5002113d613e8f0889cb023470a86f50f9e421405683750b8d132e2d685ab1a51130e10e91c08983181c1cf8fac84930924306919c894f30ec18f831d1371125679e8e8288d721ac7a94463821e08842704445a2a63cba0dac0eb113207420a9cd7102a6367a070c1e101c206d21d6c1831e590c261ea8e2484c304fc1888cee83c7188c333848b20a21e743cf87a50f86078c78e414d863a0532116c48b097d033e20884451ffe0f5c1e38674805f020c0188efb01062e2c041822d08c60e4c041802f045a438c85481330d6e041406783ad0d3e0c24776826088c7205c1a4402f806600bc77d42898b5a0a22218c32120810f668e988268783454c88643bd825604a400f8851175d0e668f385bc86cf13046d2435b876a010c36d424b8b02092a041c08322f90c06180863b1ef10c567638b6a85ff339c3438c7a85d3023c81242dd97de390a16bc6eb0f050b56289867a85a71abc26542d197ae37442b18dd282e320540b841d1902a074410a8966853718944a74257841a2d120ffc035047907e61368da283a320540b889d2839725944b3850712d506de1ea89748357130c23c8d7680eb1a4403a4171843a2c2a0a9c4ab1b3105460b88030822f05e401840d598fa0ba48f540cb84da342a05cc3b3076a3712049cb6d1319022629285290a562c1203bcbf517d629ea008c2a50021))) (q (q (ReplayFast.packedGroup 6 0x14ac293911d0a8a159c204808900de1084622416d80662034037816d07fe200c2b283cd0db21db488e867c82db00cc406880b004a06143bd86d90f0a1db4037852b0a4e0f142a28567081210b43ca403380de00cc1f983f9100605b41e6403380de00cc405818502db10fc213877b0f2a1a9c3ab4033886601ba016c06f005a10cc1fb819910161e0c3bc8184805b00b4406806f02da00cc25681b282db00b44068489079601bc21b816d092e1e4c3bc818507fa2cb20b6c11917a6149c294852517b637fc08490eb1c3a05b483084db162506ce21b8c14833301bc21e87c50a5610fc213879521e61d5a0b6c06f16b200ce0378b6308662042016c4ab095e00b424b87930ef202b2016c02d030a1b643b68c2100de05b40198199086e071c5cb87a883332f4c63586ad17bd05b60b6806e805b0664037816d00de00b40b983fd21c61ea20ccc06f101610dc59d416d902210dc5b840ad879a02b40c286b307f6202a056c3fd07fe200a044c43900df0f740b6806f0d2a14ac0f281dd0d1e149423d822f0a922c3a037c1990a4a14ac2938b0900de06cc0b6841d083e02240568bd303d2091c5b884ab16de126c2f48b6707c20fec5ba42478a4a14ac2938b09011205b40568bd3096212bc62e849b0bd230b41fd83e118d507a603780ad16ee12c463641b38a4e14942958b09032202b41e18bd30a3a13ec918844a80df05b423d8bd300de180c75283dd03d202b41e1852b0a4a2c3c0d9844b09a6409a0d9c52507ba14ac1f3869503ca0774347851d0a922892037c1e907ce02b41e18bd300de13e42258601183101be1f381e91f0e05b428e822f07ce140c1ee81e9023205b45e9869503ca0774347852507e206cc38787150ea61fe43418ae106b20a0c12386b500de305a1f8c3e70a3a0f742928a1087cf149c29283dd0a56066458441e987ba07a20f5c4db215107a60cc81e903d50f76241816c83d7149c29485250112104458941e98d3214ac0ee81e90d1e149426984d5099a2c348b489dc833311ec0b6c0ad03d61e542b3819902da20445a4802917a639e43c0876d0eae1e441f387a9092e0f721f3c16d102216445e943dd9d661d3a0f5c16d033207ac2438bd316d21ea430b8bd30cb60b843d041eb97a6204434a81e503ba1a3c294852506d243e430b81c909ae137458c9127145506663e280ad09561d3c3558bd282db02b40f581990f2a0f7440183e10e322f4c0b6874f015a180c1e184c7215e111a1f0cb49015a00a434043dd97a605b4611874e83332f4c0b6874f0c0606644018657204d0666056819903d712c43e24199815a15945a484290f021d5a0b6c4af015b066423d83f1015a06641f083e707ba2d8c0b686990a56149c0ee81eb0d1e14945848191081625c428e81d3226e07341b489dd044a2ba41d187670e0203b40ae8c432439102e05683e10a4a0fc42958b6317a6020c04289dd165a05745ec8be887e3120c0cc43dd96c6120c295852508f60f721f3c19909060f9a1f4c51b0322089c0e643e788f602221f0c3ef03310f6e3299090845f14ac292848308f628920ccc0ad16922034408822f03321f140d48bd30aea14ac29385290a4a0f241ed8a25145a28ac2088bfb1fd90f6e3e28bd30aea136484784ad0e9d0666408852b0a4a0f6c0cc83dd824e28920ccc42317a615d40cc83d508ce488430185d68333108c06c83d707922f4c2ba85270a52149458981990c06175c2b943db8a4e14a428c84cd1452048426d89e0845f204411787c517a612b435b422f97a6108c28e83e311de147c29585270a5214945849221162502b65a4822f015a0f8c40640ad969208bc0568bd307c200dc2bb848507b6004422540ad96920f841f48b2d00420f9c34a852b03ca0774347841d1816023c90a87890df210d40568c1f0a92158c63943db88c2120c20e840b0112105c1ed83dd0cea18a2117c22f0e320fbc603422f97a614a41f8880d07ea200c1e6877b0f0a10943ca85630c2e2f641fb863f0f4208bc40546b791de1d3a1f8cbad08360fc41f986b30ef61e1490a8bb48d670f340c28b3e8d5f433c85644978bfa040c24b46ab8c061ad2353c785242d1a4690b8c0a8d0f02545ba43e787c20f9c60d46818d0239e2212c425242a1d5a340ce47079919f604a8810885b10b43ab41858a5614a40c2466d8cd22b42331c18f0702073a328c4510c19191610d91fa80e701ec03982ce8c77164c0654629803e126c473461186e23192306d04500864442303cceb1b3e12b46cc46058262336a260c11f19b5001600284c088c7001423143bd800a0ef2086c0050219178600285e0838700140e145f1800a21122d0c00513c9014e00280528af7001447d4013800a004a1cfc005073d043e002810e8aaf001471443d9800a207a104c00504110e5e23c8f44872b11fc30b402f806200bc4b64393896233aa1a9c12719d5026e002809b052903de00290a901ba03da1a3c2e519d50cae10690e686070cac8c342cf800a088447b4279858648e2007c00f059e2f2208bc00504f1032e08b83030196099c83b430391ca353a17fc4d5094907e623d844c822f032c133811681970c0c1338e091a0e0c0c1a391e306a60bfc25781f905ea032a1a9c2671e0207e21a3c26f04d23432065c0cb1b290c0e1338c7f192209ac8f18e09190e325478082ff095e) (ReplayFast.packedGroup 6 0x4a409582530112032426d8273108e0264045814b0c2e035c08c819f063e25ac26a821d037e1e5c281856b0c6204b2064c30300ae094c423812b011202640458087077a02f4028861709b6051c064827306010c3610f821d12d10c06094812b04a6022443588470116035c08c84db033e06fc041851109721e643d983cd0a6d06fe2e08bd71fc1032626d80831776021c0288303047e015c12680bd04a60ef4423808b025204ac044886b0132051c05f8617033e13540648b0d15fa2abc31783790d8239a43af83a28193463418f88d1119e2a7c5748af10c46171426580c9087232847f083ef193103262ea80e50b06032439d873f0cce19943f1878f1f5e19020a3c61701ae099c0ac80ad8996331c6678c791992010c2b1801b084a33141f78cca80af1704181861709b623a402b80bd044233f40df81c900a60ef41554057957e0c3418f8acc80a313540438169073a051c02b83011d963db41ef863700a2187202bc1290256015c0568ee4873b05a418183e121290c0e04380d7050102b643580ac82d7105423d844681af169404381290256136c041816902ea0fec1f580d702660c0c0b58033079a353a0b5c16902d60c02181c17524490c06094812b10d6150c16740d781ae183a139c6cd18b108461be84d08403002c45e41e388f208020bdc6c319a505260a4817a801f006400741c1842e0c0a0a3c335028d065e1c285ca82cf0ed40e040e18a16078a067c47b019d02ce0a58300810b1044139402f816626a4092841f010a00bc7698a78816700bc26d8a78810b02140178a7909b626a41b48a65073a1334537408594ca00bc53c84db177e0d3453e8617032d00be53e808514b219a401788b313f50216017808506fe21f443f802f0a6a2d2c0598a450daa050c49c40b3805e3e84042402f805e29940b38a7d01c201262888f3a805f059c0198a7d070a48940178939043a084452280bd0462012453a82ab20b60a0c24a402fa44a0e1404180b3005d084653e8fa114b2059c64b40e181c229920b3c53511e211cc8ab8a6a81c30de453e4085887e29f44fd84db010a02d62418032810b299461987670e2a26a41bd8211010a24e423b8a6b099a11f45378a750282143c07080b4810b145c532837b1866021423887670e2a26a44038166887f27ec5328a7d14f209c436a893888770e14187441788f223a2204c3cb16a6277a0a1c1431cf90e261c4831f20bd0e26540831315410d5e28b8c7484b715342aa825b13d10cae26a88a0838b05040e242f5887e1ef216bc7670f6e4432163c669058a0dcc1ab427f823e04fc31282c5203a0caa101c6690ff6232a0a8c3811c0e0b0c352414589e60484025411584f60542019c0330d563642077c037058d015625d84a4806736446c4820319162f646a3803319c212bc2568d671b160fd421e843b084610241f18cb91b1e35fc0a28d75011e122c5a182d7204900ce2bb820319163c0401b8591000a34cc2fe81f71b1a0a0408a83e3026615a404a8d75003200540838d8f19722f242468d1d052e00cc2d0813101de185c35a80550c020e7a08ac20303ee04546c642038992351c1018ce1090e080c6708d9104fe41da101c1730062099c1fb8d6707fe0fb46c682031b222f646a380950aee32e40988d15244a00140148389082d07b62be81ec822b164c200811519c2364401b8f010aee1644099800517b2006400a8bc90502425430d86170c02134c2db839e822b164c2008d67095e36446c482f50bd2351c08a848682674374099448785c634ca13fc27f0e66364213fc63f04ea342413f8d8d0b02099c1fb8d6700563842242c0851d6d11862c4829d1439114630b8cea88871614903443f8c42199435d816d1c6d012e02588ba825f04bc6cd4113822644e221ccc9d08a2326a21acb51006110b626b8ea288530dec22144258e6a41120a3c54d0aaa051a210c2250cc5107e30b813119d5097e12f80ca882f0c2c11c8275109a3802209c14121fd103610e820f1329102e0188c90881336341378c8a87e713f4729867486a7185c1a941f5824a07d21f8c66111f218cc600428f851e34aa1f3c2c51a790f86127860e87bb047c1bb8cda879f104c4ba43cd92e60c7c0d54367818a06d2006c00d1705000e0018366871f000c206403f800600fa0f1c00303c50d660018e96856f000c3e8426580061c6a123c0031c6108be0018fee83db000c8a641e9800641ba0f2c0030f85077600181ec838f000c37241b380061a6a0ccc0031001061600187fc82db000c3e041459a8e33841018c8b1aea41f43bf8b4281a308840e68b9903f601cc75c40ad82560b3a044c14b059d01be4b780d10e5900ce15b8e5304c900b60018145071e1ecc3d7879f0dca44ac3154003805a00cc03782a300061e8424382e71021000e019806f0546000c01683e516ce2ffc1738bec80672f645e9402d812a01ba001c02d011205b40378003084230f2001c02d011200cc608816d00de000c21c8c60800714ac2948567242e000c3bb83cf0eda41ca044c03302da02240568b2d030a1dec3c2806f087210843488c1e815b02240b6803300de10e42108c1f1816485c3c18779079a0ffc60d408995b22f4c30180890aca15fc1e686d90f8e01bc5e9861903fe18fc133859e811305b403780ad0ef61b643c2876d01121a1c6118bd28113)) (q (ReplayFast.packedGroup 6 0x128636a84a082931b540a441798daa05e2186c6d50619182e36a895a88c31b5423043678daa0d9a049c6d50125074636a81d083971b540e541718daa05c212bc6d504ad0a6e36a829a83571b540d5404b8daa012a2f8c6d50be117e636a8b868beb1b545f245e98daa2dfa2eac6d512010db636a836c8b971b5433944f38daa13ca2e0c6d50d61168636a88ec853b1b5414e458d8daa46522bec6d5222915ee36a895281bb1b5406e45738daa24fa2b5c6d51039155636a881a8aa31b54499454d8daa24a22a2c6d51255150e36a89148a731b54497452d8daa252a295c6d512b914a636a89568a4f1b544af45258daa256228bc6d51259143e36a890489f31b544a144f78daa245a273c6d51279137636a894889a31b544a044cb8daa2512263c6d51261131636a890889831b544b044b18daa244a256c6d5126d12ae36a8946894b1b5448744a38daa242a24bc6d51205124e36a8910890f1b5449d44818daa255223ac6d51305118e36a894c88ab1b5448e443f8daa246a21cc6d511fd10b636a8918882f1b5449244158daa248a207c6d5120d0fae36a896287cf1b544b343e18daa25a21efc6d5124d0f6636a8980879b1b544b543bd8daa24d21dac6d512190e8e36a8964866b0e3419a42f3811e42440cf824b8b561db43bb840f09c61482022c2f3008a092a1cec3b31e1a31c21c3c31b063e00ba068cf2f0f6a38340684327864e3bca1afd1bb1f4d0d762fa85f902d90d4617d86f285eb170c17a403f811a159c01f8fe0868f023c07e8fdf0e6d019e0338e76868b0d142e091f6868b15a46e140f79a2a03da19cc011226d03561e480d483f734540fd424d827604f437040d7847208ec12680d6866b06040ee416182c221c2195c3870aa6336a181c9b1023e280a180d0c313a50bee2d5857f076a158c3de8043076a1ddc36b849311624092168c03711e50b3e338878d1cf90b2e1bc89aa852b0314432419d8a4210740ce428f9eba1a12146c4d908a109ce288911f07a109a60928cea84b70a2c5a742598cbe11fa129c3471a79062e098818a847b1b143218ec70a79080620b903283f7055427041f589e619cc0ba804a83cb1f542e881e4836b031c23a81b483cb1b0c2f741cf823a02620e6c43518f507260988174837f0cf44ed41bd843a12020c7c6890d2617ba0c6c85b00220d420c5c1f519d505e648a89370a2a24ea0bac37d0981052612b8921173d01ee00882210292163403d885882d311dc7364147847e18ea09ac13118f504b6213843308cd04ae334837318a104a61bf83aa8227473c648410d8ba21b2422e410b806e2e5c00890e28213179c6d140d79fce0a3414740d582124394008813481a3402c7c940c986f23aea059c325005d02b6112819108aa02540e7409b9f0e122467840998b063e04159408988f600ca041c4790a72079c432407d8fc60792029c0bd09be02643d5875b09b6020c02983690022088404481cd226e03440fd818f031a3ae457b8ad31caa40641618abb1d9602cc12d825900fa15ea044c4db15fa02643d187f100a60da42818aff1d3e199c044409989b62bfc26f80990a3a136c57e80530132140c041836915ee026c569838300a5026e3338e9f0fe21d4c71d87d71caa2aec4ce8af08133136c04180110442073489b80d1031e2bdc2b58a6315a61f5c57884d715fa185c1918db68113147457b408389b6014c1b4801104422bfc04c81cd226e063c57b856b0cda2b4c041808906722bf474f87f90eba1f5c89d8af1091238741f1852c81072bfc185861706722aec0418af68133136c57f805301320d0419a8afd157638ec1c18ad28133147404c84df06890266029836909b62bfc57b86670a060ce457e8e9f0ff21d741c18ad30fae0cac578408995760d741f3408389ae13dc57840538022279c0c881d30a0608840c58ef109b6182c57b8ad30022014c26b865d15e2128c76f848b21d236fa029caff0cde2bf430b8e3b1d3e2aec3fc875d0fae44ec57884891c3a0f8c75f4051982640fa009d0dd00a2489419d8e090662004c0088221070a0bec26d819f23f2406c28e80bd083a3bc408684d508c60fec1688d3d068e330c66d8db9095e3f840478dba80a3489419d8e090662004c0088221070a344c17d84db010647e480d851d017a3bc4086817909aa118c02884010e4e014c56e8c7d01aa0394262802e80a70e141af4051978e15bc1f58dcd09cd004e00880130d9e4892009c38523f100460088051025204ac110823d012a43342a7805302d2004a029c12900a23824780812b047a15440ba922500221a8c0298ecb1a9e380c216815280a705d4912812b00a208f42a8854f0a9a3c0486680951c12004409482211c72210410482cf037a063408982ab052a0804165810a802707240e182ab0d1a026a008c175244a020c008838300260254155401389be185c0c7805102520884148884707b2004c02981591a9e32546888d7d1c0609a417882230e521bbc7048299215a35c40148cc080a305d491284df0106004402880598c2e3692028c05100af185c6a7405186060144043861701ae099c09584db02b2015c12980bd108e0ef4044808b013203240968059015904b657f831f163d01660648083025204ac02b830304a60224435824d047e136c139812d1622260c559805922c504b6041830300ae) (ReplayFast.packedGroup 6 0x35842b480350002368c6758d710bce00cc2b28cc1034e3f8404784531b0d00ae01d806705860a5c1b480231ae200fc6d1856519d60a8c69385ad1ae200ac660804d011a1dc47f08669035230dc7028e8a80cf0a5c6938235004635c401f8da30aca33ac0158d3d0ad200042d6803519820134046877105923f8435e85e3073a06a40f6404d9ae200ac66081270ded00fe01f80010b660a943ed403f804615bc5c0804d03fe330464a85931ae22f3c6758c71007e1dd469386f9052e35840d383fb18c600ca026cb81192a008c6b88ceb04ce09f413b8d4f1a22057402085690162000201dc5690001008e675810707f23254011803b1c1213d41338277006a1f6c6a78d1119820a9414b815d05c601046938d3d009a106c019855d00cd01362b683f9192a353c13d8d270b5a344402082331982008c0268d871ca20edc6cc80fd068e237c6cf842f0ab9041e6d183ef015f00cc04ec56900b3179c0004035813a016414c8035054602bc083812d006602f429090bf025e171c83a412fa30a11e41b6412d886e02ba083c059015e0a9c00082a303ee041c6ae40af825e0164299809d054e00042bb80350546025409680bd086600cc05781f71be902be01980af0cfe0b6c2e583d701b22ab2097c059012a109c215812d8d5601ba084c1091a3504466988d35095e335a084cd1f095e3352057cce505ca34da04ec4d90c2e016602c84db017a016414c803505460a9c04a809d02223ddc303842708660f8c17f80330b96113c09680d9045e02ba04ec09505460a6405e809d00b20a9c0008035086e00cc6b0855323aa3c240844059817a016470480951eee01641538001032a368c083c4370bce00ca02cc09505460a6404e82a7047601640838f771ac23af42a98e850a4210dc2708f7d093200cc0db81f4820f00d404a8427087a10cc303803307c60fd40838e8503ea13844ba849d08d502be05786e6820f154c6fb409d86c23af421e860680b30a64151809508de016421e8ab91ac1016604a8f7700b210cc0194059854e0a8c11d8035012a11c402c8427017a137c26c85a507ba0f5c06c8aad05b604ba02cc2a3012a05dc1518299012a47e41a1401d8ad20fd40fb8095006e13d42b78033020e14c414b8f09003a37846a78059089a305c87c810b029e136c1004059812a113422380590139041e01b84f5021607dc2e4409d821600dc04a809d21f2372a04ec01102dd016691283af0b4500060008045192601640b9848480b3011464983f70002025465f8d6f0052343c1ff8da101963ad431f8058808b3694865824d1b4201146b7809d1a9a30843b786dd04de41ec6bd8001012a32fc15d83e50b7902760228d6f0002025465f8021006e09346d08da51e0212a41338eb51a1d011604e80451a990276000810b000206346cb824d1b4209bc2bc8095197e008401b8d3b046e040c6d283ef07c604cc01985bd1af6041c328835b0c1a3614046844f084634941f9809c84f70c2c126805b00020a047394001800201165ec8da4800301146498d4d000209bc154400199d201146498d4d02ba008c13d83990eea1bc485680011af60f942de82a305ce357a13dc27b07ea368213dcce9008a324c0ae802307c635ec85686e90dda1b6437a83ef00660d2c6c28427084632fc2de87f31b39011613d83f7008909ee13d8da48827154423c8a6c84f7021c83b40458062099c6b78ce907fe368413d82751a9a343c1f68d7b008a1ca43b98398808b01141118d3b05e239442578d96873335bc674802b1b4a07dc6d08ba307890aa66d0824d83ee36920fdc67509fa108c61241559c12111a061c0c301d9014e4e98053143904164d880531405035620a833903a100e686e84710ad204c468a90870b1e43748438d1502622f64780804b023215d401c90e501aa0f8c0c68005020a07ec0aa83050b961bfc0d58379063a3b743608398845f1aa427f82da819b1aec311841301c20aa4808879b0bc60332048c5d3018a0e4410e90ed0c32278c6f984610f5e1eec02e80611cd23a0c2c185ad011a08bc048817f114908be11781c7187e0934394417f818a05fa144c04104a905fe0c0817f013109562d6808d004201b443b86e90dda1cbc3de84e504aa0a2218acdef21da1a5c18a44f388aa11e450e416f82de17c21eec04b09e60f740d545858c3a0e8a2b0c5850a790146362805084d71584265404584d60112139c12504e5148e23d85228a9f03cc64140ad8a3602b21e7c54f079d05260ac81488b6715a42d943678a6a0d9a2d1c5690c99162603085a284070dd4101427f862609fa0cbc013032d038635d80e0879f156c1e740d7866e035a230c479203e226220ac29d0b121054230461d89160faa30cc47911a6481a0d8c1b103c206f2307c60f063a0c4423146018c0223e205bc0b719cd149e300861a89033bbc06544759562281c1be8c8487bf04ac50343d9835e26ba0e0c4d914c506e6191859d03721a5c618413f890204fc30c84750fd6189470b413f8902186423a83690ed204fc1e6872b03820f6426d84b0827f1c5c09f83d9070a0dfc1ef80170a4d04fe38687510902186423a84db096204fc800861d1f060f7a30ec381058a149a30cc31308e902de05b8032882b086c20a41458daa051207bc6d501ed06d636a81b48c1f1b5431a41f58daa07d2100c6d50401)))) (q (q (ReplayFast.packedGroup 6 0x36006843909621af41be807d094a095c02781af0a1e0dfc76c840e80fb00342d081310519013e2d08604801b12c4027800d014d013e6ed8493001a012c252400d9da612c4207837900fa013c00683b50a160bdc267858c801b12c402784cf001901f625886690a1e199c1da8137070202b2006c493009e04dc2878e3b092e11f45c880bd0322089c0ab82090a360fa400681eb22063fdc06e404f826e143c334804f081e0e2c35e84a3113e124c311817f076a11f4262858d0ba201f40ff417f8a160a3c3eb415188e20cfa09bcc67014f013c2078ebb0949013e1bc840e809718fc29a84e1009e08bc09b80a7240e1eec3b481b91c42012c4cc882d105e2b0c5ad837f1f42110c4c3404b826e06e48cb8e21009e0464025851d0841012e0e1863f009e185c09b80a7240e1ecc0dc91970f32122402584b30a220542025c535009604642b483930a3a37b46f2856707ca0e4c1e180471bb2329c1fd804302fe13c20e1c3d50386088a0dcc0a7240e1ecc3f1820103721eec3b4821d0c7e185c02781190d8a34f41298e4305c6075a111c0a7240e1ecc3f1820103721eec3b4821d026e18fc30b804f02321b148cb82dd04a60c2c0ebc8670742191c4eb859d065e26aa053c1370c7e185c0278119045e12c421c80a70f621eec3ee87691586103c0eb82230a6a012c64b850f006a16e2111c22f038610e20ebd197076a094c81e40a7896214441178439026e122431f8617009e04643628535014e14dc0eb804b0386465c1da82531e3a3d7481e41c38a3a148a09bc04f023208bc3628535026e06e418982af0fd21edc90384b10872144471d8fdd0a6e143c0e88471009610842dc83d5085648820dcc22f092e262441b8839138a11e41268c97137e26f41c081b8826f38748d183d5009600ca027c255009e05c429d87b30f5e1eec3cc87e30f161da425b8201091204dc0e184b11586103a0e1c1c3158626fc31e81571c3a0f2c5a991af1399070e12e89c482a309344eb41378c7e14d4270404f8c7e14d427081370962095431f861719d604c4362804f092e15ec71d8625055e3f7428787df03b21d2c0a882fc809f04c41128d1502ae013c29b8c970f66143c3cc883b096e122470e8fa107aa1282027c63d0a6a012c1ea8037009d04de12a821d0a761ecc3f182010d8a1e5c1d9847904ea325c09b8837137a0dfc0dcc443044504de12a827508f2087429d87b30f3212dc24487b50faa1ebc3c587e30c7e185c6758d15026214d411a84e10c7a055c70e81c3235e0f2c2508b53037204dc4d1427584aa087429d87b30f3212dc24487e304021ebc3c5863f0a6a2714270825d8c7a055c70e91af081108d611a8de484ab18fc30b8ceb0262140c28884b1049a030c4eb424d863e208211ad1a309c108be093863f033e107a111cfa11359080618982ae8317136430b818a83ff188c7bd405d818e1744365821b07161d9c3af87650e021e3c3ea816908be483c02e857f0b8a170c850859f0cca1f1c0b686d90c4e0f4a0fad1d70f4d07b62e9873f0fb2160c2f7823f0b26074e0238280838b02f419c41b78b3209520d3c5c3034e1b24390871f0de21b8c0db902d037a03047e441b79cfa1ed43ea8e0d0f5e1e2c10e80a504ba2d4c65290ad02d106b61c181ac832b06540ae419d82364342061c0bd044a004c1c291f9006e23f2037c19d00dd017e02f80c2835b0a2c0ae41a986fe47520d3c5950b9e43620d2c5a90cce19ac3f7402d8f661e7c7bf83cb08d2119c05f86a90059065611c828682ff167400d416f891605ba0bbc51d0322074c27d818d089505ce0238c8282df1e6c3d182a082bb00d4155414f8ad21132067c3e109c604b457e84791602033c50f8515029e0ab40ae8ad515c60a0c67b82cf204505760a780cf143e096c093867708a1053e58083e1025a2bf423c80cf143e30a43da87d50f621c443d78e690a2a1b2418688d711aa2a842e980c5052a2d5415990710042028c2d6814f069e158404c83690239053e55085d316020f840968afd08f2033c50f8c290f5e39a428a829511aa235c5aa802101461ed43ea86c920e2031415985ad02fe171418b8041205e1d4c56a85bf050a07a2067c19116020f840968afd0a3a144406782cf080613ec05e8489067209cc4ea40cf8a3a2bac3b586a9017a033a097c12705a904b61f0847d15d611dc05a41158ba6145486a411380960c740d54047808e099c0894047806a15a41fb83ff022a011c02c8d6c808f04542b48113010e13241f683ff04ea011c02c8cbc808f15a402c80290002011c6bc8d0d0ace39e43b686d90e464404111847705e2183c889857b1a460a5c237411587fa00ca089c3fd006643041ff80010bce41dc6d140b7864a385a058c011158d02362ad849f083101ae04a844c803b0ffc1fd801c80d30a2418b4067842e0e943b1870910d22eca026c125063a071201fc115004900ee0658033006a00fc04e8d6d0ad200ea01fc823004b00cc2b480010bce00940198c911ada00d45bd8cbd019634341f182d9008235e40358571034a1bb46918d830dea0a5c2118c63068a06b46cd403b8002159c01985e7022632f416c82bd097900962b480010066009473c87750df2179c0898035197a01a46318159033e047c09880b6804b00a4012803518ed00ae4fc84790a85008e011803f0056) (q (ReplayFast.packedGroup 6 0x33b43d98749033e22d4294825b0bd20b0c09382ec810b1ed43ea87af1cd2037408c84d1010a06ac2608e5f01b7051c31740858f661c2406e829d0166104423d84d3010a0fac016818d08c6423400640cf807e11e401f86c92212037414e853f0f6a383407680c5019e2bb47ab8aa2819f037414e803f0d9214fc3da8e0d01da03148848119019e022454c40cf8d92442429f87b50faa067c7ab80d3019e063c58a40cf8a2a14fc3da8e0d01da44247ab88c3025a03a405280c100be1ec4388859b019e0f143b6811d0dad034e1b48bcd159d033e28a81270f2d00fe02980dd18be0f9c08c89d300ca05cc018803f033e0c047f98c7a80a7137c059403f81ba02cc02983e7023201940ac8c5f02e6033c069865f04d211ec01f40cf87ce08540d58ae91cda1bf438484d31eca2bc2059c0dd019e2bf408c80b300a6192c1f340b3819e037408c8afd0b3a02cc06d8af101ea039c0bd818f153e043c3f4875d075a3d5c57b410f81ba033c08c8afd01b62bc431186c30b3a1902073c6c30b3a039a07ac6c30b3a2ba465280e78fa61f8c09e40db819e037406d84d513a5036e06e80cf15fa046405981590112043a067c0b30232036c067859d065a1112067c0b301b6086487687b51c1a1ecc3848119019e235446b83e100be2be4032884b0a0a03a40f380c10106039c0af40db8d9202cc08c81230236033c46a88d707c20c3457c85051cfa1ebc7d187a3154205442cd859701ea052c26a8af30fae122c56a84bf0796058c57580db1c4a228c20184eb143d058e24585051cfa1ed4706805f0faa1ebc3d186c91cda415c167920f00c6023c0d283ad09da061c86840f58246046c1f080cf15f2141473e87b30f3e03d20a8c3e1019e2be42828e7d0f6a1f543d787a30f661e7c59e818f15d6036c0a880f5957a135407a8af282a3033c57c814b09aa2bcc3eb83ad15aa228c50f411b8246046c0a885110799054636480b310261ecc3f181190b3a04f426a83ea827b0c8c324411b82360462096c0891189048e08c89d5001a046e2ce9208821f0f9c4e9870315d103862ce90d50d2e08f2059c119016611e41f0859d01c2303c22a8647017a1f843ee83cd0782082c0b88011231214a4078c66906e620aa070c0b308f20f8419181188167037408c8afd06460374070815900a62bf408c859d035602cc7eb8af10c462dac23880dd03563f5c5788f5715ee177c0dc87de8167046406e8a9f01c2056402983e715fa1b0c2ce856909aa2bc432487df1cd23a0c141815d06d202ca070c0dd07ce04645d389d300ca0382073c1230339037626d80dd08fa133422781510232039c07884d907c103c608c815101ba113c266847d01ce03c426c89d481e303c408c815101ba113c266847d01ce019408784d915f1043e08c815101ba113c266847d01ce199c285848b0b0e136450f82270a3e011c65180bd218a06ec08740f18232054406e844f099a11f407384d915e5039e35e859d025a05bc46489cf15de0854032832d116e199c28581630fd21f84091811b0e161c043ae87dd02ca40440f381df027a039c07884ee82df167435e86231c7a19044e887df0a1605ba096c3eb0746033400640e1869a05ca06ec047099a136c26c81510906046407080dd15ca2bcc38189ce81bb0374575812d15f2275423b86670a16019464f85870a3e287a06ec6bd0b3a38f431189cd0c8211dc06e40e1899a136c26c81510d7a13041f583e1001a17542e88623028203848a083a300f211520a8c11909b605420dcc48b0f361e8c8e884eb0796100c233415182a213645804151899a05420c6c1410242057a0a8c9d7079a38f457a40798a3615a424180bd1eaa113461583e90d3a063403c41198a72046453184db134208540a886c3099a45ac52f41198a6a070408c8a670a2a141c4f98a6103d62d5a08cc5390232100c1678a5d02ef11e4044411994ce14e473e87af0f461ecc3cf815102ee298408c84d505be297a08cc1b913e602f40a889a1023214e473e87b30f3215a410e86c3019a18e414f84b714be0f0c52484892346111a0bbc1b913e607041b48569017a05da08cc1b913e6046409289a10442070405e918916ad06e60e0819f185e07041b485690372057207dc0df038e056c07d81fc8383070c2b4853902ba06e40e08a5083730a0c29c828b037228ea0e1c53908f208740a8887310ea070c1c189f314ce446c28a92350b8a0d7c332808914ba069c16741c394a214e40e0c4c314cd054601781c1113e298c0e18a510382299c0178c970a7211e40a88a62838300bc29c81c314a2299c4f992190381070e53381c303ae07940f5ca630cf214e43b5912314ba100c08641e58a72075c53184790d7a070c27189f3185214543d787b50f1638343ea808914ba0b3c9078b3d16a6415c17485c50f061b7471341d789b200ba0e1ca670a72075c53184790066070c4d0853914c611e43648f270f5e1e8c3c58a610a0a0854439847b14ba0b3c3049109167a2d4c203856300c2389c17d87c683af075c63389f283af298453386670d7a14e40e189a1042a060c2a441c389be00ba0dcc495240d05fe23d85a282af04c41a94137841e083400640dd83ca1f9a059c1270e8a191a056c50d07c607e2053c321016501fe23c906680fb10441ea83cf1812488423384990936175c103807f2175) (ReplayFast.packedGroup 6 0x260038541015d001e0048033013a15a404a80090066011c00e80250002324465e8d4b00420b640038d6d07c6108c6bc88c71b05001e04a8cbd008e32442b384bd000e19641908ea8801310bc04a80470ad2000400e80091ada32f42b38063005210746c14009885e0f9420e85691746025402380010172002404180630eda017c36c8c89208a35ca041cd65190e32d46b185ab011e1092004c0b90ad22e8c0858095008e00040418ba91aca321c65a8d631a6216ac010808f0afe010c22b8459046e021437980a92122038c0cf85e50a42138c17487890dc6002438f810101fe17ec2fb8358810b08dc021857f0db21ef40c9907f0be635a425d8ea48107025402385690002018c3b7805f0dba32246b9857f0086361c5ec8f011a8a099c169859e80c731c43d68c7680bf15a400085ab02160254023876d0db200a463b8caf196e08dc2bf907f0f7a12ec2f985fd0d6a3a9466640298eea1be401482f280a7147c2264045804e3c142fc8b5314d100fe1c380278156021401f86c901ba009c20a804523e23c0c059811900a6237446d8a2115f6020c4eb805f09ae2bd202fc7b51c1a017c3ea87af0f460eb4275822d031e19ac2d7859b0b2e058c2da4053804e011401f91f1023202ac0318a1b0106014c4e840638156021401f86c901ba009c20a804523e23c0c3da87d51c1a1ebc3d1878b01660464058885d019e100c0608a1720ae44249078b3d16a6101c031809a819f199c7f1850103c2122c4258a1909ae2632060c4151e063e8c5018e25079608b41ea8a18816302cc26f803f0d9203740138415008a47c478187af0f463d8420191c7015602143da8e0d0f16046462384910106210c7d180b1139e273418489b08163415c8848b3d16a6101c05281668107019404140ab807e1b2406e8027082a01148f88f030f621f741e683a308aa199c3fb4085807e1b2406e8027082a01148f88f030f5e1e8c05984f308f20f341d180cf238d009e022803f016603740138471035611e422786c9079a0e8c0e58667010a134426f85d303a23c0c3d78e690f46134c1f58585160613a478e87c903c20aca042c3a30cce41ac81a8c4108060f2c1f5858511ea13a40ec81f4804f011401f86c901ba15a408c8027079a0e8c0e585370f5e1ed4734878b0f461f5404280b1011213042e88405112e165c01980d5018202f43d185550ad6067c0d68529071a44ec1ae87210df202ac65d842f1969035608c80db09a1030601380bd02320374059803f0d92067c1e680450746072c29b87af0f161e8c05883c30112130420387b50faa02147f080c11e3a033e2698584818305f40c4852907060a2c3f28361021614cc56e40b19ebe07847b1803308f61302013c027007e02cc08c80b101122bb2058d2070f6a3834063884b09be275a013c045007e2ca408c80b3007e011401380b1018e022457340b1a40e1ed4706884b09be2742013c03f0d9200fc08c80b3043a481c3da8e0d00be1ebc3d1819f006611ec05881e103ce03040638f1d025a230c01384df1399009e90387b30e120874032815f0a96009c07e90d08163481c3da8e0d0f5e1e8c3c5821d033e18640de884b00c6137c42189cd021a182459e8b53080e026e1a89090810b166c2e285ea80ab14740e24045807e011402a809b010a115428e80bd0a2232ea042c045010a00fc36480b30232019405884df019d034e05e8a02819f26c423c83668163021408c8065007e011436480dd00a606d4067409b810a04641e6806500a6275a02ac045007e046402a83cd01aa11840638f5715d9015606e829d008a00fc364811919da0154816809b016206ac7d18a98816305dc01f409b807e011402a902d0a2a03747ab819f0d9206ac06981bd03c2276202ac03f0a2a037414e804519da1ec438891b5033e0214364852901be00fc67687b30f32037414e80e70356104404d4045810a00fc36480dd0ad202840108055008a02c40cf829d01ca039c0d5847300b205fc2088f4907ea360a072c03f0232015406a80b1010a1b24072811900ca00fc67680dd053a3e8c02989b081ab1b241e68aa3240e11e462740b1810a03742b48055014200fc36480b108aa147406a80e708e211240d540e789a2174c01f8119006614fc8c0847b0f5e09b434584c08163021402a802109c600fc08c80e500661b2410e853f1f4602c423d8a9880ab014c02a40df807e039c22a40559eae03740748415055a0214271803f0d9204640d5853f0f5e1e2c07a806501be26344eb89cd1ec614543048b53080633dc1748b3d15c61e0c4e3877904b63e1c02a907e81eb03740d58085007e04641e684550bea003426085d121b209bc2f640e9810a138c01f86c901ba04640cf805301d207442b58555079a2f84294838d0cd23d5c05581ab09821bcc29f85d10c121b643bb87af230205b42e285c305d21e2c2cb87bd096a116a074c19f0042138c36480650162033e7ab89cc816308742e8845d0c120f6c1744085823200fc04280b1019e03d43649109240e11e430c87b30f6a079c3848e0d01d2028428e8f57067210c44e640f58d9244247ab8a16819f00fc0588085019e03d450140cf807e02c40678aa301eb031430c40cf808e147406740b1810a00fc1e68455032202f428e80b10062033e2888c8e810b00fc06783cd19da1b2404280e7879a))) (q (q (ReplayFast.packedGroup 6 0xe602186bf0062005c01c804b09ee015400681a9035e15ca02ac6bf0072012c91a84f6809700c400b8043244a0cbc2738cf90a75010e109821f00a613dc00984d0802300c400b80430022012c00989b9244a0c2c197915d150d012e0088aa106f20e5a008c0110096087423c8055112622444d88f2f0f661ebc3f1878b094e222c06883151f622a6c2cc85950d2e188479a85c30e3e1df483e8b53153211ec1ea86171ba90156008804b094e2082008c04b008608740188017002211e402d8055240e1eec3b4806300ca0e245d840658062005c0318b351501018e0088221029601cc8f6405b88f208741858e991042135454d404b8086004c0254055817e22fc02d86188097010c10e847900963cbc19288ab207611147d887af01a216642ca86970c421e2c79a85c30062005c9128033065e2224443871f08f61df4541907d16a5010e021805480bf01d405b405588f2215c10e92070f5e1ed43c587a31c1a1f5402a851102c200cc23d8a0502d2415c5a986710042023c04d405588f21afc2f780890bfd010e0218271154211e44498515112208741be923522360d7c01f85c50cca069c1678a9908f6104430b8ddc8087145401880171cfa48643d8871100862a541bf81a9137208440ba8aab1d1a3012021c22f043a145423c837d06be199488d85c5246a4864021888d111e069c01982cf08f62a32021c0310352005a01fc07f153900e628a850709ee08c427c403184ce00e400b803100b600fc02180cb1dde00143df404380722d4477c8064807f00c401c8017007e010c1bf805f00c6015405e85b921f62d92031c0391d0a09ac00b806304b22064240406380a6005c28a8063001a26e423c80e08087005c02f8017007200fc02180551bb601ae30b8065800a008a021c6bd026e010c1ec8063826e005c01c8065023e12ac3a3923509f22254135405f89ba01944dd405589ee01944c3404389b209ac2f68063001900fe185832106460ebc912800d136e26ec4c389b908f2426c23f837f135d00c601c8017007e01541bf838500be010c0188321001a26ec4c38063a43226ba018c0390062005c64183331dde032c2a78f0b0045010e018801700c60c8c021859d0815017e01c8055070a0dfc01f801716a2011c031832319060cc402f8c9480c712ac6268a0880ab00e400b805516a24194198805f008e325202fc0f317aa097a02ac0550062017a02ac0390ad205740cf80bd002600c47048c771be2321c7f080bd18ee004c045808f1912428c2dc8b6521520b42029c21d0432003201fc03f00720dfc1c2805300aa136c02fcb5f0269015601c86d3216200c2029c039002e281c0298aaf186a1674191805500620cc40b9405580863242029ca930072005c5a88435136e0c8408f8c83039a0ccc80a8a85058a320201fc0391d0a00fc6ed843508e900fe01c8e85002e2abc2ce803f136e00c4205832d0087153c64a403f9d0a004c8328a0715620df46ae80f31ac100e601f8039004e010c26f89b7009a134c5534043807e009c00b80430636395c3b387b709be13741e8800c8087009c00b831b104100fe021803f002e009c02988210955014e10f859d06520f0441084dc8087009c3658039002e132c557821b0b3a0ca45d887630fc6192455384d5006226dc1a683268073136426d834d004e005c62980310052120c01a8a4d001a12ac27b87b909b900a62b48483017a382402940178a9a005c521802913da136c01c8031008600cc26c803f017a0d347474043802e120c52140298052009c01cc017148613640178a47112a133426d8a41147e03344cd4029802e290c05a80171486291c61987670eba153423b8a3d099a11f451f8c471481005e5238017004e153423c8029005e01c44cd842913da00fc02a916f0fd9005e021899b0a9a11e410e86c9007227b4289853d0f621c443d987990a6a005c0938a39036204a41bf80a1014a028c0179209097216641e183c502fe291c30b8a3d07720df46e0824b0219010e2a68479043a1b2401c89ed0a2614f43d8871102b204c400b8a3906fe05d4523403d800a336201cca470026266c1e887b30e1200e401dc617000a09a201cc01313360e142328261146d00a601480270192291a014c6d117e62d44523899b0a9a11e44f68429004e426c51c837f02b2072200ec5d11c35006e18d8026803307dc0114015800a22fa004c67114d1001e54f8aaf01022a9a002c007001200dc04a8029000a00541f2856900361ad409990dd003204c423d808d1665006e00e8ba3008e353c64a8d7d0afe010c00d88051ae1006e192801b1ae1007602382671e02353c1378c94802b001404a8007029d00160148095006e011c003801d0ad20fbc08383c70b2200cc01d8c0d0c2e1ad40028133007219543008019002a02b45e4803c805303bc5ec8007008e007401283ef02a500260238009000e0fbc0148bd901de054a014c569003a352c00483ef1ada025464880010ace018c3b687750de2042c69c802907ca35e2014c0430766007404a8cbd004200a40ac86af1b4500a600e8095197a00dc83c82e11b2a357408182971656348a004c01d1922001c2b48033004a352c04a8cbd00d60f8c083810b1af23c0469c804304ce15c41708d23052e3572003c00709b2136c00e8541008e00940048d4b075e025465e82d90b19) (ReplayFast.packedGroup 6 0x1a7c7b6823f0072150c01ec5831e7a481a01cc5d3042600e42438a5b018a06041c792068073084c2e985150a761ebc73487530b0630dc28b4037800e174c009839113f229ec35e803706622d44832880f005e0dfc1618a5716e6092461b8a6d0eaa188c0c24037949629ec0098ad7006e0dfc094802f0072199c5398c051386075420e84110c2e17046de40398c4a29ec35e84ad0ba60e44001816d0e7a1fc47418e9f050642fc4fb403796a2312a00bc0691d050046008800d001e269c23c801706fe10ea00bc011001e005c003403185ea1bca00bc017001a269c23c88351066030c5fa8143061d005e4d5800d134e20d441985031cfa050c3d8899f0fba03c2008c00d006a004423780470472185c2d3802308f604c411280f68023001c0078569001a00041b4837f070a004400b8479006611ec0188999131e262c2e286690a2211e42e980c516aa435414a8bb706be4462018c00d08f21b2401889cb030204ba018c00d08f2174c06285c31852145484d87af0f622d5414a883d107e39a438880a3014a073a00bc011001a174c062839113d626544e486bd0cd2060400b8317047e00c43ac8755066a061409c861f05f22704197830680630b1c82e89c105860cbc1d84017830219a439f87390e7a0cd43aa81b302720b1c82e861f13820b0c197830480231034006400f800e1b4c44a84db216e3d542668503001e13644cb8825132626447fc85d30882262a007c4d902ad001e00780071ff2012a003c00f099a001c0078aa30a6a2a6c0088a03020a227c03c8aa1019a2a72008c0071536003c55186bd09a2083c00889b109b245ac550401189b6003e01b804309be001c00b8aa3006e134423c800f00920e0c5018c290f621f743d987990e921c241b483031362157c28a834f04e62cc4130882b097219940084017809a003a008cc710eda0bb407c82cc801f00dc01880170072004423780370072003c0038011007a137c4d8403d800e134423c80a10abe034a007c0370072012400885690062005c01e8633066e003a01ec03700720044018801708de00dc01c803d000e26c4540831122b900f601b80390022001c018801707560d04024807b140600f400384d108f20df4093803f19b630144e181d51bfe10746de403d807200dc0088031002e0d0402485690c66003e5c2800f032900e60038aa30062005c2378037007a00e201bc03700ca018a01bc055000e2a7c02584cb0062005c0d4803708de26dc1978039042a04944278a8480ab001c54f804d86fe012a01bc031002e001c54f804b035226dc1bf856902ba0a4491283a70752281c55881ef0d3a05d41b18037091e23ca003c007009a00ea003c04d0d960e6c02a80070126261c253800d1372010c5d889b70ec21f744dd83bb136a120c23e85191f2226ca003c4db009a001c01cc043155d001e003831f009a208401c400780aa0c7c1cd84150d960e2c01884cb113a226c503824106ee1d8c3af87610e921f7455883bb155201c402d8007154a22e46b580a3014a03ec17740078736132c0268031002e11ec00340718736132c0268031002e11c423b8aa5000f01f4003405b83c20c7c12087630e920ddc365864503420bba02ac04d00aa136c02d806380862ac202dc4db009a0e6c00884cb09aa001a02ac04d0736129c00682410ec21f744dd8379009a010c4db89bb073601e481e89b4809b015426c84df09a6016c4db804d154d016e1cb882106f20c744dd405589b2132c26e84df001a0f444bb87ba8093012c024805515460dac02a804b15460e5c26e40558092012c02a91bf09a10156024851100aa0dbc62440558a2239f43d887dd009219a402591a11055012e024805500b62d4403180438086012a031c031002e012402a805b1f0a1ae47cb80131562132c503820f035d016e0188017137601c403189b9136e0ebc197805a80e3003426c8ddb136e48644c3405b8062005c19d8e3b13590156024805500b601945598ab10062005c7698a0b075e0cbc13f8a8880cb1364558405b80b6018e01e804a80b70154024805b0f621c440188017067a489450585130c21016e90384dc80ab0154018801700b60894032922520aa018a032c2250062005c82a801080b7012402a814900b60f7a031c031002e0cbc61a405b80921af40d740558092136435e80550956085476981af1411015635e80490062005c76983af065e38ec27389ff042a06ba024c049152a010c549805514023b4c0248a9500862a4c02a8a0109b626bc54b8079099a2a440668a8e80ab016c02a89ae80b7012454a804309b62a4a02aca9700aa2a2c02487b9152901560248a9500862a4c3618031002e3e5c4d783af065e151c53f404989b22a5c2b98a9308f201545458379009101560188017067a01543898a0080ab2a4c02a857308f208742b486bd111e22340cf8515110a1ecc3d88b510e121c444d79021023a047c2af81df00b602841888a7f24723a340af8589171200046728775085e31c466e405b8ae611e445684d3151d0156018801706d20df40df8a00809700445594043807a00e4008824d154500f6008803d1376004c5058031002e06a454b833b20ca0da4768403d8072004423c86c50062005c79787b3007a0cbc30a8a88807b00449128a0b023e0c9401e403989ba004600884ab0072134402182d71585)) (q (ReplayFast.packedGroup 6 0x1a006c0cb0013003400480110afa005400b8021004e00ac0098029000e00bc05380c30a0614ec10287b30f620dcc3f187dd0c8e017c2f3801d0a2e21bc43680908053005c0068009002200540108027005600bc009922506163e842be86170186140c102805106e6145c52a84791b2209cc24491a2802700840068011002a00a400980068053005c0068009002a00a4010402b86661c4c009800700533e8401540278052009c0108017002a00240068ddb005704ac4f84029804e00540048349244a076a013c021002a003400880091f42001c00e801280430054008800913f2376c01d800c803b02f400285b8802f002424388831102004453d801d002e008452d801513fa39f43d787a308f2376c0cb823114ee44ec30b8489091636448d18a708043050c7d08006803b00544fe83850011005e281801513fa030c0044015802a005c52d8371002a005c52d81810022121c53d84790d92067c0068077023e19ea00bc0150022121c53d84790d922204441819f001a15f40048fa106fe005c003401586fa00340088015001204840cf81790afa12b435e8ec50f621c44465851706fe013a00ac00d002215f4004801508e2170423c81210042001c01380c50039009e0cf817d030606045398a57082219e41bf836305260f5c1148f871ea603641b2849b1ff6025c00f83c70176168a010cfa11e4a295c1418356803b067c008801508f200342be8391003a184c38781c70282104c2698156803b067c56b4015833e0034008857d0ad2002400e8021000e009c014801514e62b5c2be887b0cce00ac06288790bb6028c052802d00621fc47454031818a174c1c88e690f46071c74184ef027616c404c402b818a00aa00ac0c50afa005452b8b7300570dd4015802d82423c82015c375018a0e4435e802b0ff21a0a015c71503ba056c4654015833e0dfc85f80150e7e1c5456b861280530314008819f001a15f40048183030229cc52b837f180a42fc00a873f0e0203ac0d081a31d1a336a013c19f00ed00860068009002215a42be801d033e00cc23d8a69018e01dc7d08a5706ea06042be8021005e047c1328efd04f2292a010cfa114ae15f408f8202803b30a428a909b0f5e1ed43c587a31c1a00740038fa1000200cc43685c508f6294c8168b3d059e2d4c0b4802101460bec2bf87c7246a167a00ecc290f6a1f5470687af1cd2145435e85d3022a0a540f180c51d0641c415a85630b02421439887250dba30fc2cf83191f9d002600484d9001200a4017800d004e002400e86c7099a27d200ec02f001a009c3dc8009099a2fc2004c00d0012007453d802713f230cc3b3871506f6316c08f821114e600ac098832a80571d7c73487630e9212b400a8b4f05860baa00ec027063a009c10b91db0ece1edc01f83d1090d00260048b95003a11c4013814d001900760198009004e11e41bc84868013009c004801d08f23aec243401d801202f42e0847114f6009c00682171e9e1d843ee856902aa104481e8a72801300340cf802b178602242fc80270d96019c0308f4510f221ec10b8f4f0eca1f543b3878f071601145348009077e35ac00e85d12122171402e857f0061002600484ac8057003418e8026802b0a0c1458e83000d004e2a1885510a600ac048400d802a00bc006822f13090036009800313563e844cf8669002a00bc0068011134e11e40298231134a0dcc1af40158026376c0098003001a00444d384791f420c3a009c0270596009c0068011072e269a008c4d9002215a45df834d1a9e120c77c8dce80233b4c0c5400b84ce1b441bf8e63019607c40f9829700220afc2c585d910be15dc83a800b0a662e4c13140118da23bbc1f885bb2471003e133815920ca3e1400182970d42005415f4003801e001c008801300062d440d484d5010e00b401b860b018a174c0208a3316322b2c58f8ae1041e00f2020cb510352021c016860b1f0a1ae426a801300822b7c5648a31162e19a40c0820f08d901065a881a9010e00b43058f850d720cec0098c39041e06bc55b831300ad00f60c082c50626156201bc01316a206a401b8213010e00b47c286b923aa135419d8569007204fc01e8059008206bc2954041810e00b426a829b1d9100f6109909b0a56149429683131d3100de043802d1f0a1ae48ea833b006e00e623c804303d900de09f8417085a38ec21f402d8456001446040038022004c0078007006e1b2401c802d0a8600ac4fe885510a627bc10e803d005e000c4f8837f002f01dc2b040038c4a08742e980c50d920e4433481e90006091c15b81990df61cf42cc85950eb6078c00b80ec807b2d44008402d801e004401c8037000e2d4410986c90ba6004c1158391005e00f424381790a8a189429d87af1cd207a40b685170cce0dfc1de90bf03360a0c1598fb5017e131c2ab847b082200b42a8403d802600f42e980c508f2012428a8c2921360d545aa82950f5e170c052804100da39a43748e950565012623c80c50466084c36485d30722220c5278625048a090c01f87af0f6a39a43a9816d1c1a1f54159818f03c603b40db9070807f01dc73e403d8426174c01e803e80871edc903403f8d92174c1c8848702f21514312853b0f5e39a40f4816d0562145c333828306fe42fc1de4039866200dc00385d3002608ac5a89065101e398c017837f0586) (ReplayFast.packedGroup 4 0xa00640028001006e489402380370002001c065800d02b208ac45f80031cc61a8400b4007806e000401183950046001c01b823b006a000413383af0012000c01786d120aa07bc015812502fe186c3018e5303f6148416d8ce4801300dc00382970002008c11c823b006a003c1d7801500260074017905509a607bc0f881f3004200b42938603183a007c04f800900de1002004c3ef084607ec01982db028a3392003c0370002008c003847f074e0ea45ea81f10d3e14cc1828ed720e9001e01b800121ba00240058616800300140188037001a009403585690002008c02380350aee421c870861b0c5a17cc300860309b2134c32a839f0b9a218c00d8239000e14bc30786c91bde044401c82e3002a004463d8ca919c6009c084848d19bd001e018800d004a01ac2b48007179205ac014401b8036002201bc06b0cb6008a012c06b004a15a401883e307de136408380330aea193c87083c91b9e044c6048bc90a5e11e43074025808e0092018c4df00d500360e9800c805f185c011402587de0092001c2ad0005001e06b8006805b1774003402b855a045a014c2ad0bc1009e2db800680431424003401d9e4a001a00bc2c1000d005612780068027094400340118572))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26295 : (runProg 6 (evenMask 217) (s26295,get4 s26295 0) p26295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h56 h58 h82 h86 h88 h90 h100 h102 h106 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),Z5090,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1867 100),Z6507,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u113 Z2943 113)⟩,⟨⟨Z184,(R Z4249 u126 126),Z184,Z184⟩,⟨(R Z1021 u88 88),Z5432,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u100 Z2061 100),(R (R Z6793 u24 24) u88 88),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R Z3198 u58 58)⟩,⟨⟨(R u1 Z423 1),Z4734,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1388,(R Z5752 u126 126),Z1388,Z1388⟩,⟨Z2347,(R Z7171 u58 58),Z2347,Z2347⟩,Z3397⟩,⟨⟨(R u15 Z621 15),(R Z4900 u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,Z6256,Z1529,Z1529⟩,⟨(R u49 Z2598 49),(R (R Z7542 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4020,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z785 79),(R Z5147 u126 126),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1954 102),Z6564,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u63 Z3019 63)⟩,⟨⟨Z247,Z4364,Z247,Z247⟩,⟨(R u86 Z1112 86),Z5462,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2130 u106 106),(R Z6868 u58 58),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u42 Z472 42),Z4762,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u26 Z1408 26),(R (R Z5899 u24 24) u88 88),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z7407 u24 24) u88 88),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,Z3467⟩,⟨⟨Z676,Z4926,Z676,Z676⟩,⟨Z1629,(R (R Z6354 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u100 Z2683 100),(R (R Z7564 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4076,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z922,Z5217,Z922,Z922⟩,⟨(R u102 Z1970 102),Z6616,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R (R Z3092 u44 44) u58 58)⟩,⟨⟨(R u15 Z302 15),(R Z4512 u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1180 u88 88),Z5628,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2211 u44 44),(R (R (R Z6958 u24 24) u58 58) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z519 15),Z4802,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1440,Z6022,Z1440,Z1440⟩,⟨(R u108 Z2491 108),(R (R Z7502 u24 24) u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3543⟩,⟨⟨Z708,Z4987,Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6386 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,(R Z7729 u58 58),Z2753,Z2753⟩,Z3769⟩⟩,⟨⟨⟨Z152,Z4160,Z152,Z152⟩,⟨(R Z966 u81 81),Z5263,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2004,Z6667,Z2004,Z2004⟩,Z3119⟩,⟨⟨Z357,Z4628,Z357,Z357⟩,⟨(R u26 Z1289 26),(R Z5704 u126 126),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z7088 u24 24) u88 88),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3325⟩,⟨⟨(R Z588 u44 44),Z4851,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1495,Z6127,Z1495,Z1495⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R (R Z7521 u24 24) u58 58) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3615⟩,⟨⟨(R u15 Z732 15),Z5042,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1845 100),Z6438,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2855 u120 120),(R Z7817 u58 58),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),Z5100,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1892 u38 38),Z6536,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u113 Z2953 113)⟩,⟨⟨Z188,Z4319,Z188,Z188⟩,⟨(R Z1048 u22 22),(R Z5442 u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2083,(R (R Z6798 u24 24) u88 88),Z2083,Z2083⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z440 65),Z4743,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,Z5828,Z1393,Z1393⟩,⟨Z2352,(R (R Z7313 u24 24) u88 88),Z2352,Z2352⟩,Z3434⟩,⟨⟨(R u15 Z634 15),Z4908,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1553,Z6280,Z1553,Z1553⟩,⟨(R u113 Z2632 113),(R (R Z7546 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4044,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z789 79),Z5178,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1958 102),Z6576,(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u63 Z3031 63)⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4440,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1122 86),Z5499,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2135,(R (R Z6887 u24 24) u88 88),Z2135,Z2135⟩,(R u127 Z3254 127)⟩,⟨⟨Z486,Z4769,Z486,Z486⟩,⟨Z1412,Z5984,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7467 u58 58),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3505⟩,⟨⟨Z689,Z4935,Z689,Z689⟩,⟨(R Z1654 u88 88),(R (R Z6361 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2705 49),(R Z7617 u58 58),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z940,Z5236,Z940,Z940⟩,⟨(R u102 Z1974 102),(R Z6628 u58 58),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u15 Z320 15),Z4529,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1242 26),Z5648,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u108 Z2223 108),(R Z7015 u58 58),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨(R u79 Z543 79),(R Z4812 u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1444 u90 90),(R (R Z6047 u24 24) u88 88),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u49 Z2522 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3566⟩,⟨⟨Z716,Z4998,Z716,Z716⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z6392 u24 24) u88 88),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7747 u58 58),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3794⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4184,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z978,Z5288,Z978,Z978⟩,⟨Z2025,(R Z6672 u58 58),Z2025,Z2025⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z376 u24 24),(R Z4648 u126 126),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u58 58),Z5728,(R (R u26 (R Z1310 u18 18) 26) u58 58),(R (R u26 (R Z1310 u18 18) 26) u58 58)⟩,⟨Z2316,(R (R Z7093 u24 24) u88 88),Z2316,Z2316⟩,Z3351⟩,⟨⟨(R u108 Z595 108),Z4857,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1500,Z6136,Z1500,Z1500⟩,⟨(R u113 Z2568 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3619⟩,⟨⟨(R u15 Z737 15),Z5052,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1851 100),Z6455,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u56 Z2880 56),(R Z7841 u58 58),(R u56 Z2880 56),(R u56 Z2880 56)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3980,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z761 15),Z5134,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1899 102),Z6547,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2961⟩,⟨⟨(R u1 Z211 1),Z4325,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 Z1057 86),Z5449,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2090 42),(R (R Z6803 u24 24) u88 88),(R u42 Z2090 42),(R u42 Z2090 42)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z449 65),Z4749,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1397 26),(R Z5837 u126 126),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u42 Z2360 42),(R (R (R Z7319 u24 24) u58 58) u88 88),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3452⟩,⟨⟨(R u79 Z648 79),Z4915,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6296 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,(R (R (R Z7551 u24 24) u58 58) u88 88),Z2645,Z2645⟩,Z3697⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4052,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z794 79),Z5188,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1962 102),Z6594,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u86 Z281 86),Z4464,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1151 u24 24),(R Z5505 u126 126),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2154 42),(R (R Z6947 u24 24) u88 88),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4776,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1426,Z5996,Z1426,Z1426⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7491 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3519⟩,⟨⟨Z693,Z4955,Z693,Z693⟩,⟨Z1659,(R (R Z6366 u24 24) u88 88),Z1659,Z1659⟩,⟨(R u49 Z2719 49),(R Z7651 u58 58),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4120 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z950,Z5247,Z950,Z950⟩,⟨Z1978,Z6640,Z1978,Z1978⟩,(R u108 Z3107 108)⟩,⟨⟨(R u79 Z335 79),Z4539,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1274,Z5658,Z1274,Z1274⟩,⟨(R u108 Z2275 108),(R (R Z7054 u24 24) u88 88),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z551 79),Z4834,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,Z6080,Z1452,Z1452⟩,⟨(R u113 Z2527 113),(R (R Z7512 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3579⟩,⟨⟨Z721,Z5007,Z721,Z721⟩,⟨(R Z1788 u36 36),(R (R (R Z6398 u24 24) u58 58) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z7767 u58 58),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,Z3826⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4208,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5302 u126 126),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2030,(R Z6700 u58 58),Z2030,Z2030⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z400 u88 88),(R Z4692 u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1341,Z5739,Z1341,Z1341⟩,⟨Z2326,Z7124,Z2326,Z2326⟩,Z3359⟩,⟨⟨Z605,Z4879,Z605,Z605⟩,⟨(R u26 Z1506 26),Z6155,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2572 113),(R (R (R Z7530 u24 24) u58 58) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3635⟩,⟨⟨(R u79 Z743 79),Z5061,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1856 100),Z6467,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u56 (R Z2885 u24 24) 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4004,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z5142,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,Z6558,Z1923,Z1923⟩,(R (R Z3015 u90 90) u106 106)⟩,⟨⟨(R u65 Z233 65),Z4352,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5456,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2121,(R Z6847 u58 58),Z2121,Z2121⟩,(R u63 Z3242 63)⟩,⟨⟨Z459,Z4755,Z459,Z459⟩,⟨Z1404,(R Z5859 u126 126),Z1404,Z1404⟩,⟨(R u102 Z2376 102),(R (R Z7400 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3460⟩,⟨⟨(R u79 Z659 79),(R Z4920 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6336,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u56 Z2658 56),(R (R (R Z7556 u24 24) u58 58) u88 88),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 (R u82 Z902 82) 86),Z5210,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z1966 102),Z6603,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u86 Z290 86),Z4492,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1168,Z5602,Z1168,Z1168⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R Z6952 u24 24) u88 88),(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,Z3264⟩,⟨⟨Z512,Z4782,Z512,Z512⟩,⟨Z1430,Z6008,Z1430,Z1430⟩,⟨(R Z2476 u44 44),(R (R Z7498 u24 24) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3538⟩,⟨⟨Z697,Z4964,Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6374 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R Z7696 u58 58),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3763⟩⟩,⟨⟨⟨Z139,Z4140,Z139,Z139⟩,⟨Z960,Z5256,Z960,Z960⟩,⟨Z1990,Z6648,Z1990,Z1990⟩,Z3112⟩,⟨⟨(R u79 Z344 79),Z4548,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5694,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z7083 u24 24) u88 88),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3318⟩,⟨⟨Z565,Z4843,Z565,Z565⟩,⟨Z1471,Z6108,Z1471,Z1471⟩,⟨(R u113 Z2532 113),(R (R Z7516 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3595⟩,⟨⟨(R u15 Z727 15),Z5030,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1798 100),Z6410,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2847 127),(R Z7793 u58 58),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4237,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1004,Z5308,Z1004,Z1004⟩,⟨(R u56 Z2050 56),(R Z6730 u58 58),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z405 u88 88),Z4716,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1361,Z5745,Z1361,Z1361⟩,⟨Z2342,(R Z7151 u58 58),Z2342,Z2342⟩,Z3380⟩,⟨⟨(R u108 Z611 108),(R Z4893 u126 126),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u26 Z1513 26),(R Z6166 u58 58),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7536 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3644⟩,⟨⟨(R u79 Z747 79),Z5069,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1860 100),Z6482,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u49 Z2929 49),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),Z5091,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,Z6522,Z1871,Z1871⟩,(R u113 Z2946 113)⟩,⟨⟨(R u100 Z185 100),(R Z4251 u126 126),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1023,Z5435,Z1023,Z1023⟩,⟨(R u102 (R u100 Z2067 100) 102),(R (R Z6794 u24 24) u88 88),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,(R Z3200 u58 58)⟩,⟨⟨(R u1 Z426 1),Z4738,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,Z5823,Z1389,Z1389⟩,⟨Z2348,(R (R Z7308 u24 24) u88 88),Z2348,Z2348⟩,Z3399⟩,⟨⟨(R u15 Z622 15),(R Z4903 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1534 86),Z6260,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2609 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4028,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z5166,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1955 102),(R Z6566 u58 58),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u63 Z3024 63)⟩,⟨⟨Z249,(R Z4368 u126 126),Z249,Z249⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5463 u126 126),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R Z2131 u106 106),Z6870,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u42 Z474 42),Z4764,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R u26 Z1409 26),Z5911,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2401,(R (R Z7408 u24 24) u88 88),Z2401,Z2401⟩,Z3498⟩,⟨⟨Z679,Z4929,Z679,Z679⟩,⟨(R Z1630 u24 24),(R (R Z6356 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u100 Z2689 100),(R (R (R Z7565 u24 24) u58 58) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4077,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z934,Z5218,Z934,Z934⟩,⟨(R u102 Z1971 102),Z6622,(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R Z3093 u58 58)⟩,⟨⟨(R u15 Z305 15),Z4521,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1235,Z5639,Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z6991 u58 58),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨(R u15 Z524 15),Z4808,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1441 u90 90),Z6024,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨Z2504,(R (R Z7503 u24 24) u88 88),Z2504,Z2504⟩,Z3553⟩,⟨⟨Z710,Z4989,Z710,Z710⟩,⟨Z1712,(R (R Z6388 u24 24) u88 88),Z1712,Z1712⟩,⟨(R u56 Z2755 56),Z7730,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3773⟩⟩,⟨⟨⟨Z153,Z4168,Z153,Z153⟩,⟨(R Z967 u81 81),Z5264,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2019,Z6668,Z2019,Z2019⟩,Z3124⟩,⟨⟨Z364,Z4632,Z364,Z364⟩,⟨(R u26 Z1291 26),(R Z5707 u126 126),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2295,(R (R Z7089 u24 24) u88 88),Z2295,Z2295⟩,Z3326⟩,⟨⟨(R Z589 u44 44),Z4853,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1496,Z6131,Z1496,Z1496⟩,⟨(R u49 Z2542 49),(R (R Z7522 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3616⟩,⟨⟨(R u15 Z733 15),Z5043,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6439,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u56 Z2860 56),(R Z7822 u58 58),(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R Z5101 u126 126),Z758,Z758⟩,⟨(R Z1893 u38 38),Z6539,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u113 Z2955 113)⟩,⟨⟨Z194,Z4320,Z194,Z194⟩,⟨(R u86 Z1051 86),Z5443,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u42 Z2084 42),(R (R Z6799 u24 24) u88 88),(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z441 65),Z4745,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R Z5831 u126 126),Z1394,Z1394⟩,⟨(R u42 Z2354 42),(R (R Z7314 u24 24) u88 88),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3437⟩,⟨⟨(R u79 Z645 79),Z4909,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6288,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z7548 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4048 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z790 79),Z5179,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1959 102),Z6580,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u63 Z3037 63)⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4448,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5501,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u42 Z2141 42),(R Z6900 u58 58),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u127 Z3257 127)⟩,⟨⟨Z496,Z4771,Z496,Z496⟩,⟨Z1413,Z5987,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7485 u58 58),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3506⟩,⟨⟨Z690,(R Z4936 u126 126),Z690,Z690⟩,⟨Z1655,(R (R Z6362 u24 24) u88 88),Z1655,Z1655⟩,⟨(R u49 Z2706 49),(R Z7629 u58 58),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z941,Z5243,Z941,Z941⟩,⟨(R u102 Z1975 102),Z6631,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R (R Z3097 u44 44) u58 58)⟩,⟨⟨(R u79 Z328 79),Z4532,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1254,(R Z5649 u126 126),Z1254,Z1254⟩,⟨Z2241,(R Z7021 u58 58),Z2241,Z2241⟩,(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨(R u79 Z544 79),Z4826,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1445,(R (R Z6048 u24 24) u88 88),Z1445,Z1445⟩,⟨(R u49 Z2524 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572⟩,⟨⟨Z718,(R Z5001 u126 126),Z718,Z718⟩,⟨Z1765,(R (R Z6394 u24 24) u88 88),Z1765,Z1765⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z7753 u58 58),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3799⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4188 u126 126),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z979,Z5290,Z979,Z979⟩,⟨Z2027,Z6691,Z2027,Z2027⟩,(R u63 Z3136 63)⟩,⟨⟨(R Z377 u24 24),Z4676,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R u26 Z1311 26) u58 58),Z5730,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2317,(R (R (R Z7094 u24 24) u58 58) u88 88),Z2317,Z2317⟩,Z3352⟩,⟨⟨(R u108 Z601 108),(R Z4858 u126 126),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u26 Z1501 26),Z6143,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2569 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3620⟩,⟨⟨(R u15 Z739 15),(R Z5053 u126 126),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6456,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u56 (R Z2882 u24 24) 56),(R Z7850 u58 58),(R u56 (R Z2882 u24 24) 56),(R u56 (R Z2882 u24 24) 56)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3984,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),Z5136,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1900 102),Z6548,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R Z3012 u106 106) u126 126)⟩,⟨⟨(R u1 Z213 1),Z4327,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1058 86),Z5450,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2099,(R (R Z6804 u24 24) u88 88),Z2099,Z2099⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z450 65),(R Z4750 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1398 26),Z5853,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u42 Z2361 42),(R Z7361 u58 58),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3455⟩,⟨⟨(R u79 Z656 79),Z4916,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6312,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,(R (R Z7553 u24 24) u88 88),Z2647,Z2647⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4053,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5189 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1963 102),Z6596,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u127 Z3051 127)⟩,⟨⟨(R u86 Z287 86),(R Z4468 u126 126),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1153 u24 24),(R Z5508 u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R Z6948 u24 24) u88 88),(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58)⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4778,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1427,Z6000,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7494 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3521⟩,⟨⟨Z694,Z4958,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6370 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),(R Z7672 u58 58),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4121,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z951,Z5250,Z951,Z951⟩,⟨Z1980,Z6643,Z1980,Z1980⟩,Z3108⟩,⟨⟨(R u79 Z340 79),Z4540,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1277,Z5659,Z1277,Z1277⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7067 u58 58),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z555 79),Z4836,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1465,Z6088,Z1465,Z1465⟩,⟨(R u113 Z2528 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3589⟩,⟨⟨Z722,Z5008,Z722,Z722⟩,⟨(R Z1789 u36 36),(R (R (R Z6399 u24 24) u58 58) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z7768 u58 58),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,Z3828⟩⟩,⟨⟨⟨Z175,Z4209,Z175,Z175⟩,⟨(R u82 Z998 82),Z5303,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u56 Z2038 56),Z6702,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u127 Z3163 127)⟩,⟨⟨Z401,Z4696,Z401,Z401⟩,⟨Z1343,Z5741,Z1343,Z1343⟩,⟨Z2327,(R Z7127 u58 58),Z2327,Z2327⟩,Z3372⟩,⟨⟨(R u108 Z606 108),Z4881,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u26 Z1507 26),Z6156,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7531 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3639⟩,⟨⟨(R u79 Z744 79),Z5062,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1857 100),Z6468,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2912,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4005,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),Z5143,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1951 102),Z6559,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R (R Z3016 u90 90) u106 106) u126 126)⟩,⟨⟨(R u65 Z237 65),Z4353,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5458,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2122,(R Z6855 u58 58),Z2122,Z2122⟩,(R u63 Z3247 63)⟩,⟨⟨(R u42 Z463 42),Z4756,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u26 Z1405 26),Z5864,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2378,(R (R Z7401 u24 24) u88 88),Z2378,Z2378⟩,Z3462⟩,⟨⟨(R u79 Z660 79),Z4922,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,Z6342,Z1606,Z1606⟩,⟨(R u56 Z2660 56),(R (R Z7561 u24 24) u88 88),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3716⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4072,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u86 (R u82 Z903 82) 86),Z5211,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z1967 102),Z6604,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4496,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R Z1176 u88 88),Z5604,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,(R (R Z6955 u24 24) u88 88),Z2189,Z2189⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z513 15),(R Z4783 u126 126),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1437,Z6015,Z1437,Z1437⟩,⟨(R Z2477 u44 44),(R (R Z7499 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3539⟩,⟨⟨Z702,(R Z4965 u126 126),Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6376 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),Z7706,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3764⟩⟩,⟨⟨⟨Z141,Z4144,Z141,Z141⟩,⟨Z961,(R Z5257 u126 126),Z961,Z961⟩,⟨Z1998,(R Z6652 u58 58),Z1998,Z1998⟩,(R u108 Z3113 108)⟩,⟨⟨(R u79 Z346 79),(R Z4549 u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5698,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z7084 u24 24) u88 88),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3319⟩,⟨⟨Z567,Z4845,Z567,Z567⟩,⟨Z1473,Z6112,Z1473,Z1473⟩,⟨(R u113 Z2534 113),(R (R Z7518 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3596⟩,⟨⟨(R u15 Z728 15),Z5031,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1799 100),Z6411,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2849 127),(R Z7796 u58 58),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3832⟩⟩,⟨⟨⟨Z181,Z4239,Z181,Z181⟩,⟨(R u82 Z1010 82),(R Z5309 u126 126),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R (R Z6734 u24 24) u88 88),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,Z3186⟩,⟨⟨(R u1 Z408 1),(R Z4720 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,(R Z5746 u126 126),Z1362,Z1362⟩,⟨Z2343,(R Z7157 u58 58),Z2343,Z2343⟩,Z3392⟩,⟨⟨Z612,Z4894,Z612,Z612⟩,⟨Z1516,(R Z6168 u58 58),Z1516,Z1516⟩,⟨Z2594,(R (R Z7537 u24 24) u88 88),Z2594,Z2594⟩,Z3645⟩,⟨⟨(R u79 Z748 79),Z5071,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6492 u58 58),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u49 Z2930 49),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z754 79),Z5094,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1885,Z6527,Z1885,Z1885⟩,(R u113 Z2947 113)⟩,⟨⟨(R u100 Z186 100),(R Z4252 u126 126),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1038,Z5439,Z1038,Z1038⟩,⟨(R u102 (R u100 Z2069 100) 102),(R (R Z6795 u24 24) u88 88),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,Z3201⟩,⟨⟨(R u65 Z434 65),Z4739,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,Z5824,Z1390,Z1390⟩,⟨(R u42 Z2349 42),(R (R Z7309 u24 24) u88 88),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3432⟩,⟨⟨(R u15 Z630 15),Z4904,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 Z1540 86),Z6268,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2610 49),(R (R Z7544 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z787 79),Z5168,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1956 102),(R Z6568 u58 58),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u63 Z3025 63)⟩,⟨⟨Z258,Z4424,Z258,Z258⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5484,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R Z2133 u106 106),(R Z6873 u58 58),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z4766,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R u26 Z1410 26),Z5968,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7409 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3500⟩,⟨⟨Z682,Z4932,Z682,Z682⟩,⟨(R Z1631 u24 24),(R (R Z6358 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u100 Z2693 100),(R (R (R Z7566 u24 24) u58 58) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4080,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z935,Z5220,Z935,Z935⟩,⟨(R u102 Z1972 102),Z6623,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R (R Z3094 u44 44) u58 58)⟩,⟨⟨(R u15 Z308 15),Z4523,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1236 26),Z5643,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2214 u44 44),(R Z7000 u58 58),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z531 15),Z4809,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1442 u90 90),(R Z6028 u58 58),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2510 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3563⟩,⟨⟨Z714,(R Z4990 u126 126),Z714,Z714⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6390 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2764 56),Z7733,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3774⟩⟩,⟨⟨⟨Z158,Z4172,Z158,Z158⟩,⟨(R Z969 u81 81),Z5266,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2022,(R Z6669 u58 58),Z2022,Z2022⟩,(R u63 Z3125 63)⟩,⟨⟨Z366,Z4636,Z366,Z366⟩,⟨(R u26 Z1294 26),Z5726,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2300,(R (R Z7091 u24 24) u88 88),Z2300,Z2300⟩,Z3327⟩,⟨⟨(R Z590 u44 44),Z4854,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1497,Z6132,Z1497,Z1497⟩,⟨(R u49 Z2544 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3617⟩,⟨⟨(R u15 Z734 15),Z5047,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6443,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u56 Z2870 56),(R Z7829 u58 58),(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3966,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),Z5123,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),Z6540,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u113 Z2956 113)⟩,⟨⟨(R u1 Z200 1),Z4321,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1052 86),Z5446,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u42 Z2087 42),(R (R Z6800 u24 24) u88 88),(R u42 Z2087 42),(R u42 Z2087 42)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z446 65),Z4746,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1395 26),Z5833,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u42 Z2355 42),(R (R Z7317 u24 24) u88 88),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3439⟩,⟨⟨(R u79 Z646 79),Z4910,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6292 u58 58),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z7549 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4049,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z792 79),Z5183,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1960 102),Z6587,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z3045 127)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4452,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1129,(R Z5502 u126 126),Z1129,Z1129⟩,⟨(R u42 Z2143 42),(R (R Z6918 u24 24) u88 88),(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z506 u90 90),Z4772,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1414,Z5991,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7489 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3515⟩,⟨⟨Z691,Z4953,Z691,Z691⟩,⟨(R Z1656 u88 88),(R (R Z6363 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2707 49),Z7639,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4108,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z948,Z5245,Z948,Z948⟩,⟨(R u102 Z1976 102),Z6632,(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z3099⟩,⟨⟨(R u79 Z331 79),Z4536,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1261,(R Z5652 u126 126),Z1261,Z1261⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7026 u58 58),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z545 79),Z4827,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1446 u90 90),Z6056,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2525 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3575⟩,⟨⟨Z719,Z5004,Z719,Z719⟩,⟨(R Z1786 u36 36),(R (R Z6396 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,(R Z7758 u58 58),Z2806,Z2806⟩,Z3810⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4205,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z980,Z5299,Z980,Z980⟩,⟨Z2028,Z6695,Z2028,Z2028⟩,(R u63 Z3137 63)⟩,⟨⟨(R Z378 u24 24),Z4680,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R u26 (R Z1313 u18 18) 26) u58 58),(R Z5731 u126 126),(R (R u26 (R Z1313 u18 18) 26) u58 58),(R (R u26 (R Z1313 u18 18) 26) u58 58)⟩,⟨Z2318,Z7098,Z2318,Z2318⟩,Z3353⟩,⟨⟨Z602,Z4877,Z602,Z602⟩,⟨Z1503,Z6144,Z1503,Z1503⟩,⟨(R u113 Z2570 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3632⟩,⟨⟨(R u15 Z741 15),Z5058,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6459,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u56 (R Z2883 u24 24) 56),(R Z7851 u58 58),(R u56 (R Z2883 u24 24) 56),(R u56 (R Z2883 u24 24) 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R Z5137 u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1901 102),Z6555,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R (R Z3013 u90 90) u126 126)⟩,⟨⟨(R u65 Z226 65),Z4328,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1075 u81 81),Z5452,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2102,(R (R (R Z6805 u24 24) u58 58) u88 88),Z2102,Z2102⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z452 65),Z4751,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,Z5855,Z1402,Z1402⟩,⟨Z2364,(R Z7387 u58 58),Z2364,Z2364⟩,Z3456⟩,⟨⟨(R u79 Z657 79),Z4917,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6320,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u56 Z2652 56),(R (R Z7554 u24 24) u88 88),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3707⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4055,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5192 u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1964 102),(R Z6597 u58 58),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u102 Z288 102),Z4472,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1154 u24 24),Z5587,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u42 Z2158 42) u44 44),(R (R Z6949 u24 24) u88 88),(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,(R u127 Z3262 127)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4779,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1428,Z6003,Z1428,Z1428⟩,⟨Z2454,(R (R Z7495 u24 24) u88 88),Z2454,Z2454⟩,Z3524⟩,⟨⟨Z695,Z4961,Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6371 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R Z7677 u58 58),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4123,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z952,Z5252,Z952,Z952⟩,⟨Z1983,Z6646,Z1983,Z1983⟩,(R u108 Z3109 108)⟩,⟨⟨(R u79 Z341 79),Z4545,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1280,Z5661,Z1280,Z1280⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z7068 u24 24) u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R (R Z3316 u120 120) u126 126)⟩,⟨⟨(R u79 Z556 79),(R Z4837 u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1469,Z6096,Z1469,Z1469⟩,⟨(R u113 Z2530 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3591⟩,⟨⟨Z723,Z5010,Z723,Z723⟩,⟨(R u100 Z1796 100),(R (R (R Z6400 u24 24) u58 58) u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2826 63),(R Z7781 u58 58),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4211,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u82 Z999 82),Z5305,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2039,(R Z6712 u58 58),Z2039,Z2039⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z402 u88 88),Z4704,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1356,(R Z5742 u126 126),Z1356,Z1356⟩,⟨Z2329,(R Z7136 u58 58),Z2329,Z2329⟩,Z3375⟩,⟨⟨(R u108 Z607 108),(R Z4882 u126 126),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1510,Z6159,Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R (R Z7532 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3641⟩,⟨⟨(R u79 Z745 79),Z5067,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6472,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u49 Z2926 49),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),Z5144,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1952 102),Z6562,(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R (R (R Z3017 u90 90) u106 106) u126 126)⟩,⟨⟨(R u65 Z239 65),Z4355,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1110 86),Z5459,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2125,(R Z6862 u58 58),Z2125,Z2125⟩,(R u127 Z3248 127)⟩,⟨⟨(R u26 Z465 26),Z4757,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1406 26),(R Z5865 u126 126),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u102 Z2383 102),(R (R Z7404 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3463⟩,⟨⟨Z669,Z4924,Z669,Z669⟩,⟨(R Z1627 u24 24),(R (R Z6350 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u56 Z2665 56),(R (R Z7562 u24 24) u88 88),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3718⟩⟩,⟨⟨⟨Z88,Z4073,Z88,Z88⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5214,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1968 102),Z6607,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4500,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1177 u88 88),Z5606,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2203,(R (R Z6956 u24 24) u88 88),Z2203,Z2203⟩,(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨(R u15 Z517 15),Z4800,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1438,Z6016,Z1438,Z1438⟩,⟨Z2478,(R (R (R Z7500 u24 24) u58 58) u88 88),Z2478,Z2478⟩,Z3540⟩,⟨⟨Z703,Z4979,Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6378 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7717 u58 58),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3765⟩⟩,⟨⟨⟨Z146,Z4145,Z146,Z146⟩,⟨(R Z964 u81 81),Z5260,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2001,Z6659,Z2001,Z2001⟩,(R u108 Z3116 108)⟩,⟨⟨Z349,(R Z4551 u126 126),Z349,Z349⟩,⟨(R (R Z1286 u81 81) u90 90),Z5700,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u108 Z2287 108),(R (R Z7085 u24 24) u88 88),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3320⟩,⟨⟨Z579,Z4847,Z579,Z579⟩,⟨Z1479,(R (R Z6114 u24 24) u88 88),Z1479,Z1479⟩,⟨(R u113 Z2535 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3613⟩,⟨⟨(R u15 Z730 15),Z5032,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1800 100),Z6423,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2850 127),(R Z7802 u58 58),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4245,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u82 Z1011 82),(R Z5312 u126 126),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u102 Z2058 102),(R Z6747 u58 58),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3191⟩,⟨⟨(R u1 Z415 1),(R Z4732 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,Z5748,Z1364,Z1364⟩,⟨Z2344,(R Z7162 u58 58),Z2344,Z2344⟩,Z3394⟩,⟨⟨Z618,(R Z4897 u126 126),Z618,Z618⟩,⟨(R u26 Z1519 26),(R (R Z6238 u24 24) u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2596 49),(R (R (R Z7538 u24 24) u58 58) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3649⟩,⟨⟨(R u79 Z750 79),(R Z5072 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6494,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u49 Z2932 49),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z755 79),Z5098,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1886,Z6535,Z1886,Z1886⟩,(R u113 Z2952 113)⟩,⟨⟨(R u100 Z187 100),Z4317,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1046 u22 22),Z5441,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 Z2071 102),(R (R Z6796 u24 24) u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R Z3203 u58 58)⟩,⟨⟨(R u65 Z437 65),Z4740,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,Z5826,Z1392,Z1392⟩,⟨Z2351,(R (R Z7310 u24 24) u88 88),Z2351,Z2351⟩,Z3433⟩,⟨⟨(R u15 Z631 15),Z4906,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1549 u90 90) u126 126),Z6272,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2624 113),(R (R (R Z7545 u24 24) u58 58) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4036,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z788 79),Z5170,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1957 102),Z6575,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u63 Z3030 63)⟩,⟨⟨(R Z269 u38 38),Z4428,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5495,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R Z2134 u106 106),(R Z6880 u58 58),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R Z4767 u126 126),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1411,(R (R Z5974 u24 24) u88 88),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7410 u24 24) u58 58) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3501⟩,⟨⟨Z688,Z4933,Z688,Z688⟩,⟨(R Z1653 u88 88),(R (R Z6360 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2695 u120 120),Z7584,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4092,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z938,(R Z5221 u126 126),Z938,Z938⟩,⟨(R u102 Z1973 102),Z6624,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R (R Z3095 u44 44) u58 58)⟩,⟨⟨(R u15 Z309 15),Z4524,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1241 26),(R Z5646 u126 126),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u108 Z2217 108),(R Z7008 u58 58),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z539 79),Z4811,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1443 u90 90),(R (R Z6046 u24 24) u88 88),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2514 49),(R (R Z7505 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3564⟩,⟨⟨Z715,Z4991,Z715,Z715⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z6391 u24 24) u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7740 u58 58),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3793⟩⟩,⟨⟨⟨Z162,Z4176,Z162,Z162⟩,⟨Z970,(R Z5267 u126 126),Z970,Z970⟩,⟨Z2024,(R Z6670 u58 58),Z2024,Z2024⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z374 u24 24),Z4644,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1300 26),Z5727,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2312,(R (R Z7092 u24 24) u88 88),Z2312,Z2312⟩,Z3328⟩,⟨⟨(R Z591 u44 44),Z4855,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1499,Z6135,Z1499,Z1499⟩,⟨(R u49 Z2547 49),(R (R Z7524 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3618⟩,⟨⟨(R u15 Z735 15),(R Z5050 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1850 100),Z6454,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u56 Z2871 56),(R Z7839 u58 58),(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),Z5127,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),Z6543,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u113 Z2958 113)⟩,⟨⟨(R u1 Z201 1),Z4323,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1053 86),Z5448,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u42 Z2089 42),(R (R Z6802 u24 24) u88 88),(R u42 Z2089 42),(R u42 Z2089 42)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z447 65),Z4747,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1396 26),(R Z5834 u126 126),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2358,(R (R Z7318 u24 24) u88 88),Z2358,Z2358⟩,Z3451⟩,⟨⟨(R u79 Z647 79),Z4913,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6294 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z7550 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4051,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z793 79),(R Z5186 u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1961 102),Z6588,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u127 Z3049 127)⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4456,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1142,Z5504,Z1142,Z1142⟩,⟨(R u42 Z2145 42),(R (R Z6946 u24 24) u88 88),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z507 u106 106),Z4773,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1425,Z5992,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7490 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3517⟩,⟨⟨Z692,Z4954,Z692,Z692⟩,⟨(R Z1657 u88 88),(R (R Z6364 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2717 49),(R Z7642 u58 58),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z949,(R Z5246 u126 126),Z949,Z949⟩,⟨Z1977,Z6639,Z1977,Z1977⟩,(R u108 Z3100 108)⟩,⟨⟨(R u79 Z334 79),Z4537,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,Z5655,Z1273,Z1273⟩,⟨(R u108 Z2274 108),(R Z7035 u58 58),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z550 79),Z4832,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,Z6059,Z1447,Z1447⟩,⟨(R u113 Z2526 113),(R (R (R Z7511 u24 24) u58 58) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3578⟩,⟨⟨Z720,Z5006,Z720,Z720⟩,⟨(R Z1787 u36 36),(R (R (R Z6397 u24 24) u58 58) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 (R u56 Z2811 56) 63),(R Z7765 u58 58),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,Z3813⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4207,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z990,Z5301,Z990,Z990⟩,⟨Z2029,Z6696,Z2029,Z2029⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z379 u24 24),Z4688,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u58 58),Z5738,(R (R u26 (R Z1314 u18 18) 26) u58 58),(R (R u26 (R Z1314 u18 18) 26) u58 58)⟩,⟨Z2319,(R Z7106 u58 58),Z2319,Z2319⟩,Z3357⟩,⟨⟨(R u108 Z604 108),Z4878,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1504,Z6147,Z1504,Z1504⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7529 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3633⟩,⟨⟨(R u79 Z742 79),Z5060,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6460,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u56 (R Z2884 u24 24) 56),(R Z7852 u58 58),(R u56 (R Z2884 u24 24) 56),(R u56 (R Z2884 u24 24) 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z5140,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1906 102),Z6556,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R (R (R Z3014 u90 90) u106 106) u126 126)⟩,⟨⟨(R u65 Z232 65),Z4340,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5453 u126 126),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2109,(R Z6838 u58 58),Z2109,Z2109⟩,(R u63 Z3241 63)⟩,⟨⟨Z455,Z4753,Z455,Z455⟩,⟨Z1403,Z5858,Z1403,Z1403⟩,⟨(R u42 Z2367 42),(R (R Z7399 u24 24) u88 88),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3458⟩,⟨⟨(R u79 Z658 79),Z4919,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6328,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u56 Z2654 56),(R (R Z7555 u24 24) u88 88),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3708⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4069,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5209,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1965 102),(R Z6600 u58 58),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4484,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1167,Z5594,Z1167,Z1167⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R Z6950 u24 24) u88 88),(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4780,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1429,Z6004,Z1429,Z1429⟩,⟨(R Z2475 u44 44),(R (R Z7497 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3536⟩,⟨⟨Z696,Z4962,Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6372 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z7684 u58 58),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4129,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z953,Z5254,Z953,Z953⟩,⟨Z1989,Z6647,Z1989,Z1989⟩,(R u108 Z3111 108)⟩,⟨⟨(R u79 Z343 79),Z4547,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5662 u126 126),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 Z2278 108),(R (R Z7082 u24 24) u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3317⟩,⟨⟨(R u79 Z557 79),Z4838,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,(R Z6100 u58 58),Z1470,Z1470⟩,⟨(R u113 Z2531 113),(R (R Z7515 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3593⟩,⟨⟨(R u15 Z726 15),(R Z5011 u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1797 100),Z6407,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2846 127),(R Z7786 u58 58),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4212,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u82 Z1000 82),(R Z5306 u126 126),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u56 Z2040 56),(R (R Z6717 u24 24) u88 88),(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z403 u88 88),(R Z4708 u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1357,Z5743,Z1357,Z1357⟩,⟨Z2330,(R Z7144 u58 58),Z2330,Z2330⟩,Z3378⟩,⟨⟨(R u108 Z610 108),Z4890,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u26 Z1512 26),Z6163,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7533 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3642⟩,⟨⟨(R u79 Z746 79),Z5068,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6480,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u49 Z2927 49),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4008,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z768 15),Z5146,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1953 102),Z6563,(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z3018⟩,⟨⟨Z244,Z4356,Z244,Z244⟩,⟨(R u86 Z1111 86),Z5460,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2128,Z6865,Z2128,Z2128⟩,(R u127 Z3249 127)⟩,⟨⟨(R u26 Z471 26),Z4760,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1407 26),(R Z5871 u126 126),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2389 102),(R (R Z7405 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3465⟩,⟨⟨Z671,Z4925,Z671,Z671⟩,⟨(R Z1628 u24 24),(R (R Z6352 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2671 u36 36),(R (R (R Z7563 u24 24) u58 58) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4075,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z917,Z5216,Z917,Z917⟩,⟨(R u102 Z1969 102),Z6608,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3071⟩,⟨⟨Z300,Z4508,Z300,Z300⟩,⟨(R Z1179 u88 88),(R Z5607 u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2210 u44 44),(R (R Z6957 u24 24) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z518 15),Z4801,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1439,Z6019,Z1439,Z1439⟩,⟨(R Z2479 u44 44),(R (R Z7501 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3542⟩,⟨⟨Z704,Z4980,Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6380 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,(R Z7722 u58 58),Z2750,Z2750⟩,Z3767⟩⟩,⟨⟨⟨Z147,Z4148,Z147,Z147⟩,⟨(R Z965 u81 81),Z5262,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2002,Z6660,Z2002,Z2002⟩,(R u108 Z3117 108)⟩,⟨⟨Z354,(R Z4552 u126 126),Z354,Z354⟩,⟨(R Z1287 u81 81),Z5703,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z7086 u24 24) u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3321⟩,⟨⟨(R Z587 u44 44),(R Z4848 u126 126),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1494,(R (R Z6116 u24 24) u88 88),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3614⟩,⟨⟨(R u15 Z731 15),(R Z5035 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,Z6435,Z1817,Z1817⟩,⟨(R u127 Z2852 127),(R Z7814 u58 58),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4247,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u82 Z1012 82),Z5431,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z2060 102),(R (R Z6765 u24 24) u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3197⟩,⟨⟨(R u1 Z420 1),Z4733,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1371,(R Z5749 u126 126),Z1371,Z1371⟩,⟨Z2345,(R Z7169 u58 58),Z2345,Z2345⟩,Z3395⟩,⟨⟨(R u15 Z619 15),Z4899,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1528 86),Z6248,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2597 49),(R (R Z7539 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3651⟩,⟨⟨(R u79 Z751 79),Z5089,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6499,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u113 Z2940 113),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26295 ok26295)
