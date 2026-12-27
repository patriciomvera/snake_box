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
private def s32150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307490654584856) (lf 57349) (lf 57349)) (node (lf 12953329817) (lf 7896134297435675148328) (lf 12953329817) (lf 12953329817)) (node (lf 15638077577) (lf 882810542942093372) (lf 15638077577) (lf 15638077577)) (node (lf 16846315699) (lf 1098976177022189610) (lf 16846315699) (lf 16846315699))) (node (node (lf 1138699) (lf 1117015865977405536) (lf 1138699) (lf 1138699)) (node (lf 1941675) (lf 963875881695756352) (lf 1941675) (lf 1941675)) (node (lf 6510223377) (lf 990906273606893648) (lf 6510223377) (lf 6510223377)) (node (lf 1056887) (lf 1098989372369879100) (lf 1056887) (lf 1056887))) (node (node (lf 12013756563) (lf 8043708236831480463376) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 801717705861644300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 7231970428395444469768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408159)) (node (node (lf 51131384569869) (lf 981868289972715544) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559227) (lf 1004411579695415334) (lf 12953559227) (lf 12953559227)) (node (lf 7047274567) (lf 1098969578475929620) (lf 7047274567) (lf 7047274567)) (lf 3490135))) (node (node (node (lf 873778601320824964) (lf 107212853706780) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 88859811120682653817520134) (lf 7896044228741662457902) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027415749) (lf 1004413780731969604) (lf 14027415749) (lf 14027415749)) (node (lf 16712130743) (lf 8560226096787239862322) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206980094170578948) (lf 6420169578360718196752) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176664260774) (lf 981902374833176662) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410953375891) (lf 134154513014866) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023663) (lf 1098992671441682500) (lf 2023663) (lf 2023663))) (node (node (lf 85772108734596) (lf 6862891440528599253016) (lf 85772108734596) (lf 85772108734596)) (node (lf 8120639513) (lf 1004417075508805644) (lf 8120639513) (lf 8120639513)) (node (lf 14832853149) (lf 8117513223126915891208) (lf 14832853149) (lf 14832853149)) (lf 3375413)) (node (node (lf 121508719730829) (lf 8043564128240474112028) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557171361) (lf 882810541734133802) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712016101) (lf 8117414150532183326740) (lf 16712016101) (lf 16712016101)) (lf 3342691))) (node (node (node (lf 2617319431) (lf 878307492667850806) (lf 2617319431) (lf 2617319431)) (node (lf 2751782921) (lf 8043618185729653817398) (lf 2751782921) (lf 2751782921)) (node (lf 15906611397) (lf 134155385471044) (lf 15906611397) (lf 15906611397)) (node (lf 136905775456441) (lf 8117450199120411656248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892722831) (lf 8264898028930557345808) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 1004400582565707784) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426781003847) (lf 7231754255613330292744) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056833) (lf 1099008064738918470) (lf 1056833) (lf 1056833))) (node (node (lf 84626873552489231146975240) (lf 9150341748868272947224) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1116998273120780456) (lf 860285395295158292) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106390194929471084095471648) (lf 6789149493632830849036) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3506497)) (node (node (lf 86441664369572614215221262) (lf 7896134290838605381660) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 860290894866645042) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 1098992668220456980) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 981891934036115520) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15637749897) (lf 8265006138411358617658) (lf 15637749897) (lf 15637749897)) (node (lf 100949364644900102929465358) (lf 1004417079669555274) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255135803) (lf 8707854095871248138296) (lf 8255135803) (lf 8255135803))) (node (node (lf 114909770817677) (lf 8264961079325340647440) (lf 114909770817677) (lf 114909770817677)) (node (lf 1499191) (lf 990866691188293640) (lf 1499191) (lf 1499191)) (node (lf 1843353) (lf 7748380183268449107976) (lf 1843353) (lf 1843353)) (node (lf 3178765) (lf 8707854110164899299410) (lf 3178765) (lf 3178765))) (node (node (lf 3959660571) (lf 8264979098121896673304) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 1044940126843371540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 1098987170125365260) (lf 1990851) (lf 1990851)) (lf 3342667)) (node (node (lf 1318945) (lf 7084369471799921393704) (lf 1318945) (lf 1318945)) (node (lf 1630405) (lf 882810542673657912) (lf 1630405) (lf 1630405)) (node (lf 7449976937) (lf 7231970444888118886438) (lf 7449976937) (lf 7449976937)) (lf 878294295977984016)))) (node (node (node (node (lf 90119) (lf 1008913529116033048) (lf 90119) (lf 90119)) (node (lf 15101075617) (lf 963862687556223016) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 1044940129527726140) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355885498596) (lf 1098989371161919530) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9597722763) (lf 6198790635077291409424) (lf 9597722763) (lf 9597722763)) (node (lf 1548429) (lf 9150593972437638709312) (lf 1548429) (lf 1548429)) (node (lf 14027448465) (lf 1044957723055947856) (lf 14027448465) (lf 14027448465)) (node (lf 974959) (lf 1098992670904811580) (lf 974959) (lf 974959))) (node (node (lf 1220629) (lf 8043744265628499492880) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 1004403881369075724) (lf 3825655833) (lf 3825655833)) (node (lf 6510321755) (lf 8117414143935113560072) (lf 6510321755) (lf 6510321755)) (lf 3162407)) (node (node (lf 85837127663781805736280076) (lf 6420223628153316507676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105565801365660) (lf 990896932522786854) (lf 105565801365660) (lf 105565801365660)) (node (lf 16577798375) (lf 7305712375291212873748) (lf 16577798375) (lf 16577798375)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 878307491728326696) (lf 4630585349) (lf 4630585349)) (node (lf 100616656707719) (lf 837765196524503086) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832722117) (lf 945863680263340100) (lf 14832722117) (lf 14832722117)) (node (lf 16577781943) (lf 1098999267303587890) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537279629) (lf 7600761199080276983824) (lf 10537279629) (lf 10537279629)) (node (lf 385065) (lf 1008926171620704346) (lf 385065) (lf 385065)) (node (lf 981902380672499858) (lf 1062970465587028060) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1958079) (lf 8707854102468317904964) (lf 1958079) (lf 1958079))) (node (node (lf 5838921751) (lf 8043483061248158040088) (lf 5838921751) (lf 5838921751)) (node (lf 66524279021593) (lf 1044940126306500620) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 8560280116893024223240) (lf 794719) (lf 794719)) (lf 3408183)) (node (node (lf 8117414157133615939724) (lf 7084369465202851627036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1153027620231151800) (lf 936853737262678058) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 7674728321559367811092) (lf 7315742795) (lf 7315742795)) (lf 3342697))) (node (node (node (lf 10134560903) (lf 1008913531129298998) (lf 10134560903) (lf 10134560903)) (node (lf 3825541129) (lf 9150449851752004452406) (lf 3825541129) (lf 3825541129)) (node (lf 1062970472298791108) (lf 1004417079401119814) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16712114409) (lf 8560199078488010473528) (lf 16712114409) (lf 16712114409))) (node (node (lf 13892706439) (lf 6862972500923845558288) (lf 13892706439) (lf 13892706439)) (node (lf 102266796662930) (lf 846751503112175624) (lf 102266796662930) (lf 102266796662930)) (node (lf 14430134471) (lf 6272559592575707807752) (lf 14430134471) (lf 14430134471)) (node (lf 17248821441) (lf 1098999268914200650) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330428900450345598984) (lf 7084333434206809341976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1116998273120665752) (lf 846758100181942292) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 9445746397716005126304) (lf 6936804511016068513804) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195205)) (node (node (lf 1564833) (lf 8265123215508996046876) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 882803389875388466) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 8560280123490093989908) (lf 1941739) (lf 1941739)) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 963883583041880142) (lf 92919001325703) (lf 92919001325703)) (node (lf 10994736881380318601250) (lf 8265105217603160948794) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 113813078204559) (lf 1044946177043005514) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250171) (lf 1099008063799394360) (lf 16846250171) (lf 16846250171))) (node (node (lf 936836693155233932) (lf 7896044212248988041232) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407855654) (lf 1044957718224109576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 6789167505832317108232) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 8707908158857985982556) (lf 3326221) (lf 3326221))) (node (node (lf 10537361547) (lf 8043645190834743672856) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 1062930883168428052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 8707800028486463782924) (lf 7047258181) (lf 7047258181)) (lf 3539279)) (node (node (lf 6509830173) (lf 819747499480105000) (lf 6509830173) (lf 6509830173)) (node (lf 14027382921) (lf 891813887665029176) (lf 14027382921) (lf 14027382921)) (node (lf 893009) (lf 1098986072358551590) (lf 893009) (lf 893009)) (lf 878307490117713936)))) (node (node (node (node (lf 1204357) (lf 878301993364799516) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 1008898683830009896) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 1062972120223285308) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16645005540) (lf 1099008062859870250) (lf 16645005540) (lf 16645005540))) (node (node (lf 11476885643) (lf 7084234350616960499728) (lf 11476885643) (lf 11476885643)) (node (lf 129754989936780) (lf 8265105228598277226574) (lf 129754989936780) (lf 129754989936780)) (node (lf 15101206673) (lf 134154378010704) (lf 15101206673) (lf 15101206673)) (node (lf 2105591) (lf 1098999267974676540) (lf 2105591) (lf 2105591))) (node (node (lf 237589) (lf 8265123208911926280208) (lf 237589) (lf 237589)) (node (lf 31339772715033) (lf 882782499154460684) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241869853) (lf 8560172030501967134728) (lf 6241869853) (lf 6241869853)) (lf 3162411)) (node (node (lf 103914386186389) (lf 7895963154052764991516) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 1062954526560845862) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 7674674278363839266836) (lf 16577781927) (lf 16577781927)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 878301994572759086) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 9150449847353957941294) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832722061) (lf 1044942878508122180) (lf 14832722061) (lf 14832722061)) (node (lf 13872528070710259417144) (lf 7231970454783723536440) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1155205) (lf 9150287701274697891856) (lf 1155205) (lf 1155205)) (node (lf 532521) (lf 860264503768612872) (lf 532521) (lf 532521)) (node (lf 6241804357) (lf 1062977070374420584) (lf 6241804357) (lf 6241804357)) (node (lf 8658067577) (lf 1099008064604700740) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429659287) (lf 6420223625954293252120) (lf 14429659287) (lf 14429659287)) (node (lf 101717107875993) (lf 1062926485121916940) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843423) (lf 1099005861554880520) (lf 1843423) (lf 1843423)) (lf 3359035)) (node (node (lf 270359) (lf 8043618171436002656284) (lf 270359) (lf 270359)) (node (lf 565315) (lf 1044957720505810986) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 8707754996888236507156) (lf 16846266603) (lf 16846266603)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 927848738104918074) (lf 13355835527) (lf 13355835527)) (node (lf 12416524455) (lf 8265123229802647207990) (lf 12416524455) (lf 12416524455)) (node (lf 1062970471896088716) (lf 1044943978019749958) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 141303956185273) (lf 8560226100085774745656) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1140973581) (lf 8043564121643404345360) (lf 1140973581) (lf 1140973581)) (node (lf 1089973376620322962) (lf 891787499385962504) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 7674512142180183867400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 1098993771758633040) (lf 3219847) (lf 3219847))) (node (node (lf 88520954912905) (lf 783709906368053272) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665770) (lf 1004410478975811604) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925349) (lf 1098979473543856140) (lf 1925349) (lf 1925349)) (lf 3211591)) (node (node (lf 1564827) (lf 1116978477817331740) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 1044932977064927282) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 909359) (lf 1099005862360186900) (lf 909359) (lf 909359)) (lf 3359103))) (node (node (node (lf 92919001325701) (lf 113262784905294) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745452171) (lf 7896134310629814681664) (lf 11745452171) (lf 11745452171)) (node (lf 8191291231262545068174) (lf 1062960569982378058) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792364093) (lf 8707746011679214305340) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422724115) (lf 837748703850086416) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669491) (lf 134149546172424) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 6936804508817045258248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490073)) (node (node (lf 14698111123) (lf 7896134288639582126104) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 860280998456541222) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908965) (lf 1098999264753451020) (lf 1908965) (lf 1908965)) (lf 3162451)) (node (node (lf 4362346513) (lf 9150422822457658785832) (lf 4362346513) (lf 4362346513)) (node (lf 1712325) (lf 1004418177973239864) (lf 1712325) (lf 1712325)) (node (lf 7718199347) (lf 8560226090190170095654) (lf 7718199347) (lf 7718199347)) (lf 1008913528579162128)))) (node (node (node (node (lf 1597575) (lf 963877533110681628) (lf 1597575) (lf 1597575)) (node (lf 15302197380) (lf 8264961095818015064110) (lf 15302197380) (lf 15302197380)) (node (lf 13893197963) (lf 891820484734795844) (lf 13893197963) (lf 13893197963)) (node (lf 7986667575) (lf 8117414167024857743410) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 8264825971336519286800) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 9150593980134220103758) (lf 131403384971431) (lf 131403384971431)) (node (lf 6107586579) (lf 1044957723190165586) (lf 6107586579) (lf 6107586579)) (node (lf 2056439) (lf 1098987173883461700) (lf 2056439) (lf 2056439))) (node (node (lf 702645114753925252) (lf 1116971880747565072) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362543129) (lf 1004411577950584844) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057693) (lf 8117504215927661133832) (lf 68725987057693) (lf 68725987057693)) (lf 3211569)) (node (node (lf 121506840682645) (lf 6715398554930970476572) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 860285396771553322) (lf 1564847) (lf 1564847)) (node (lf 8121032745) (lf 8707691946493453205524) (lf 8121032745) (lf 8121032745)) (lf 3514795))) (node (node (node (lf 1155205) (lf 1008913530592428078) (lf 1155205) (lf 1155205)) (node (lf 1035927981128999046) (lf 9150593962542034059310) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027366541) (lf 1062957271447494724) (lf 14027366541) (lf 14027366541)) (node (lf 1693423836756508728) (lf 8560136028093227171896) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 5301739535) (lf 6862945479326081286160) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 860278797419986952) (lf 1466419) (lf 1466419)) (node (lf 186923151409220) (lf 134156258107500) (lf 186923151409220) (lf 186923151409220)) (node (lf 1056889) (lf 1098992671575900230) (lf 1056889) (lf 1056889))) (node (node (lf 14429642887) (lf 7600815246673852039192) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184553) (lf 860278798225293332) (lf 136902151184553) (lf 136902151184553)) (node (lf 1843297) (lf 8117234002149041668108) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 516123) (lf 8043645193033766928412) (lf 516123) (lf 516123)) (node (lf 1614019) (lf 134151827873834) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 7748569341049868779540) (lf 16040943787) (lf 16040943787)) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 1116999922454822970) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 1116992771468492854) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806795) (lf 134153706717247) (lf 61028331806795) (lf 61028331806795)) (node (lf 2056315) (lf 8560235107285029503032) (lf 2056315) (lf 2056315))) (node (node (lf 5435957261) (lf 6863008529720864587792) (lf 5435957261) (lf 5435957261)) (node (lf 4094107669) (lf 936853734980976648) (lf 4094107669) (lf 4094107669)) (node (lf 2040023) (lf 1098959682065825800) (lf 2040023) (lf 2040023)) (node (lf 3211529) (lf 8707908152260916215888) (lf 3211529) (lf 3211529))) (node (node (lf 12416458905) (lf 9150404799263056248856) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648939) (lf 1004417076045676564) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 8560136003903971360780) (lf 1990887) (lf 1990887)) (lf 3162443)) (node (node (lf 1826967) (lf 8264925063722461151272) (lf 1826967) (lf 1826967)) (node (lf 15503909063) (lf 1062972119552196658) (lf 15503909063) (lf 15503909063)) (node (lf 16040911055) (lf 7453313359374526644262) (lf 16040911055) (lf 16040911055)) (lf 3506559))) (node (node (node (lf 10268844169) (lf 117660831416406) (lf 10268844169) (lf 10268844169)) (node (lf 102816082649227) (lf 927847084676726848) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 134153975357514) (lf 1712209) (lf 1712209)) (node (lf 114852675792889672121417788) (lf 1098987173346590780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013707411) (lf 8265006115321614434320) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 860278797688422412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 7748461248061741924360) (lf 121510733373595) (lf 121510733373595)) (lf 3440925)) (node (node (lf 1286173) (lf 8043744270026546003992) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 860290894061338662) (lf 4362575901) (lf 4362575901)) (node (lf 16443547845) (lf 6789149498030877360148) (lf 16443547845) (lf 16443547845)) (lf 3424597)) (node (node (lf 10805813393) (lf 8043645199630836695080) (lf 10805813393) (lf 10805813393)) (node (lf 1613961) (lf 1062954527768805432) (lf 1613961) (lf 1613961)) (node (lf 16443662515) (lf 1098993768940060710) (lf 16443662515) (lf 16443662515)) (lf 878294296514854936))))) (node (node (node (node (node (lf 90117) (lf 927848735823216664) (lf 90117) (lf 90117)) (node (lf 15100813465) (lf 8265069178910537269288) (lf 15100813465) (lf 15100813465)) (node (lf 1908873) (lf 891816086688284732) (lf 1908873) (lf 1908873)) (node (lf 16309182643) (lf 8560118005998136262698) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885787659) (lf 123158389555296) (lf 2885787659) (lf 2885787659)) (node (lf 12684976269) (lf 8265123235300205346880) (lf 12684976269) (lf 12684976269)) (node (lf 1513262256791076880) (lf 1004423677142073424) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1056863) (lf 8117504244514963456060) (lf 1056863) (lf 1056863))) (node (node (lf 14161240211) (lf 8265069165716397735952) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 1004400582834143244) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 7453331357280361742344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440927)) (node (node (lf 85835946946058649289785356) (lf 9150593950447406153752) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 909832139229970470) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274535) (lf 7674611227969055965204) (lf 7047274535) (lf 7047274535)) (lf 3539287))) (node (node (node (lf 1089541) (lf 878297596123529256) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 8043618181331607306286) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832771275) (lf 936856481008582724) (lf 14832771275) (lf 14832771275)) (node (lf 16577880279) (lf 8707800049377184710706) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094371930116) (lf 6715317483540607893520) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1071961176664260750) (lf 9150593984532266614870) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092909203) (lf 134155385585746) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023647) (lf 8560235113882099269700) (lf 2023647) (lf 2023647))) (node (node (lf 1237015) (lf 7084252369413516525592) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 1004418175020449804) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101304989) (lf 8560235080896750436360) (lf 15101304989) (lf 15101304989)) (lf 3391797)) (node (node (lf 6936696433977169445004) (lf 8264925057125391384604) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197728441) (lf 1004410480452206634) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241449) (lf 8560136008302017871892) (lf 15638241449) (lf 15638241449)) (lf 3178857))) (node (node (node (lf 4764803079) (lf 927848737836482614) (lf 4764803079) (lf 4764803079)) (node (lf 7046766631) (lf 7896071254737473241142) (lf 7046766631) (lf 7046766631)) (node (lf 14832672909) (lf 909835989198389318) (lf 14832672909) (lf 14832672909)) (node (lf 16712130745) (lf 8707746009480191049784) (lf 16712130745) (lf 16712130745))) (node (node (lf 11745222795) (lf 9150341744470226436112) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 860288693024784392) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672326) (lf 8117197971152999383048) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8657838145) (lf 8560226109981379395658) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330320810210796666888) (lf 756688308603781144) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1116998273120780440) (lf 860288693830090772) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12987084341976450596896) (lf 6936723446222775697420) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3522881)) (node (node (lf 1319067) (lf 8265069172313467502620) (lf 1319067) (lf 1319067)) (node (lf 1459221259480481796) (lf 846774592856358962) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 8560235087493820203028) (lf 1941613) (lf 1941613)) (lf 3219847))) (node (node (node (lf 9740061028098481635332) (lf 1008913531800387648) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962468488) (lf 9150449853951027707962) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 945866978798223434) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315739) (lf 1098999267706241080) (lf 16846315739) (lf 16846315739))) (node (node (lf 720655664502898824) (lf 9150404794865009737744) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 1004423672310235144) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950489) (lf 8560036922513145774088) (lf 16711950489) (lf 16711950489)) (node (lf 3195149) (lf 1098999269451071570) (lf 3195149) (lf 3195149))) (node (node (lf 6107144219) (lf 837753101896597528) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 1044916484390510612) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1089999768121016514) (lf 1098989369148653580) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3359055)) (node (node (lf 2214830105) (lf 7896026211044618059816) (lf 2214830105) (lf 2214830105)) (node (lf 15637995717) (lf 882806688410271800) (lf 15637995717) (lf 15637995717)) (node (lf 909417) (lf 7305757421183091310630) (lf 909417) (lf 909417)) (lf 878297594512916496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999920173121560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671490523280) (lf 8265123222106065813544) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 50033081278475) (lf 1044957721713770556) (lf 50033081278475) (lf 50033081278475)) (node (lf 16645005554) (lf 8707800044979138199594) (lf 16645005554) (lf 16645005554))) (node (node (lf 10403029131) (lf 6420151563962208682000) (lf 10403029131) (lf 10403029131)) (node (lf 1941693) (lf 1008911877969543232) (lf 1941693) (lf 1941693)) (node (lf 15101206735) (lf 1062963874087403600) (lf 15101206735) (lf 15101206735)) (node (lf 974943) (lf 8560235109484052758588) (lf 974943) (lf 974943))) (node (node (lf 1946361877) (lf 8265105194513416765456) (lf 1946361877) (lf 1946361877)) (node (lf 8120639543) (lf 860290892316508172) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057755) (lf 8560136001704948105224) (lf 68725987057755) (lf 68725987057755)) (lf 3211559)) (node (node (lf 85837127663780156267462668) (lf 6715371533333206204444) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 1004423674323501094) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 8707664924895688933396) (lf 15638257831) (lf 15638257831)) (lf 3539291))) (node (node (node (lf 1409392645) (lf 1008913530189774888) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 7896071250339426730030) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906463941) (lf 1004418178778546244) (lf 15906463941) (lf 15906463941)) (node (lf 16577650871) (lf 8707908135768241799218) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537279629) (lf 7895909104260166680592) (lf 10537279629) (lf 10537279629)) (node (lf 4362461201) (lf 1117015861212676192) (lf 4362461201) (lf 4362461201)) (node (lf 1089988771729391762) (lf 1062972122370768988) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1827007) (lf 1098999268511547460) (lf 1827007) (lf 1827007))) (node (node (lf 10268893331) (lf 8264843990133075312664) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719529) (lf 1044912086343999500) (lf 106115288719529) (lf 106115288719529)) (node (lf 778331) (lf 8707854069482969071624) (lf 778331) (lf 778331)) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 8043600157037493141532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 1004418177033715754) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 8560172037099036901396) (lf 7315742763) (lf 7315742763)) (lf 3178861))) (node (node (node (lf 11208302727) (lf 1116999922186387510) (lf 11208302727) (lf 11208302727)) (node (lf 7046897705) (lf 864791192335286326) (lf 7046897705) (lf 7046897705)) (node (lf 990906280788394124) (lf 1004418178912763974) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 136905641238713) (lf 1098989372101443640) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892968591) (lf 7084333429808762830864) (lf 13892968591) (lf 13892968591)) (node (lf 133053390700723) (lf 882810539452432392) (lf 133053390700723) (lf 133053390700723)) (node (lf 16577650899) (lf 6567707497755597504520) (lf 16577650899) (lf 16577650899)) (node (lf 141303889002688) (lf 1099008065007353930) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10330428900450345582600) (lf 7895990173451506008088) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1531963) (lf 1004406080929234964) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 7674674273965792755724) (lf 876645) (lf 876645)) (lf 3293509)) (node (node (lf 1826977) (lf 981870488995971100) (lf 1826977) (lf 1826977)) (node (lf 12027736550504854511682) (lf 936846585403932722) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941733) (lf 8707854076080038838292) (lf 1941733) (lf 1941733)) (lf 3441021))) (node (node (node (lf 10268778631) (lf 981897981551394894) (lf 10268778631) (lf 10268778631)) (node (lf 10994736874783047434250) (lf 9150566947541339553850) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717199) (lf 1044946171204460618) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846119099) (lf 7674728343549600366652) (lf 16846119099) (lf 16846119099))) (node (node (lf 936836693155233928) (lf 8043618164838932889616) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407855638) (lf 1062954524547579912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 1098971776693911560) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375385) (lf 1099005867192025180) (lf 3375385) (lf 3375385))) (node (node (lf 12550643867) (lf 8265006119719660945432) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 1062972117538930708) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 1098992667683586060) (lf 7315693637) (lf 7315693637)) (lf 3211601)) (node (node (lf 2214797329) (lf 7084387486198430908456) (lf 2214797329) (lf 2214797329)) (node (lf 1908935) (lf 1004411580903374904) (lf 1908935) (lf 1908935)) (node (lf 860241) (lf 7674737338654227218470) (lf 860241) (lf 860241)) (lf 927848735286345744)))) (node (node (node (node (lf 1597573) (lf 878304192388087836) (lf 1597573) (lf 1597573)) (node (lf 1384581) (lf 1116985074887098408) (lf 1384581) (lf 1384581)) (node (lf 12175328519691862294538) (lf 134153237921852) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2023543) (lf 7674674294856513683506) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 7600743184681767469072) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 9150548944137946316878) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 134155385569360) (lf 1728595) (lf 1728595)) (node (lf 2105583) (lf 8707908141265799938108) (lf 2105583) (lf 2105583))) (node (node (lf 86321931657363) (lf 981863891926204432) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524279136297) (lf 1004410478438940684) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 1098986070345285640) (lf 68725718605853) (lf 68725718605853)) (lf 3195179)) (node (node (lf 121506572230805) (lf 8264898035527627112476) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 1062972118746890278) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 7748461254658811691028) (lf 15503777959) (lf 15503777959)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 878307492130979886) (lf 10000343173) (lf 10000343173)) (node (lf 819750800968704134) (lf 864786794288775214) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15906463885) (lf 1044942872669577284) (lf 15906463885) (lf 15906463885)) (node (lf 1693423836756623416) (lf 7674692312553558081592) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1286285) (lf 702640715028725776) (lf 1286285) (lf 1286285)) (node (lf 335889) (lf 630578720997998600) (lf 335889) (lf 335889)) (node (lf 6241804309) (lf 134155988697183) (lf 6241804309) (lf 6241804309)) (node (lf 1056893) (lf 1098989373040967750) (lf 1056893) (lf 1056893))) (node (node (lf 12282159251) (lf 6715371531134182948888) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297257) (lf 1062972117002059788) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 1099008060578168840) (lf 1827035) (lf 1827035)) (lf 3391803)) (node (node (lf 270351) (lf 8264979100320919928860) (lf 270351) (lf 270351)) (node (lf 581699) (lf 1062954526829281322) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 1098987170662236180) (lf 15906726091) (lf 15906726091)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 963877535123947578) (lf 11208417415) (lf 11208417415)) (node (lf 11342766217) (lf 981884782647132214) (lf 11342766217) (lf 11342766217)) (node (lf 1062970472298741900) (lf 1044957722384859206) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 17249018041) (lf 8707800052675719594040) (lf 17249018041) (lf 17249018041))) (node (node (lf 1140973577) (lf 8264925050528321617936) (lf 1140973577) (lf 1140973577)) (node (lf 4094107699) (lf 1004411577682149384) (lf 4094107699) (lf 4094107699)) (node (lf 1843415) (lf 8117233999950018412552) (lf 1843415) (lf 1843415)) (node (lf 3293443) (lf 8560280156475442823248) (lf 3293443) (lf 3293443))) (node (node (lf 10805780629) (lf 6863008534118911098904) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 891794096455729172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 7231970430594467725324) (lf 1990885) (lf 1990885)) (lf 3227975)) (node (node (lf 1826971) (lf 6715398561528040243240) (lf 1826971) (lf 1826971)) (node (lf 14430101703) (lf 1044957721042681906) (lf 14430101703) (lf 14430101703)) (node (lf 7449731119) (lf 1099008061383475220) (lf 7449731119) (lf 7449731119)) (lf 3383707))) (node (node (node (lf 10268778629) (lf 981902379597906006) (lf 10268778629) (lf 10268778629)) (node (lf 15772016811) (lf 8043708263219759530048) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092566125297806) (lf 1062972121162809418) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 14020102025499227553884) (lf 1098986073834946620) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5570453523) (lf 7600923328666862616592) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 134155384979464) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 7231952413996934955016) (lf 121510733439179) (lf 121510733439179)) (lf 3522841)) (node (node (lf 12550627467) (lf 8043708241229526974488) (lf 12550627467) (lf 12550627467)) (node (lf 4094124061) (lf 860285396503117862) (lf 4094124061) (lf 4094124061)) (node (lf 16443613413) (lf 8707908114877520871436) (lf 16443613413) (lf 16443613413)) (lf 3195219)) (node (node (lf 6509830161) (lf 837761897989619752) (lf 6509830161) (lf 6509830161)) (node (lf 15638077637) (lf 1004423675531460664) (lf 15638077637) (lf 15638077637)) (node (lf 16577896691) (lf 8707800042780114944038) (lf 16577896691) (lf 16577896691)) (lf 1116999919636250640)))) (node (node (node (node (lf 1204363) (lf 981891931620196380) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 9150404811357684154414) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 1004411581708681284) (lf 15772377291) (lf 15772377291)) (node (lf 16712130803) (lf 1098981675117281330) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887580933094851559428) (lf 9150269686876188377104) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384971407) (lf 1008919574550937678) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618214931) (lf 1062964968028889170) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056431) (lf 1098989372906750020) (lf 2056431) (lf 2056431))) (node (node (lf 85772108734610) (lf 6198808653873847435288) (lf 85772108734610) (lf 85772108734610)) (node (lf 8120705081) (lf 909804096918732812) (lf 8120705081) (lf 8120705081)) (node (lf 8389369885) (lf 8560226073697495678984) (lf 8389369885) (lf 8389369885)) (lf 3244337)) (node (node (lf 103914386137229) (lf 6862972507520915324956) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 860288695306485802) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004648) (lf 1098979474080727060) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3539297))) (node (node (node (lf 1220741) (lf 1116999921649516590) (lf 1220741) (lf 1220741)) (node (lf 1035927981531652230) (lf 1008901982364893230) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15906611409) (lf 1062972120760156228) (lf 15906611409) (lf 15906611409)) (node (lf 136905775554793) (lf 1098981675519934520) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731956875) (lf 7084306408210998558736) (lf 9731956875) (lf 9731956875)) (node (lf 3959873587) (lf 1004393985495842824) (lf 3959873587) (lf 3959873587)) (node (lf 186923151409172) (lf 5460866824533992112136) (lf 186923151409172) (lf 186923151409172)) (node (lf 8658034785) (lf 1098993771087544390) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429905047) (lf 7895963151853741735960) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184537) (lf 1004393986301149204) (lf 136902151184537) (lf 136902151184537)) (node (lf 12987084341976450695248) (lf 8559955859918876213260) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3350935)) (node (node (lf 778267) (lf 8265006121918684200988) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 134155385258026) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 8117504222524730900500) (lf 16846250187) (lf 16846250187)) (lf 3449251))) (node (node (node (lf 1122313) (lf 107214866972730) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 7600923351756606799930) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806791) (lf 134153706922054) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389615731) (lf 8707809059874974351416) (lf 8389615731) (lf 8389615731))) (node (node (lf 5435957257) (lf 7084369458605781860368) (lf 5435957257) (lf 5435957257)) (node (lf 169328817668146) (lf 936823495659749384) (lf 169328817668146) (lf 169328817668146)) (node (lf 1761433) (lf 6567788562548890320904) (lf 1761433) (lf 1761433)) (node (lf 3227913) (lf 1099005866386718800) (lf 3227913) (lf 3227913))) (node (node (lf 12416393353) (lf 819738703387082776) (lf 12416393353) (lf 12416393353)) (node (lf 103916399648923) (lf 945837291984273428) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 8707709956493916209164) (lf 1892547) (lf 1892547)) (lf 3195211)) (node (node (lf 1564815) (lf 9150368779262130241576) (lf 1564815) (lf 1564815)) (node (lf 14430036103) (lf 134155385323570) (lf 14430036103) (lf 14430036103)) (node (lf 16040911023) (lf 8560118003799113007142) (lf 16040911023) (lf 16040911023)) (lf 3539327))) (node (node (node (lf 11342585993) (lf 1008926176385433690) (lf 11342585993) (lf 11342585993)) (node (lf 1053944579064422538) (lf 8043744292016778559552) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6510223439) (lf 134155385520202) (lf 6510223439) (lf 6510223439)) (node (lf 14020088513050138345532) (lf 7674755365147364638780) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14161191059) (lf 9150449830861283524624) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1004393985764278284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 8560117987306438590472) (lf 138003407855819) (lf 138003407855819)) (lf 3490077)) (node (node (lf 33537050976269) (lf 8265105198911463276568) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389140541) (lf 1004406082137194534) (lf 8389140541) (lf 8389140541)) (node (lf 2007269) (lf 7674593213570546450452) (lf 2007269) (lf 2007269)) (lf 3359063)) (node (node (lf 12953329821) (lf 8265006128515753967656) (lf 12953329821) (lf 12953329821)) (node (lf 15637979273) (lf 1062972119954849848) (lf 15637979273) (lf 15637979273)) (node (lf 16577880275) (lf 8707908129171172032550) (lf 16577880275) (lf 16577880275)) (lf 878297595049787416))))) (node (node (node (node (node (lf 286725) (lf 963877532842246168) (lf 286725) (lf 286725)) (node (lf 12953329809) (lf 9150512894450206359592) (lf 12953329809) (lf 12953329809)) (node (lf 1044949476048404616) (lf 936852082962071612) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9224480056519836713138) (lf 7674692304856976687146) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033271307) (lf 136352529088632) (lf 5033271307) (lf 5033271307)) (node (lf 15906349227) (lf 9150566950839874437184) (lf 15906349227) (lf 15906349227)) (node (lf 1712335) (lf 1044949475577888848) (lf 1712335) (lf 1712335)) (node (lf 1007735) (lf 8560226102284798001212) (lf 1007735) (lf 1007735))) (node (node (lf 14161436819) (lf 9150512881256066826256) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 860288693293219852) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956382669815962) (lf 7674692286165279014920) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490079)) (node (node (lf 85837127537679366701088780) (lf 1008889887736987672) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 1004417077253636134) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 8707628896098669903892) (lf 6912794663) (lf 6912794663)) (lf 3359067))) (node (node (node (lf 872488965) (lf 878301994170105896) (lf 872488965) (lf 872488965)) (node (lf 96218610196615) (lf 8264979110216524578862) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906513099) (lf 1004417079266902084) (lf 15906513099) (lf 15906513099)) (node (lf 16577880247) (lf 1098992670233722930) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246859) (lf 6862891436130552741904) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664227982) (lf 1008923972597448790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361344659) (lf 1044956066809110620) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023615) (lf 1098993770953326660) (lf 2023615) (lf 2023615))) (node (node (lf 3691192343) (lf 7600761203478323494936) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 990868890211549196) (lf 66524816023593) (lf 66524816023593)) (node (lf 123160135155868) (lf 8707809033486695284744) (lf 123160135155868) (lf 123160135155868)) (lf 3424565)) (node (node (lf 8117288054694580748428) (lf 9150368772665060474908) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197695649) (lf 891817740988891178) (lf 141300197695649) (lf 141300197695649)) (node (lf 16712016041) (lf 8707709960891962720276) (lf 16712016041) (lf 16712016041)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 963877534855512118) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 8043645207327418089526) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906414733) (lf 936857586962661446) (lf 15906414733) (lf 15906414733)) (node (lf 141303956283625) (lf 1098986073566511160) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892706443) (lf 756683910557270032) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 1004403881100640264) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104422856248672278) (lf 1098955284019249160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018081) (lf 1098992671844335690) (lf 17249018081) (lf 17249018081))) (node (node (lf 10330428900450345598996) (lf 6715398552731947221016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1116994424628641944) (lf 1004403881905946644) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15101305041) (lf 1098969577939058700) (lf 15101305041) (lf 15101305041)) (lf 3547567)) (node (node (lf 1319063) (lf 8043744272225569259548) (lf 1319063) (lf 1319063)) (node (lf 1876165) (lf 1004406082942500914) (lf 1876165) (lf 1876165)) (node (lf 8389501029) (lf 8707809040083765051412) (lf 8389501029) (lf 8389501029)) (lf 3375485))) (node (node (node (lf 9740061028098951421956) (lf 1116999922857476160) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1400875) (lf 864793391358541882) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 1004418179181199434) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315707) (lf 8707908139066776682552) (lf 16846315707) (lf 16846315707))) (node (node (lf 7674566190327676371080) (lf 819734305340571664) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633258007) (lf 1044940126038065160) (lf 65424633258007) (lf 65424633258007)) (node (lf 2039961) (lf 8707610875103090622472) (lf 2039961) (lf 2039961)) (node (lf 3244301) (lf 1099005866520936530) (lf 3244301) (lf 3244301))) (node (node (lf 6107389979) (lf 7600923333064909127704) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 1044957719029415956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 8117504218126684389388) (lf 1876069) (lf 1876069)) (lf 3457359)) (node (node (lf 2214830097) (lf 8264961092519480180776) (lf 2214830097) (lf 2214830097)) (node (lf 1712327) (lf 1004410481391730744) (lf 1712327) (lf 1712327)) (node (lf 7315726417) (lf 1098981674311974950) (lf 7315726417) (lf 7315726417)) (lf 878301992559493136)))) (node (node (node (node (lf 1106053) (lf 107212585271320) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 981877086065737768) (lf 319523) (lf 319523)) (node (lf 12175328519692063694914) (lf 1062954528037240892) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136355885498596) (lf 1098992669696852010) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11476787339) (lf 6715299469142098378768) (lf 11476787339) (lf 11476787339)) (node (lf 1941645) (lf 1116998269026631744) (lf 1941645) (lf 1941645)) (node (lf 1843409) (lf 1062963868517261392) (lf 1843409) (lf 1843409)) (node (lf 115457138689183988937637950) (lf 1098993770416455740) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946361877) (lf 9150548910053085855760) (lf 1946361877) (lf 1946361877)) (node (lf 35737953558553) (lf 846753702135431180) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 8707709954294892953608) (lf 53332555816989) (lf 53332555816989)) (lf 3227943)) (node (node (lf 85837127663781805736230924) (lf 6862945485923151052828) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 1044940128051331110) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 1098976175545794580) (lf 16040911047) (lf 16040911047)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 1116999921246863400) (lf 4630618117) (lf 4630618117)) (node (lf 127004935774343) (lf 8043645202929371578414) (lf 127004935774343) (lf 127004935774343)) (node (lf 13624713357) (lf 990899676537126980) (lf 13624713357) (lf 13624713357)) (node (lf 2039929) (lf 1099005864373452850) (lf 2039929) (lf 2039929))) (node (node (lf 1187981) (lf 8043483056850111528976) (lf 1187981) (lf 1187981)) (node (lf 532527) (lf 105015977697340) (lf 532527) (lf 532527)) (node (lf 1089990970752647314) (lf 134155385667676) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9445859000902036996286) (lf 8707908145663846449220) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893319) (lf 9150287705672744402968) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 1044957718492545036) (lf 106115288719513) (lf 106115288719513)) (node (lf 778327) (lf 1098999264485015560) (lf 778327) (lf 778327)) (lf 3506487)) (node (node (lf 8117414157133615890572) (lf 8264961085922410414108) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231151776) (lf 1004423674591936554) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 8707745989688981749780) (lf 7181262891) (lf 7181262891)) (lf 3441009))) (node (node (node (lf 13355786375) (lf 107214598537270) (lf 13355786375) (lf 13355786375)) (node (lf 7046766601) (lf 8265069186607118663734) (lf 7046766601) (lf 7046766601)) (node (lf 1062963874826322060) (lf 990900776048754758) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16712114361) (lf 7748569360841078079544) (lf 16712114361) (lf 16712114361))) (node (node (lf 7600842263877932630150) (lf 7600842263873569800208) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133053122240658) (lf 882780300131205128) (lf 133053122240658) (lf 133053122240658)) (node (lf 14430134423) (lf 6789068426640514777096) (lf 14430134423) (lf 14430134423)) (node (lf 3162371) (lf 8560235120479169036368) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 8264925054926368129048) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487979) (lf 882810540257738772) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 8560117989505461846028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342661)) (node (node (lf 1269911) (lf 9150593952646429409308) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 990889780932476978) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 1098999265290321940) (lf 1957999) (lf 1957999)) (lf 3506557))) (node (node (node (lf 11342520455) (lf 1008919579315667022) (lf 11342520455) (lf 11342520455)) (node (lf 10994736881380117200906) (lf 1008908579434659898) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532684431) (lf 1044957722653294666) (lf 131405532684431) (lf 131405532684431)) (node (lf 1130536563082215610) (lf 8117450201319434911804) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 936836693155217544) (lf 8264979093723850162192) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730989123407757334) (lf 1062972116733624328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 6789203534629336137736) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408153) (lf 1099008066215313500) (lf 3408153) (lf 3408153))) (node (node (lf 14698127515) (lf 9150449835259330035736) (lf 14698127515) (lf 14698127515)) (node (lf 4362575931) (lf 134153237594132) (lf 4362575931) (lf 4362575931)) (node (lf 15906709733) (lf 1098993767195230220) (lf 15906709733) (lf 15906709733)) (lf 3244369)) (node (node (lf 4362346521) (lf 7896044225443127574568) (lf 4362346521) (lf 4362346521)) (node (lf 1630345) (lf 936849883938816056) (lf 1630345) (lf 1630345)) (node (lf 13577380159482921549904) (lf 8707755006783841157158) (lf 13577380159482921549904) (lf 13577380159482921549904)) (lf 963877532305375248)))) (node (node (node (node (lf 1138823) (lf 878307490923020316) (lf 1138823) (lf 1138823)) (node (lf 1876137) (lf 6863008546213539004462) (lf 1876137) (lf 1876137)) (node (lf 14698537163) (lf 134155385405500) (lf 14698537163) (lf 14698537163)) (node (lf 8121147479) (lf 8117396152626348228658) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624500363) (lf 7895891089861657165840) (lf 13624500363) (lf 13624500363)) (node (lf 3154468903) (lf 8265123242996786741326) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 990907373118521426) (lf 6107619411) (lf 6107619411)) (node (lf 2105567) (lf 1099005865044541500) (lf 2105567) (lf 2105567))) (node (node (lf 86321931657349) (lf 9150593946049359642640) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279136281) (lf 891817738975625228) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389402717) (lf 1098987169856929800) (lf 8389402717) (lf 8389402717)) (lf 3309867)) (node (node (lf 88521223348365) (lf 9150341751067296202780) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 134153237741606) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 8117396136133673811988) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473761))) (node (node (node (lf 1122437) (lf 927848737299611694) (lf 1122437) (lf 1122437)) (node (lf 1035927981531660455) (lf 8265123225404600696878) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14832771269) (lf 1044957722250641476) (lf 14832771269) (lf 14832771269)) (node (lf 1693419988264484920) (lf 7748479288848530505784) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1171471) (lf 6420223621556246741008) (lf 1171471) (lf 1171471)) (node (lf 532497) (lf 1004379691844468744) (lf 532497) (lf 532497)) (node (lf 5570600981) (lf 134155989672040) (lf 5570600981) (lf 5570600981)) (node (lf 8658067553) (lf 8560226107782356140102) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642899) (lf 6862945483724127797272) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297241) (lf 134149814607884) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 6789068428839538032652) (lf 1827031) (lf 1827031)) (lf 3440955)) (node (node (lf 778273) (lf 9150422815860589019164) (lf 778273) (lf 778273)) (node (lf 614467) (lf 1062972119015325738) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 8707773011286746021908) (lf 15906726059) (lf 15906726059)) (lf 3375481))) (node (node (node (lf 13355901063) (lf 981891933633462330) (lf 13355901063) (lf 13355901063)) (node (lf 15637749927) (lf 9150593966940080570422) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 1062958376529264710) (lf 1695823) (lf 1695823)) (node (lf 16712016057) (lf 1098992670636376120) (lf 16712016057) (lf 16712016057))) (node (node (lf 1140957193) (lf 9150368766067990708240) (lf 1140957193) (lf 1140957193)) (node (lf 3825623061) (lf 909832137216704520) (lf 3825623061) (lf 3825623061)) (node (lf 16711950551) (lf 8559955857719852957704) (lf 16711950551) (lf 16711950551)) (node (lf 3318163) (lf 8707854109065387671632) (lf 3318163) (lf 3318163))) (node (node (lf 10268876937) (lf 7084369463003828371480) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550600218) (lf 1004411578487455764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 7674692288364302270476) (lf 1876163) (lf 1876163)) (lf 3293511)) (node (node (lf 1237135) (lf 6862972514117985091624) (lf 1237135) (lf 1237135)) (node (lf 15503843527) (lf 1062954527366152242) (lf 15503843527) (lf 15503843527)) (node (lf 16040943823) (lf 1098976176753754150) (lf 16040943823) (lf 16040943823)) (lf 3408255))) (node (node (node (lf 11342520453) (lf 1008923977362178134) (lf 11342520453) (lf 11342520453)) (node (lf 12550758539) (lf 8265069192104676802624) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 134153975185471) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 14020102025499227553852) (lf 7674737350748855124028) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10134659219) (lf 7896071233846752313360) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 666609717040283660) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 7453313342881852227592) (lf 138003542139091) (lf 138003542139091)) (lf 3375389)) (node (node (lf 14698111115) (lf 8265069170114444247064) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 860288695038050342) (lf 8389107771) (lf 8389107771)) (node (lf 15906676933) (lf 1099005861823315980) (lf 15906676933) (lf 15906676933)) (lf 3375445)) (node (node (lf 6510092321) (lf 7600923341861002149928) (lf 6510092321) (lf 6510092321)) (node (lf 14027366537) (lf 1044940129259290680) (lf 14027366537) (lf 14027366537)) (node (lf 16846332147) (lf 1098992669428416550) (lf 16846332147) (lf 16846332147)) (lf 107212048400400)))) (node (node (node (node (lf 1597579) (lf 1008913529384468508) (lf 1597579) (lf 1597579)) (node (lf 30239724199943) (lf 819750798014988334) (lf 30239724199943) (lf 30239724199943)) (node (lf 14698504331) (lf 909834889686761540) (lf 14698504331) (lf 14698504331)) (node (lf 16712130791) (lf 1098986073163857970) (lf 16712130791) (lf 16712130791))) (node (node (lf 1206973497100812292) (lf 684626316519211024) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 131403384938639) (lf 8265123247394833252438) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438020456222074355730) (lf 1062972121699680338) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2056415) (lf 8560226106682844512324) (lf 2056415) (lf 2056415))) (node (node (lf 83572884127876) (lf 6420169582758764707864) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825541145) (lf 936853735249412108) (lf 3825541145) (lf 3825541145)) (node (lf 15101305051) (lf 8707800026287440527368) (lf 15101305051) (lf 15101305051)) (lf 3309873)) (node (node (lf 121506572181645) (lf 7084333436405832597532) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575929) (lf 1004403883382341674) (lf 4362575929) (lf 4362575929)) (node (lf 16712016103) (lf 7231970434992514236436) (lf 16712016103) (lf 16712016103)) (lf 3162467))) (node (node (node (lf 13221666949) (lf 107214061666350) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 1116988373421981742) (lf 1384489) (lf 1384489)) (node (lf 14832771213) (lf 134153573490756) (lf 14832771213) (lf 14832771213)) (node (lf 16712130805) (lf 7674728341350577111096) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731956871) (lf 7600815242275805528080) (lf 9731956871) (lf 9731956871)) (node (lf 3691405331) (lf 860280996443275272) (lf 3691405331) (lf 3691405331)) (node (lf 186923151294484) (lf 6789032397843495747592) (lf 186923151294484) (lf 186923151294484)) (node (lf 8658034753) (lf 1098999268645765190) (lf 8658034753) (lf 8658034753))) (node (node (lf 1253401) (lf 8043537104443686584344) (lf 1253401) (lf 1253401)) (node (lf 136901614182553) (lf 860280997248581652) (lf 136901614182553) (lf 136901614182553)) (node (lf 12986944728738600452128) (lf 8707529812508821061644) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3408193)) (node (node (lf 188431) (lf 9150449837458353291292) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 860288695843356722) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 8560226080294565445652) (lf 16846250155) (lf 16846250155)) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 927848738507571264) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524425) (lf 7896071256936496496698) (lf 12416524425) (lf 12416524425)) (node (lf 61028197556295) (lf 134155385487430) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389615707) (lf 1098993770148020280) (lf 8389615707) (lf 8389615707))) (node (node (lf 114908697059469) (lf 7600878292670588829712) (lf 114908697059469) (lf 114908697059469)) (node (lf 1387141674337452052) (lf 1004417075240370184) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 16711868569) (lf 6789149491433807593480) (lf 16711868569) (lf 16711868569)) (node (lf 3293449) (lf 1099008065410007120) (lf 3293449) (lf 3293449))) (node (node (lf 6789122479188201341064) (lf 7084387477402337886232) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001394393259) (lf 990873288258060308) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 1098981672567144460) (lf 1990891) (lf 1990891)) (lf 3244363)) (node (node (lf 1826959) (lf 783718702461075496) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 860290895269298232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 8707691956389057855526) (lf 16040714415) (lf 16040714415)) (lf 878285499884830736))) (node (node (node (lf 11342651529) (lf 1117012567442522202) (lf 11342651529) (lf 11342651529)) (node (lf 1548459) (lf 8265105220901695832128) (lf 1548459) (lf 1548459)) (node (lf 53331750412305) (lf 945870277333106768) (lf 53331750412305) (lf 53331750412305)) (node (lf 14020102025498287898684) (lf 7748542341442337062972) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12013723795) (lf 864770301614358544) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1004396184787566604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 8707691939896383438856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522845)) (node (node (lf 51129237020685) (lf 963853891463200792) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311901) (lf 882810541465698342) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876165) (lf 8560036929110215540756) (lf 1876165) (lf 1876165)) (lf 3408215)) (node (node (lf 15100813469) (lf 9150449844055423057960) (lf 15100813469) (lf 15100813469)) (node (lf 1908945) (lf 134153237889080) (lf 1908945) (lf 1908945)) (node (lf 16577880243) (lf 1099005863568146470) (lf 16577880243) (lf 16577880243)) (lf 878301993096364056))))) (node (node (node (node (node (lf 548869) (lf 981891931351760920) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 8265105207707556298792) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1004417078730031164) (lf 1663051) (lf 1663051)) (node (lf 136355885498596) (lf 8117414162626811232298) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5033517067) (lf 5756068777307456864272) (lf 5033517067) (lf 5033517067)) (node (lf 15906201741) (lf 981890280205271104) (lf 15906201741) (lf 15906201741)) (node (lf 15101206735) (lf 1044949469739343952) (lf 15101206735) (lf 15101206735)) (node (lf 1007711) (lf 8707800054874742849596) (lf 1007711) (lf 1007711))) (node (node (lf 7748434236364146507923) (lf 927820696397660176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 828739303625916428) (lf 3825655849) (lf 3825655849)) (node (lf 1810525) (lf 7748479262460251439112) (lf 1810525) (lf 1810525)) (lf 3522847)) (node (node (lf 85837127663781805736280084) (lf 1116976278794076184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559197) (lf 1004418176765280294) (lf 12953559197) (lf 12953559197)) (node (lf 16040927463) (lf 1098971777499217940) (lf 16040927463) (lf 16040927463)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 878304193193394216) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 9150422825756193669166) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027415693) (lf 945863686705791044) (lf 14027415693) (lf 14027415693)) (node (lf 16577781975) (lf 1098993769745367090) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155211) (lf 7084252365015470014480) (lf 1155211) (lf 1155211)) (node (lf 4362461225) (lf 9150593986731289870426) (lf 4362461225) (lf 4362461225)) (node (lf 1089990970954113218) (lf 1044957723861254236) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1958111) (lf 8560280149878373056580) (lf 1958111) (lf 1958111))) (node (node (lf 5838675991) (lf 7895909108658213191704) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023577) (lf 1004423672578670604) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 1098993766926794760) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 8117414157133615939732) (lf 783712105391308828) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305118368) (lf 1004413778987139114) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1117020816129425576) (lf 1098981673104015380) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309929))) (node (node (node (lf 9597689991) (lf 981891933365026870) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 8265006136212335362102) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611341) (lf 936857580520210502) (lf 15906611341) (lf 15906611341)) (node (lf 17249018101) (lf 1098987173078155320) (lf 17249018101) (lf 17249018101))) (node (node (lf 11745222791) (lf 6715398548333900709904) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 860290892048072712) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248573974) (lf 6124985639985762959368) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018049) (lf 1098993771355979850) (lf 17249018049) (lf 17249018049))) (node (node (lf 10330428896601853558792) (lf 6862972505321892069400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9150449853405433495704) (lf 860290892853379092) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 17248821469) (lf 1098976175008923660) (lf 17248821469) (lf 17248821469)) (lf 3178821)) (node (node (lf 1319055) (lf 8265105201110486532124) (lf 1319055) (lf 1319055)) (node (lf 1613957) (lf 882810542271004722) (lf 1613957) (lf 1613957)) (node (lf 1639378441399517284) (lf 1098993767732101140) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3391869))) (node (node (node (lf 9731907719) (lf 107215269625920) (lf 9731907719) (lf 9731907719)) (node (lf 10994520702000933650442) (lf 8043708259921224646714) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912858300559) (lf 1004423676739420234) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250203) (lf 1099005864776106040) (lf 16846250203) (lf 16846250203))) (node (node (lf 936828446616682632) (lf 7084387473004291375120) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93694038668630720082395158) (lf 1044909887320743944) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136354475983000) (lf 1098969577670623240) (lf 136354475983000) (lf 136354475983000)) (node (lf 3293453) (lf 1099008065544224850) (lf 3293453) (lf 3293453))) (node (node (lf 10537361555) (lf 7896071238244798824472) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 1062954525352886292) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 8560226075896518934540) (lf 7315726437) (lf 7315726437)) (lf 3490127)) (node (node (lf 4362346525) (lf 9150404808059149271080) (lf 4362346525) (lf 4362346525)) (node (lf 15638077639) (lf 891817741928415288) (lf 15638077639) (lf 15638077639)) (node (lf 893033) (lf 8560172046994641551398) (lf 893033) (lf 893033)) (lf 878304191582781456)))) (node (node (node (node (lf 1138821) (lf 878294296783290396) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 9150593959243499175976) (lf 352291) (lf 352291)) (node (lf 12175256455500754599946) (lf 1062952873400983612) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443654372) (lf 1098999266766716970) (lf 16443654372) (lf 16443654372))) (node (node (lf 13624270987) (lf 6862873421732043227152) (lf 13624270987) (lf 13624270987)) (node (lf 15906349197) (lf 8043744299713359953998) (lf 15906349197) (lf 15906349197)) (node (lf 1712273) (lf 1062972121565462608) (lf 1712273) (lf 1712273)) (node (lf 2105595) (lf 8560280145480326545468) (lf 2105595) (lf 2105595))) (node (node (lf 204821) (lf 963849493416689680) (lf 204821) (lf 204821)) (node (lf 66524816023607) (lf 882810539720867852) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369947) (lf 1098981672298709000) (lf 8389369947) (lf 8389369947)) (lf 3309863)) (node (node (lf 86322065875085) (lf 7084306414808068325404) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 1044957720237375526) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 6936804515414115024916) (lf 16040911015) (lf 16040911015)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 107213659013160) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 8265006131814288850990) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611403) (lf 1004423676336767044) (lf 15906611403) (lf 15906611403)) (node (lf 1693423836756623464) (lf 1099008063396741170) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10537246853) (lf 8264843985735028801552) (lf 10537246853) (lf 10537246853)) (node (lf 385041) (lf 127558314950719) (lf 385041) (lf 385041)) (node (lf 8929206034056095482002) (lf 1062977068226936936) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105473) (lf 1099005865581412420) (lf 2105473) (lf 2105473))) (node (node (lf 12282175639) (lf 702645113075236888) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 1062954524816015372) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 8707908112678497615880) (lf 778319) (lf 778319)) (lf 3522871)) (node (node (lf 270363) (lf 7084387479601361141788) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 1044940128319766570) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040960235) (lf 1098986071150592020) (lf 16040960235) (lf 16040960235)) (lf 3457393))) (node (node (node (lf 11208351879) (lf 878307492936286266) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 8265105215404137693238) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472298791052) (lf 1004423676470984774) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 17249018089) (lf 8117504242315940200504) (lf 17249018089) (lf 17249018089))) (node (node (lf 1187857) (lf 7895990169053459496976) (lf 1187857) (lf 1187857)) (node (lf 133053390676114) (lf 1004410478170505224) (lf 133053390676114) (lf 133053390676114)) (node (lf 16577650887) (lf 6936642379230459625480) (lf 16577650887) (lf 16577650887)) (node (lf 3187075) (lf 8707809073069113884752) (lf 3187075) (lf 3187075))) (node (node (lf 12416393367) (lf 9150368770466037219352) (lf 12416393367) (lf 12416393367)) (node (lf 94902964506261946789871642) (lf 882786897200971796) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892581) (lf 8707691942095406694412) (lf 1892581) (lf 1892581)) (lf 3162439)) (node (node (lf 1269903) (lf 1008892086760243228) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 1044940128856637490) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 909391) (lf 8707908119275567382548) (lf 909391) (lf 909391)) (lf 3539325))) (node (node (node (lf 9731907717) (lf 1117005970372755534) (lf 9731907717) (lf 9731907717)) (node (lf 12550791339) (lf 1116994970491748410) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297862) (lf 1062960575552520266) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727732019261) (lf 8560172059089269456956) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1204243) (lf 9150422809263519252496) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 134153237495816) (lf 101717107957927) (lf 101717107957927)) (node (lf 104575551798932480008470554) (lf 1098976174740488200) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3424537) (lf 1099008067020619880) (lf 3424537) (lf 3424537))) (node (node (lf 12550627475) (lf 864774699660869656) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 134155385077780) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 8560280119092047478796) (lf 16443580645) (lf 16443580645)) (lf 3342673)) (node (node (lf 6509830169) (lf 8264979106917989695528) (lf 6509830169) (lf 6509830169)) (node (lf 15637995657) (lf 1004417078461595704) (lf 15637995657) (lf 15637995657)) (node (lf 1990771) (lf 1098989370893484070) (lf 1990771) (lf 1990771)) (lf 981891930814890000)))) (node (node (node (node (lf 1204359) (lf 927848736091652124) (lf 1204359) (lf 1204359)) (node (lf 1876101) (lf 7084369475098456277038) (lf 1876101) (lf 1876101)) (node (lf 15772278987) (lf 891820491177246788) (lf 15772278987) (lf 15772278987)) (node (lf 8121147447) (lf 1098979476093993010) (lf 8121147447) (lf 8121147447))) (node (node (lf 7453250302387237781643) (lf 8043465042451602014224) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 981897976786665550) (lf 96218744414351) (lf 96218744414351)) (node (lf 7718264915) (lf 1004423677276291154) (lf 7718264915) (lf 7718264915)) (node (lf 2105535) (lf 1099008064067829820) (lf 2105535) (lf 2105535))) (node (node (lf 702645114753925252) (lf 1008885489690476560) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362543145) (lf 891789698409218060) (lf 4362543145) (lf 4362543145)) (node (lf 6510321693) (lf 1098989368880218120) (lf 6510321693) (lf 6510321693)) (lf 3326251)) (node (node (lf 103914654638229) (lf 756690507627036700) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564855) (lf 134155385225254) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 8560117993903508357140) (lf 1908841) (lf 1908841)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 981891932828155950) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583082487942) (lf 981880384600621102) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15906513093) (lf 1062957277017636932) (lf 15906513093) (lf 15906513093)) (node (lf 13872528070710259417144) (lf 8117414170323392626744) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3154255887) (lf 6715371526736136437776) (lf 3154255887) (lf 3154255887)) (node (lf 1369129474180055056) (lf 1004384089891045384) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 6241689621) (lf 134156257165407) (lf 6241689621) (lf 6241689621)) (node (lf 8658067521) (lf 8707800060372300988486) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159239) (lf 7084306412609045069848) (lf 12282159239) (lf 12282159239)) (node (lf 106115288604825) (lf 134155385012236) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827023) (lf 7674512144379207122956) (lf 1827023) (lf 1827023)) (lf 3506491)) (node (node (lf 221207) (lf 837755300919853084) (lf 221207) (lf 221207)) (node (lf 680003) (lf 134153237774378) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 1098989369685524500) (lf 16040943819) (lf 16040943819)) (lf 3408249))) (node (node (node (lf 13356032135) (lf 1008913531397734458) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 1008906380411404342) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 1062972120894373958) (lf 44535523139655) (lf 44535523139655)) (node (lf 9445854497302812360888) (lf 8117513249515194957880) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 44531361882121) (lf 783705508321542160) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094058517) (lf 1004413776705437704) (lf 4094058517) (lf 4094058517)) (node (lf 15101255833) (lf 8707529810309797806088) (lf 15101255833) (lf 15101255833)) (node (lf 3178761) (lf 1098999269316853840) (lf 3178761) (lf 3178761))) (node (node (lf 12416393365) (lf 8264961083723387158552) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 936830092729516052) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925351) (lf 8117414146134136815628) (lf 1925351) (lf 1925351)) (lf 3342663)) (node (node (lf 1564823) (lf 7084333443002902364200) (lf 1564823) (lf 1564823)) (node (lf 13893165191) (lf 1062947375842844722) (lf 13893165191) (lf 13893165191)) (node (lf 16040943791) (lf 7231952430489609371686) (lf 16040943791) (lf 16040943791)) (lf 3441023))) (node (node (node (lf 92919001391241) (lf 1117010368419266646) (lf 92919001391241) (lf 92919001391241)) (node (lf 15772115115) (lf 9150512907644345892928) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 134153976143946) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 14020102025499227422780) (lf 8560181066288524214332) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10403094675) (lf 8043645186436697161744) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 1004384090159480844) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 7674674271766769500168) (lf 138003542139083) (lf 138003542139083)) (lf 3391773)) (node (node (lf 14698373275) (lf 927825094444171288) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 1004403883113906214) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941733) (lf 1099008060846604300) (lf 1941733) (lf 1941733)) (lf 3391829)) (node (node (lf 10805813401) (lf 7896071247040891846696) (lf 10805813401) (lf 10805813401)) (node (lf 1908933) (lf 1044957721445335096) (lf 1908933) (lf 1908933)) (node (lf 16443662547) (lf 8560235097389424853030) (lf 16443662547) (lf 16443662547)) (lf 878287699444989976)))) (node (node (node (node (lf 1597587) (lf 1116999920441557020) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 7084387489496965791790) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 909834883244310596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130775) (lf 1098989371698790450) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206980094371930122) (lf 6198808649475800924176) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 855780147877691534) (lf 9150566962934502342742) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 134154512121919) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056383) (lf 8707800059272789360708) (lf 2056383) (lf 2056383))) (node (node (lf 85771907383428) (lf 6715317487938654404632) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639529) (lf 936825694683004940) (lf 8120639529) (lf 8120639529)) (node (lf 123709890977949) (lf 1098992667415150600) (lf 123709890977949) (lf 123709890977949)) (lf 3162419)) (node (node (lf 121508719730837) (lf 7895990175650529263644) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 860290894329774122) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257833) (lf 7674692292762348781588) (lf 15638257833) (lf 15638257833)) (lf 3228003))) (node (node (node (lf 1613957) (lf 878304194132918326) (lf 1613957) (lf 1613957)) (node (lf 3825541159) (lf 7084387493895012302902) (lf 3825541159) (lf 3825541159)) (node (lf 15906513037) (lf 134153572704324) (lf 15906513037) (lf 15906513037)) (node (lf 16712130793) (lf 7748515317645549535288) (lf 16712130793) (lf 16712130793))) (node (node (lf 11745239183) (lf 7895963147455695224848) (lf 11745239183) (lf 11745239183)) (node (lf 92487031319406406267060242) (lf 860285394489851912) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1761367) (lf 6936606350433440595976) (lf 1761367) (lf 1761367)) (node (lf 1056865) (lf 8707908146763358076998) (lf 1056865) (lf 1056865))) (node (node (lf 31337759285257) (lf 8264898033328603856920) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495894168) (lf 1004396185324437524) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12987084341976450695200) (lf 1098959682334261260) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3440961)) (node (node (lf 778263) (lf 864776898684125212) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 1004403883919212594) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 8707800032884510294036) (lf 15772246187) (lf 15772246187)) (lf 3539321))) (node (node (node (lf 9739988966106397196292) (lf 963877535526600768) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637881001) (lf 8043645209526441345082) (lf 15637881001) (lf 15637881001)) (node (lf 43435743043599) (lf 936859779543466058) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389615675) (lf 8560280143281303289912) (lf 8389615675) (lf 8389615675))) (node (node (lf 114908697043081) (lf 7896026197850478526480) (lf 114908697043081) (lf 114908697043081)) (node (lf 169328817618964) (lf 1004418174752014344) (lf 169328817618964) (lf 169328817618964)) (node (lf 2040033) (lf 7231871349203642138632) (lf 2040033) (lf 2040033)) (node (lf 3326217) (lf 8560280157574954451026) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 7896044216647034552344) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1004423673115541524) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 1098986070613721100) (lf 1925315) (lf 1925315)) (lf 3293515)) (node (node (lf 8191210140627507527822) (lf 6863008542915004121128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14027382981) (lf 1004406083345154104) (lf 14027382981) (lf 14027382981)) (node (lf 1076488969238724782) (lf 1098979475288686630) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 878287698908119056))) (node (node (node (lf 6198790635083801870468) (lf 119859854671962) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400973) (lf 9150548936441364922432) (lf 1400973) (lf 1400973)) (node (lf 5436465169) (lf 1004418179583852624) (lf 5436465169) (lf 5436465169)) (node (lf 1056891) (lf 8560199080687033729084) (lf 1056891) (lf 1056891))) (node (node (lf 14161207443) (lf 7896134284241535614992) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 860285394758287372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 1098979473275420680) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3359007)) (node (node (lf 51131384569877) (lf 8265123213309972791320) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 1004410480183771174) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 8707610881700160389140) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 10805780625) (lf 864783495753891880) (lf 10805780625) (lf 10805780625)) (node (lf 1712265) (lf 134155385372728) (lf 1712265) (lf 1712265)) (node (lf 16846315731) (lf 1099008062591434790) (lf 16846315731) (lf 16846315731)) (lf 878304192119652376))))))
set_option maxRecDepth 524288 in
private def p32150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3a1a9c38d06a50d561c6835489e314ac27844c38a5a130a262c52d0989131e29684c688c714bc231440f876a103a209c3b5082510361da840ca04714a429f453b8a5214ea29ec5290a793fde0fa8ff69f97094c7e543af84120eba7e3c3bf1f8d3db62c98f6c9f0307cc7c04f918b5a3e427c2c2051f0912be30184ae9ebb0e347ae42a187320a8223bc53708ed13f629984fc883f0ef420f44718a6e11c2237c53708dd11d629b847485f70e5c17d42ff872e0bfa180c3970601129e1df84a686d30e541b44363872a0d8a1b0c39506c112a61df84a889a314d426842f9872e0be217ec39705f9184606186109e3b0e5478e43dd87760f72256c3bf09590ea61c983a887570e4c1d543a787260e9a282c5330a091406299850089ff14cc27f45038a66140a2a4c5310a913ff61dd8ffc9ff30cd47fc4fbd877e3ef2810c57b1ef53d461cb8f50a03f051480ec7930ddf1eec37742a3846608e42c782a2a037123c0735019853e031c05f807e8e031c040e050178322077a80ac56f0b4e404e2ac8608a0231cb43c0c7990f011cae3dd872aa01f09bc1b0500d82d6068a805c233046a0034804c54f0431401e0fd83aca00b08041d65003809e3fec11b50018b22162c32b4fff8d5a0a740ef4ffd80ae164c1ee4ffb818e030c0104ff9872e188409782fc9fef14a4361853e89570efc2554ff5801a08e27f9c161030d3fc635d852d1fd212543c287870fa61f243c7877d0a7e06c42624fef8d76145c7ee8fed83d23fae3cd81870dfb1d1437e4fe982ca198424a84f08a8714a42a14fe7872e04bc17c4fe583d2145c7f1c5290d7614fc7f0c62f1fbf1e4c3dcc7bb0f713f7629481e90a2e14fa7eccfd91fba05fc0c08cba9fbb334c0bd8cc29fb7162c2d34fd9999e32fc0be8d089faf373475584b51dc512ae30184aa9fab05a405281a29bf336046fc84b51bd13f4e5b78ca3096a31027e8cda71d1a12d473944ab820a12aa277c163092a13ba7e7c3bd0b7e158a1b2c39506c93f360e181cd02b93f2e01a804b00fd1c5e39d87169f93072c0ec815c9f8f03ec2564fc58026006403f4fc3802e01fa7e0c5350a62139a7dfc04b04713ef62998535094d3eee2c8858f0d593ee613783629f6f07dc0ae4fb5855e28c27d9c3bf01f612aa7d8c3bf09553ebe2c080430b36018c7d6c7a70dbb1e3436e4fab9ac2358c22b8d6a9d333a6474d84571d413ea62c5823486cf0e541b34fa782d606a27d2c6b10ced3e8e0fc80a901d10a961cc82a49f430e4c0fd83a69f3f15a42cd4267841e020c1334f9d85423e6e2ed85d70ac509b6107808304d90ebe36483ae9f33094417e823a997b036406d8cbc9f2f00ec08b4f958d6619da7c9c3950bea17e41b14f91841e021c136474b8f1a1d2a7c7c57d007e08627c6c57b0c1119b62ab85590cd93c7e2c98f1e9f1704440c34f8987261b2410483aa9f0f1b2410483ac9f0b02fc0744f838d6e0e7a7c0c5290d7e12042a04f7f840a0eb27bec3b10ad60f0a328c3bb0a6e14d41ee46418c821944356471f810e09aa076c7c10e3d039e07681c701cd3dee01d82189ef30aa415888ca9eef3b742b58ea0895f041425742eb871e0baa7bac0290786017c7b9c6d90e913dc601483c29edf0eec02880cb07b93db61778f1e9ed7008479082c505f906162948541030a3da63c886f78f921bda7b3c5b70bbd3d961c986c7065e0eba7b1c393075d3d8610280ec88e714dc06584729ebf1d043cbc7990f2d3d76330816506a53d6e29983950cd61ab27acc603020a0b327abc0bf0f57081407141ad8be6158c30e860c835706ac0e181ac8b8f15343d585c68db31f0c36c4f55828a3d4e3bd87d30dd53d3e36787468f571eac3e0879c8e233d3c3884f518c5604ec17e47598eb23d3e3e087469e9b180433582ce9e9718ec32286ac9e93049c30a81490c6e3d1e37887990f793d160e381c5054a1a8417f4f43871e049430b82ed024318dc39387d30f69046e090801102353d0631f864f0d593cfe2c582591e7b0bcc79dc05304713ce62b185df0bea1ab2798c0f701ea077a002c583000a166c384cf310e1111ce2ee84729e6f0e641514f358a6e177423b47558a6e11ca387c70f0f1a1d523a7c7c10eb11b3e367874e800b00140008583043d3cce3a78f318f821e8a797c7c10e211e963a8875a800f001c0008581079d1b4636887a48ea31b443a846d58daa1c523afc5c70eb21f043d5470b8f861c2a14fc399053d1b5636a875e9e5b1c2c3e187129e571ae43194f298f821c22793c5830b353c9607d811e9e4704d409c80209e4304dc0998020825704b40958020875b0e4c1d64f1f80ae08e278ec38303f60eb278dc7310fa61f1278cc0f90599184634b869304e20a8a305c6110aa6182a524ca4906360c1418b89e694933c64524830713f93c66185831f13c13c5e78b8f1906420c2c4aa4f199e2e2924184896c9e2f0c6c182831912b13c562f585e91cc93c4e07c85f905993c460e281cd03513c3e7448e5505a63892786c1c7039e06a2785c4b11cb93c262ac82c304753c1e34b868f02d60d92782cef90fd20abc4194f0381f200842b082ce9e030ab477fc2b511913bf62f485eb1d2538ae2f485eb1c553bee18c831b10153be615682b50fc53bde34b8695009e014c0ef4ef5855a0ad446a4ef3806e047a778c1f5073d) (ReplayFast.packedGroup 6 0x142c497506b8cba41aa8b0c1ef0291457e30a8632a2bb04948ae416782ce068a07fc10301fe077a8aec6bb212307bc848515b8cba143c7ca515983da0dec35b8319073d455e1ca816b03bd45560b58366a2a705b420d8502920b2414240847f1531241648a847b120945462ee80cb08e9417e062905ea22704a4889514f832e3cc28a6c7330e79452e18288e2a29317e4306414184de0d9a069c0c7045e0a92068c161071a0794069818301a2035437f86ef0281034e37c86f50dde1b4c0698140a27744ec0b882c8a28f15cc30451458082088288ac5dd222944ee7ac913b0595450e08581e3030d450632e8678a27f0abc4d2513d8de21cb287ed0fd030d44ee3008500a2731a647a682fca26f09f40d4413382660be289ac4610ecb1d943ca513381660e147d3513185f21894167512f8166068a896c2bb1eb944ae28a81ef224544a66ae80d51a1d447e094911ea24f1c9416d512581f20b22891d023224340ac33b511f8a5a0e3430c82bb05d64476397868ca0d71ad4835511b854a08941178344a2333fec1525117877e0ef427f511581960a92889c61905d5444600b8116a2131054884510f8222373281ed03d030544363818768a2171b242a451098d1e1a4c28181cf0ea9441e0888dc094d7197c32e8a6aa20b0cac7b191038d221a4c875510187023e1a87fc7cf031143f637d8736a0eb058432f9075031143ee37786fea1f3055c08d50f78ad20f0a87ac7cf0ced409628c9024a1e709c479b50f18df63e2a877c1cf0a0543a611182a1053e1a8487450ed88461412875c223054a43a60ea82fea18f0e048635035819640d2873c3c321cb0274374874ca1c71d341e150e180161c5286fc6d10e91437613e8f36a1b7055c27350d987a611ba86bcfb900fd43568159022a1a70f5c23850b583d2043485a8fdca1a305b428f81a8a17f09d485f50cf8efe1e4a866c6fb0e81432e02d8404a19315c412f8f7aa18f428413783ad0386071c84e50c58d3641e2861c1c70759430611790bf8582008285ec253053d426e0b0909aa177059c0b48020a1370ddc84d50b982da06a285bc543216b40740a550b38ec61182858c255204142be31186ac8bfb17f435650ad8d260a92855c74121531e5c2a1509f82d6427a853c5f30c19429628c90a38d6a0f2a850c26f0d1e1a4c1b381cf20f1427e137909da0f21a6c1b3509b8cbe0d5284cc7b30e79425e08a8113004142563649086a127148c0fe86c91f3941860b69060a0bb121482e50918a8640740a4502d8d7e40b47c0508f83aa0572846c39f20720522845cf2105fd42263358504a10f080419b8f62a10b04340a250838c32420609484c680ef01dc0ff80e2a0ff04bc17e50418b9e410283ec66502de0b1c1b4507b817e41e61378f368e031bdc3805077883e113283ac6790f9f1bf43e7507380f6039a838c0bf1f4541be09782fea0db012c11b506ba05a0f2a834c58b046d1c5e0fe8716a0cf173c2305065839e0392831c73b0f99418620a8502a08b07a48225047a08e118282fc419012d417620a8472a0b707f42918f9ca0b3105482bc1770cd6140a82ac3d308e1414e0868186a0a302b4074504f82861bcc3c5504d891e03a2825c0bf1e6d412601a8218a08f101c22850459f023da40c450439ebe0f2a820c0b908c140fe01a8ffea07b1bdc376503b8606052281cc6f10e8140de24a84f0a06b177479b503387020b3a818c65d09e140be3d987d0a05b19e4815c7b30f2140a62478f84875f0e4c1d750278156069238bc5230a911c1638b8704a01f00ec7ffc57104313fc63ce878e9fd307ec7b14fb9808e01240ef4f9d891a15227ccc56d0b4d3e0e0e087a09ef3005403f4f758ada3f6a7b8c6b50a32408a7b5c48f1ec13d1639c879a9e871cc41a94ef1820a180c16747db801a005c08f47d987323ffa3ebcf99046d1f561cb8f6a8fa718547f847c987323e720c2c1e903091f1e1d88f7489df14ac277453f8d7614fa3e1c3151e851f061ca900e8f7714ac7f447b187323ee23ccc2b31ef11e361c58f828f130ec47b8471f8b5a1c7a2a0c1c91e8909a6107826884d7083c13543cb8a5215021d9c3b307950f461d983d085db0e3c1764221841a088210fc20d043d10461da841085d30e3c17442e7871e0b9a1a8c38d06a10afe10882be8e8b0e2c778439f87160e7a1e1c3b107850f361d983cc879f0ecc1e7449d876e1272230c52f08c11c0e3a287028e871d143a147398e8a1ce2397c7450e5d1bce3a286f283831e640e046fb8f321bea3b3c7990ecd1cee3cc87888de31e6437846e98e761ba236fc73b0dbd002e3c6800a8dcf1e3437347af8f621eba3b2c7b10ec91de63dd87788e4b1eec392477f8f761dfa3d9c7c90f8d1e1e3e487868eef1f243bb47338f921cca391c7c90e451e763e9879c8da71f4c36947858fa61e123bdc7d30ef51d8e3e987628e631f4c39847278fa61c9a3b6c7b30ed91d763d9875c8e371ecc38d46e58f661b923b5c7c30ed51c663e187188e0f1f0438346cd8f821b323b8c7c10ee11a363ed868c8fa31f5434647a18fb21a323cfc7d70d191e763e8868c8a9b1e7c2a647078f3a1532382c7a10a99070638281c08e071c1c0e046ff8e060702369c6ff0381002e369800a8d9b1b34005502583d214a42a087910f921f1c32f867686af0e341ab434f871a)) (q (ReplayFast.packedGroup 6 0x1c0438fa9068e2af401485e715c92af656a8006868f464c1344007810e09a48c98007068e2af4558cab1005200945874ab1959600b45584abd84d2464c7d48437162a2af45724b159f52009458a4347965e0094575400780063ea41348b79068e10e42168445191631bc6578c5508ae001c3a9875d082216b413f8bb2868f09a48c9834700520a34575434784d2464c7d48b79186e10fc2024087810e0d1c5d28ba9051a30da5d4cfa90872111464585eb195d2e961a3808715a92b6624780ea95ab179c7d48c31087217a46424347868e08f40438fa904d22de456a919315b230c46288ae5195e2ca402180d50bd232142108c69010a02745bec6e30db2018256cc5e7186e17ac1f88c8a95ab021c56a8fa905022e845d784370bd62ea256ac347010e3ea41348b7923262b546188c5115ca2ca421b842b01aa020c6428c692356115c2d686e10e9e104256acb7d086e09a48c9823d15aa2b625bed1c304d12b667d48ad9162b2df458e4ad9957a035403086db0dca46aa56ac26923262de456c843715a92b665658043182d2b56134919316f22af402185eb18892af62f58ad88f4b1e94208434784d20e641cb900a810f09a48c983c11f5209a45fa834715ca0f0c3a3874d1e5e1ba42f385eb15d62b641408425087e2af456a8ab10b5a021c04e82af04d50d1e134839707322f9c8d7826907823ea45fa87890e9a1ba45bc834718862c545d24c4384d22de414085e718a92c561348b790bce17ac62a8c45084a10fc6218b15010e2dc606a809c868f46bc13483c11f522fd43c487490da21d3436f8b79008646948dd8061027a0abc15a8b71068d46be13483c11f522fd43c4874d0dbe1d1c7978b7918a246bc5d78043041e472c03080d501b62ca4642842718d20abc38f51cb84d20e5c1cc8be7847a402a5c6c2af056a25221a3c347171a10121a3c26907823ea45fa87890e921b445bc839707262f9c12883470c5a469406a8b28971b09a47d48397073210fc8e58b8d2015472e1cb8393234a4714128862d068d3ea61348397073209547d451c98bee3ec28e3c55d04f5467604180851742467460e47118e220f0a8dcc0252371470e2f391c3186d2f9e5f38b05008646e28e2c5e717f146be5bc8c5123262b94021802903b607241cc839307861d3436f827f1652038c3cc91b897eb2fd41cb839904a2402a5fad1c5186215ac6578bf5235e2f3c169828b181147161cb83990ace15a461b900b238709445f0828b18020b4c8d6519384a6464a8e0c0f30d9946fe093915f237b3d1c0a244a789e6129a8ddc04300c546e606a8060a36f17dc7d951b5801a005c08e519f872e0e4c8cf51b1808604fc03151af872a0e5c1cc82cb0592156400b823aa35b0e541cb8c3d04da2f1a8d5c083013946761ca8399215316fc04a827a9f231e043d04b9584a23dea5c8d0a90e592e361288bf497132234187889096fb17ac5944b79872e0e645bac59300ae08ea1d9c58107652dce04385ad08252dc61cb83990726285c18a8948967317dc3034af9872a0e5c55cc1050c060b42134c26916722be4012802d15720fe45be4b39a33a0e541cb828d05122e445bc8b89167244945b982d316e909a61348b8d17222ce48ce8b7116eb46b45ba4b71872a0e5c16a8b7097130e541cb8b88971b2ce41ca839705162de45c4c2d716e32e545b9826d8bf20b2a134cb95072a0e64134826d02f22e245b8827f15f20284040808523552e260bc8b8301662be25c1c083014109b68ce811b0c160cf40aa864904c509a61cb8395224a2dcc0e481d107261b847978b8d16f209a45c88281051a2dc457c834d1f22099c5c1842f171206a40c082ad135d09a65c686e11e5e2de41cb8395224a2dcc1c9826d15f209fc5b8834d0b5609a48d78b890ce20ab453251af872e0e548928b73033a46c408d426d96f20e5c1ca912516e609b45b8803b0af60e5c1ca912516e646741cc860b0c1e157413d801b235e04728d9c55d0c1d09b61a685ab04d946c68ce860b235f0cf41698b74971b182c1458b910bce19245c651ad84be179c5c651ab970616fc13d51a98e960f0a8d3c19d1de50f462c0804307a146962c08f9ea34703ec08e51a182f20e228cfd19f06813f1e2fb8fc6a33f1a5c1cb86a50726467c32b519da33a2e528cfc157067d46768cb8b73072e0e4c8108b3905aa2dd43268340a33700d48ccc57b0431465e1ca839705960b248cac553002208628c9c3970732012c119519186f61e328c7c38d0cbe1e72897c1c7039e44ba8c6c4a309a1462e0fa81f311e517f630085fc85d3185c15d830b05d1462632f8678a1e700847fd90f2a30f3cdc1528273044e158a8c2c50b0cba1ad40f490a506fe448289ac1f3017244d42a15183815607e40d4518184020e9a8bfc615024e1aec0f781450dd61bbc378877b0f261ef426385430c6e0f2423c8597080945f60bb866b0a01448e35a9122817b02ec05e8020a2f7058432f8352a217082488551798d6a142c1e55177870e0eb277bc6931dee0a92176c61902520bb28bac3390f5d45ce28c8188a2e3049c30a84c4a2df1cac39a516d8e661f4283ad02b0cf91ebe3638f628f2b0ddc83a46898f261e543dc87af0c6e1a242f6515d862a45728b5c315024a185c176516983621312533c65f0cba299a8b3c5cf0f39459609d84d0a2c7) (ReplayFast.packedGroup 6 0x3e4167409b996a026c61a91dd193207740e583f907e20f845748c8918a60ba4653844308522cb40728c6d11ff035c22b88fe85d3026c61a8cb507c2314c1f88c8905d2302c8ee8c99140e11142168cb118da19c422b91ee940f141c04d8c3507e2322465a83f915d20ba460591dd1932077429a81cb03a614cc59681a901ca035c0c088ab092a22b2174ccb5013630d48ee8c99076e0ba409e8bf7194e47c45b2803d023a046c07780f903362f4c5968211140e2ba401283f107c2322462980d700862ad403086d70d9a02140418bb0940f026c50351f1996a47742598c9897ef14c42998525033e2d9404d8c35196a0ba409e85310a6a0fe42738ae90c9a04fc5fb409b996a477464c85310a6a0ba409e84e70c9a2fdc2588ca701362d9401d811d023603e40cf8bd305a6302a5d8cbb118d90f3e0228585079d47be2998537152e13ac2168c6ca3db14d429984a91f7a005c2ac865091ff14d4299853711fe125448051eb84ba10125d8cb8f176147a67ef8636a3cf03e401d811ca3cb067c08d51e382f2046a8efc12703de1ad48ecd01f204546a61948f48a2db16a4275840c85d332d44af82e8a2c72a1c1568a369e4f3c9c88ec19f213314c429985249e4f2e3c04c8290971f14cc29b85bf812a16fc20f4b1981f22abe2fc82ce85d30ba40ee81cb0a662c6464c8b8f165a2abc6368f2718a60f941f68c8901ca2ba406b8495112d2abe1748b19193225cc55785310a66108c644849520a311ec4bf4f2785d22c6464c89731e4e30d45c78b2d155e414422b8cb1087632224b9c5330a6e12544b95051810a00b42b585a907861d1c3a7849508253c9e5c78b2d155e07740e58537085210d41fc83e118da322457480e518a6035c22b8892971f2c6464c85310a662abc2928443033a30d425a8b6496333ef42fb8cb4955f2abc6538515194e14c4299850f12fd2abe65385310a6626042848984954300f408e4a7b81f20472500d163140225fc28c898094031434289898492fb17e4307494b8396074c0d28289034d24ee17f82ca85d30ba429885350a6625f46538a0112762a7453d91e1193213ac2588c6d186a10844a54a7b96ca3f2425b8a0787f230d249dcca70a2a24ea500c5310a6a14cc4bc850912f525f64be8a01165a14d44c88c89091e0ffc44a80d515d1280621e8991191125f665a895f89ca182a4a5cc890a6214d429b895f12962a4423f80ad1215257e4af897c932314c429a853712e211ec4bd493b8a6a14cc2848aa092133f7c29d409b896a32d48ee8c9880bf017c04d86e50db50ba649d8aaf0d2a072c50382e9066e0eb41c0917706d626441598aaf140e0ba419b81cb0d2a0eb41c0917706d62644154833b065a1afc0ee8909091e41424c8c6bf0a6a14dc50089ed1322282423d902485d32abc0ee853503960ba453d8b8f05622c6445f4b8f8a6a2abc1748a7b03ba072c47a8b19815a01e40714a7b85660ad44fb42e9940e1afc35381dd0a6a149c2998537067a0cc45c78b19055e0ad45158a7114f629fc52182a520f2173c30b821b05d2297258cc5351212243615688f492131a9c0ee85350a4e14cc29b88ff1212233c46f890d0b9e0a9483c8617043623a4174c2e90cc24472503c1dd0a6214d458c8a7d05620ad4503890b171f02b403b4b198a6e14c429a8a910b9e14cc54e86950396149c196833b075a0e045278aa306d629a430b86b90cc245b4896495f83ba14d40e5853708f612044af88fe92fb07742988535039614dc548847f1216257e03c80e49297322429a85371296329c2238443196230d42b5847b090223fc03c84051ffa2ba45c780410f8d252e28485310a6a14cc29b8a9d08f62a3a49dc535163224ec298897b0a6e25c4353869508f61afc15982a9056222544a589671efe41ec1c3836b12be249c812897c96331a9c0ee853504a209745c782a515d2252c58c8295165a09fc5d84b198132077429a81cb00b6038c06a889495fb426433b4afb852a087a55ac23d20411ea62bb8f7a800b00148ef8af6800b2cb48ec85690a6214d459b87a900522ad481081550502094c2738afd15f618b414a80048f5347648d48b190dbe1ea4793862d0c1546a68ec85690a6214d4273862d1e4e46a43d351e18a6a14cc8ed4f9781f23e5a8efc4b5166e2c8c8eec5f71f79476e07d84a8a3b308f412691d51569475e1df84aea3ab15dc8244b198a6a14dc09e8155156a46ec0318b1900823ff457d4f278ad214d429b91a516323ff47938afaa3a71ad433e51d18cd605dc1b351cf84020cec7b151cd8a52145429f91cb9fbe18ca8b1c92922c624aa8e1c33105fd41960e19064a35f011410f51938b1632128b2c55904713ea6042809c994305b42824411810a1042645c58100860f3a208c5a908213216177823898df160c8a24c558b02166a628c2ef0599024e049809506cd311631591648ebf02142d4875f0821310e13a817306c12c161718b0497f31af41cf8bf595ca18ca5f3c56f0bee19243064ba98f721cd25d2c2e317f12db62b9860e962b19343064af98c9a182a572c7430f7d0d1e11f834684db2be455e826d15aa2db425a8ca084db0e541cb826c95ab0ae48d64abd872a0e5c8924347852a0e7415b4269810a13ac20940878e061e0c8b840079f5209a40438347000e2ca48c9802515c9001e2f38006868f))) (q (q (ReplayFast.packedGroup 6 0x39455d8c9291ff07740e591dd16b22d942218429088210d45998aed193a31cc47f8c8e96cb07740e58ae3192e32ac222842b086e2c9c6338c8311ff039447f4b59a3ba0f0408481dd0396074c29b85070966322464e83f1088a10ac63f80e5164606946328abb88ae035c0be88a89323006c20f49738b2e00145b28c0712e62e8c5c54973800a2e040848abb0d2a14c429a86a30a660fc46248ba716b23f2409f84e71322195c8ee8b93092a41444b94c078b2e00148f68b93096a0f845c5c5350a6e2e2a5f5c0f9023d2d961f68b6497a704240024b6597022eb45b24bb58336046a5d6c25323352eae00b82cc8933165c00285810b062d9424c8bd323ba12d45c944998b02160c1f08b650932165c0024ba784a23e3a5d1c4b516ca47745c9c5350a6e2e1c7fe8c4a95a7094c7df44998b02477462584b509662f4c24c83f1088231242f28ba6957714d429b8ad31ffa2aea5c7c65709cd2d6629a853717d63ff45bb4b559e521b5a589c03702392a5e36f87568aff145454b454d85de0b2a002c57f000a1534368c19d213100162a68497171e00142208b128a9b15fc2a6849701361a9c34e81dd0a62074c29986d116aa2e3c144827f1e6e0d9c5ac857b16322e542f38cab172630445da8bd9052a0d34511850b14492e3e5c7809a96ab026c5aa8b8f8bce2cca5aacb5502aa2dae059811a96b332e45b58cac96ab2d64131902116a92dae3388c1496b32d64305857b0c1e15642fc84e500761aac35381dd03b2072c0e986a30236047400b87d71e6e09fc89b4b59966e2d5665c8cad0ce20a2460a46d18afe153424b809b16aa1b445964b558d4e077434a81cb0a66179c599828904fe0eb479b91628da3179c2f58b33191e109c8f086d096430c6456bc14520720e7a368cc7309d632722bfc54d18a62daa2a6c4970da20a340028b13086e2c8224bc4970a9a1094215857f013600b4630457f8a6614dc2d9841f010210ac212842f01361b446418c25051643dc603874d0dd215fa368c5eb013515fe0c080a08a9b125c04d86d10afe15345c78b3f0ace10a45a8802d16a915362bf8b6f01361b442bf8497171e2cfc5af854d16a210842f28b588a9b15ec56b85670a9a17bc307457f8da2125c793857e96ab0f0c041802d1869194686f8f9e8aff313c5c7857f175a2e8c8f084b1175515fe627809b16aa026c8f0857f0b56159c1d8802d21c615342f785c70962328a2e3c57b0c1d15fe5c7809b0d561a9c0ee81d90d4614cc29b857f0b0616045b2857b0c1e15742fc841f002a19445c08f370fad153601683b10b56083c2a685c70dca146c5c150e3841e00ec04d85330a6e1264656857b0c1e17bc2ae854d083e1b948734c4fa1c61084627809aa1c715f401d85330a6e438a368c4970a6614dc5b5803b0da2159465c90e38c1e182c2ae841f0036139408e46d18136125c368802d21c51b4604d84970da20f0c871d0e31875439e00d8b8302f2047a871c4210bd6323a65ac23d1f1d1b463a486d10e9a1ba45b5803b174e2e3c5da85330a6e32d42cd862d197215ec306855d1706107c0bc801b023d32d611e902119712e9e29a85370b0616045d34cb18e9a1ba48d54ca785ba3266392873496ab179c61d4497892e2d540168c990882026c21d8c60993300940168c5318760fe45764c8998560fe456f4c6d87f2113262ec2af143d2d5624b8c5318ba026c220843b16aa31862f58c2496ab15a45fb8b5498bb026c63980850bd6323c21a8c3b18ba0ffc5764c5d8ad2315e06a90e698a7179c04d4c358a6214cc3a686e91869313e2f28c92986b02840bc85249837160c0208247043d2b762f28adc974f315c7fe8b9296ab14c4299852502f202845c1808505022e9a480c5f916d9125e24b890116dd2b5e29a85370b06160459d8ffd16a9240624b809903ba14c40e585330a6e2b5c60d91e118f60fc41f083f901ca30d463f8c4b15be115c06b89030a12240261ac497183631ec1f88c93013207740e583e107f2317407288ff15e5306e24b91e119462b5c24b84b118811186886846098171d9c2304bd38a6a14dc2c1858117172dfc7fe8c1a96cb14d429b8b971ffa317256bc49719591c1e22883f1089d126629a85370b0616045c58ffd189d125e04c809b23ba2b5c5b283b5010a2f4c64b8c2f0ad200b4228844b186a0f0c3a3874f1816104c24b84990e0e1b342c08c53189d302e2d68c0a98a714d429b8ffd17160fa40208ae2986b083c605c28117592f4e5b28085013211442258c35181612c41ff8bd3159e009404280a109621b843a782690b5a0a045d14c0ba3ba30ac2b4802d17a6302a61ac08523ba13ac2888c2b0ad230860168c0b81422fde37490e296cb47746328c670962308256bc3f115ad2cb62f38caa95af02648ee81dd03960fe40728b6518ca319c6308ad7165a035c2988535092a14244854b65813207740e583f901ca0f848ee8b65192e320c57188ff189d2d9604c81dd03960fe407283e123ba14c429b8b2d09d631fc56f8c4b01ae115c2848902965b02640ee81cb07f203945b28b2c97a714c42998bb18a2e146c5544b6587f215e40ec85310d4614cc305860f0c9a13942fc82fd16ca25fc528830917de035c5624b658a6614dc28a8a971302294c23e830917dd2cb6298853312222ba628a8912940f272428a89ca85d3) (ReplayFast.packedGroup 6 0x2b5a8fcd1f90f6949f6111833304c549ee1df86030ac54416195910524f3088c2a052778a3a13f280fc1ef021a407c7ee46398cc2059427846358c721a0431a527582da12b2939c16d034949c6097907f02ba03e4629526f819a077a934c6bb24d149b60f488a6a4d72aec3c95269829614ea933c4790a75052e3c987910f721ecc0a54add95ba14f289ed13d05d5491e0f78125248d2aee30b8abaa4cb19740b18e798cee37963e781868e1339e474a8e731bca1d9c38491a4a4c704944f052618cbe0d4286ad0d52311497e3dc87b30ce9497639582eaa4b70dec7af525983de40fc3428fbca4af04340c5525582da14842815253a37a18ca928c303065618cc30b888ca413042c904524f8d76150a926c7930ef212ea925c01b002e0332924cf690a79491e80f853ca44f145c0f583210d76489c06a90b4a44f042c19086bb244e44aa922c13b0601490e085837f18fe14643c987910dde1bdc0a181b715bd48261bf9208a48343548e9523f8d7641d291ec129098941d628c8c7f06fe41d291dc1ef0a861e4437b810b225641ac0db80d503053fb67f683caa473049491bc12713c548d61978656a46707bc0f588c0a07b058481e4add9ed22b7233ac6750d0a18ca842c1e32109457609286b922ba45842f592318de21ef4051522f827a042c5c0522d82c2488a915c6b50a2a408a7a9c495098905267a981488bdb1ae42f64b8f803605a45c75229824a4242913c1b7030948960928c34a0871b0c821874497231aec5c85223824a042c81e52218c2a131a5c8c1ef1721487e35f8542a43b04940a2521b8d7e14ea81ec1e3207a05125c8cb9122d5486639392178f6a457a87dd0fb028948563388e62a35f05dc0b784ac9e8f05247a38632a08f04ec17f47678b0a46ba0d9c7970ece14ec2a185070366411a909c1e706fa1e32908c207092203a2907c4b719a94836088818aa40b1be40c5c18b035e063237cc6b30df21bec3dc87cd02973e9433e86852409051e0a581b1028d3fbe0b081111fdd482e0db8186a413146463f8f690319481e246910aa40b179c31852038216369a900c6b51f3d3dbe7fe8f6f053d47fe00083c2a3fb0c2c46d51fb861227828fcc72705d947de8fb8321061622328fbc8e30612226a45ec8bd23eb11ec46051f3864225228f8cf1523df394c2f38e509bb7376c67d824319b9376e12682411bb542360f6908ca3db05dc1b44f7380ae08da032cf7300c9473e02090f6a39b0e7c5728636a39707cc8d851c38c2e40fa8ddc1ef2363185c8cfc6bb2396150a8cacedb0bce3b728c6c5e71d3d36fe6e78dbea30f0aec61a4dcf8bd617a46e74dbf9b7e179c6de517b8d6218ca8bbc617024a3e0a8b9c04b00920c028b1c6bb03de150a8a9c43901d53cb6796821ea26f07d48555135821644ae80f85429eab3d542634ff79e62045a7afcff71ebe1d12855c6c321561d127d6cfad00c1446e1028f62a21f1224075510d821e0512884c2231bd5028e30b8636813f028c001809ea1ef00a403090e79ee61e22698cfdf0a851eb66fe82411a6117b62f686370f721eb2871c0bf053d437e18d8e3aa1a3070c0e780e2a16f00a40208c1b214b2d54030509f83f2068a5d5c2ef1756321284ccf9b230d41ae0f790b6a0c3031c88d47d58ac21f52828c02d078540fe35891cca073142c835502588fa44d27e4c1e922e53ef635a912a9f5f146c8874f9f86ea4092571c50d15c53bde0638ef69e4f0e1484f44ef8a2213ba29fc5290a7d2e4e09b8b9298df091c6374deb825e470a64ec6232319324e1bb917a991f14848a94c8983fa434263fc1e9214931ee29090608e3f083c38f47458d861d125acc48716b131ce0e181cf01d1319e2c085831bd531962b4878898c3020c2d5826a98a700ec0cf811e989f3cc408f4c4b883203142384c498066055408e4c3b83f645da61ac61705d530ae13791d0984b0f2c3b28462982305b42804bef8cc62fba603c1cd038a06925f7c16d093e14842804bad8b6e107a5d1c05103bd2e4e11482fe971f04740d24b8b84c240fa5c3d0211ef615c48cf4b858bfa0b3a402c8050ac52a8e294852d15452e06087892c96ff0444087892285bb0aec16e4b658baa158a5acc51d082a44242a481c3038e140c34d8754966702e423f85cf08c52c5636391ce95db07ec1d54ae382c62b7256fc1e9030d2b760f4818895a71aec8af4abb8f7218ca4b9c4e50c191e9e8af86dd8ef61ed2257c57b04a20862072c597000a03942cb86dd021214d429984af1fa62e5c12884a9232a3ef2257c10903b214d435185331fa62e5c1df84af1f7a2aec17e855915a51b763d380e512e647746158b870ad200bc57c8bad17e2042456f8fc90db91e9e0728973096a12cc5bf8c41185e2eb457c83c90b2e1e9c2b38405087630ea47fc57b16291e9e567802702123f245f286dd9f82093c09f862d1f5d03961fc897315da23fc1f880e50bca2e12072c5310a6a04245d38fc909ce18b41f888ff23ba03941e084991f1e08f42cd87a70dba2d642598ae308862b7402180272376018409f8cbd17dd2b8e5f98b3315c52d666448bf11667009c8d84aed8b2e2bb255dc6950a6214d43518aba95db042434a85310a6a1a8c5cb8ba715773f245c740e5821207740e581d30a6e159c47f8af319721114220842b086e069459b8cad18f6)) (q (ReplayFast.packedGroup 6 0x1a847da82551bd53ed62cb848109b64cfa7a4d32504be3bd43948f490b2e02cc5c681eb1dea0ad49ae810b1fc2134c7da4fe1824e4d3a7a4c597171a4ae47a48fb50d424bdc05982b526ba0abc9188a168e534c9477a8f050b46097c35086b90e52452c8fe831b172604bc101807d25724d844538fe1121b136c4864fe18b2e185418d86a103d2096c5b288f308f61f567f085428e534c9477a825f0b2e1ca427092b909b601f478286a126661f545c9812f26be4d8605290971f6d4d7e35c86150c6e1efc3a187bd0f2e4b3c9a6cfdd114d4b3e967933b855a22823eac0b326751ca63ea9325171a097c2cb86a1269a3bd435c8615024e4d7c39488caa6bf07b496b534d921a4bde12a90468fab4c9477a8b8d0b2e1f5446d88cb0c2e049439447d5a64a3bd49a686170d722fd48e6425b814e02c43ea42038d422e4c6f5812f20fe080c12d92f702ba00dc07c9097023d041608284aca3fb47f447d8321112147f618c831b1135452e8a591fd11f5452e18d914a8e5302cc394535d855e26729adc2af14654d669a688da97134d645c48327062a236a9acc8fb11360c344715357855e285a612c6b518494d563939112a6a70dec1bc88b2a6934d244d1522d86060dac1c0922ca26b0abc51c89a5226a286a99dc6bb15ae4cec15687bd114e4d463cb8fdca69f051437887bd0c694d3615688c69e87185c8bd81610cbe0aec7a187b4a45b4d1415789a5143648b4513520d856a0abc4ce8a330a360dfc37c920c8e471ae439188a311ca23640f1934b8a361be4956418d855a229c5bf88fd03c6146c1bf86f903194d2650c91bd14754d0e1578a38a26b1afc89a51cd855a235a56bc8cb1142231c0f386172399060e46588a10d82042c56b81b703051ca615686b9114e1ca431b5335914248c4463503d91c622c4477812502160dcc81e53339f6a243648688cea5734ccc99a4fb5855e3ed27a4c6bb03de3d2430a80db257218da999c2b526853ed615a8a2a9deb4ccc77a8fb4a68f0abc4a25345929e0abc44d4b8d971a2244156888aa6870abc517533f8d764cfc0f985430f261ee431b80a30c2a4d0615a8a42a67f1aec99d87bd0f2e150c99ec1f524d94cee31b80a32673185446f5337929a0abc44c51cd86f2473299ac8d3055a23e2999cef511f54cc61eb8058a65f3d8c0e282fea65b245448c851911614cae0b08adca6530aec87e53278d622a2a992c07b26094c8e1b98a62a52b042c69a81812529435628c90d4a6431b041cf531f84ba094c17f425785fa095c1804ee98bd23ba298ec6bd073d4c6e09282e6a633132420253178b1a0f72988cb7f1b7d4c3e74385e71d0942fe85f930f26214c162479304a62b4c542f585e71a394c5668d85e91a5d4c4e0608470970304445c051cd8d7a47328e7c56b239d248e0fa81e903de248a988c5b904f54c3e00d82cea5ff153c97f530d802a00341148f2100b14c2e16b8e169df72e4c3ea48659df621941908800936f0db41bc837b136d4c2608590fca60f25ac0f189baa60b02b4073530385220d9413d5301866204bc83f815d01f23bca97fc5510bbd4bf614a8df8a1bf15ac87b50cd86f6437a0c1c1e706f24b3c8668182a5f70ab41bc837b134d4bae354869b0d4e1a4c97552f986d20e227c6c5f91f194bde35486a725eb022c04481dea5e704041ad82c8a5e3124407352ef8576444a976c40509b60f72975cfbb04754ba6088892aa5cf03ec08b52e580360462971c31523794af60e292bca5c30c9c90552df9e3646223e7c12525091c8632e851302c61f3a16dc72105b5052e35d814aa5b72294451865f0c2e4b6a96ec3bf22fa21fa96dcabb0f3d4b6678d912ca5af049c30a928b86424a128dec6b125151ca60f191bc8e47049494592d7114a30d408787290e460b7296bd28b05762292817c65d205d4b56349905aa5a707a40b0921f1e8a0d3a968c125254d4b3e0f38379073d127e24f8604a4b7145492d52cd95ca45ea965c5590aba177a964c6850f663e92878c1ed06f22b5c1cf81b721e21d02905c10d03da0df428d878d0e7e1d0437786fb24151f3e0c387cf1f494b1e092861724a53fae36183191fd54b160b086d2826f0bf417d8137046d4b0e09292c18d6a4aaa95fc6b50216146494f51bd821646f295ec1d501d12fd61938bf522b13fae1bc8feaa5770dcc06852b99fbe493a95bc1c3075939e628d8e78a56b0f9426852b3824a407a957c6b1255d474e81191230f261e4434287b90f6618bc2f391d2a5630ff407352af83d24a72956c16106e63e2a955c1ef021e14548ec52a9a03a408a952c1f925494a9e35f901ea54b0304055848901d14a8e0f7903ea46307bc09286b92376042c2f5923102894a1e0929286a5433f7c31a529d86fe4a7294fc1e320461e4c3c886ef0dee482e9058144a53b14640a5c14b20454a6e3c387d0a533161c2d352978a3643f6649837702c243f294acd950a8a3642949c6bf0a2a45ec31a86850bce19ca7f5c1ef0216407c28b8fdd036e3faa5b2c5d916c94a3e35c928ea523043c6cd528f824a0c54943453d8a2e043429e901d02854a0e09d928318894a366cc8d978bce365a104c20922e94a2e09286172513078c9424ad783da2b5a943c617250b043c92952838c060c02940c22500b144d609281ef061244d293fc2230666411a56bc10b06f2) (q (ReplayFast.packedGroup 6 0x30ec5c687211fc247342c6820306ea49622c6c69318763c1434d816b06ca0b0c16091550b7209d43508213042a00847908563263e1634986811d225d1c863498c3b239a1ae434d861717ea45ec3da872726a2489237cc22b0b96158a051d3250d361a4c35080a30df20cac1d48f63075e0dac1c081e10386071417e82b91de21c844d09345269e4cda4d0cba9227e0abc4d189a70642052c283850b0a0226825d4cba9055e0c840858f43147628946538c929e870c8435c848124752ea69a182af0d7e12045138f9f14791c863908887111e227499b865f0a32448a390c721116222cc45783210296141c285850111591c865d486b90642042c7a185070a023ed448b872112213ed695f850d12253d0e94f891721fa23b25d4c8ef12324cb498446f9a64a1be45c68ef503d60ad4157935b26ba0dfc08588e30e424ae45d48a2c8e67146c82946f9a64a2e3477a91cd23fa3d0c35c872302160dfc28d86f9030e06dc0a2925325921bb2391d33b114d080e78088e681474c94051836b207a0e0439187331f6a4d1c18582029f6b41640f582af1332285450e83212695238e19092be8e674d147da82af024a0c2451389a5147a0aec0858c9325761cd4345925c8e4717348fb88e30e462234443888f113a1ae41c786170576197c64987350e661cac3e881bf18691c8e47191f70e45238e9a288e3116223bc48c81e302160aec94b503d86864c945c68ef51fc20c5499f4d35a5be426a051c0b1264a028c7c38ef5171a3f841a1903d1f0e2e3418a811b021e0ad46c78d3526ba036494a505983d64a3a81ed3251f0e3d0c77a928f1fc1028e34980a306060ea478b40a3a07a028c9929059266e07ac35c82af250e286282cd03d01464164157891d255e254282cc0a3207a02c434990590752097491380d901b6046c0878cbaa0b340f405193251fc212048dd503d81464c9489a934481474c948fb903d01464cdc45788e103c646c2051d03d264a47dc9029059111a028c4435059a3ee173423d9058a41b0f4c2685205a64a47dc81e9205110e4c94957889ca40b46ec91888a2a07b4c948fb903ca0b34cd41c89058a26b4d0c95980d9226940f69a2891511c64b444584fe1a6ae4d624dfc37306ea26fa35ec37b06ea298a12dc6bd264d06361bf8a6c83074adc1b340b19fc202cc0c180b105123e1a058c18d0306096c99280b1266d060e9928b8d04b640f404c8183064248328e5c5eb0bd23bba7f0d3250d26421c12d8fe0a3631ae49434f4383da078c4534203855e24744a889471e862512058c25b0162029c992903d0642080c34986a1055e4d2441c89a306563c8408583a91df60bf4147838105d24a325d4c51d0236182c7d7418da64a096c81e8183031a0ebc7c3832b070246c4443888d113a223c35c82bb19262ea492851b19f0e0e041b583af06061c8a855c10b2651063604c9337115e245c08583210a3642aa0c1d32504b640f404c91fd171a06340c150ab86fe481281ecef5268a026481e9343075e3e1c195922ca07b24541d78f8706060cac1c0903c9e930c2c5254ad78cba297a3eac3e518891ca65198375143d096e059825b09021a4c7a4908704b60ad49ae87290d764c9456b87d50bce41d49ad4ad79e92096c349908721561ca212dc0b315ae4c943498f49210e3c1439486a12362472c8a5831b172611ec12d88f3042a2d928e5d3250d263d24843933d0e521aec2a187910dee46c434d86a122960c6c453807d051209fc9808517255a070c1b388e6a363080c56b91b1051a3c528d8d3250d263d24843933d0e521aec2a1879b0e864b3c453929d23992b5e3498f49210e1ca4181833115ae4d5c24091caa15707cc855935e95af3d243949325236202cc349908706624d6418186bb0bd649ac56b82ad269946c605991b0a6a30ae415d88e725ef05ac96dc38506c947368e688fca3631ca49928f490d26421c99e833126b20c0c8d84f498d264bdc7a492db09024bdc96d830306564d4439481f30d76150c3c987b9055e25149b0c6170c654d463498c3b0e521204913c2af2376489c4cc52dba5ee0cac181869318761ca499292db111a221c9b080a38bd61aec05193510f794d8697b93250e524b6c3498c3b110e07a435d85430f261ee492852db86560c0c3498c3b266a0e449b086931876173423d905983de1aec29492311152228c459861715764b6c3c9879f204619742839059115948c60f786bb253a48c4472536183de0cac181869318761aec8dd88a3253a239297bc729264a2e3497b80b3064207bc9b052f781664c945c681ef0e521aec04c91fd25ed4d8e3d98672a6af0ad49ab5361856a4d7e35d935d253a4d6a855d2fb21554bde0c182ad114e4a7447e4729a64a1a4c39490871de91ca6992934501661ca404c92b383de4bda394c0b3264a4d7c0f7853901321a4c95983a907021ca2959d3250d7e22c49af830306564acc471535fa64a3bd29a7c6bb055e120448e89471f3e254299fc11b021e182c6cd52f7855e12044d2920914793ed61578a1a8407097c10186931e930a241d44729a68a245445888ef12324cb435f92090bd21e52101c25f0b2e4c947828ef50e523d24185832106362e349ab8fb504064ae27dacef50fab0c845c684db266612040f986bb0c2a1f527a4c729264a3bd47a48fb51fc3138495c4fb58166) (ReplayFast.packedGroup 6 0x293c16582bb17a217945eb4aa78a5a14a434381bb036a1a0c5538aa4953f11b454f4aa786fe1cca54fc52b0a5a137c5ac8a9e88db11b46f584d30a5614a426c8aa69bd711e42948683037e06d4295868b090611b426983d31bd6136c241868b0a5606d40df86830a5225fc942862d167231126f5c5790ade101426d805b12fe0c847a3446d88da11e420a90d888db13643508deb03aa11b426884a1090617dc1df847908d6032406291470c0e00842bc856f089a00c42024deb88f241541e98dea8e67146c87a8732a0ab11e482a933d09061a2c29581b5037e1a0c2948479077a134c26d84d907a64cdc553897f08ea04145b285790ade101402d92e51e8d4cf6241868b0a5606d40df86830a5217dc99bc4d309b613641e9897f154e3114942ca51062a4a12995c3bd26554cd60b88020a65b10543aa532b882e158a994c46f08e21a840ea84d0a1df11bc238869b21dd42260bb90888ccf198c3338562a64f030423a52e586060c547a88a509773003c97240038a5e14ac001476f805a1db43ac83c2881f14bc295852d0a522a741e98a9480071d4c367875d0e8e103c00183c28edb14bc2958bb88e9314bc29585a90819120e24185eb1965120e9938af10a5e14a43a487530eda036c2414749a64e2bc43a48c3f0a5e14b43b743b38a5e14b41d953278e9230fc2f583fb19652ee6042840e8edf0f8c3b74a8f89a62a3a3b7cc5b0ed7010c1e647498e922cd414685e9196d1d2606c802d0a5e14a4241876f0ed61ba43a48f7d196e0a048d58bb884cf0d3414a8266a61b16a42095309804a0182983d0490a9e41b22d6c20f0b59410e0fa9042a35307ac02e91a8a60317f416552fb9e6e031c11c52df8bfe17ec3564f1b8d62197c84d8f1b0ced17ce2fa85f30d594b4632e850f0ce5448635a85150cbe448429d461b8c3a186c2b152cf850243a2964c33520dd48860939220a58f1b1c88d52b38d7e4aca95bc3d322a14ace0f984810a854a7e25285048b6716cc20f529d86163f8294bd297056a0ab445a529793ae0abc45d4ee589623b9294ac11502260e647fd81df02d2425a949c0211ff6012c152528f93fa0ad4461528180d24a02946c50f1d214a1e28784951dc54a0e097815c9d473a9c2598ea2a4a349447574afd86f61adc57e9158a4ff02cc0d5527184a20d22935c0e5013549764c482ad131d26e64c789ff06ee27aa419c5170a1226e2382c705106541462b590508fa714243e9425b8d76096a92cc62124fd489618a9224a08f18ac9414f738c56411a64ec5931ee504d609a8c9c991f199c64744618a5e1182658c02d19620f0a928cee5096a374291dc325130517b630b85990bd948c605f80e2a45b163c11a4ded824a049c5274705856237b22d6c5ad0e0a1c7a419c83313f5489e49b82ad126148462b89298a3a707d48e9520593f6079c4c951d383d2263a8d8c4b11a4d42de14a8247216d397672284b51cb944fe66c8d13096a349a56ec1e915b937b61548a2e90670ab44ec482390460ac415488329047208c156882880cb1e2401480648c07010c0208dec820b180c0824de58b72177a491cde5124544d60f4932aa1fb0c54963492392464c1a7a2c0ff09512b7e0b1850d15bd29060b18161148137ae20a8470898718542614de5924607b40f3892a98bb09bc0b5838506cd1be632f81610cf3379433c46a9815a48421adc0fb0c09080e63f8f45213502c63da82bb26a9028e05184e106b61a4c051908701624c9435086a90df20cc483f8203257207cc77a890d00fa37ac82c831b18b937ae2b991488df34c9434980a3210e3f8477a820321fa4ae2354d3250d26028c8438f0506b616bc35086a9066237ac83f82c30df11aa605193250d26421c95c8fe11dea1aa487ec30b03e6470c48646dd8dba45ea85fc72505b9416667f80d51aa134c635d8d3115a5414e03e826286b7028c270835a9f6b179c7334f9f839a075404b812a9e87243497d837f26b90d6e99280a304060d6c3499087257207cc48682b518bb31741ba8d4a986b30d40db83529a97197c653435b8d26028c84393251e0a02c41ad869b0d4e1a840fb816b070a45540d1836504ea045408990970256352c8ab435ba64a1a4c05190870406243495c8f0501621a8415a935d0a323d0c7cf8deb025e41fc1618b9304560b047da829106b6084c10a8f8d263e00845b28f67012e071c938903d9a5a03546b84fb58586084c85f4f9f81461a4c84393251dea4ae415a81f31fc20c2c9af4f4381461a4c84393251dea4ae410182b503e60c0c9af490d856a4d6a101d3250d26028c84386a9239a4c9434980a3210e080c95c8ef506ea197c7a18693210e080c35d85290b9a463c30a890c9e871f1428a8fa48e47197c1ba81f5194d1aa699286930146421c78280b10d521a6c35386a1239a1c8c0fb816b070a45540d1836504ea0454089812b212e077c6a5c04f019237ac96582cc8e473bd495c86bb267a1c8c28c837f23a5329e28a912295cb2b948ac4bf5a0563e9242fc4d110bd2b9657286349753352c06a8cf693430dfc47e47219de231122c6c0450441028e05192d5264a1a4c0518c3b171a163477a92b903d61a4c61d82b509024d6c92787930f221ee43d983212525163605193250d2630ec77a91fd0b1a416c95c458d8d2630ec8e68b8d0b1a0dac92c458d8d26))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c302508189e6149269ac6b50a3234d20a4c619024e052484050f5838e1a4c79b50e58036047286cc889056a24da85fc3871f413ab675685eb23193ab674e85e91d5942be2409200840f081c074505592de0dd44ae504d8612286a80bd28f05660ac447d4fc786fe29927a3cefd261d3cb64ed8ef3855e230a777c52508a5397634d82a09c4f09748cd4b2d965a2e326f5c2431be930d62ae8c34995b00bc1e1470b8ad20364385426b805a020c04e86e10dd23cbc3a6826b0a960f0a655c0ab2099325e0f9924e990704bc79d4c3d8c564912328c65118c930de1009282986b09cc3e44c3186ea0aec896916f222530be2bc860e984f13cc2564c1d8c424b2260bc337230106260b0837703110eae36383aa8e431c847a84c018aa246ca5fbcbf7118a0ad44ff4bf785620acc47e4bf3852a31824d7c9b7137e26ba5f0c0b303512f5e2fb860e97a313cc7e34bc78082035487b434fa29a0d3a395c535215d0d4e84d816104061cdc23c86fb01d202647e442e785760b9a1a8c5151f010b9e3c9878f0e561cc41a98351036e0994173821b05411aa605f86a8978704ec3158f510602088c1a44ba19e62047408f814d202d2e1e1b286650c1d2d7e02182410b0a01845aa9144969b0e3c09287028eef408c25e87770f212d2624292b6964f11f463f4b0f8a9e15643074ad586ea0b6a565ce5d1b352b260828c449563112c2d984528e2715ac2b48eee8e172fdc04f43ef8aae15442d342678ab615542d3421d8c420bf2078d0bb034500ae0038395072e0e640158ba1159203c4587826d178e099c10e8acb04820a24600834d142a2754171825f17c1099e1338c370bce30c210ec21d01e209b45e38b0f00562b245d0839507320a241308c01069a275210ec00704860872078c00716be00ac5d08267186e2b2463087130e16001c3b38c1704ce30dc2f38c3107de00ac5d08267186e2b2463087150dce467404c8acb15622dc2015c27f161e00ac06a8acb04fa300456a8bc701e22d32015c02b04fa3002015cbd10056001c1cb839915aa2f1c5a68b2713a62e1c5a44b2784fe2c3c56a8bc7169a4674593809d01e22ac2593cbd100561b843718f290e322f0c59382b6969b0b5c5a64bd1800e2d7e1208243159608765c58c3080570abc56a8bc700562d7c61e402b84fa300401580f1987a408412e82d317c100ae6008399072a42a460e827f161e46741da8007041a07240e8839707262d340d1802b01e205ec7d486e10d9a087415689a896bf0e641ca90a9183a099c61b827f161e46741da8007041a2b2c55880411f521b843a786cd261a03cc07884e9184e3f1c5a6426796be0a041468ba1159246b4587836b000e0e540e481d1072e0e641a68267142a1c4c171870b17c22f0c5c38b4d034605ec4cd4bc3800e097412f8acb183630c25afc28b18012d261718be0964f0e745f04ac9800e0a545d04aad83da07c444c4aa3955a026c2f58aa2955b2ab41fb8c2f0ae232b48ee8f7b15912ab60ee8aa308f22ab40e580e9164e03640ec86950d46095412f82ff17e63d8c656864922952ab6556828d19552ab62f48aa399060ff40028aa3185e12d45568cac965b0c247f04ac996be12d464b4aada3ba325a551caa307e6026a551c43716591e3687287888e7b1adc18d878d0e7e497c39e4a9f8d6a4902549cd8d096a389a547cf2d04d50b6e18582bb0cbe0b6c393873118691cd615d8c93022242fc39a4a698a3207a48914a4d8a1e1eea3bac4950a1e12ec3dd87850ee927060e28f6292e31e1c3be44838732176c35641518a5e25c40a8852b090614b4547497189060544345852f036a06fc341852d08f2147488584d309be13845388a9312e20c9c55192530c66270408487bf03fa05b40d3874306d64c82241c52d0a5214bc0a88a9109b214b4294852f02a22a4454f89c314d2120c34581b5037e1a0c54c860d0bf2136c4ba8a4d15452a9e0ba9334954704349294a4d86060c547a88a4c953f0544297852b0a522a54290848302a214bc2958529152a14b45488a6903fe13643064a698af6120a527d0ff0ced05460a884831217191c3054527840a0e9a236c74322b111ae20a83d321dd07fe2fa85f7182105460a8862d0c16120a0a8c46d0d0e06ec0da86830a5a14a454f8bd1138e04440a8836b1cf22a920a8ca9f0a5a11b42948bd1138e0444553897b154614ac54e84830a4e2f5c5568b49236e293c7fc846b01f207fc0a88ef312162b2406b8b0c949f14ac294852d153a293c7898bc3057629a4607c1770cd60d92235c6211ff204bc2fc82e902ee42247ad846b03bd0eae19d83aa97af0dfc55243ab84020eaa5e8ca9f08da14b429484830a562a745518aa712f62a940b68bd1181e37ac3078bd706f629f419d8aec9bd714b429485f90bea3fe41b28a4f14d20dd415d8bc2981f11b454f85290a5a2a9c4bd848317a20dac5eb860f0bea14a42968a9f08da14ac63d8a9c97af120c2bc857317ae17a464d84b518712f4629585290a5a2a740b68aa3090617dc255860f1ff215cc2b78bd10cd64b6a553c46d153e14a42968aa50a5a2a7c294846d154e271c2958a9d181e0dd4534866b18f5303e2968a9f0a5211b4241810f154e271c2958a9d17ae183c2fa8c7a97af120c2bc85730bd230e45b48c0f236e067c64d84b119512f46296852914d2) (ReplayFast.packedGroup 6 0x3f5a70ac6791c292b8e5718e15a40e1fc2571c5610aaa19e43068eea8cf3145c28487df261e1fba0c4c2e50cf20622527cad51091203e56a87fc8f5f07ec3d7479590b621c443f8885101a21342e786b9071a059429780b90cc207ac8bb4679803e004c1c38679182e047493f4679816630ec34981fb070e0e9c00f80190ab6004c78681ab054a08e4196811c83130b9499a87950132431c4078679240e3854527818915c53f262b085550c1d217e42f888295c70acc41741898a260622527d02d050642820c4c1e5149e06241598826949f1bdc3c88c7f056620aa33cd0c70132441433c8f87212a0ebc104836b06061fa40b08a4f101a488c4264a4f83ca293a3f4c83f0ffe21648de885a8cf344140f290c701324cd470a8679208a214441f80b910b614a463f87910f361bdc3f4836b182e40b43ff885502c62d323f4cfc915c61fa2822d3351c2a44140b0920106e6469c2869044a34f14a41de83bf109a20a443f90870d1e13f233cd10503ca431c04c88571092220c33c81890dea1cc48c6c2bb19253856240847f10d9203e8638813101e44144088e151f0e08241b5881f05b6208270ad0c7003e158488282d11022204c8c6881f06722c543fb882106120aec33c8e14a31b2b544105189862a46ea8a0c811188a2062407c2b3101d1e563ca9038a1430ef41df911709fa073c34d8f36a07315540098218a05b0ef41df911709fa070c69ac68f075930961bb8d3490bf143443f48418d7216648d447e990aa057c88b4795a20a4cd41dc83bd0f2a431c22888711042216c426852f017207940b0828b0fd120a6410880d024a042c18492ba8fd3305c7c3880d11062d343cd92b28f2b0ee41de83bf08a2112c2e18479261a19e43ca911709fa070c0e7868f0d360eb41428f368f2b431c35991050f2a07943f4887b10ae21241bb92d923111fa61e587910f66462442a837f20711e5640e8813103607cc8c64679a18e19e2289c7950a26146443d4795903a142c40d4679a20a19e440e88131022142c56a881b103e445c0e191748cf3144c28c887b10ae212488b8ad5038645d444044c18a36145440e42e587720ef43f482e50d3619e426088151052218c97a87e905ca1a6c33c84c1102a20a443181e5077e0ef427e88610132219c35985131082170c972828f050e1e540e18367109d21061de82e50d3619e426088150fd220a443183b9268920a61df83bd09fa2184414809910ce1afc28681e5266a217423f816307961e4437b837f1f9120a61dc83bd08a220a422544c1877e0ef4172869b0cf213f443087e9266a217423f85cd0d4202e41dc80b318ba114442788670b860e3433081650d66210443181f30981210696a82e4898314bc1dd83bf22f2142c61290390f1e0dac3c2879d1e2213c4260885e8cf30b943f4869b0d424cd442e80b90a5e0eec1df85070cf2218c0f98f810f1e1e6c3c28841102a148462e8861109e0e340b287bb266e1c0a420c84110cd3e5636686d700c521060bc87e90a0e19e44318f810f221ecc37b86bf03e60ee41de902d06fe210443091410b863e54226502d888e10f48164679a66a217423f8523102a19e421e90a08cf30ee41de85450cf21132770c4b51dc12006059844c85cb1fa4172848d1001441e0888e78949f0ddc0b0865f0d66146c5274801a66a217423f83b9077a2004224844d0a462054850c561003e15548d3860f220d200640085c310ce1acc33c8099088e02cc143828f102a3cdc0e781c7222e152443090a10a261e54427467990ce1acc2e1880107720ef422585070a3a148c430881502c619741bf81110cf10b963f49343266a217423f886303e60b9440a934b10ce31fc3c886f7205a170c1bf884120722182816c51907720ef41df902d08994d2e3f4934310c60b947ca53378246217a7cac863102a07cc99a885d08fe0ef41df88670a3231fc3c886f71f2a40b604c8189109e4224430837f15c53e56431881510ce07cc41483b9077a11441bf852510830ef41df90891a96213a414c1f3266a217423f83bd077e170c21d88670a320dfc81690390cb24cda172c1f310524cd442e847f01724d2c1728507261e2184285886685cb02cc35f933510ba173c1dc83bd07961e3c3c887b305ca1144290886710c219747ca836b06ea0a44137884e85cb1cc4059933510ba14bc2e1843b10ce4c3c430865d20720dac7869079054a3cdc427822304ca0e340b2918f06ae210417286d2a69702cc35f81f308fe0ee41de844d0896170c283852110ce0f2c43087910cba4d8a9a4c51f261d4d1e2e19345891a11229a1c2b30fd146261bb9188a67f0ee41dd840509ca099a400c1eb09c2200299ec521261d4cd62ee9334a66f13f4430533587760ef406584769dbf3b7c25a8dc8a61f05b488b530d87720ef497ac48d08954b96349843f0a913cd60658f34a00f3c1c80352db865e0ea2964c32f0c420bf40e28f64a56f3c7c88a528f83ee455a939c1f724e5080e2f48202a50b0ad44fd526f885e1d5292fd2df0959494e1c2900ca49f26344cb8ad5131549166e084b51da10d762de835d04f547ee18c91faa48323048d9c2af13b116be2d785b10d5946b697a926ea33b0dfc471493192620abc444518d86ea40e286cd0d905660ac4448516f8ae62f5a8acc5cb0b92158a8a6c6911ec5451628a8a9ea1ff)) (q (ReplayFast.packedGroup 6 0x7c009811e8f9f0e748c083108d531b1c1d4460984aa08e22c6c56b0f11144e873806289130e1c1d5445f8b0a16321a9c84d188a21e2141c3bb077a0a0a188c31102be4c94411431182be3c12173c3b9077a148c05992f485071224989418982c221da0afc15f03120a0c40a83bf077a0b9c844886102c6219c32e831110c61ad41bf81e9220d0b9e17383118d52057a173c15f03120a0c4278867102a4cd442e886308f64802141d335003e004c1dd83bf040a431c173811705063e1c1d683a70d8e0c0c1888817103e1fdc40e847b06b207bc6228d3110310c4610283ad0d26412c13285610aaa1b1c3048f87218e0d4c188920310110d4e1bf837310b50c46863831110b6216447187fe8623081405f83530a262212141c2050032156c18891751eca08e4871828320510c46009801f05ce045c2b090c7059e4cd41dd831110de207c42c880b071a05840f1810b164e212c15d8309024a362429785610aaa18241de8db708be43ea188c55506d6004c00f82e7022e431c289831106b1144e2b085550c12431c1dd83bf0a26216c3ff86b102220c840f191bf0fd2311442945138ac2007c86382cf164e144c407880c8a2705840f1810b1b1a0aec426865f0d62441a1acc81310422b5440842e78ac2007c86382cf017e00642ad870305ce08e487182a50d263dfc14180791ead0b9e05f9087182e01dc349828320950b96196870306b20e9a16dc51310be2082104c07b080906260af81f9017e32aa0afc2e50312057c16d87cf05c208242839335077a0efc4148523218e0e1c85f8c3b06061a3c34986c719420b9c4178c170f290b9e99a82e715aa401c60b882685cf220442c8a6b1f020dd4173500795aa1ffc428885708fe46ea70ac383200d1f3e2aa80130432082470a830306720cdc40f87f70c2e1ae40f587ce9c2b082499a881708fe141c1d7881d0d7e20841d7881d1c2a45d41d3881f06d60c2c9344e15875e207410087f7024a0c249554829847a40e216dc15f05ca0b6c0c442f585ea08e2380c1fb22e90b6e2aa90c70a0e082416d801306210b6e408884d107e07ec8498c3b070e0dd41d388490d8e120418192691095057e17281890412141c99a83bb077e0794863815f05b61c045938843107e14bc05c837502160e340b0865f030e1bd437d86d30f9a048c0938fa5108a212c30f84d08e031554009831110990b6e0af90c704124cd409e817905b621c442d852f10510b6e0f2850705b6214429780b906fe0c24380816310aa147495f88568e0304941c7870122850b6e0f285072155057e8638209266a0b6c05c887110a2200c58a815f15aa21ba16dd0c70412141c16d815f0ffa2c9e882903882bf07942b0801f162a0b3c0af87031096213441f86b110ef197c1bb91068e070804196812f229a0bf20afc01f077a0efc0af816302c2215441f8505065a04bc89c42dba66a1c0c86383bd077e0e3c16d815f02c6058442a885b10a21ffc2828b150cb221641bf86b10c2e3e948b387c48e0714a4296852f10da200c26b886885b7431c0f293350e061e6c3df8877162a3854094909b208a2c54816837705b62204593886ea137216c42c8f8b8616185c8bd4e15871e1b4c0e086f50e5a1cdc70a885b06fe3e2a70ad18d110a0c2c8c34877871e079440687ff06ee21dc0e08737231921de2b085550abe156c1dd83bf024604a440284d10c3e0b6c4054703871e0b8486381e5266a158400c85550abe156c1dd83bf0e721c0c09181291c2a08e482288770ffe201484d84d104ca428635082a090ef2c5426d885315aa21da822c80d09b621e2816cb1502523e1c1b584d710a60b6c43b4e158e7240b470a9045231a1ffa822c3bb077e42548438ae310e940b61dd83bf101a21e457190869c2b385440187ff08fa480270ac3bb077e421c240869109a248044294ae38d22134239ac80721121ffa286c849188a21d2104c2090fe23e1c1b583af06061b2461d90c70fbe1f9c3fa81610a1a1acc88381e30e6a1f7419687e4841308243ef81e9266a1fac28385cf0d7e11ec1e587910f2e1bdc57187f30d8e4cd43f5852f07760efc8638b150fce1f741c681610a1a1e843098e1525b60eb43f281c50c3213443f64e1586d6450a571c6bf0a0e08243ef81e9266a1fac23d83cb0f2e173c29783bb077e431c3f3838d0a1a1e8430b86150fc31f9462287ec8a1b197c3fa4209a66a1fac2978507077a0efc10487e5071e14343f986bb0c2e173c23d86790f1e1e7432c8ca1208919e635d853a8a1b07ec8ba9038841307ec1048f650fe508261dd83bf188a1fb430a86bb220a1f8499a87eb063e11ec2cc91e90a750626172818904110c46882821884cf042c8bf4209a66a1fac13384df0fe211ec10487e509ca1f7433c921b0f221bdc3638f6525b6070c0fd836b222e1f7c3f7810d15bd0826133820906222c543ee43118fc2137c3f8812506222c5436386bf18761f7480f87de8413099c36393350fd645d419c8b15041207840e181fb07521f743f891170fbe0dac35f847b0fde058c286810b1fd9099e99a87eb15c638541334ae38fe64cd43f58ae30b321f8470ad10521421fc470a902ca1431fcc35c852f0fca0e3c2e7861721421e743c7847b1c2a14ea850c3bd077e196427e90458fde19743fa502d8ac2007c2aa83b900260efc270860d023a) (ReplayFast.packedGroup 6 0x3a6436985252112214442b877585061c8e24087e68da70ee42b085550c0e0ef423c83bb1d32048c3f9801f0026147426b8723092a206c27081190da61cd2391c3b90ac2007c2aa855f0ab6004c40c84e102322014369c10d1b5d135e1dd83bd077e12fc99484d7108621c440b92e31005122e2b085550c0e0ee41de8e9b0ac2155430383bd077e122c76384b106b214842b085550c0e0efc1de8ec709620d6424585230ac2155430383bd09160efc76384b106b212d46db819f1d0206741dd8eb318ea11e41dc844d0b86116c0ab87cf1c95116e0a884790fe60eec1de83bf09ce311499486d30d621c8c286887b08b621b2391c7f30d621c8c3fe884703de4b44815853e8e471fcc35881510246185c09888030e6a116e22d902f25a104c630b81308da7220c406884d09231aec0f790fc8917122c2b085550c0e007c00983bd077e3b1c25884b506b236dc1738524891711e42b085550c0e048c3f9801f0772004c1dd83bd077e422442d88130a363b24763851d096a215c6db81e90232055426d840510a6165c30a8fe286b30ef476442e789c20462091c12305ce048c24587f30fd215842aa86070696007c1dc801307760efc08f82cf06ea0d647e88c450712206438187f7021e12343ba910b0a3a206a091c48b0cbe1fa41a587f30ac2007c091881d09821c8c18882cf06ea0d64381885c8247122c091930f092221ec28788228923048c98787f309161ac432f85610aaa181c1a5801f003a157c1dc83bd077e14543918fd70f2a057c168827b1c52383c1a68e910cee066c3e6844b0f2e499a098c3152545048e283852109221e543f9848b0d62197c1c683bb077e208c294872302be0c4440086130c2e20ec268883102ca048c09888e303de3ef4811836b0f261e3c37786d3016e1eac3f048018a0e20d429486b10cbe0e341dc83bd0f421e743cb87c50a7619cc23c85c3100120d6391831102be141c358865f07760ef41df85cd106a4ca423b847903aa14ec26887930f221a443dc87b322f619dc181836b15d920d62e785d11069208e24587f30f2a293a3f5c50d0d62212c3cf87b909b645ec18a880889231e5424587f3092221d4286887b10921f8c4b88a4c8f2b0eec1df8c45110a1fcc24586b10cbe0e343ca88750a1a21ec526873b10961e823cac3bb077e3114248c4910916197c27380b306ea329c0f981f50fda0c4403c8f6a8923221424587f306ea1f4c30a86b10cbe329c33b81f303ea1f143f7815f231e0a0c41b85d310d5122e3f487f307760efc410848b188a21e417388830fa64cf443f448b8fe60e343f488210fd621344118883269221fc245834b09c2148c24887950fe9122e295886707760ef41df9335107a174435c87a10f021f8c43c848b2651208e3f488210fd61fcc433838d0a521aec782887f0a121f4c43c880b0f1e1e742e78871266a208a782c7e9267a2082430c0b30895208e2e8883c901714fc0f784db10191fae1de83bf0cb21984650887e8fd31fcc3f4880b1046220c35d81e90fd5208e3f987e910c21ae44114861877a0efc32c866124ee21fa411c7f3071a1fa4405886707760ef41df882310e24cd42438b59107a4ca4442887f0ba2218443c48238a5e1fcc1c687e91016219c1dd83bf0b9e1a343d086f30e76208c3fa84910a3a21fc3dd8879188a135c426880d062a0d4c84248238a5e1fcc3f48867071a173c0b081e501723e0c1a984e11019202e1de83bf0a0e144428b887f1016220a3f4c51b0fd1202e88b84fd03861a3c7ce47e986ee1fcc3f486b10cbe19dc3e686fb0f961ee40b091431016238c31947e98ac21554303865f0fe60ddc78d8a6902f20d2c00c83b90ab60efc3f48fd107120e6c0af8f0510460ebc11d92fd10713c162aa8013066e08623f4c1790fd1362630a8861a5361eea3f5cfdd0f221bdc95647e3892a48f2104c3b9077608223f0c6610a560e343f983bb077a0efc3e985090fda1f8430b87e30f3a1e3c33c847908f64ca43f547e38b9e17443f593350fc520ee1dd83bf0c2a185c430482d9e6631523f9cd89107620b415787f2905b362441d82a9105936260af82b50fe60ac4416d325105932ae1df8ed0964f07bc8954adf8fba0a0c401488183f202a491847df83c607ac3ef486787760efc30a886690fb0cb4411486586f60c6c3a248238ac2007c593481f877a0efc3ce918f0cba213a405c3bd077e0c0c4328cab10160ebc85f8881103e1ad40f7837f0a32042c81187910dee2b7c43e882299570c0c19083af101242fc3fb837f14d2197c32e8734964f1c0c819918091c715842aa855f0ab60eec1df86150c2e201462287fc8a1b0eec1df86150c2e1432442c52d0a5621ca248c49107720ef4056844a8e6b0ef41df873490fb0ddc7f9484387760efc4218c4510d11f861dd83bf0fc11eae0de80b5040a02b43d583a700b640ea43bd08910b50d4e1dd83bf024e04941a9486f8d760eec1df863315a6219e30b835290c70eec1df86150c2e4502430c873188a211a42fd3630f212176534912303de1fda42cc38b0722057c41c484f90f6422442b484b8b9e1744436933510711fee15a82af02be0c443fd8b15107520a636383ac904f0dec188482390b2422443e48158cba1adc33b480f8c420bea24ec52d0a5612723e7c36b0f9d09a6370874f04d11ffe3638f7e8fd3))) (q (q (ReplayFast.packedGroup 6 0x48e09181a109ca00720d0c087062e1fe2091c30303420c42043c08706060074963845a816f136400e40878606007400c855b016e048c18c815f0476021c22ec5a504c5048e091845908b70c641884459803a158400f82cf259102de00e8123027a0c0c7e28403016e188422c8ef906221b1c7e48656816f016c00e84df09b20c2442288490fca14b409381ef024620fc1c683030632043c0af8311028620c485f86eb016e4b144084459803a158400f8223059e203a091c31902450d6600e85a5091e08221a9c62105fd0b6e35a902283434b1c00e41238606007418886c707020ea2043c309063a209202fc0290a25007616d801d010e220a00ec087003a1fcc35882db034214bc02f85610aaa181c09183bb077a0efc42b88590a1a422443d850f25a20d4c3e2881f08ba0d64762843b1d95007616d8123077a0efc00e850f109e0ef41dc801d0a0e4d1a00ec01d010e1fcc35882db034214bc09183bd077e215c42c850d211221ec32e86770f961f143dc881f22f6174c41c831b02bd00763f982db034214bc337801d010e216442484590fd6139a22cc82705b60efc1de812310ae422443d87f30a1a216435881a10a5e0e6c0af88390ba61e843c087e309b621d200ec08707760efc62282db0342115402f85610aaa181c0918019003a0ef442b887509ce4224097887b250e12542928ca31da24a3c24780cd06f6057a1a9cebd1d7210ec76042db8fe6017c16d85150cf21e6c3a187930f72048c2b0801f077a0efc432831106a60b347c5883f2112211c8c28e1510210d4e29c83bb077e311427387f300be0b6c28a86790f361d0c432887d06210b6e29c805f0ac2155430381230fe60eec1de83bf10b6422443f85090cf21e4c3dc886f06160c6c18f8321109a0c44417880d188a305c43c8383092a149477141a185b612140d042db810e017c09187f3077a0efc438885110da1ac484485290a2a19e443587930f1e1e443cb865d0efe1ee43c287b325a20b6c42182e78c2a06de24a84c5036e40c216dc6b1071e185c31785e10f410686043805f0ac2155430381230fe60ee41de83bf1d423b4425884b51dae37040d086b105b6214443690890cf221ac2928791033a1ecc22685c325a10b6e1dd83bd077e4cd4237932909ce055425f41a187760ef41df885b10e24224994887f092a21e2043c48d09c2017c2b085550c0e007c1dc8013077e3a8476884b50962370476b85230231017e23c85610aaa181c3f9848b0da6017c0d08507010e12d416d851d05ce115c26b84e10d72048c3f983bb077a0d4c43588730e6a4c4c3ef92d686a715842aa855f0ab60eec1de849510f221a440c880526261f7c1bf926485cf12d400f801307760b9c6d942db8da6021c25a81a100be122c23c85610aaa181c09187f3003e0ee400983bb077a0efc29290891026215c3ba885108ae36cc08c815509b6101442985970c2a3f92043c1a100be122c23c85610aaa181c09183bb077a0efc75d8457010e1494844885710a24c4c39140878fe6021c1dd85610aaa181c1df8ebb0916115c02f81a108f2135c27083bf003e004c08c8dc70fe61ac41dd8ebb08ae327c28381230a3a0d4c32e82db09e21e143e285e925a10d4e40d810d0e690b6e358815108f20eec1de81630cba205c3fb8863103211bc8b885cd1f21021e1dd85610aaa181c1df8ebb0916115c0d0805f02461fcc1de885b10424224292887f02c620840a8847907760ef426b887110f24cd49898471107a1fd405a839103ca13844068353010d068602f86d30ac21554303845b05b60efc0d08ee285b7048c1de83bf05b6130443b41a188f21b4c02f848b0ac21554303845908ae116c09187f3003e0ee400983bd077e12c47eb811909da214484481a089db0eec1dc83bf1fae05541de933508de12fe051933e88b715842aa8607003e0ee400983bf08b612c41738fd688b7007c00983bf1dc612dc1738dc688b30eec1df8ebb09623af202fc05f0f2906863f4849510d5017e29186d3091611e42b085550c0e1fcc1dd83bd077e116475d845708b6017c27384bf2652210c438886d0262200a02fc02f02120efc0bc847907720ef409e805f1a4e056c56581a1089a1f3c1458e8c83430efc0d087cf1d19017e1dd83bf1d76010c02f8d6d088e3b9c2b580db0f8d017e04280d700bd116e36983bb0ac2155430383bf08b23aec64f81790a42148c283848b08f20ee41de8dc7033a35b42268085005a170c22d813d02aa349c06b804300bd116629085230da6122c2b085550c0e1fcc25a84590fc212543f344598a46141c23c83b907760ef422b8c591b66067422685c308b211ec43d445988b2054427684950f56219c44188790d763fc440547ab82a21ac496887c50f3a11ec28646d38da61eac29085610aaa181c1dc83bf1d4a1b4c3d583bd08f20eec74c87e1092a148c3f3c7f30fce1fa6438884310d221b409884db10051f9e23c83bb077a0efc14193290fda120443a47e190d6148c141887b09021fba3d5c6d30f2b11e41dc83bd10c11b4e24584790ac2155430386d30f2a1eac1dc83bf1d563a94275881b0a364b723d5c5610aaa181c09183b910b621542878eaa8f2b15842aa860702460ee41dd83bd077e42248778e9910a11b4e2b085550c0e0ee41df8ea508f215842aa860702460ee41dd83bd077e) (ReplayFast.packedGroup 6 0x1a9c152820d0a6a072c299828904fa0a2c0718b37177632e401280d501062fcc14a871511a2233c24d800a848b0c0c35181d910de086c17f886917161a540e5815d10e62bcc430824512660c147b1893690e7072c0ec886917160c0c0ae86a310de086c17f86951ec6169478b48718ae21a9c0ee8b3b169609542c5827d04323cdc006823690df21a42b886a703ba2e5c43182550b162dbc10c82d9001a305486e823690d3026c002886905b23054436c28b10d7179c65c4869800a0b5416c809b10ce2f1414585e717b1219e2fc85c690c32ffc4308b6e90c715c412a8f7a90c304fc579485d90ba00bc0148ab690bb2d440138ace8c13162c30446b783ba072c56c457f8612291a29bc033022d14c62cf856280ef01dc2988533010e14dc284850f139d14de2998531010e281a24bc1d9039619247e0840302b911f6035802080ef01dc283894a80ef47842bf819b02121adc287847d0a6214d429b83871646125c03b8bf102ae195427340778a622a2c0ee86a306320c1418b898514ae2844884807725711ade23e857f06d6141c0ee85310396074c351853301660e1c0d28a830d6e0c64182831712fe2944505910900ee28d415589108d6f14cc2988aa90d6e217408485330a6214d454e885512fe055c5848bff0c92125a42ac1ed10a9217629885350c16436c5ff447d8afe14cc28a850908fa0e1c543447d8a1214542bf836b03ba14cc059847d226e0c0c18c83171302283403b8ae910ba0c14529485d8a661a9c35190eb055628da23ec1dd08f23e8c23e482783ea1854413485ba1922f4a2bfc5070396074c5f045378a6214d42998aa5092a2aa223ec5090a6614dc574847d0afd21660938b268f970c8457241b78f9a1cec3e5877f036d20b630c923c87a3452407c8f13183a0472127c3d1049e20b242bcf59211121560938b2090a730f41a148518d8a416a427c51d240d2136246844e909707640ee80589093198c2528c10908714840b6884280ab01545d148478b4216742b14845903a0692421c1f9204d20fe0fb8fcd034520f610d8fbb0b1649aa41dc0c9004120e60f98ca6906f11fc8fa48358d421a4c32b4831807a468a322c58b0ade19147a585f30b7a158a417c5f90af62abc165801104460862415c6150a1212548b4853e877f0efc1ac482786364b348c8401380264562412c0132231208e0098c348ccf004c333482180262a9a078c01301e1207e0099292903b004c85d461b8026186a40dc01325292066009908a902f004c7cf481380262d92408c01321e502f600980bc901b004c84c480b8026425a404c0131f35201e00990c0900b004c80147c980261f220d6c0130359200e0098f389003004c790412b802604aa3fec0131e45008600980208ac7004c2b147fb8a2a19da2b0c56108991e560f48794862b0c548ae412383d2048a172c20105c91fe606392808fef1b1c96d47f5865a30da3f9c1f515591fc6129930682e305c494f415182a22d5a3f7c15118451fb60a88ada8fd7054464347e982a232023f3c15117951f960a88bec8fc7054458f47e182a232323efc15118bd1f760a88c7c8f9f054464847c782a2311a3d5c0131ff519d635886748df30ddc37c47a183d23fb23cac6b521a914f60f1853c8eeb0c2c55d473583d2490a391c6251df51b4e18c90f08cfb0dfc95f467b83c64822337c6b520e918f61b689be8c3b03249984607a06a3dba2b0c4530a42107a2afcc732305156e0ad807e8aab386416a8da08a1b054460244f186721aa2276c1fb2171135e34990c289830a7c34981c71ec5122e2918f0c877f25c43dd43bd85f60be434889c087770d840e18d3506c50cee19d860a877319f433f867a8623078c64985190e6e1e5c16d42838c7a191c3564209896e12d472b41a1838e073c214842d0349057e30e8594816f091c6fc40878a222ec200fcd551d0605f46cf401d8f324a5a00cc47f056a0acc4fa40138032007400f8013016e057c28384df09ca04740d0808710ea0a0c08784c0810f0684009801d09ae139400f811d09be0efc1de90890032021c1dc83bb024e082442b810f1f922b2c32a840500b6122c0a383110dd60cbc39392ef1091122e04386c109151306043801d1b2219346e042098342007405b815f09ca141c14184ed203a486a0d0c013003a139400c8555098206843ee8209043113b600c808707720eec8b084c12195135e00e84df016e0064043801d003e004c1df84d710ea21ec272811d1012043c24a8d931b7219542f58dc289af057c28380b70032021c00e85610aaa157c1dc855b07760efc27282830982101402d84d7100a201c24a8e4d0c9a32aa260c01d0aaa004c22cc5a504310a0e23d848115be116443482830fd9116635f808703de049c08791d882bf0ef41dc801908960a342244019803a137c22c83ff091e1fc415982b51056057c00c831088b311e4276805b091e004c2aa84c102be0c4410c8019803a00642ad833908b208ec22e44ed810e007400f83b900260efc27283ff023a44fc3268cf319f212d466644d78d7e021c087906a898b0ffc22e44c1810e44dc15a837b0fe912fe83c81cf0f81122e1b6908c88b744e427e4459803a1b1c1d4838108b10d6630c87e28247145c9564087810e0d6409141a1803a18b43fd41238246021e00e84e5010e007431687fb0fb9)) (q (ReplayFast.packedGroup 6 0x20f26cecd011c6204fc6ce4dcd87b20f6c59d4dc7a3a648126dcc1cd012e20026dbd22113ed36ce3358cf88b6710bc42485b29b272a2c53e9287150535b6519899d145e4afc4a44d558a2e14544cb42bf81e60afa69ac31d062e0c7c4b64d278c4e16525bdc62716f533e67d8850499730e540ef4cab800a2ec24e5c5091395328e2a7901289f3107c27c8452993f010c0208de2992348ec4b54c8d926e0c6c4a04c8780b22072640cad512ad31f60f588ae98eb370416a8e2498bf2cfc17e4c59967e41fa62bc403119d313e0ea8f3f05492d2e5a58452988f147483b4c418a3a16fa61bcb3f0601019606d8064986b0c2452a4bed97da0c848264bed97da253a611c2411bf130764f7865f1421305635c8636980b043c088891c97ff3da40c549a9937a0c2c4d44bfb8cca0da25f2c69917c92fc680086570c4208ea5f6c30b12892f962e08b3e97c319ac8f64bdf916e0c2444446b78d6e3ec25edc4190ea92f660f7814a97af07240ed80e297a73d4427348738d8e21ca5e5c01b01992f161cc82a11e6e013c5d04bbf809e08e25ddc52508912ec620284d9262d2e8e0968058974320f411c4b9d896e21e25cbc107004115fe2bf896a8b6316c433285628e571cac313856294a329445444b858c2e0c2c8cf4b7b87b216525bbc1ef228920e60f988390d0a40fa5b8c50f15052d56525882d1501018e5aa80628947128c2734b6f8a1214545434ae98a122ba25b2c1ef112119a683e83690cd2158a5abc0d500c9127e333849e96a312d46b640ff81fe3ec25a5d08108992d1673184b71c8927364e8851513992cfe31486250ac52cee33388210a052cde2dd8496964f041c3d54b239232245433e88b09643190c3298496963f02340664b0983ee068a581cac7173e42dc6044af78c36195a579c14d02a6077a572c3a70752071c8564adfa1a2427a2c8cd5501b2035468242f58b220bd256dc4d90c0d16be10d80070bfa0bdc2d7856295b316bc93d4acf8472207440081de958b1a6434786569583404484142c7858e158a55dc011141503a610280e8956f0bbc5ba4aad903a077a554c0f900412a9e2bc8bd69547043c088888694d33b4c2f38ed4940f199c5034a518616291a527c7fd09a129364108500946f199c27e4a359046158a338c6711db9282e2fe82cc940f16ec20f49c18cce140a4dfcef120ae475a4c0c41d09fd05ce0b9897182de00824a5c13f04920192471c02516e1233e0e3908e910b0e5c09781de9107006c0ba8f4d0a0921fe8e8810490fb343c06b8e888b6b3f3c2da844c84f309e40b9909c90f7014c02781de862711ec44c41218d720c4c2cc8121222521e66e68dc7096236ba43bcc9d16ea0ccc7a848758122077a439c621246921c632f886f86ee29a202ac1fb02d60e0c0d14005800a0152436c00521ad1916002864485070014141486b800a4c02434c0051fed218600291ac8b5f00142d7485d800a497a42dc005251d212e0028ba0903700147a04483800a120a401c0051e891f660028b848da3001440d46b7800a4b7a2f9c0050be51ab60028c4e8bfb00142fe46ab800a453a353c00522ad03fe00280fe8d4700147dc4695800a1f62320c0050c8117ee0028f4a8a6b00144014533800a3cc224bc0050d59077e00281de88b3043487e42578ab217ec180825720d9083e1be904283b3120450141d38aa6169a04dc495148901de7ed830080170e1c1a4400580ee2a8c00283f70882026c0e9886a800b002c42d81d3000a14d42998bdb23ae3f4a0e9caf90015039612c91928017002c0728bfe8397020c10780410d2903960058005177e1a8c0ec81cb24d6086c17f8f13168a039404d41cb892e002c00281d3177d00160e582d70016116400284998c92182a22ccb6f08b22f4a0e5c00b03962f7c57c8c1483bb192c30541cb8396042400581dd17fe126424b809a8ca3003410c449980162ffc072c0e5001647745f8860b0c5a12641fc84b517c9126610d84990b2e002c56282470ca22f9434ec2631f1d07760e58af903b90f460878b8c83bb0774436809a83bb2e2c12f827d05123e3c1458af9166e042442e8cb917763104579856b0106315a0e5c00b07a21a745a280050d4e07740e58b8b04be09f455b828910e23cdc59f8af701c60a5412080d511691a76108800b23c22f4c42d8bf1076e03cc5c5828b10c62b14144827d17f62ddc5848b9d008200940418695a1c22fca24dc00d222111668648bfe87a32d2c0058bdf21922f4c5a5420d8c923e320e9c571007642c41e8400b8d2a072c1818f63001621a45c581d90d46074c0ae820d05fa192478b4245911a0c14448420d801621a42b886ab0d4e1a740ee8695041a20f412a8219001a004411b9079155d083600585f9039621a45c581d303b20c0c0ae86951ec615c435182ff1e2e0b34008845883a71a540e583031ec6002c4348571171601dc551869d03ba076429a81d30d4614cc01d90b1223a0bfc1e88365041a0b4c1ce8ac1048a038c58180d511b6239c47b83bf11e9091603b86d11545083601d8571216201dc55183d103ba1a9c15283030d46076417f911d0d2a072c7b18b8b16f62f1417186b71fc1002e1818869048a478401d86a303b221bc10d82ff17161a740e98ca3001630541698bdb01f244941b3827500420fac425400b876e2bcc020821b03ba) (q (ReplayFast.packedGroup 6 0x139a0c1cf8700960a1c2e585c9167e45cc4f382c300261654349869b0305279e79182ce92b30b3c96587d880930d240244107820e107a49cc28900cd03f607e8aba862b0c5445e404980ce00c403f804b00923d9417f48799fae2e7443c4855821e2152436c6c50c151c6e38d82b689f713ec49f470592660c1449b44fb89f6246a033c3ff00cd13ee49a9201128513de18e91fa874b26bc1bf8bf687430d7c1d243078a660472103c10101fa32e416540e9860e256205ec31d0612279a05dcc11071101be18e8317060e2552033cf8f0742019c07480bb072601bc7c292bd23aa0fb46368035209202f42a892ff0ac2107c2298207169613dc27d92c722362b8c27344fb9642392c1a243a197160fb479c8ef923aa019c38283a1189200d48248fcb00fe42fc2a8804709f613e401a90190bb709f457243a187da3ce477c91d500ce1c1401a90491f9601fc2a88047189213ec1d0915108ea1a4c61d84f99b7e0e96498810b113e0abc4c443a187da3ce48ea8453189201fc02485530aa20c0c77c806707261c14636840700b6158427c841f188e309c43684f7074a0e842ed92ff2606125c17882568bb7209486386a10b9a0b3c26883011b7e3d1c5518ebb0d7e3d2c812893889f7129427d84750d2630ec1af45b79bd63b6a27dc56106bd12966de82431af50d7e1598aa2837b1d34828406787da00d47ff806723aa41242bd8c8d060620d427d93270aa2176c08d8705041612940de835e894b41ec825827d13723a22105c24b1db5019e8ea820b006a3ffc1f684a500ce47c2252d151254a0d7c08d81bd822236fa033c5b723aa412410584df0aa200d47ff85db1246046c6df84a516fe0ab460292bd18e6475401a8fff0e0a31b4203805b037a025403341bd8d820a44825836b0b9a06f489b893e8b6f475401a8fff069247c2105d0490aa2475401a8c6d1df200742db8e3900fe0e642b084f908a63104105470588061c12421c321063e24c2382d0490af647548e545db9f4602ec2b045bb9ed63aba2dbc3ed22a200722afc60f09db4b2c2f942a78b6e2cda12bc39314160b247b782cc82bf0e1c276410789ce04ec12b406f818203a2033c349067e0e5c2dd84d907f2137c037806707da016c20f8021020e042487c85210ac2157c83885c306d61c149138b770d7e27fc42a8a08820f0d2419f83031086041c17782c50582057c1c489b91e8d057e00982a70bb6057a351c2c5060112961589310820f194c3108301020e13cc27a84a508a620f4009420b84161a8a12bd15104ae13422ddc5b70b762c827bcc4f309513cf62d88604828f051c0f792a898db47546364d3589063cf434a4c8d9a6a323418c832113f93dc63638c3a86270c4c4494f6fa18e4b2a798c6c70c423cc2765cecb090211ec9a988f29ed7374425b8eea9ed33a0c6b2817b1b753d9635084fa94074adc8a8435f94060ac492e42d186be471c1684f4184e63d022dac5570aa216d27abc62920d9081e22982070176311a2dfc5bf05213cb61598f2c9d6705ac75945bf8b7e42a205ec0bd01d13d5623a8f4d8d421a6c30288128b7f303c2df41d38ab2074a6b6c6050025207e96989f289f73be479c881f00390a9e38286bf054e49744dc8d6c854f1c1435f84fb054e0aa450190b5129135b628b90b51ebe24da27dc70509f63d7c1548d6c9e97424491492369e5b0ac447c4e39806a3d2c00e48bd917a3cb218ac93124820c544e9c8b7055e274a466c2a90566235a45ec2a90566235241bc2a90566233423d88d283b322f441b81d89c6720241524c0b9c7217ac71944fb85520ac4605899c89eb13ec27a844a98170aa428d8a3294074974154899c837b4c8484691370e8206f46058a029e973f2c80c4f45987a139a7a0c2310ac53cfe59f88189e7300447e14f33993a2dce2c986068dab1c7c36a8b729e630cbc9974f23a08e139a790c1c50345048630c812088b3078c22c41b78a1e06da3fdc6b50ff53c6e0f7910c93031ac487e46d183ee1b42385c02d0e15208e2a8882284f307a47b8417582ea2602061c0c304f11fe623f90408cc704b43fc41718cc605c241ec21b10791cce0f187328f1b00a43c646898d721a22782c37f220d2e1e0b58b868b5b0ed42d64f0386ea448277dc32911f53be60078f7884ef00840b7c16f04ed16d62ae85b489f313e42264e818bf23a02769c16122853b2e765837b1da53b9e773896b063a27ea773c319062e24fa771c25b0d6a2a3276ac80105f932466488ed49d4b00ec7814b9d89662e747524c9199220c8c1948a889dab27ec5078327127d3b4e1bf89ba9d97273c1bc8a8a9d9334241268e8e990309f497c49839306258464089848aff15fc18c830512ad09de13b8366957704040ef437d957608621b7ce39049a33c2153cec9054e0df41b78a289d930a9c4cd8371134d3b1e4f28a11141e2b544f74ec59476286451c8ad514493aee508837f13250b1e1b98a3e84ef09dc16383648c7b18f47e34eb984fe3e4c2e34eb3812209ea31bc6150c6d26e64db89b89d37346409f8dba8e571cac24b479586ee1e5239ec37b0e793a6621885009d0317dc0834e5790f608da725c4e70a4a12846224e199fbe14fa70ac6bb25423f72256cc9d0809095e0828257095902ae8c180ab20c91a0609381ef203e04343408f549bc7086c11a883d800e) (ReplayFast.packedGroup 6 0x1f6c3568bcb023d34e61458fa299a7334c06a8d389f8b44fc06a8b509f772a3415a89189f472be41468fa31f7604a27e1c1fd0a4644ca7ddc4df06913e8e09492f1042604a47d181fd0a4637e66fc927e9f473db42bb812909be32aa7b6c11b1e860f446d34f439e862682799c5230355383609a801280cf019c2024df9823a03dc0d44cab85023e8a637c0090f1904a61408128972b13641a44b919ee6126a094c28d20362be40944adba5722e3477a8b911fc104a6145812895a72b6c20249c19f66476c2ac89c0956f2dd420247839e663f1a36bc4c91ff912b601d8b951d5504a62bb81291e72053c25684050f062b0455b879916a244fc9288df901aa01042c193090dae3ca410f82950bd63832560c2511ed92ade1cc84050f920a7c1508559039e071c0638cab25da3e8a3c1c3c905720c0c81a83d3156e1e649998b51227e37e406a804126121b5c7948c6f1582444a256c14f1e7210ec43c414f82ae479a094c57706063f0c20284ad025213e42e4814f1f764ae2094c3c9060640d41e9801d25724ccc1288fc51fc204a484187830ef61bcc3da8f1b171a13945698ef4895b3f0c2568fc99d12389416b8dc0829f053c26c86071ffa15643e4414f829e3e8c12884db1f8f1f242ac86069f8b0cc419988529f8712b421d81ab16e63f0631e8fbf8bfe21e25b9ce911b4e12dc73944ad8aee0c0c08481571ef600ec5ca8eab10a64ae45c684d9066607bc9998fe1024e18640a286eb0ef6131c1e4840508f21afc42c414f86920d040a784db167e0c045b984ac9f77496c7cd485390a6139a7c8c4150cd92c0e621897a958f3e44003802b158e2c0a593c29f039e07545934fb9839e071c0d14fa386920d0c10982510d4742843514eab85421f2414f86a10d361eac07c835a9c1f021c41b8b71056a22ba6b8d03d1c1e35c41358eaa9f3f1eac79b4f9d9ede047440080f906011a8e3e4829f03aa1a8c3d54f9187260e5431e4f4b86fe3e424b1d05506da0dec4b149b7810a1e324d7c61d1e9518f64d789b70c793e6e23d848111e511de64e8233245a013c23b4f9186ea26327c5c47f14e93d96189847f12e924f64a1893d0a1624fa41dcf65092d0316062883a895b3f6c2564f858d261652454c47b11513e0e0ab8b089eff05c41644f738332064c0ef4c6fa27e49446378df89edf003c8724f6b89ce30f479c8c449ecb20f42ef45ed91c223042f689149e97417c01044cf89ce133c2924ee5a24a3c644bfc60122a925ee400830092d337240bd8d6e899f172c26783d9093e004a4b3cee51d5d01de59f807692c346c468945b78b6e0dec1b68a6c8bff4744082836306c217fc8d7495d92aa25744b483bf12cd255e4ab897f12c20efc4bd4f4982da13fa5b8cb711515273e4e7850f13911a262cc86889e7304148e88ef09e47474489d4c2b820a30ac778470f8e1e117a790c9cf06ea26ca55cc8af08fe270a395c6990d421a943954207840e0b3243fc87f1571328689c8ca0850f0a1c7a84efba3e628c2057c0af107d3be633385049caf3d245464b519a7e2d446af4d49822604540c987ab15e519462bd8650991f146c4c94c87990e06a2585cc8f17de158a563cac701aa2c2a678ccf101aa3522725c8f90636245271ccda705aa386a6a9c08d15e5333e68080d51aa529560178029199d29465288305063629522c8c5911c4f036406d8cbe96972cfc83740af815e02940958fb690eb023443a4abb88a62d2c226432386462aea643cf0d190d277e4ef8f0313d127964f28309127d37ae867922a9b734854734485f8d6a217c16d4cbd918a230433e889e997307cc16d4c739ee6139a636c8c1113e23143ca88b8989322ec89b88c093434d4c4d088a6968b2d146cd4c4783aa36e2613c9eb06ea27fa5f2c1e511312eee0f981e9110d03a63da862e817b03a405e4325901e01ba191c32506463bea192c891064a226a5d4c23f0492337a5cec0391ffd01be03787049697105429245a78ae2169a59bc83d1cad1b5601e86ac80b30f6c02c44eb89d61b52576ccbd17512b8e59f82fe957722244618327117516f659f82fa8b73211c2dc85bd0bf524ce15c8f50817b02f44a0830b126502f619080bc8e0b13dc382410182020d9a537c0fd059d282e3638aec93cf45f47ac8c0e81d30c7418f80e893970dcc1bf8a6e9273204c2374907941e12044614837810e14544e540bba2fa02ea2dbca6106ea2a2a29bc273167d13e627c891708fe2a6a27cc47b0902241a252ca47150629f41df8a6088e7153c7df431587aa4caa083c1cd1e41019e2398ffc808f019c02380311ffd01fe4108504809b12041894047809a011a024c6670a01011e18a804900ce00c479c807f008e0ffc08386c7187614dc146827f053e0e846df431580ce00c402580ad00fd01267c7804885e31a845f2404980920136056806680930ffc033803100fe041c0248345075e011c025804d00b60a241d48ae50d2611d418a919b09f1041e033803100fe012c023801d04fe0a7a024c067015a019c0188ef900fe012c024893905e20ffc08342f19032060e34883a8820f019c1f68f39006201fc02489391df202cc0c18f87008e012c8248e2704fe15442a9829f094a0bc416791d1020e2eea27cc8370b6d129624d804700960fb48b986a108ea13e441b8e25094a0b5c74442879592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272e28a877692232ba448849b1802226b66288559190926163e4829f039e2fea313c627002525a60c6837506fe142c4d8492b96f63832344c15b0d1124365438495150122be062847490af4ae45c684cb25863f82410c8211df11e561388ac08eab00840628bda824304843aa807d23a91d56090868984ba011a03dc07b00f2011a289c8cd13ba0abc46244d7916e22e456a88c4899f1b1438b44cb921a47321d0c7c920fa2b020a4c3bb06ce19941664121824219540a4825f05163e1c270834884ef036c06c8cc082930a340a44267853e135c1504149a60a052212ccb2311c2099c45988a315aa2292123c2470a2624520a4c259024215b42e1830304ee19541fe83eb1eea3e6494c81d319464324140828b1ffe0044344832d09b640141668fb10d5e0eec1d08149099607647e443a189963b1c1d084ce8d133dac1a2468190ae0b2a1d0c4810741096609092b104b113d61618b0289073e6c47c425982421954365856d0b860ff412c815704ee3dd47cc81d3003a162465187c91c66120c142826f1f7219b41d284f50b22132c636425982420fac32a86cb0ada139c1a482590b3e0d0c42983970c562b64622408d811a19f602880cc84ef097c090417f82fe060469b4095a152025413b4129801a3ffa090c12902420a2c7c345eda49e2652267c4cf18d9048614581208a2722c448c920111dd091e7e788e12312228c8ce88e482434c141468120829344bc937927e824304a40a490050d26080460b832d048e0cec0ab84db1f060484897927f02ce05b423c842f095210143aa8f1f03b2132e611913e824304a40a48247099640143578c17065a0eac2e1830302420acc267cec7099e284c78189f0899f3b1c0f985430f261ee4319861713bd04867f988ed0242246478188ee8243048428a86890a75048647288f10576048426d890e8997055c02a4247825205248028693182e0cb41d58303048e11e4202833b07923c7c26d84cf09960acc75d9128899f12042e183a105020a8426788b1123227340f4837f153d133e46692af099d0e8644f88c3255e2312123c1290292091c1d044cb9182245447090c71ac90e8660b832d0756170c18183a105663b1c86391b2874324542f690c711c1091e0948149065a0c0c80286af182e0eac2e18247074207cc15782b3099626544ed8795218e27c2265d2af233e185c4c543a183e6150c3c987b90566284c9b089e8848f091c1d081e91162227c4518ad50552229486388a08743150c33788b10d12227a123c8c5123222cc3448fdc829304a418189cb048e11e420283c907421fdc36383390c9a136461d83ad03c219f424081490996042c6f681450dd61dec289837f1c4d144e52b90831549132e4c281110995052665e89ad0a26271c02e81488cfb2a8c33e88af0996245a33ec92b12d219f4340890e92d322746f58fa29257228c45992c3110d0e8612389cb07421b720a5c1ef0296217c1ba865d11d5099e957890f04ce227236ec479080a182c27383d309920764482859924a10e861238479080a272c094832b074230ec0fd80550d221a3c305816709ce0b241ec84c91ad90e86094832b048e11e420289cb0741144e240892a899f228c45988ab0c2e1b7484143a18c16139c26483a110f1132e1bf8da68743139c1ec8013099210bc2929089099d091e09482470d8e30ec19c87f713960c0c289843b0c9a0e841598aa314023f644b4824d099634ea500c8a3115e22cc4438515248d0e865008c9f218e0e849208d5519a532f64c5899712364b0c4c94c9f89f629547ec810b01aa34fa52ac98d132e3c0c4c94a01997a2222289c4051e3e19341408cd0899705f40c08da2848f132c4e5824724fe182c2898ff11fae40f446145138606272c123927f0996182c1a281290b860a04273851305de3ce43ea8cd08a270eec289903d140206348944a019fa63552289cff3154633641268dd0899704a419589cb048e49fc2e583030c16139c1408251042633441f28fc71f7e49fc3058cd107ca08f426589b5164627346d08ccf1d1e342464f922f14aa15a428944cba4fe182c27386b91b0221e443f903d24fe172c43c80a309962dec009849f140220dc087818d1b4d36063058aa31af63f3c2dd906b1b0236bc85b8d8699a333446d48aa29f8f1f2409a8ac09b7736ec68c8aa295831eac14f4247939604a421d842f080a182c27383d907b6004c7e383451f922b041618da91fe637d476d82471a3d3f1e202832b0502084c790852523a2133a790c1fb01e1133e30584cf1efe1492591cb23113536a67fb8d1e9af73f1c44c4cd19b7a36a46c18cd11af63fdc85b4c978a2a40f24e5cffb02520e4c01d811b03f63c3418349b5939627441ba89b4831b3c841b9818c94a7089401045098a2a142464b8a5320031dd43c94ffb825210ec202811b18761a4434786c70c16139c26483d90026053c3024ff781aa35aa7f9c8b9118a3c0c4604ff1939a25a415988b09fdb090c1268ce69fbb07a42a149699d923f6412689689faf284c50785191329244648b850f122127364e685170a362aaa7e9c689192d23b648a88e1922e238456a88ec9f9f223444d888f15aa22727e3c917115e4b8c4704d658552234a68ccd6501aa34627d1c88d2106225269cc6bb0c6517b646985d10bd904a609484e11a710a8e151829e9797) (ReplayFast.packedGroup 6 0x9542d784f5135e4494787890509f2433424188ad0f4d1b5e1dd8faf09f11af641b89ce8cd3054c5e546278732352466746238b922b8c391822b0025177e7868307035515b62b685308b6327042a98fb28b5f16c48aa459587da3f2c2ca45098b3e098c11386d68a073dd4033449f875243d41d3448b87c211ba1ebc8a5090226ca1ddcab9090222a455c435b9cc6354467f80d51221052640e81a882030b3408082ca803f007c7b4409381263e3c04983f9088a10dc22081491f0e0d6c550811b01ee07f40d4435b8aea49fc1438cc117f50a1e5768aa31342363a0a4c09307c2139c0a48aa1106203d409a862709a1052604984e708560fdc1f083f9088a10dc220835b02920a1a0a5c0db01b2330a0a4c32b060649fc2e585c30502094413380a308de349c49580130c46280427c890502920eec24f83d712220c4c0a58d7a87af16444b4903c82933ce416484d1039a0522143c35b0126110493f84e708560f841fc8445086e0ea41d382810d1e1a4c0e181c70a063cdc143870a86b7024c1fb83f90aea098c220927f124610ac1e383e1088a10dc2e58bfb19824b3c8a88227044a39545768b3b1d9613e44828aa306263ebc946898113550c5607a84d08127024c3d480930b960d6c24684d302363dbc05981fd0916148c644905b1562112c89991db0d221a3c3498475062a0f5c75286048923478c050435b812604841ad8fa102350d6e04981210b96170c1ad85af051a0a0401d8491259e40d47558fcb04aa089c1128aed05fe046c08e8ee5103a2c2c3348f0f12223f3c35e84f902962382248c0930076042428492b9171a3bd42488fe08b5f024c78b803b0a13048453d8bd286b71b2c04981210b96172423c848508760ffc1fe8425087e098c140803b0a1216bc9678227044a004c08d8f0d1dca21f479b80210d421a6c1ad45af80760a040908a4104360484786887d1a6e2b6c39180128a133c5c6608b3f045633642ef85ae84b33c2c72240938242024c12c8f89051a3ccc5ed42598126011c090825907520e9c7d0868f0d26070c0e3828d05023cdc1b388bd0a26210c71d8cff1aa20dfc1ba80d51149096604980470242172c64682811a7e007472a8cab0db9024e09085cb012612347c4825908060a34140821304aa142478b8aed17f60a7c1d0912f0c7a2a8c6c742598242024c7c484d3091a0a34140821305fe01b42848f1704b2321460545098242024c7c492cf17f50bfe131840500ae164c1ee860700261d54391823a84b307f4078409382421424146828101260ea41d38fa10d221a4c0e281c71e6e0964201825505fe1c2e41d8aed1546366a12cc12101260ea43498281074e071c79b828d0a12096436b83ed08ea20ec72a84f91c76399c6a88e4506fe1c2a41dcbed055e47da36bcab704c5096609083a905020e9c0e381c503861a44109828d0b96172417f82fd045649ec0098723012e10bc43c409384260a0414685090242172c36580930b3e100c1f5825500261b5c78b8aed10760a7c7e383a1225e096241dcf1710ad1b5e2e585c9259e13d2049c6cb04260a0414685090242172c36b83ed1f96024c78b883b217a0e84897863d181520ee0908bfa81274b3c04946d78d96084c14085090242098c202883b1e2e2dd481a86d7159520ee0908263080a164c009805716f2172c2e48b3f259e1c8c3aa883b1ffa18047a847558036028c3aa40938b9617241cb8f3f167e13d417f82fb0036312c0098c4712b2165434d809289eb0e5c79f8b3f09ea006c625895905f51426090847908760ffc1f28425087e49fc1408d3f07520e9c357868f0d26070c0e3850306ce3cdc2738287048e40f46b289cd19e214240c64d65855e2fb269fc121087649fc140843f07fe3f047b68cc11b1e33c45514d37843608ac1138ada99b3311c17e4bdb86922f6a5ddc1ef1775334e198928290b70ba478c812f10b504de2ac8625026d20264048f3681a7034c11786a110311af67dd86bd1c75334615788e6999f07dc0578fd502ce11f6039847c998332349678f168e571a443954bfb98462fea65ecf4b13e60dcc4cb4bdb991a2f6a655cfdb03a61f2264fc1f324d921fe77a8fe1061638ec6cd8acb05ae21fc70b496192c234b2642c63d0bfe2b2a52fce391c7529067a18e3a861f29040b18161061e297a628cb7f056a2a8a611cef506422e325fdc3d11b352f6e08d929121b12c8e07e82c8922748cc5dd48ad890216da1eac3d50bb211ba43ec169012d1e9e43e8d5c8aeb0a2c3d384df12262c0c93f8121088a10dc21587a70aea0c0c1e38f8f174e0a0412e8333067a215c3e48ac102e222b47078dba960711040904ae9853241a256cc2b526b91e9e09087a71f1d11de78f8f3508ed1e9e145812104a21e9c4898441088a10dc215857500fa0f1c270828124fe280445692b91e86132c28a8e90915b1f2488a8ac109f23b2c0b88faf251a16444564a0194023ce47e44a5788de11c402792ea8f4f048422089130aea0a2c655927f1ed9131e2658ef526663f84176c6b124320bb20bfc615024e1e9c263401f82fe007a500cdc11da212cc76b49df9e7a004a4e0d1db02da2702489c28b13bd0efe478890f11ca0efc48949e989962e345bb92b893bf0484222803d088215d41e08281095a055c26581090236047407b81a903c207f495c89dd8d7e)) (q (ReplayFast.packedGroup 6 0x2a4209bcd55191e2842009c28b0025024e1f883e108e1007e7278e3d09623932009c09312be024c0a38aa708560f0400981cd0b4a112c35481ad259e0e642b985c305020a34109903508822db458784370bf23e4c51b84df003e042408d8f0d0bbe136485e81e1026e164448884c6826f16dc15184f90a2a210a00fd03504262c9c0d582530c7a007c09b8591077615fc1898feb0905051e00981cd0b4a112c35481ad259e0a4c04985730b860a041468213206a137c8b78b6d161e17bc7c982870212046c08e80f70b66136477c8607045a117414f805b1e1a1314283814718160d6c27c88ad0afd0d6e7358e851cf6381463385690b59051e2db86bf12c6051c1ce88a90612292a116cb0f0ae645bc77c8b6d1f26169435482930b86094c0338479087606a40f082a306b615fc1168911056a2dba116c22d1cda381c1358d5686b738c471a84b11c6d0a8e2db86bf0a861e4c3c886ef0ef21ecc151839d16de0ee448684ba854716dc35f89631e362164092934111bd0a1e22581cd0d520a040498013035a084c5b68f930ae61694146916f0bf22c9c1298225050e18f458784df15a610ec4ac85551c6d0a1e81a8fb903563cdc21d8bb0839b182c04941ad8126182c3238013089630042b981ad09be2db42fc86a9161e0a0414682131f260a1c1cb8c5f0e4614d40e6905e850f170c2ca4137a4fe0a1a083c01b02de09ea009c44b012615cc140828d04323dec006895f00260e646008b6d035a17e409b81071f720bf4151413788960a04049919b0ae63dec4af8013093e2db47c985f522de0a347c7860b0432003458790350732170c26f82830c922ec421d89590a060d6a009c0930ae608640068f8f1ef6466c140844b0b862c3c11b80130bf204dc7c9801d0d5242fc7c49015017a376c36e8ec70bda19bc2894503808e0e9486c8d9d06de3b24124824b241d13d63488f84898f3a0c2f58e8e88972be404943b991520ee2223c6b10ce50d8e1b08c4312e10d6e63689b904590bfe0a58d18845b112c6844149823a468c18a4093812605247c74093850205248ea835b02420d8c04980af119e0bfc27084db230205242e1822d085e111c29291d10c7a164463687990a060a7a1adc1490f510bfe1b1809309b605241ff8281087604848c085cb1ef602bc116c1211f8221e42558a5e82930d8c04982ff088213841468213050210ac21b8c170aea01f426d83f707c2098c0a488cf015e11c436b8a008293205c60b85750b96054c0a48559045a1f6c08f8b3b003641f4311863d0b22452c1ad422d902e15d42e58f0d0b5e21f408985b11e9211c431182c91e1e13e448290cd1f36364a0a4c21b000e172c0098939044e08b40a48bca85ff0a34140821306c6024c60b857500fa172c2e484db09ea131c17f856d04aa0fac5a5857718ae0a7c43f457782a605347558c87023e41f431e8626898f0d8c14684f50126138426d82810426305c2ba807d0b960f941fe8425090a098c2638ac70b3e0a4c33182271676021c6b8444b81aa355a1b1c44b06c614267c7812088970d8c19c857486c7112c28483630d52170c26c84e509be15dc140828d1f1e06ac47089e9206a1b5c744457787e20a0414681ab11c221e452f8425137d112e28483630d5216942728ac5106a137c2bb85c90b9649fc57b8281051a112c21583f907c211bc22e85fd0c0a156436b8f39146e007e00f86bd1b751816009822b020117f67e48ecb14bd112e93f85c90b86238422589e9259e40d4308841f1e46297a2bbc4df0a1213941b186a90b860fc426282810aee0a340d588e113d2089c2e4887924f6297a284c7a909ca046c26f85a5106a2b141b186a90b86084c140828d023a45547888f0d01f2087479b859486c714242d286a9088e11042e485cb0c36137c42387831ffe004482482810b3a1364272864f003a43642fe869b06c63ce45658fc5063a0c6445d436386c6297c30283a50a4212a22fec3990b96170c35b85fd1e6e2b2c7e289df1f720c7463647838a12169480745098b96110421d86a909b213942848047080a0a043c1801c8a13142427284d9106a2b1426f8441085e10ec22386a90b86084c14088570a4a474431e892b04a60a844f4492b8d52117403389e890af172c2e1892b225e041c8aa8f370c46165642b89e91152132a284c7a909ca136441a8ac50b92172c30d811b088210ec2e5852123b6084c7b7811d01ea03e431186050026165428449a1852e2c7a4b3c9671dd5021e04386bc92d31ae435989d092b3109451b8e0e92573ee443e48e182363f02456c47b14ce462c42f48a992c60dd41bd8309147d210e35f877703de1fcc4ae483786422f62168cf3514ad024604882d08193032486947a780f64c123aac6b10c5d0df68cb837c8e170a2475c41cb804a072a334c1771b6516ce00d85b28b3f19a440b8c170aea172c7e688cf012e188c43f44c780fa098c10d8213182e07dc0a4866304523bd47f0830b098d13d604984e1182e15d403e84db085e10ec220859f0a4a13d49678509002605c414082131582095417f44f5812613842cf8525088210ec60b86cb0aea01f42e585c909b60a0410982ff23a20fac2b682550c7a13d4313c591229629022cfc4410876024c2708c170d9615d403e85cb0b92136c6678627029a04540c9811305020bfc2cf83eb0ada) (ReplayFast.packedGroup 6 0x2dac01b821512be3aaa052d14b14a2029415a8a5113520c4c89a8add061e298a052c39d0d7e12044d49323061e0612002c0eb031e0654052880b000a198a045cfa11ee20d12032cb6b02ae019401b8fff01150d36169800881170a248c0827f051a00dc00080b101164084168ce970bce3a52058c363018e1592045c289230202cc1d2408984a23e72000c00100cb00dc0598bea803f2b644534001816603ac000808901162bcc5dc4001800200dc075811b02a612145e54001803a085413f828d01d600dc00083f7085a0fe408d90f907c2054c032826305a22f2a000c7db051a000400e821504fe0a2401b802106c603d407b8449006e3c94075811b21f2054c0aa8af310c211a420b855518b24ccc7f0861909c2139420292b91dea07e42cb8fe50c6a007c05883d680030674000895f02350bc634886990d42125a032c2f11da90006221819d051a0a2408d843d0002055c7878e730b5a17a47214001823604f43cc800121f20554787806505a617a473440659d2e343c2b5806481d70a2443f80eb072a0e4c31e8c1281d721fc075828904da22b413f800700022edc14a834d01521ec2456c28910fe304a075c8ad11be076c0e4843901d5237e1cc8393003a22b64568393072e237c0ab834291bf22b419e8b6a915b0fe4454c00704360fdc131487f893202b4146827f072e3c4c42bc00710ae0a545d985e7175d215e1cb839307323f843d882bb17aa179c5e747b1872a0e641c98eff143d1e262728a488e9b36e471d471984e20a64350821310311b761158b4a8c3700ec2bd8a7b09ca45222e5c0b30ac105be1c2816e891710a4245411781ee045a2bac507088d0ef61c683bc80cf10f40334565a18a1ec21b7c36f0a23092c1248d0a877b19842958d88868f049c0f185110dba043482741f9a53a3bd2073c079023a046c07b81f9015206a4073809d88760a42041c04326110026000828b051209f47178d471c020024677802501aa46ac3708f2f17e631842f38dd5052605ec716400980020a2c7178b8b115100060008d4704fe00247168b9d04aa020c70b8e011baa0a5404e86a92302127c1de8bec813b00046a380091c5a2e7413f82550ae2386c01c809d016602b47a1409d8106385c75582d91b1900260008d47051a1e22000c0010aea33bc5c58e2d019e179c0098e2e800315d46778b8b1c5a020c70b824b0aea33bc5c58e2d1c36020c70b80010012094c6ea839d0b06186c2e540098aea33bc70d80831c2e011c03d839d230222ea000c57519de386c0048001013a1b8c37487190e9a0d1c7c790491c3a15941e14347971638b40418e1704a637541a385cb9c02179c1408e2e8aeb020c70b8575050238bc06a85cb1c3a15ac2f38e2d10ae3754431894b1b19215e2ba82811c5e172c70e80831c2e092406a91ce8b9703540128e1b0106385c7c785e71c5a09546ea85cb0db61b9404f8fa9030221fa2e5c041049246e22bac0250132386c70080d523561b8c38c85751c3a0a447c780831c2e0d1c6ea82551c5a17ac42b45759c02009406a91ab0dd21d3437187191c36020c70b8c651c5a09241ce8347056e3754149817b84aa04a609490688107020c42c8cef051a351c06a817b1c5a09342e58ba70f4e375414085830082380430d839b0ae9172e09080828a131e9c009417b8106097c28440839c5e020c86488a881071a246778e2f02f6386c1448d470f1238b412f827d1f1e380470e808301aa172a0bdce2f02f600e4454887d84be3ffa3c4c5e71c5d05ee6c6868919de38bc6a3817b115a38742b587890e9a1ba443e48ad9c5e3e3c12f88a98bce38b243fce1f085238a243ec0d5013d216603d801290af10dc71245ab8b5616a4704484386fe0dec4c747ad9fda1eb23fac7f505d21c0a414c1f31a95125e24b8283214d1fce01d91a28f1b4c2c6cd47879df60c6c18c894e8f07200c0fb84e68efb4a848b1472b947e18e452240ff81fe077a38dc08518411c362a9854f17551b760b19036875b04941848f1a8373185432e849522e21df43bf87870f3e06e4818430180f241cc02380e6806701e4023901b00f22ed401940eb80f2011c07540bf8d7e1ae4507403380f2081436e839300f200cc1028a7b236a047429980f5017e0eb43488301201208da36ec829068900ce01b803320350bee17d85f90ac50c961928c8c8c3f187c52745fd8b0a17f216ec2bb05ba326464946d7a54248aa35ec1150226008440e8d5285eb21ec17a46b7a56a139a313c69121fd188e56a891e8c372bec14a871b0e1918462f58ee88c0b179c69444cda632139a07fc4cd01fd17f614a8045151d08862c182208bdf3eb42cd407980f24c122efc6850c610be617c8f5720fd172e2b5878c8b9316746f286408b674944126913e8b5f3a9c2f38ea88b5b0b4c70e459f9afa37dc25a8de68b2b364471e84b51c9915de5648f508ae739041048d948adb19ac876917c8aab1cac26845358e263abc2b38eb081c7454c071409183be03f404842878fe60a1a1dcc7f3077207ac47c45038c2e4ce2263c913246624fa262c1e317c9120e4ea82af1171112e01c821887731fcc143896a86b7088c88a4313890612047c542a38d0a111a143c1f316c9045e0c88116845b056c02340b7a27e02dc92841cd906a45d436381c71e6e2fc20d6c4b31c7d051e294852d0a5e))) (q (q (ReplayFast.packedGroup 6 0x8620edc56b0e221c7a083c56304f6199408341d78a1236940eb85e71b45075e0eb83fd1b3d075e28485e91b49074612a8fda83970c0400941c9891e004a090c06902b903ae13783a081c721b42a440cf84de0d840e78564813b10f404e40ad844a2b02015c1111235001e01580070436048405680cf01c60fdc82940e38d2e0724181833d01c615241cc807907264ae41cb8fe11dea185c34f839503a234e426d87bd0f6a4ccc3cb87810e4e20ac41692ef09261ec428082af11d5038e1f8802a819f033c056802b000e086c0ed81c901d6098c071839707260d0c1cc8b8d0396137c95c41cb872e0e4c1cc8fe1024a0c0c96084ca815b0e641c9801d00f202b40238bd6824300ac0e5812115f20fe401588a91f1d072e220802a824300ac7c7823d072e0e641c987a7088610a421a812115de1a2403e8b2d17f904860908b2f0bd22c72090c0070082035498486db0dca238c0428c7681d70fdc01540cf87f200ae0e58597024209fc136828d10ae04840e580eb051a1a24003824300560e5c1c980cf00f20d0c31685830bce2baa075c12101d609b413f81cb05120a340eb82e282430af4130807b02410b8e2f38c0c82430e64090828103960af41cb839305c60e641c9801d057a01f413043b18c2e34e215ec6890242072c0038243005615a414082bd165e2f1c57542bd8bce072a090c12104c201ec09082bd072609840e58397073201f400982e3965a471215ec39907260072130c1cb0b2e001c10d83990726098c5eb801c82431a24130828b024109865eb81cb0b2e09b442b412182420a420ebc1d7167a0b5c5cc41cb83960b8c130839518120e4c31e802b03960b8c1308baf050232bc2b58399072a42a4634827f165202140bc8c2084c3098413f8399072a42a414082bc873b334450f42bd87fa1132130cb9f073a0af41488261157a0ec21cec26d015a0982171c1cb073a0b8a1d8c395039207441c9828d034618f21cec0eb03962af41ce8c0917820ec415e858517b90e76003829501d60e541cc8393057a1ec426583710e510b8e17183b118122d8413682d7179d0b8e0e5826d03ae2d1c5ee82d51781075e003829503ae2d0c16b8bbc83af001c1cb839907260e7416c8a1705c62d020e5c6a503960a2415e81d684c30ec45cc85851735075e1d881d703920e5c1cc8393003a09840ae8b8d165a043c5a14585800e0e5c1cc839305c63f821d8c25f0b09072e35280eb057a2af401583b1000e0e5c1cc8393051643245c5827d1fc21b9c30181cb05c60c145cc8abf052a035446541cb800e2ef45cd81cb15851b9e0038b0515fd0af603d8bd683970af40e541f983f201e478b46a580561a940168007072a0e4c145827d195e2ebc5f987150dce46845c146a585122ca22f7cf1700f2452a2c1c041005215a42c185ee8c07001c5d28bd48b0b0e5c1c986550681156e26491c888e30314238426b806a156a12cd19900222aba0c0c44b0521039605680008163097c7c780b103ba3ac2058cb8b016203942b882590c96060212ccb8b016234ca0c0c4b50c1a17dc69240b18ae219540c0914904be2e7443e800d002206044d683eb0162008c3018d771bfe0354120809f96fa027a0c0c1dd07d6097c43e8023001a2e747c78b8b030209f42c2418181ca002416b8e9681cb097c864857101ca35fc32a8fda81cb2e2c8648cd704be2e7469e80b101aa090404f86e307d61b640418db08163097c5ce90c91716044466b8d3d01aa4324088825f1716335c43e8023016235fc1f586551b622d7c170834506820cec24b40b1a192044405883eb1b6102c686481110d4a361412f857110fa003430490691e8203941358d8b1716335c5ce8d3d1b4a06046e58b6700460f24021825910c236d404288e30dc202c424b85f71b89218612f887d001a2ba42c5800f0ae2281c3208fda84b309648a843cf84820f3c54b80828d4b097c5ce826b04ca0a42135c25f173a43240888d3d1f1e36b45c58cd710fa003413e8d8501aa09ac149829520d235fa2c2cd331aee3ac47608e1101aa010c3528dff048242942c246a5a0d20a4c1354585808616141208afa8cff12148a845df849a11221dbc67f0bbd02c61db80b085eb1a9417a45ad8a2a16b21dcc3b9050f14e414344c583d21312421c04f134120ce11c85590a9e2024119479983ea14e44918079193d1cd61b58fc08e1f2dbc5b846818e1e0f3a0afc5210166057a30cc73501aa19ea2d6c1ef05b514c601e8f248a0b168c29844eb908627fc1bc8996892f14246e984970bd2370224bc5091ba60ff42f38dd0889303541d2c56907490f5e02d9304874b31bc87b430f8d522cb212cc4231e6906567ac868121123dfa0c2c1cf038e06920c1c69b18222eb2058c2112381029612c8e6280cf260c1908c3480cb09447d040058656060c76a400180ca0a240008c1716d500065b58157014e0004032827f006e019c00281cf01ee294c14f406782a62daa002c06500022dac0028037025609fc874903505260854146828901d6026408481df0f56031c07c80fb0162061412a8253044e138426d84e5032a0294033830f085a109c976430f861e10e48f8430f861e0e942f38e491cb213ac70143a59c8612c472d430f9cbe179c7304067888610c403341958cce3a6428240a5a296294405282b51065061613f80650002) (ReplayFast.packedGroup 6 0x1cc43e6867714da0d54132809d0b8e05c4629418d837e14840be8529031906fe295852902fa14bc0178a94814305f4050413f89c246d2050c02f014204fa0bec48d005904fe295852d0a52051c20a8a9c81431a2c29781b5037e1a0c29484d909b6134c54c928b12e900be242802d80c205f43f0856b027e02840a8802f005a037c7be876f0e8e1f7c3b883e70fce03cc1e343e78142054430d80de878f2f443ee417d814204fc0be850d01be24043f3860b01be193416987e482fb037c0a88687037606d4341852d0a520dac8f2860b033e13742718aa51cf2271a09fc7e900c212c43ee875901bd0286030817d027e1f841e387eb07be1f1c06f80a10fba01842fb83c10992129c22643df805e0184016858c878f037c0508be70fb904fe06f80a10fba17dc09f87eb0c92451a09fc061027e05f625b87e8827f01842b4802f085e1dbc3ef40a1896a0186050848507be0184050817d078e14bc2958529152a05b409f89030a4206940fd82b514e904fe030817d0a520f7c2978b4f01be01e403d8975159a04fc57c8be287bf123405043c7969e12342978529090a0f7a127c51f02da07f40d2417d87e20282064c52f0a52123424289c28143018401787ef02a2028406487e902fa037c2bc852f0a5614b429483c7049e270c4e489c7082a3734877424f8fd2037c2bc84df167212cc3ee40c982a214bc294824f01920f7e08889c2819310a406f857901920f4c23793290bee204a064c42901920f541e380df0af214ac2968529153a20842fb88130915093e295852d0a3a134c4e2810d09c225e2050c15101421fa406f84b307e5028606f84290a420f8455385230a5e14ac2968529152a4ca454e4061805e018405083e10fdd028601780610142037c1ef803b0af6123c127801308a1028601783df07d22b3401283e70d0e14bc0dd81b50d06108c60f80850eda1d84374843b014230e478285670ebd093e232848d0846103c0a3841d07b20f6c333887e80c301843e383f11831018606f852d00c21fbc1fb87eb07661d4c3ae842b0fc2159c3058af907f218b43f2824f0fd90fce55387dc80c317c41f9806108022b32030c0df004a010c3b587570dbe035455a80608be30fcc61983b30ea61d743b68c1f084a179c61c43f3886e10841f983f5093a1d4c3ae876d18d6179c638449d87661dac57340f38be203cc24e402f805e2cc43f183fd0bce2caa3acc5f70b8d00be06f802f15ea0a2c5868af9160e186c1698b00805f1f8c475802f164a1d6458b890d096e2c42486c7e30a5e0fd455984370842322c5988b1b0ea623fe3ae87488eb30f943f1402f8fc600bc21a8b10805f1f8c017875911d70ff459547598fc615a421d842316621d6458d48e18e92307a3e7c00116c50f9e1ef83e7186516362c68f7c885710ac3b687de8b1b3d3c1d9443380020542208c4330fbd037e06f8cb703921f3a06fc7cf01be179c47f40df98b61044578858d0d9e1d1c3e783f5187e037c8288b348b1b23843e740df88222bc43e780df0002125c2c687470d9e23861d98401196516360178f7c882314bc2968043079a1b3c3a3858d08222cd447087ce882314bc2968043079a1b3c3a387530eba1f3c012841118f23df447548ff87ce32ca3b5c52f0a5a1daa475c421187d238621c8c3e8eb30f0c3ac874891bf197c56b409180de0874646405380a608a404848ad8ad631bc86f41a782d60e0c0d348a9896237120d1ceb3034501a603880690abd1c5e243871690ff00842508a4c8c0b1814695487b86e63b4a3ccc7991fc521d608d81d685e3042c0eb4007800e0bc2183c007060d1e0e00387828d7b001c35e46d5800e1b522e4c0070b9121b60038b228123001c048486b800e2e42434c0071ee521860038bca90bb001c59b4857800e29ba07ec00701f90a9e00382a689db001c276484b800e2e82416c007164120ae003887a9037001c5674283800e0a0a401c00710d51f6600388688faf001c42e47b1800e212a3d6c00710351e5600388028f03001c3ec45f3800e17ca356c0070d591aae00386aa8e3f001c3eb4641800e19022fdc0070bf514ce003853283bf001c0ef40ff800e03fa38ac6a90c15191600382990c8916e600385b88067011c0198ade8e230b54004470d896e125a373c111092d1b961b981d68db704440eb46a5800e21d413d469f827e075a34bccfd04823772301c249047e331a2cfc007236a0334183458585ae125a2c1c1e324390e8600783a0819f0e140674327864e4c722b2c251042a084c075455f800e07dc55643a180361e52107c519041d0dbe13e836e84f3042c28c837f0c3209e406c8bfe873300441608ed4872f001c2af439589c2011a1c9c23d23350c0626d84aa85c712142294243847a0b8c023815b047a0b8c8cd8243060208fc6fe4301847a0b8c8cd8e6704870c04121436183ee03c2180c23d23aa0b8a121c24304960c042f38ddc86030b8c11e822c85c70c0411e8361049209341208ddb05c60e4c6be42e3878204242cf82e30f590d86180836119c608fc6ed839519aa12d43d682e31a450e5611e839286c30c0411e824b0486376c1b08cc7072740843d64361896a1eb41718ce0860308f4180824d04823e3c6f34301847a0c041218f8f19bd0c0611e8f8f1a210b8e2fb88fe857b055c8d1426d84ea0082130c2510e1a)) (q (ReplayFast.packedGroup 6 0x8c11e8013025211d499683e3173a3bba094c4850045030632a80b1004608f42ee86c718762c54023835f023604a43018ccd048235e2058c023047a2c5402380c1040a443a011c28f047a2c5402386c707663ffc00883c302523cc412b802301621a5c11f824919c9008e11e81291f1e0f340118ba919e6192c6894023847a04a47ff8023001e403c5ce82a70c06332c65d8cc703b633347be87471e5e2fcc2c28cc9052a075a153c23d02523ffc011800f201e2e741ef82a719ce192c16a8cdc854f08fc0ed8cff198a3df43a38f2f17e616146758d0f052b0d742e441db89da18ec32585b9108e33a4153829503b633d21efc00919b6192c11f8cec879b08f40948fff001e16742d0824104920f347b38a070c8217ec6ef43cd8492090411e8129173a3e3c1e6856b07be192c1f343df9a820f7c6ec43e78ad609046f78d4507bf03544db43cd849209046eb864b1bd10f0e1d986c7078619541e3cf630752071c0df43c3847a0ecc8638b15008e3ffc006900f1f1e182419792c91de220bc89f824915950ece11e8f8f162a011c363824307660f0c4398c3b09b2046c1e6854f0aa608e400b83c6879b1b1c121823d10e630ec58a811b1f1e011c10c800d002208e42ac83c79f6216ca1e1c57b0432431c006882f25922c3c11c43b38d8e402c43983558af60e5a147c1c9047a2c5402380131ec20a3c3ff42e5824e3d4a160c5eb0bd235ca105c5590bea1a5411d415d8a022c3c33340ff8bf230ba07ec3810419012e0ae804b03e203fc1ff8a028097466c0ae80fd0416012c07f415d808e08047b1869102ba1fc4837420d93a622f42898ad5090505760239181217e0e040ae40ff808e01e41d781d9008e46041c080ff008d03f602382011ec61a4483787f101fa082e02382011ec61a4483f869305820b940398f9e81fb011c58a82011ec61a44837907f0fe201e41d78ef101fe012c1fc820a8097011c1008f630d2241fc06580fd0095082e482831f1595057658a860b02ba07c65c5904908e6090a0aec6e70bd903fe1009181162a0ebc1058fcd119e0574941812d217e07c4436860b1f1e09f4419824307fa074c63a80ff0b29082e85f8b150c160ebc0f883ff0806082c72a404b84023d8c3498691059e0b242ac906f20da012c039881083e329540e0c60b0dcd06fe13e829e837707c45fc402b821e00aa0dcc657158a18846f141b590463cfa0c6c2bb0011061e11286d080a7013c029417d95b24cea0a8c4171271051e482831b062503ce0078b8e8007000c0dc40e780062d32070c003231d034600180d081bf000c3cf40dd80061bfa064c00303810286001868c80c3000c3e8405b80061e7201bcaa91da900c60fb81a5180e073c0348fcc805f04542af402d825e157a014cd670bce35a2001c03700b600a4018802d0512000c3f2850d05b20542014c02d051200e40174003806200b4144800300520f945a98c0305b22fa201bc003006e2b441f287ec806f000c1f683ff0f8d00c657c80de805f000413f80e6805300b401b800100f2038406e80a90fb1000e018802f005200b4001842718c5000e018802f014230a4014802d000610fc64d40038a5e14b42b5874900061d3c1e6874723fd00be0508029005e0184566876b0ea61d74016843f084e238461c4061805e00a4050802d087e109c61c8c1f0e921d6c3a883b3080630ca017c0c901be17dc01785690b020ecc36787a3005a037c306844b0c5a08f42cd402f805200b403087530d9e1d743a3802f01e61f3c5b1803900f2468a079cbe701bd00be297852b195a152c2b5840d005e00b42138c70819315ec06f402981421fbc0168029080601ec3f5856907661b3c3a38cad086500a605087ef0fda00a43b587530d9e1d743a3802d0a5e14ac1e1854b0ad6103420887e0814300b405083f507f61fac06483b2814300b405087ed0ed60326222842d0ea61f8447f87de814310e40164031805a00c421c83f9028e1fb43ad87510ed500c601887ef005a032405084b302f9032601887ef09260f24016843d019203cc3b987510ed60ffc56640c98212037c295852d0a522f2478980f916323114064917d09c22a720bec43d1859051e01684430fd214bc222842d0fc245b43ef40c9805a2c4c050c02d169e10e40a84031896212d401880f30ee61d44030403180621dac367874718ca00b40508037019210f40ce8beb0fcd032606f8ca5041a2f32050c0a1005900c6064802d014200b4018815507fe29ec3f340c9805a1fb421e8ae08143054421e8b5c80c30ecc030876b093a0ff43f6406187fe100c3f5402f887e00b60be802d005e1a1c29781bb036a1a0c294848501923c1454d402f805e14a4297852b152a02840c3802d084610940a3806101be06340df8b5d09622d6c250855b16a60f7c1fe8b62837f14a4297852b152a051c016806101be12dc25a8c950942156c62683fd07be32920c6c0a100c22da425b8ca8830f14ac294852f152a05b403083c101be148427f916f08a10286016848501be061c2fb8fb302fa028403083c10a5e14a454d818d08a213648a3418d8a5205f429781bf0d0e06ec0da86830a423c144e14187814206fc03083c101be061c27e84510bea2db20c3c1bf014242240168521019206fc283817d0142042401680df0d0e06ec0da86830a5206340c386f50df6) (q (ReplayFast.packedGroup 6 0x12d461080851cf9023e85f83371f1e0cb4030801303ee0e1c7ea848909c201e493f912f0a4202cc806886d02b6136c3c1808f080a3c7c0698b51227e02dc06b84d70065034e1c38fc8811f0fbc2b883eb1eaa1582040c49700120b5c74a40618026018458190be80c30e1c93f40138102004c089811503ee01e410c80010f521544030814d011d018608a80130432154c2a887a900f200047c780810226034c030819102d2040c148827b104a44540c1845080c301e400081f70352044c009811502ae42fc069827d15820182069c157217e045400982190aa615442a790210f5201e40008f8f0102044c0fb8c83100a077c2af819102d2040c148827b01a61e24052408f833e21a414887ab0d4902060ab808f217e0202047c38502d6044c08a81f70f5631743e088850cca081a040c01300c301e400e4053a01e090a028d13120dd004e0ab90bf09ca004a017c515207e1a1442f4013805e053417a807900a6004c9ad88fc80270204028860b063601e40098e6880a7014404084db0c16014c030831b219a0a2c734406189c2020412d802f029a0bd4028842b0436044c08a8a2f14fa18540308229005a207440586bd018a023c53a85d301c21f149688a83194244e467c84ab0aba154c62c40e1945e0e4402d80e10cba29845418be11e1219a2030c61514a2291c8fc917a80a7020403c84e10856086c028802f029a0bd426d825b0252145402988f50c2a018446d914b05d9018603c88cb0722044c08a8229005a207440586bd018a023c47985d3028e19cc3d98060828f196432e865f11ee051c473405389c210ac028802f029a0bd404081290a2a096c3058113022a04240f98cb9153e217c3c9836b0d0a19643bc87b90c6612ec16984930012014c11f829522aa00b440588df011e220a0a3ccf91e122f82094c1f50e79014e0fb80530d790206017814d05ea01e477a405180a2182c0bd8fb480a310ac017807d0c1605ec11e811509c204f402882290166202c35e802d0102023c0a38193030e04a20c9ca8b06362aaa0c3c14700f201442158223030e246454682ab1479061e03c842b00a2044c08a8229005a051c27082ad1016023c040812f0c1605ec0848179063623f426d81f303961ddc283870f0b62116a0a3c42b00a208a44058115005a023c040807d0d7a02cc017860b09c2061c0c982ad02260454114802d018a202c040817b021213840bc81cb00f2145425e87790f26051c29d41cb8b861c4c610419389c201e4725807d005e10ac0288223016608a435e880b0102044c08a802d018a023c0c3860b02f2064c54482ab1471064e18d8a750b8a035411a8d1f18420fc468941878c1605ec11e813d025316ac6b08d75198a358c021856700be072c6af83f11f5501462e1842b00fa182c27080792296294402880b303ee325c0c9819f10561af414840519cae0c1418d8a58805f136c03e814d030e04a4017841d1fce41bc1ee862500a2216a017c113022a015c0178ffc830f0534215818716e910ae03e817b04c500be062802e88331064242844c82f7169403e859709c201e40a684db07d60bd4215817b09964ae477a93330a2a1afc41386150c5e0c4c484417b829a05ec20e442b82ae42fa20ec113022a031430e855e85eb198c36842ad8d863b8a09cc2f5083904b62a982ac81a70034069405982720162090c12d024102b600680ac84d709741354427851e1e321ccc01b073107462b881d0864f07b41934129866204a20e6c3390399022e1c3808a8007143c001417782ee15b220ecd3510b90c96181832485f304bc17c4295847e0a545c94411882237246d584b11b85104675184b71dbd0ab62ae85f918b102a60e281d510ad00ce0548941021e02c420880332126283a054c03309c2283a019ca13015227c432f803310de2652054c0a913b61e9c77940a9a18e1042019c2ad0066107445e4033a17e0e1c03c80a90065107650990c713e2107478142ad93fa405c156807913b6011c440441d8a72241c23d92a5140910464fe82b50f4e230a207c3190636261a206c48114a110061e48b3312ed0fee45c82b513d508c62a78557046216f2179c2f3052e077a1fac05707d10fce26d8b9487d313641ee43e78e821e5c91543e38bce335a1efc10b024a185c15d913d0b050f361c18f1d05723c1a1e1cc9d245a11d21d9c46f08e203e47a6438f804a3e54366813d0dc212421bec03b05790dbe4af811c86bf01ec7e5435d82ae20b427342d986a601ba166c11b16fe069a153c60b092d0a5634886990d4245543c0428f85b2125a104c5270d522b9441d404d809a3d920d6c573041206b212bc3fd1c2509266038fb684830f4424b4103820649d211fc2c912fe0b3211acd1708ae3452102c38f07160e3451f41db962a011a0e4c5e71cd1069e0d38d91039236640d38d9107fa365a0e5c7a51915069e2f48d9908f20a340e541298a9e155c36e40c183f6069a058c60b0236125a011c0b1047a008c43992c90fee0e0412c4023804608f4058824308ee030409486c7107a0e047c84129804602c4121823d01821764363883d0a9e11dc20a837d201612fc33640c1847a02c4121802308ee1b1c61d8b15008e08e411a800d002e126c2ee9035140603042108423082a12bc3eb887881830ea41b5836e81631b1c32a8f63038e0ebc7f480c10162) (ReplayFast.packedGroup 6 0x191c62a91b70f461b3c645845501ca171c227811b1ede060c2f9403d8a1202d407f815b09be13941b183f900f200f408480910af2045408d8b87141602ac2db83b913b9056e284864d012103fe05a85090c160242077c0911d1102d61b1839107ee0fe41f0815b088603fc21480b51d86359c68d8e211d6a0ed404280430422257c55080ef071d02d61b180790bce02d20adc36300f202d41fb815a816b110401e8e87022a388c1698e5315f23b72048c6711dad01e61b183c3174e0a2c1b183c310c60f2c1f083f9012202d4270828900f200f4009811f0036045476a80f70e0609f434c92f880f300f405a801302a61ec403c8115035247bc0cd829d052e0ab47b1868f0c4e15f47c782270ac6170420d8166833700f43ed823b10c20f5420a81678852021c53440b5807a04540d4811b15423dbc8f2819701ea02d4273910b0a921a4476a8f171ca902d662284d10d223d8c78b91ee812300f408a83e107f2139426f811b154203d435580b5043a065c0cd91e5089e101c7c791ef22ea15fc35f857f01224c941dc85430f1e1d8c833816b165a45440b343cb807a15e44be80070c16191c272811b1542045c7b791b5032e03d476a820b0c1d0f0e1b183f705160f0c57c919487870fe434e4391996a0d8e1c88362873b00ec554439189323a821b1ce9d0bce142474f43618a123ab219ac7f90eca3e02075c63d01d63d0a186cb2d23e101fe292842300fd0c168318814811304f401d811b023a29ec7b780f5099602241829333024e0c3496092b90d8a07f438b859e861b0c0c10e8b2c860b022409e84cb00761fcc7b78a7b0c3e135443b92b9187a3f8459692c2811304f408d8f6f00760c140f083b90b3e148c0444305827a132c77a86b1007629ec087898125ae3f849998f5124e230f2071c4cb021e0a9c26f810f092e04f495c83b905ea1afc28a877709260f0424c84110a12179c6e54089821e022415386c50e2d0226059813d007607f46fc838505e23dbc53d91b5003a121c38b80e30d22002415d8fe1011200da17cc4df054d0bd628a924d0b590bc6780839c85db00447ff42d9821e125a16bc26f17c10ab60b5914a855742fc8c0811a852b39cc13dc5850011069608d81a484c31304150425b821e4ba211fc6bb0c623f7c1e5423584be0d22119c40d2295019e8fb848100cd08c60a88504841b24141dd804d02160c840d34209877613e40ce804c835b06b40d3420794e2296c53a8a770fa629ca0f8c50919fa0ff42f48cf683b7142467e41cf8236054c29941cb80263eda0dac01306c106a641880130a6106960158496833b0dfc17841938d7202fc35f82b3122904862628bbb18f901c600981f7024220fc03880f08323046c55181a6831f280c119804f078506361578c04830f10b421c846e816f07ec06080b71f4d05f632f83751f7905ee3c887b30ff505ae98a80d5005100560068015045e206200fc17d003d05a62e786bf2049059e4798893061a23720a6c03b028f2fac0098a7a825b43ac29b90e882031c64874409591da0abc7624035806a01ec04a828904fe04b4023904903b601ac8c090050a9e154c196868f0d2604040f8823905420d8c106412d812a0a2412e807d04a60e9c1d481c50d224c7c09683ff028d04b604a828904ba0e9c0e283a90d224c7c129807d00f609fc5c5812c828f082472a412d82d23c5204ac07b171600d409683f907fe0fb40a6825d00da01f4129821502ce025413e8381028e05a41e3816b106a028a0b5c80300120b5422991e5092d05a634986c7054220ea04acae507520a4434784f5012a11320b3cb8b029a09741d7825300fa21cc639415b8bce3b6a0a6c04702aa056c02541479cce179472a4143a1d209c40da412d88060ffc8e58edc825304b44b9411581f22a84009811e8227098400689b0821b043406a80db2492495a086c10d0a7a050c06c86ed0dee495a081ccd501aa34ea070c42714bd02be00980ae81bf1ee406f40318166139408a878b0e72138408180e106d6004c0fb8113034a49cc01881cf02d605a47e68a8314c23d7489682b9148e3f9c17c8231045e01cc40d411389c22a2408a87850f8a03841b5850715163e9432e8112822b138454584e5022a14842708a8901c20454283810306d62a0c0948a61070a0382094c65d1f4a1f143988ad50f763d74523893314f904562708103002607dc0d29273006205ac541870f13f629843dd8a7d09ba2a24305831f1cc5044e2908a8282071384070836b002607dc5458115034a49cc0b58a830e1e237c530810302260cd45448fa50f9a1cec3dd863914fa124c62283e110f1040e54583030c160cd45238103150504562708a8b01c2045419e83311512291c56a838514c10456290811509ca0d0208ac0e106d613845458a830cba141c19a8a891f4a1f3439d838514c21eec1f98a7c8227291c979818c820713746188a7c81c3004c584816d0356141c0fb8167201a13842db8a8314c2004c07084dd094a29f42548ff9092a2abc74640e195161984544860b15aa3e9452387cd0e761eec31c8a7d092631141f08fd081a70b64646407787de01da05bc19b033a063c8c18000811f38648af406192be023c85f83371f1e0cb4030801303ee0e1c24484e102f249fc89785210166108c806886d09b61e0c1fe8535001216146ae81d71ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x142467e80d51a9e112c2bd8e6886f307b43e585e70e790c9e23c8c8d06920b3415a832709120de4286442b85023e3c13f827d00f6179c7388d5b08561124000442b87fe3d1a1ebc001049a01ea0dfc1bf00a60e0e2ab81a6837f014c121801d04de09cc5c58243119e3ffc2b8849900222d2c16481be869f090c029827d093203820f3c48908f6122c0b086c103ce0e7c15d834e864f1224193847b09c60c640c843279f0e0ebc1c0832708562c5419684d700650c9e7c3838108b60fcc35981e303110c3676685e71d9d0b4e1378984806f00ec408801b006d048e1ee81230ada0f5c3df86171e55048e1ee856d07ae0dac3a18123053a1d1419382d309c210ba091c6fd07060b4c1c38381061a048c23243838de61cbc1ee856d07ae13842178125244a0e0c842830c87070e0c15d84648adb0c2c1eb456985e2132c2578ad509a1028630b916b0bc61cbc0504567a3964652124c7a7049106fe3d381be848b1e9c122420d8f4e0832044c7a701110bc63d382f081c71e9c07140eb8f4e03aa104c7a7041108ce3d3823280cf1e9c03341938f4e064a2afc7a70cf904863d3812083231e9c0c840958f4e02522adc7a711d90fee3d383fa8ab31e9c92542418f4e09022abc7a718a103f63d380fc811b1e9c046454b8f4e274a00fc7a7003d15163d38b2c87731e9c1dc42878f4e0a1a262c7a70989120e3d384828a071e9c28143138f4e0c4a1dfc7a7077d14f63d388428a6f1e9c41d44c78f4e131a26bc7a709ad14ce3d38c2289971e9c26542478f4e091a298c7a71261144e3d385128a5f1e9c920404d8f4e0132296c7a710c114ae3d38fba8a531e9c7a145278f4e2eea286c7a718910c8e3d383228a0b1e9c79643bb8f4e0eea27ec7a7119913e63d388bc89eb1e9c5ef41d98f4e0762276c7a715450f463d383d089d31e9c80b44e38f4e436226ec7a717ed00763d3801c89a31e9c7f044c18f4e47f225fc7a7171112de3d3933289671e9c5c644b18f4e4ae2257c7a71de912ae3d3923289531e9c8fb40cd8f4e033224ec7a7119112463d388be891f1e9c45a448b8f4e22da244c7a7113d11ee3d388ba88ef1e9c46c44758f4e23ba239c7a711cd11963d388f088bb1e9c474445b8f4e22e222bc7a7111d113e3d388d0888b1e9c45044418f4e231a21fc7a711ad10ee3d388ca886f1e9c46944358f4e224a219c7a711e510be3d3889c885b1e9c460442b8f4e2222212c7a7111510863d388d4883b1e9c44c441b8f4e2252209c7a7111910363d3889a87e71e9c46243dd8f4e23921ebc7a712310f2e3d388da87871e9c45343b58f4e22921c8c7a7110d0e3e3d388a286c31e9c458435f8f4e22421aac7a711e90c5e3d388f8862b1e9c47d430f8f4e22aa186c7a711650b4e3d38916855b1e9c487429d8f4e23f214ac7a7112d09ae3d388f684d318847ce4249803e0bc408886e4837f00740df80e08443101c85940af87f2114a000c2210002340405784371a1902be12480858bce01ea000c00115f2343a000c0af04d608842a28001197e108c681808508763434134905084d7342468784b10eb2341a057cd0f04d6075c01d80af0af6182c2e3875920423dbc8da8007023a191c6838723103a03d42588d090332082c22e426b82f2092403d8569000232fc11081090356108c38d8d0284d316a43a3874f082613a429240018442123c00081d7044210f421c8d09096e3402124c3fd044334142f485091a1906f618b831b006502d615c92f681072fd4851407b80f6020c73780b51ab208840de86e9016a356412484231cfe021447183ff1a1502d6124843d00f73a3c0418e6f00f612dc0eb408387e2092203dc26904d6020c7498d0b00f600046ac8025047a092406a82951d1e02d473f8421115a39ba05ac07b0002356405a8e8b0eb23a5214ac07b000235641248295086a39ba14acd0b01aa09242b58423136e39fa041c26b047a09a4685807b0002356406a8249084a39fc04288e30dc61b6404183e51ced09ae8108e9484d30ffc124425b84de215a124c2210b863d1a110c5091d2501ee03d83d71a15044e01c887c805300a424c8d6a81af094408940298a1200a2065c013049101d6009927280db44fc06b8b50808b101426f807b09ca011c036826b06be0114284807504422e3404480ca8443445441183a1009a172c087811b1b9d032e1e88dce80eb085485f86c707520f1c144844d08a6149420a841b06aa2bda022c40510b21394202835f00f6011c036826b00ea08f41b080450bce032c6de82211546314415786c7078e3012110c70107a2445441183a10b95032e000811d1ede0e7407a811b08a604cc380819f10d20c3414880cb043f16d42b040458c5a3adc76c825b1ca637cc2c087a3008a3ca457d821f0442382c14982e104fa0c3a12dceb7234a3b6211dc03b006d08461378e5d18b9080e1018c2481873c9c06780c3018e0e7489741438426085411181428337458c3c887b30f261ee419083750cea179c3be40d182160dcc06841839fce203c7a241679fa21614549829482b715642c5893a82330e2431e81d6822b2524085899c81ff046c12d81a681df16bc2f38ee0816b16a41348fa881570464973831509cd024628483f71e8d00f603c839106c602d41fb83f907c200f46828e851cea142474380ef0ace182c31684e509b2) (ReplayFast.packedGroup 6 0xcc086898d0bda066c19684fa821b31fc8938792816f006481a81d9002a00cc22484dd1b8e02da039c0151f1a006481a81d90066035c0e88073037e431c22484dd091629247da923e80e7035c14580151f1a003c00c82f7045e08ec08681c702264a0c0398807006a0e22089c0151f1a0692086c0d70032003c00a8f8d1e6e1a4c08683891ec608040d2410d900e0b0c10b8808801f00540198019001e006c138903503b208642a982cf218e112426e8dc709d602de2458519247e020c2f386850f31006608682a9029e006400e8f87002a044c284852f0a6204e405b860b239504e608682af09120fcc0a78531003200747c381390a5d053e00c801d1f0e005427c81130a1204340308513029e14bc157848906fe01ec77e85e7247d053e00e8117065a044c80582428227006400e8f87002a13e408981170b2e0c0c08681770a5e0abc70a84888227045c2848019002a00741f781fb022643240d18290822f0434157801509f2053c08b801902ee11ec7c390bf230214bc244919d0a6105de154810c829f13f41f9411787360072086c10d003200747c38117056610da08bc10d0566045c00a84f9021a10942cc832903de1b5c2894139802a467427c4117802a13e400e810d0032460403083030a120cb42898117088a11042cc81e906fe146430b807b047e40542f48e96822f0acc086c019002a00cc247810d13b2007424081172302018418189890a2631fc1bf923f0a321e5c2f380d2822f04344ec801d091e12042988117016f005401991630f221ecc3c987b906420064289819b22f618d424186850bce15d405b4117931209e4289410d80323e1c00e40fd82fa268a069c7bd0f9a0edc7d2406f881a046c30582d8803300641b5801d070e0e0428982b300de0aa4222406f802a13e400e82a9093a2b5432f81610882008c212832d075e21c421b40238d621cca00cc023003a0e1c00c402b807614b2011c179002a00741c080fd0a26008c1968531021602c2011c483003a0ebc438852e802b005400e8b150d8e008c298802b0216078c03783a9075e144c1c0852f0d66120c28c86f90bd24802037c015003a2c5401185310056042c181832f0a9601bc1b583810a260b74241406f802a007458a80230a620cbc2a58125060600ac7c392a70a5d00ae00a801d00463dc400cc989055e122200ac0150c9a00647b88b15004600ac87c84968033005432684e509c60b6400c836b002a139419f84e309be08b4329864d0caa3e3c01d82bd023609a48f28117032e259c4b0813909ba093432c8fbd0915006600a84e5067e138c116864d0caa3e3c28482d90076053c07282bd023609a47b78801019e0a4414b831109ba21a41ba896712c209341fd401581a6139400a801909c6043c03781a70076051c8da811d01ea2c3c10e8f1f222a0fa2037c01909ca138c037831d0632137412b847b02fa120430c83fb18ba263a00cc0d300de139400a8019217e008c015811b161e1b1c1d482830bba0fd413083e5050a36fa069c01501a6408408688672591043627284e3021e006426e8f8f008a069c0f3831d063205f417a84d913ee0fec249849502ee27e2069c06f002a191c06986511095034e7c780150c8e006412184e5008a11e406990bf218e0ea41d78f310056046c09b836b09f6131c26c81a724720c2427a89e5021a262a069c01509ca138c10884f701a60c942a081d50bf2096c14f42118032137427284e304860de4166821109be12441fd425789be27ea0f3c1a709be3b9a068c52124fd01be00a85f50b8d00de23c915103b100560688019106a005412182a1054a09bc0ea835309ca01bc1bc8c270855005600c8257106a188400a803703cd095e00c883503ce0bec06881e704ae004c03784dd052e3dec13e82810a9e1d3411c8f3b10d5095e00c8ac5106a079c01d82571e3e034417d8f8f04fa01141ff863d06230f5c21542fb9e6e2efc2a78f7a84af317413787db1f3e05cc07c836883cf034416c84e509c506fe16482cb002e4592068c019106a2b1436383a910e609f45e240198622006436383c680330c44411801909ca0344350858704ae15bc17d806f02360e0a068c4e509c6006418882a1054a099413781d506a6034c0df89b907f611240f380d1056a498a12bc4e509c6006408d82d88033139431f849906220e842718019063a1c1412b83248033138c24c84dd0622084400c81fd069e0fec1bc84908033138c31f849906220e8400c880f04af00541ce82d88033126426e83110422445412b82a1053e17342c380c707d20d3c1fd837900321acc32f89e105920b2c88f813513ed0d3e28684e284af193c1888211222a15b41a7801987f60de423d89e100320aec12b456d90da0a6c401450d80a60b62248c17d13f50c4624c831109ca138c80782d886233ffc0068609092209f481a900f1f1e2e2c5ce90bf162a431c01183af2592076415c88671de213ec7e283f308b61224188842c8923162c2848b9d201e15c414882730c8a0a642b180e10c021eb2245d2850859112624482b5131d0de627182b509ba0dec1bc925b08590de636082b509aa2154248432789c600cc193837909b90c9e6468349008e11ec2248509091617a42868e5119f60c9c06a80b31a9914361fe8b9d15d9122e67e8e6501b60ff4729444988f632341a480470bce)) (q (ReplayFast.packedGroup 6 0x33e2ae8849083d032627984a71ef215744c840ab9f4202aa05cc40307fa0432050d09309be028426584e10a5602e401d860b081e051c067800900720aec1b680c90c2a0ad41ee8bc3055903260dd8bf903da10ba05cc60b0142138424b82b5021e10ba050c4cb09ba02e452582230166148c27080a1049e00ec8d18c110d323e72050c0a109ba132c29180b30172292c284822310460e8420f884c81730a740508a7908fe02e42e78fc300720e34059852309c225bc0f584dd047a049406e80f9150e19840b284610192039c204840b0e6e1da423185fd05760d5a07cc4e112de049414e847f0172173c0f5824f021200ec18491a3028a3d2411086ea81bb13844b78125053a02e47e18039016607ac06e8a87049e042418482bb26361cb4378814481bb13844b781251f8600e41c6829d03d6059406480dd0e5a1dfc8b5852b09aa0d6454040a19f8600e41c684e112de132c26e835b222a121c38b8b591496086c26786af150e14ac33080a10f8502b600c8337031a13b2044d15f0762278a039c0890965019e23880f922a20f54083403994ca0ad423240058166001401c9199000a219c14480e500ce075c053827f0072171c305870b0bee13c41248557015a04ac19e807d1f9a2e5a033c00500720a248cc860b0e1613c431e400584fe00e414480e50166019c0398215000a13c42ab821103ae046405680eb0aca05cc12a8ac506cd0016072828904fe02cc0338073000a00e410f80ad036e082c2ab869b023205cc0a0421f81ca09047c3822b07520e9c348868f038607141b3822d045e0fe41fb821e845f0d8c72a92450a6e3ce417e422d89ce039421c843d07ca2d1439085368457039401c887d04ba087c21c843d10f22dcc79c827a843f039410b84431401085e1b184cd2489082e0db82a10aae09441118f17034d06de1338251093d01ce059806701ca061c00a8289034a3e1c7c78b9d008e16cc26680b300ce03940c3801504fe00641448267034a011c7c78b9d0b66127c1a2822f1f0e00e414680a7087a00842dd84e7049a1284043860480cf019c00c80b304fe0a24072844b0a9e154c0c3826700e64014381869325f5061e24b8111018b112415982b10785019e059803905120a3410a8c1700ce21f412880eb05a1019e03e8289182e02cc0728fcd119e0844059800504fe0a2479b869b06ce18f47448439087a019a002c0b30512085c7c3820b182e13c413f80e5000a028c81a8208800b0a2410b8f870416305c10a847904fe00e414680e50412031400283e1030d0016002820a818b1494218932d07aa03143338171036e158a10ec6e7003d085e105827f051203940598211042e075c08c828f0aca069a10bd0350aae044427083ba842314a436d801e84170a3413f8019002a082c15081d12395082e00a92112395019e14480e504162dca002c27f00720a24072847910f22dcc79c85ff0422082c278910b09ce1324053800500ce2d1443e91ea84170a2413f80e5041508465b98c17041749fc39a41e788ce1562055d181015503ee23880fb076504362b88f7b07ee039401d850908a611340a6810d0ae221f424c82550b4a079c0a182d31d560e8410f827d15ca18f42c885ef1c75079e0a6803b01ca04cc8f285be8267004c0f3410d90fa0fac24c845522a2006412a85a5014622bc099820b03f205dc6a88ddf021a391a105d0bf075e053a101c6670a0210a477c41f192d600c44dd41db929200c44ce40ab8d520ea434880aa82ef076c67f81770bce33ea0dbc5d50b8103a6358861505ca000c0db92d10ef6178407441e782a614b20f1c5571b7d038e07184b2811f1aec04741bf8a0a122a0d1c10f05e9064e00a8192832f121423541818a120a420bbc1dd03e103e62a880f8815b005c0564151802a13a2090c13d0241028e0518018829f142455d41399056082a083c01b020d044e18583de821b03541e7408b80c2022a001c6b1000503e62ae815080ef139427081f70026097c1a08019025e0ff41fb83eb22a20d0436583ef01f22e742b8921124a61e0403b40f98a12006c2e540db8846205a069c3330285031e24c8ed6817f13040c840b78c52004400d821904562062028c24506320c241e5404b87da0ffc8a840378bea2b1201ac5f50c1d003e01a827f003200d41378015017e00d407c8019001e00dc2f485eb01b60fb42848d2e801f00d407c80b7003209bc0078cbd0a120064137816b1e8e011c1c480510402012c1d1832d0ad902de2848035003209bc00a80b7017f074c17682ce816f006401a826f04ca11e465e82b901f2031c05b8019006a09bc23c8cbd001e005401980bf07f627bc4c6851918fe48fc3cb85e701a60144181804a817f005401a8265003209bc05f8cbd0572197c93087310f8a04dc33b40f9803209bc132842d09120fcc101845a818f00d400c826f197a021413e8034816f265c40f8a1080a3006401d8f97155203e4892812b045e0cb4028408580f600042f380d51ab500d600c903503b200540198509006a0a440c08b9d0aa601cc22484dd09d6122c042923e80e7431c133854d093d00d61b580151f1a006481a81d9001e0ae4039829f0542071c0638693073a02dc8638f631de20064863828b05123e3c00a8035092e044c0868ec713260cb408584fa82273f141f9410d86060064863836b002a) (q (ReplayFast.packedGroup 6 0x1dfc007836b02a2034400e89f907a6058a092c9ff08f63e043c787850f261dfc0a8812513f204c426d816385ce27da098c13f131e02cc0a8893702c611ec7c087930ef214240f986b901d2272c09884bb13ee0f044f084930faa1132092c13f131e003c1b58509016604920b1c13f131e0424087893703ee003c0599253184d04fe0078179027e26e20a7c3c907a636da09fc00f06d614240a780f8801f003c284847b01f2053c09f89ea829f11ec13782af13ad003e23d84810a72053c1c2898f13fe46144fc8019001e0b5a0a7c9eb08f604fe41489fe82770dac0a389b8820b27ec335847b18f649544fa840702d1007633f801c81e712140a7404d85b2013206fc11b0381034e33f83e105c5031e6e588a91b59030e240918480bf017c060c0c10186034c20e40c381860a54217865d0d6603041c881630a4e3c12061c0c10722030c21786b306fe037c26280c70312115c1c084b281bf0304069c4ed02360be2063c4ed10e9030e21780d30186107428e8509091a03041c8851b018e29a2069c4790186107406083910a3a442c26f835f01a6484c1818323097e49e4881854881a71cfc3dc80c3083a147426f840d08f217ac88584c10c69030e29c80c320ba0132061c0d301860d7a069c0c10722431c9008456818703041c8839b041e138c26080d300a10306061841d01be0304217810506be0dec079905d009a138c06980510a2a410a079c10509650306217829501e617a432e80c3083a04141dc80c102f645e2082cf7101bd03ce14a80c3083a142c32e80df0d7e4b443e6873b09b2106c24a885f035e40c206fc40d0186010c20e40c3a12610bc1af837b0966138c07982950186037c2878457102a1f14398912d1eba104c15c9259178503ce21780df09aa103406f80c308ae2b542098b5917de02cc0b681fd0276077c28f824f01e604fc1748bc30199037e06184570cbe03041af838b0d66106c428840d0c2a041414a8b59086a13042e780df02e5041628783050f75030e1c280c3096503061bd835e80ab0c0c85f40438c5a14e427381a5016206c402a92b30f361d0c0c68ef1008624bc4328b7f218e017e157891c808706c40c681051de2069408480430a420302021c18f0c5a069430581b100aa4acc3c9818d020a1de42498043097214540f640438a72013408485090e1a14847768ed70ad60f9438683c100963af469683fd0086017c2dd418f87a6065c0dd418d80aa4acc3c987b9031a063c3cd874303e618b430581a502121aec004827b1ea20b540db41bb80aa4acc3c987b9031a063c3cd874303e606c4316860b034a042435d81050aee09ec18181b790720e7c31a896f0b320cac4a14055836218b430581a5021202c42178391036e1e443cd87b30e8621941af81bb041614e40268f0308ae001402a420b8162065c1c841bb820a0a5413d915a836f10bc28a80b1072206c4249862d0c16069408486bb0a720b6c29d81af009a065c082829504f640c4831915a832f14840cb41b18c5a182c0d2810901621aec29c81b1031e0c2c1d887bd0f2e4acc21783910a2a2b548e1853b08ae0ee423c804d018201541e984312651063e209895b09020ad4781818f12a906c662287d500960f4c1f083eb009a085a0d2c1a503620a1c29f87930f1e1e6c3bc87b90ec61d0c25d818d092606ec0db842f10ca0d7a0dbc1b710ca2554315813b188a0f24599920d12c906de0db895a83db0ad44b741bb8c5a14e427341b18c5a14e427381bb085e0694316860b092e046c35d81ed082612a456a86170762470c22b87b503621c9c1e682ea83db046c0fd8f6f027607b429d8f030f26115c3bc86a70976124c62290c707a6157a0f6c62b0a7201341e9803b029106ee0d281f30a7e1e4c3dc818d090206ec78181ed031f254c157818e83db069424081f30a7e1e4c3bc84bb092618b430585390a12139c62287d507d646520ddc1a503e614fc3c987790976124c3dc818d0f1e1d8c316853912b6139c0dbc62b027631149068400834b18b430584970236141c28a842f056a05544b740b1822218b40bc80b0831f431c4a2418d86160ec20bbc4df0c1606920b9c61522f50596025826280eb02cc03a412b825603e20aac0b303f601841c3927f007637e20a3c26f01f105161c08c16828313c400a412b842609b202fc59900bd0496290816d035613fc0d484508233012c0bb40a7814e1062083c4df075e3e1c1c08107092e13b408880ad021e0acc48d8921125e4414311410797020a9a031cc1b0082018a07cc005052103660b98368816f013418c8312815f32040b983888103176c130406b8b320202025c0af047a47541ff83f900960014226404b809602bc11e804709b60554201868907f20e4c03580c9168a092c2dd406b9596092c928404b815e08f4023806b0806090c34483ed07fe312c025818f08fa08dc2a780b6815f001407c850907f20ffc057807d0d120fb42018253058214242f58f15008a17a406c84c109523afc6fd90bf075e0b8408d868108aa083207cc50907f20ffc057807d0d120fb420183630052011412991f101f2179c3058edc81f33b6475a8df120a21d1c794845f0ece0b84073c2930a6d02be07383f907fe03e41b191d50806011c0aa84db1b7e0014057844d019212d418640f981ce0e540ec40e78096006206ec3211e55) (ReplayFast.packedGroup 6 0xacc060409d83e607bc0604091856a10fa046c007034d015e305800705b1014e2d28014809f04040964049967e25ea01ec5890152056a01ccba30037001c467400b8d721b0435f8a88800f001c00d81570236424c005401b800e0ebc270800b80da01ca003c04b0016001c00d80810072006200dc00b000e006c0a681830a1200f400a900f00a600640018a4902763c5489b81be807b012c01cc0b904c5006e00990bf0172090c0b28017802a0c9a003c00b0a12053400380e50076055c43e811b1ede090c00b821500360ce403984ad222a159413e8049009e0fc48e583c101ca012c01e809100720db40b5829c809f055c321803b02920ce403983330c5a3dbc08e8509008a11e402b803b02ae37e429085070606013c4b1807992ba3d7c4ab4057838e066440680cf08a1013e0ab807305260c0c01d8109060e37e414d85070a420d7432c804f0e122bf42db837523be2972027c3bf056a12949238a4a80930f841f291151046158200dc157023605340058017042a00ec08e80f506fa21f400380e509ce214c1c38c3b03f6060434886930c4e0c1c0a4920d16f628d40464017802a3d141a2400b8a1200ec00b8157023609448da881d002a0d241a28019001607ec17980f8802f218c2848007009600ec00b801b002a08642a785530092000c0de802a809300ec85f80ab0702046c3ed87f5047100ae0e48e668037218c284801b07e247c400d81a9078a0fc400b88630a12053400380e500561c1c02480d3082e10547aa81d518be013c00990bf0a89013e1e08509023613940fc82ab00f2021c30840498782142401d80490a7a03e48e580788093012408e811b0d5642fc05b8f0e8057006c1e283f1002e001c01d842901f600ac024811b03320c1a024c01302a61b52015c1a90a12071c027853d01f2067c02b802a803700ec00d811b02a61ab410a811f01ee04f4792804b10c6005c202800701ca012401d811b0fb63c9424284230266015e11388210a49012611e850908a2079c1138049010e14d42d78eed0bce34a45ab8d6e8037218c284814d000e0394025803b0026468c08e80f5003621a435580a5069a01ec73980010bbe179c6bb401b802646d47b7804b10c6005c202801b044e1214066401b8096218c00b84050a12001c072801b08a212140cf853d0139006e01d8013023a03dc8d180e503ce088c2118215217e0124052804b0afe014415a8b6f2079005e431850901ca012c01d83e507c2015c2c98453089a005c009819f03320c1c234853d01f1005e1f083e50236047c9768469039d001e24c804b15f24084131814d0eb2039401d836f0a1203dc07a8017029a00ec57c857b000e0dbc00d8ed501ea03dc24c804b2042098c485860f12be04e40cc811a802f005c00d857b02ba1c1c2bd800718022c3c20f80d30e3d01b60368509091a137c305856680db012c26984df000a123428480c5014212641fb810d07d6454403684e108a604142a381d104be0f1c05f406d84ee01b4386814b01921132050c509091a0014270804b0052028406080d502d6012c24c8d1e814303142468509000a137c270804b020e0c0c1d780a1089a114c09383eb22a231048748f16824f0c0c78b822304c502862468509000a012c0504107800a1234284804b020e02861fb816b0782123426f81270142182c01e82d8824f0fdc246850909c2046c2768dbe820f03142468509000a137c26984e100960414083825f024b2bb40c8410786c600a411e85090526041c0b582b70e3a1d2c8288ed9074a3472083c405079214242298507056a1b0408386d302fe0c3a083c39b0a56482c1b041058a46114a062c48d000a138426f85091f1e114c29180c50c16046c08340c5818a000a068c57119550316062815109ba4b8427140bb837a000a03ac52100e9003e059899c8007005405d80030a0a003a05dc0bb001e03440a8859906521df2068c15109c6034408285150539041635f80bb0cf21e4c3dc800f0b32041426d8354820b0c7c31b40d18566003a05dc00f0176120418a859901a238541e1863501661edc3d9829d0dae0784143801324a611cc32f83750ff5034605d8481062a0c7c00740bb8006003c544831f000602ec09e81f11512003c2cc8313020a2d2453e8615182a11e40018313169229f482e8a830bba03443da4105800628bc15783168177000c18b800f192225ac02e8104800713840018b5909a602ec0078125024e137c18a4127801e02ec00184d316b2049409384df12d9049e093800f0176000c2698b59024a017409884df150904c600780bb0006134c5ac81250cba143c24a834709be26f40fe85230096348405991db030a1e52093c00f0176000c2698b59024a137c53f412585660d5413580e9018104161a481188007003c15984d309c2137c05d86b308660d5418a80c10646173c30a812700064a24135801d078502ee00784e10175034624a877b0f0a130c27783c9080e11ba05dc0bb09be2a3205dc4d312de0a744208a80803b147c284848d0166416c2298c89049e1a3c0d480ba801f11ec00789fb09c224dc0f581510d72134c96b89f6801f14e4007801d13fe1464285898f13f20414613401d827e263c23d8f810f261dfc0a88125080e0cd44fa80d1002624dc0a7801c81a311ec0928407066a27d44ff813f131e3e043c787850f26)))) (q (q (ReplayFast.packedGroup 6 0x12046d481a309261f52011c0190076017c00b802300ae431c0484071811601c402b803b0046005c02f8f71012305f44c6408b80e2008c00b8345217e17b2038c017218e006202bc02300b6005c4c98f7100ae017a01dc01707e6016c5088071007627cc01189971f021e3c3c284811ee2011c04580b302be283431c860b092612546d487d51411020e863800e80e3141c011899702aa005a011c02300e227cc1b9802300e227cc0b0805b07e6284424086bf02f2017c09b810b0f4101c601183f3002e00ee863803a8047017c02d8017002a00cc8ce8019218e005401989ef183a05841bb802280b7016c00b405f80e200cc02f80b11235017e271801d1286431c49a865f00e200cc060805f127e120404e815f127a0dd4041407189c63dc4271801d0182017c49f8481218e13ea02fc4e300b7424c0bb400d847a1b1c1c08f63048607140e3827d00b63cdc2c785d7106a15ec8cc800d10ce317c11c405b8d8e402c0dc82592591006e09e9181210e007413e869300363cda02ac03107960d5418a86bf0c2e485c393805b25de444c32c80b508e5007600e800f00aa006458a814500fa017c04a8061162a051403881e900fa017c84386af182e136c1578123012217ac04c818908e9026603e805f09b6140c7f2409183d2480423a845d08ee0c2c698407180fa017c60b82af00d3048c1b0838f15aa0ed202fc201000e334a02ac0c100770abc007401d801e1b2442784e1240e416c2698507003a137c49689691252249c88085d1077a248200ec4df01bd003e007801d2202028a00ec00f09a602440078a330a7228ac01d899d03b6214400e8a3101d228b201dc0911456003c51986b30876079401d894909be4b5c518403b89c2003e01d805f09ca02440348a33007610ec240800f00aa0e144ce8c7f0f221ecc3c987790e4a1bbc1b58115129219ec28c834b005f068c5bb83ad0ff612f432d802e80d30294007402fa0a21d1c16f80ed057d003e01d801900d200bc278803b00d201c4048802f001e13944a4400f812210ec24080990cf6003a038c03b00d201540178509003201c43108333015501c601d8069005e0064278803b00d201c40488949142e0c249614071807601a4017809100320eac19e805500e2267405b8091087612041bf81110152075c60789e7032a3c4c2118e88816f01a401d802f00320cf402a85090c4202ae5c98399025501a60488a33003213c401d8069015500ee01d80bf016d00ee05c8091145e028c21b8019028a00ec278894d065602ac0f5810f1302286205cc091145e02961c080a2807700640488a2f014605144a683810a1203e413a90bf074e0ea44d18a3b03861a3c0ce83650076126c5544091814a024402b40ab80be28e2052c091014a138405580b780be28ea055c4e101220e6c01784b0814b0ad40604091856a137c21b843f09ca03042d6846d0f35015602a80a3012228ca02ac0a50cbe028c055843b06e2015465340ab856a14547c087910f66029432f80a30e521fea051c0a5015602dc58a80b900bf017c05140b98032029405580b7210e1abc84a8061147610dc4d181e5031102de00c8951018602e44a7894d075e0cac05b40c38182137c7b8894d215e247205bc019066e2b544a240ab814a02ac05b80bf147a28ec00c9093134e0ebc1958113143902fe26f8a3a816f02dc05cc069014502de05580a5016e1e4437b8019067242fc4d3851710f502de959843e815702ac00c80b703f602fc85f9175017102fe0fd801922ea00ba05bc0a50156048405b80fc817300641958ec4816f029435981888157029426f86b3015610840f5909303122692055c6b3014a006484983af06562b54220899903d60622052c0a5144e017c51280ab1336424c0528a2700be2894055899b09c2251c514801d09a6288c0748a20815702dc0558946816f0294513805f09c22892055ca290156287c05292e1144d02ae0528a2700be289435c8019212a251c1d7832b08b22852052c4df14520bc400c8339014a1ebc4cd40a5944a127458a8279128d028e0178a3c80bf01a402f802f056a28ca034c02f00d2254403089a700320514514833723020dac7f7406980be00bc24086bb0032458c3c9806906561dd450e4069805e42fc4d3810b0642023202fc43f005f00bc210805f087601541f3886480bf015435a8019014a017c2228069018205140c4849c80d31ad4052805f233a111202fc01900aa42fc1958441200214fa02ac1e903ea02742228061087500be00c805f005e0154030894f217e0c0c19592c31435015601782b51461004e00981f7025e01a4941402f80be07cc00c8481056a0d443c987910f721ecc02a85e7005e02ac25985390d96028c0cd80b701ba0bc428586131eb628b2055c1f7002601f46698b8509a100be02f83510f261ee402a81f30bce42fc181802e80ab017c35a80550c5e18d430a84b709b61e1a02ac0550c69017e055805f134902de15180dc80bf07cc56c92b30a2a017c36b8fe30c2a267c26d83211239017e28a87910f661e4c3dc80190bce111c54f868506d6305c06e805e815702ac28c84811f0242bc3c887b306fe146435a866f0cee179c34280191fca289c1c08c1701bd02ae1bf851903e612bc2408f81247e020c3c985e70d0a1ee43aa40a9818628b2052c5190a1611140af844e8143) (ReplayFast.packedGroup 6 0x7140e380b7022a00d42fb8e810042025c2038017003e011403f81750822021c2f380ef018d007e1f884290406021c17f80c109da373c74d4017834e03fc0c8810f022205a449240138c16003600180010012006c00686a9002e004c00e40178006000435480050036142405f8017051e02142544017800202fc04180030d52001400d83af0a123c5482c8246801b000400682d90039004e1578191064201ba006c003001209f40008381000a006c1d78509017e026405581cd041a091c273800d007e0b24165816b07ca04d2006c1a701fe043c0218b808013000c0008009001a1aa41d383a919460714348886705fa3fd48cc400d800600044af8017001a182a004c0030002004c8c08017001204641268e6680270064000838100060ebc2848013002e003413e80ab041a007c01284e723e21c8426487d4804b0c74050401f802e0e041d780bd048e046402e80a0802708047e688cf25063d8c058827d10650026147851080070004004806121263dc41c380030032012c002806504263ee40098f20800700040048f710c1630ec34981fb070e0184059804b000a3ee407880a50426035c00180168013000400480190672182c056849680130004284801f01f2009412880c9042608541958337011e02440a08f87000a012c041860b0412091c0b580850b0a139c1f287fd0aaa037c00440258282012c0418025002e0d1412183d705de182c03589b4804b0504002804b065a0cec0128033197a44a426b40258096090c1eb80d704f5007e002804b0002020c284827d0156009419b832b0672094410a8213003e182c05180ed013a02a40ea86a100da01340b584a30d6d009600a860b004a005c15984ed092d009600a8303065a01b426d8193003e0acc0198ec7026e076433c8fdf0111007e0e0806880270164273400384f60f5a000c0070006005400980010016142401280cf01c6031407a81a70a0e03f4114862109be030c2d6817d0f261e4408986ef0e4a1de437b87b3073204ac1b58385005e062c00f4025800600ac00a80130002002c01285090132017c02582130b8e219c01b85f709be0ee426c8283011601c407c80d917620dac0578479008200c4028857f056a487c387879312ba1de4184810f0976026c5214031834e00c40d640418a4207fa015c003002a00040258213000a009410a84df158a20d426c80130016043404c8095017202d401580511f8a3d6401fc711092d00ae0d38acb168a155c0878f590a0e14840b7842700f10006001864d0006005419980250026136426f8251000a012c11e8303021a041401582d912c60002015c10d000a0dac13e838901460614283852105b201e2012c00700060094284801307e2012c2be800523e2159c4be8dbf002a0b540678e2b017205ac02840258026000c2848f8f047a012c002857d007e2e9c26c864d09be0fc41f0804901f200ac0bc81ab0852019c02680291bea347c02080d5004a027a024cba7007e15f4002833306060dac13e81e3070a36fc06780a301da02a40c281a102e200c6283810f00f100ae2ab80eb03ad008e08780c080271394001c0070046000c07b802300060c0c05d807d119e0854080812900260482011c0070006008c181800b191a017c78b402380060c0c28480bb00fa414c109811d0132138400285ef14a20ad495987910dee008c0da800f010a26a402b932280470c0c05d811d0bde0ad4119800502d62944109836b04fa008c4d481cb01b6032a011c1110a2e062c08180d507c5002e0b280228007002c0018343069249c410a821300562be40a68f6f00e6012404880e48057000c1a48213042a49c41a18509006203e40158091011e012403680df09ce31141ed83d900420b142b1403184fa0374015c60b0219009e084808c8007000c005c5090c1600aa001c5090006257c2b3400387e20f9423c8159000e138426d800304a20cc4109804b000a04f4284895f0016009c9298205023e033406480f1108a0dac13e850700ea02742e680630062015410381f30a863f140d987930f1e124c3de87cd0efe1e143958b55076229ac3fd40639ebe0ad42ad402784a2084c10a823d000a012c0758121020a0e24000c00100f6075c01380631a86177c6f040038006138426e925b037d003e0a3800e81a30344007401d85260072036c06d001d013e027800e80e70a4c03940e38526038a056c29301590206040800e82430a4c10e40198526006208bc293022d047e1498568823b050c00741159012003a089c29305e104361498240820f0a4c1cb41058aca003a00fc293003d040614981f881fb0a4c2a240fb9956003a07bc2930a6503d614984ca81db2b0400740e99f8e003a072c4ad001d037e615800e81bb1a8c00740d3989e003a067c29307a10336331800e8193445400740c5852612ca061c293096102fe882800e817349f400740b78c0e003a05ac811001d02ce830800e81633bdc00740aba06a003a054c7c9001d0296152800e81470a7c007409d8542003a04cc225001d0256113800e812309cc007408f84e2003a045c299001d01c62ee800e80bf088c007405b8d3e000202bc30b06360b1c4d4404781c20c04565403b80a6074a011c243002f006401d805f002e016c02b8071002a00cc01190bf0606011c86384ab0c1602cc0aa8507106e023c1ba845b13da)) (q (ReplayFast.packedGroup 4 0xff41f5800f041a029c3918230801f0d8c0148f77055e32c41b0810b1b0500360048001000e002c85f800500360ff4092400b801200040038053022e074404040078096002c000900f0012014c2b88007001a0024013800b80021264000800900a615c4002800b000e0384007800d034e0ff45768022801f000400480530a1200ec2d38117001e00f2003c00b000200240298509000a15c40e880f90022001c02983f709320ff414785910b6a2d2c2f7401180020024005800707ee1264023400d9e2e03dc027400b800e000424c827d0016084c000805303a215c400683eb021a01b407484e6801b09f400582130002002402981d1119e0fac051803902420e14016811e801700040048053022e0342004c00100a6002400081dd07ee432412f85711ffe48440e883ef03a6006407d801101a6020c13e82cf186e0d1426d8fb102cd002600090c90002002403b825f002a08d2004c00104be00040ee81868007006c08d4001800e000400190bf0096000c0008009001604f410088cf003a3d8c34980a48013000c000800d0e2a00340048003042a0014000801b075e142400b801d00261b1c8ba81c3038e041c08781a701e6183c2fb8b0f003e024a00bc003001209f4000800d04260854002801b075e142404c80950156004c8ba84d90386) (q (ReplayFast.packedGroup 1 0x403c0004005800e000400480530016003414781d10036020400e80e70642016c0048007075e000402981d10102007410980050b4642fc1fb850904fa) (ReplayFast.packedGroup 0 0x96000c24c800080070014003800b001242fc001400b800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32150 : (runProg 6 (evenMask 217) (s32150,get4 s32150 0) p32150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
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
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h56 h58 h82 h86 h88 h90 h100 h102 h106 h108 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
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
  have good : Claims4 f s32150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4080,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z790 79),Z5286,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1863 100),Z6494,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2956 113),(R Z7422 u58 58),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z194,Z4716,Z194,Z194⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5742 u126 126),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u56 Z2050 56),Z6639,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u63 Z3233 63),(R Z7711 u58 58),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4878,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z6051,Z1393,Z1393⟩,⟨Z2344,Z6829,Z2344,Z2344⟩,Z3462⟩,⟨⟨Z691,(R Z5050 u126 126),Z691,Z691⟩,⟨(R u86 Z1528 86),Z6260,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2597 49),(R Z7067 u58 58),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3722⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4188 u126 126),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z941,Z5448,Z941,Z941⟩,⟨(R u102 Z1951 102),Z6540,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z3051 127),Z7615,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4753,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R Z5856 u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2122,(R Z6670 u58 58),Z2122,Z2122⟩,⟨(R u127 Z3257 127),(R Z7753 u58 58),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4909,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u26 Z1410 26),Z6076,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2383 102),Z6870,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3563⟩,⟨⟨Z717,Z5097,Z717,Z717⟩,⟨Z1644,Z6310,Z1644,Z1644⟩,⟨(R u100 Z2687 100),Z7124,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4428,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z976 24),Z5593,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1967 102),(R Z6568 u58 58),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3106,Z7648,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z335 79),Z4780,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,Z5980,Z1273,Z1273⟩,⟨Z2203,Z6721,Z2203,Z2203⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7796 u58 58),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨Z586,Z4935,Z586,Z586⟩,⟨(R Z1442 u90 90),Z6118,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2478,Z6920,Z2478,Z2478⟩,Z3618⟩,⟨⟨(R u15 Z741 15),Z5166,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z6406,Z1712,Z1712⟩,⟨Z2750,(R Z7157 u58 58),Z2750,Z2750⟩,Z3866⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4536,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u82 Z1012 82),Z5659,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2001,Z6604,Z2001,Z2001⟩,⟨(R u63 Z3140 63),Z7683,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z394,Z4834,Z394,Z394⟩,⟨Z1341,Z6015,Z1341,Z1341⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6773,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3372,Z7838,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z621 15),Z4998,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1494,Z6158,Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R Z7008 u58 58),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3670⟩,⟨⟨Z758,Z5236,Z758,Z758⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6454,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u56 Z2860 56),Z7343,(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4108,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z794 79),(R Z5302 u126 126),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1885,Z6522,Z1885,Z1885⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z7467 u58 58),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z4734,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5748,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u102 Z2060 102),Z6644,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3241 63),(R Z7717 u58 58),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z459,Z4889,Z459,Z459⟩,⟨(R u26 Z1397 26),Z6056,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u42 Z2349 42),Z6835,(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3498⟩,⟨⟨Z695,Z5058,Z695,Z695⟩,⟨(R (R Z1549 u90 90) u126 126),Z6278,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2622 113),Z7098,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4212,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z951,(R Z5453 u126 126),Z951,Z951⟩,⟨(R u102 Z1955 102),Z6547,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z3062 127),(R Z7629 u58 58),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4760,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u56 (R u24 Z1189 24) 56),(R Z5865 u126 126),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨(R Z2131 u106 106),Z6695,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3261 127),Z7764,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4916,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1414,Z6090,Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6878,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3574⟩,⟨⟨Z721,Z5116,Z721,Z721⟩,⟨(R Z1654 u88 88),Z6322,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),Z7130,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4456,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z987 24),Z5606,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1971 102),Z6576,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u108 Z3111 108),Z7664,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4801,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5987,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 Z2217 108),Z6733,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3300 127),(R Z7814 u58 58),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4955,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1446 u90 90),Z6127,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨Z2504,Z6971,Z2504,Z2504⟩,Z3633⟩,⟨⟨(R u79 Z745 79),Z5183,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,Z6411,Z1765,Z1765⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7167,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3875⟩⟩,⟨⟨⟨Z175,Z4628,Z175,Z175⟩,⟨(R Z1045 u22 22),Z5694,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2016,Z6618,Z2016,Z2016⟩,⟨(R u127 Z3165 127),(R Z7687 u58 58),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4843,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1363,Z6020,Z1363,Z1363⟩,⟨Z2295,Z6781,Z2295,Z2295⟩,⟨Z3380,Z7849,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z646 79),Z5007,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,Z6163,Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z7020,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3688⟩,⟨⟨(R u15 Z762 15),(R Z5246 u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1851 100),Z6459,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u56 (R u24 Z2875 24) 56),(R Z7361 u58 58),(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5309 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),Z6528,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),(R Z7488 u58 58),(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4740,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5824,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u102 Z2071 102),(R Z6651 u58 58),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z3249 127),(R Z7729 u58 58),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z4894,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1402,Z6063,Z1402,Z1402⟩,⟨(R u42 Z2355 42),Z6845,(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3517⟩,⟨⟨Z703,Z5067,Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6286,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z7111,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4320,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,Z5462,Z961,Z961⟩,⟨(R u102 Z1959 102),Z6558,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z3093 u58 58),Z7633,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4766,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u56 (R u24 Z1200 24) 56),Z5954,(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R u42 Z2141 42),Z6704,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3265 63),(R Z7768 u58 58),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4922,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1428,Z6095,Z1428,Z1428⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6882 u58 58),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3589⟩,⟨⟨(R u15 Z727 15),Z5133,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6340,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),Z7143,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4484,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z998 82),Z5643,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z1975 102),Z6590,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3115,Z7670,Z3115,Z3115⟩⟩,⟨⟨(R u24 Z356 24),Z4808,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1287 u81 81),Z5995,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2241,Z6741,Z2241,Z2241⟩,⟨Z3320,(R Z7822 u58 58),Z3320,Z3320⟩⟩,⟨⟨Z602,(R Z4965 u126 126),Z602,Z602⟩,⟨Z1469,Z6132,Z1469,Z1469⟩,⟨(R u113 Z2526 113),(R Z6981 u58 58),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3644⟩,⟨⟨(R u79 Z749 79),(R Z5192 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),Z6439,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z7171 u58 58),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,Z3880⟩⟩,⟨⟨⟨Z181,(R Z4648 u126 126),Z181,Z181⟩,⟨(R u86 Z1052 86),Z5726,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2025,Z6623,Z2025,Z2025⟩,⟨Z3197,Z7695,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z414 1),(R Z4848 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,(R Z6027 u58 58),Z1371,Z1371⟩,⟨Z2318,Z6818,Z2318,Z2318⟩,Z3437⟩,⟨⟨(R u79 Z657 79),Z5030,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,Z6234,Z1504,Z1504⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7033 u58 58),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3697⟩,⟨⟨(R u15 Z766 15),Z5256,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6472,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u49 Z2932 49),Z7380,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4168,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5439,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1901 102),Z6535,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z3037 63),Z7584,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z247,Z4747,Z247,Z247⟩,⟨Z1168,Z5833,Z1168,Z1168⟩,⟨(R u42 Z2090 42),Z6664,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z3253 127),(R Z7740 u58 58),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4903 u126 126),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u26 Z1406 26),Z6068,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2364,Z6865,Z2364,Z2364⟩,Z3546⟩,⟨⟨Z710,Z5089,Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6298,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u56 Z2665 56),Z7116,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4356,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z967 u81 81),Z5504,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1963 102),Z6563,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z3097 u44 44) u58 58),Z7640,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z309 15),Z4772,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1235,Z5966,Z1235,Z1235⟩,⟨(R (R (R u42 Z2157 42) u44 44) u58 58),(R Z6712 u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7781 u58 58),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4929,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1438,Z6106,Z1438,Z1438⟩,⟨Z2454,Z6897,Z2454,Z2454⟩,Z3596⟩,⟨⟨(R u15 Z733 15),Z5143,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6347 u58 58),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),Z7152,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3860⟩⟩,⟨⟨⟨Z139,Z4508,Z139,Z139⟩,⟨Z1005,(R Z5652 u126 126),Z1005,Z1005⟩,⟨Z1980,(R Z6597 u58 58),Z1980,Z1980⟩,⟨Z3124,Z7675,Z3124,Z3124⟩⟩,⟨⟨(R u24 Z369 24),Z4826,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1300 26),Z6002,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6747 u58 58),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3352,Z7830,Z3352,Z3352⟩⟩,⟨⟨(R u108 Z610 108),Z4989,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1478,Z6144,Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z6989,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3661⟩,⟨⟨(R u79 Z753 79),Z5218,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1799 100),Z6444,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2849 127),Z7335,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4692 u126 126),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1063,(R Z5731 u126 126),Z1063,Z1063⟩,⟨Z2030,(R Z6627 u58 58),Z2030,Z2030⟩,⟨Z3201,(R Z7704 u58 58),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z440 65),Z4855,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z6038,Z1388,Z1388⟩,⟨Z2330,Z6823,Z2330,Z2330⟩,Z3454⟩,⟨⟨Z671,Z5042,Z671,Z671⟩,⟨(R u26 Z1512 26),Z6250,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2575 113),Z7056,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3710⟩,⟨⟨(R u79 Z786 79),Z5263,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6486,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2947 113),(R Z7387 u58 58),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4092,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z791 79),Z5288,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6499,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2958 113),Z7431,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4720 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1110 86),Z5743,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6640,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3235 63),Z7714,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4879,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z6052,Z1394,Z1394⟩,⟨Z2345,Z6831,Z2345,Z2345⟩,Z3463⟩,⟨⟨Z692,Z5052,Z692,Z692⟩,⟨Z1529,Z6262,Z1529,Z1529⟩,⟨(R u49 Z2598 49),Z7075,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3724⟩⟩,⟨⟨⟨Z35,Z4196,Z35,Z35⟩,⟨Z948,Z5449,Z948,Z948⟩,⟨(R u102 Z1952 102),Z6543,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z3056 127),Z7616,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4755,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),Z5858,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2125,(R Z6672 u58 58),Z2125,Z2125⟩,⟨(R u127 Z3258 127),Z7756,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z512,Z4910,Z512,Z512⟩,⟨Z1411,Z6080,Z1411,Z1411⟩,⟨(R u102 Z2389 102),Z6871,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3564⟩,⟨⟨Z718,Z5098,Z718,Z718⟩,⟨Z1645,Z6312,Z1645,Z1645⟩,⟨(R u100 Z2689 100),Z7125,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4440,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z977 24),Z5602,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1968 102),Z6570,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u108 Z3107 108),Z7650,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4782,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,Z5982,Z1274,Z1274⟩,⟨(R Z2210 u44 44),Z6727,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3274 63),Z7800,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4936 u126 126),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1443 u90 90),Z6122,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2479 u44 44),Z6921,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3619⟩,⟨⟨(R u79 Z742 79),Z5168,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6407,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2753,Z7160,Z2753,Z2753⟩,Z3868⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4540,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1021 u88 88),Z5661,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2002,Z6607,Z2002,Z2002⟩,⟨(R u127 Z3162 127),(R Z7684 u58 58),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4836,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1343,Z6016,Z1343,Z1343⟩,⟨(R u108 Z2287 108),Z6776,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3373,(R Z7839 u58 58),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z622 15),(R Z5001 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,Z6159,Z1495,Z1495⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7015 u58 58),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3680⟩,⟨⟨(R u15 Z759 15),Z5241,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1847 100),Z6455,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u56 (R u24 Z2866 24) 56),Z7344,(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4116,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z810,Z5303,Z810,Z810⟩,⟨Z1886,Z6524,Z1886,Z1886⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),Z7472,(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z4736,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z5749 u126 126),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u100 Z2061 100),Z6646,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z3242 63),Z7720,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4890,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1398 26),Z6058,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2351,Z6836,Z2351,Z2351⟩,Z3500⟩,⟨⟨Z696,Z5060,Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6280,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),Z7105,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4240,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z952,Z5458,Z952,Z952⟩,⟨(R u102 Z1956 102),Z6548,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z3063 127),Z7630,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4762,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1190 24),(R Z5871 u126 126),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2133 u106 106),Z6696,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3262 127),(R Z7765 u58 58),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4917,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1425,Z6091,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6879,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3575⟩,⟨⟨Z722,Z5122,Z722,Z722⟩,⟨Z1655,Z6328,Z1655,Z1655⟩,⟨(R u49 Z2707 49),Z7134,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4464,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z988 24),(R Z5607 u126 126),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1972 102),Z6580,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z3112,(R Z7666 u58 58),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z346 79),Z4802,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5990,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u108 Z2218 108),Z6735,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3316 u120 120) u126 126),(R Z7817 u58 58),(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨(R Z591 u44 44),Z4960,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1447,Z6128,Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z6975,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3639⟩,⟨⟨(R u79 Z746 79),(R Z5186 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1786 u36 36),Z6423,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7168,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3876⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4632,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1046 u22 22),Z5700,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2019,Z6619,Z2019,Z2019⟩,⟨(R u127 Z3166 127),Z7690,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4844,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1364,Z6022,Z1364,Z1364⟩,⟨Z2300,(R Z6792 u58 58),Z2300,Z2300⟩,⟨Z3432,(R Z7850 u58 58),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z647 79),Z5008,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1500,Z6164,Z1500,Z1500⟩,⟨(R u49 Z2547 49),(R Z7021 u58 58),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3690⟩,⟨⟨(R u15 Z763 15),Z5247,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6460,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u56 (R u24 Z2878 24) 56),Z7363,(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4144,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z5312 u126 126),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R Z1896 u38 38),(R Z6530 u58 58),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3018,Z7571,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),Z4743,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,Z5826,Z1129,Z1129⟩,⟨Z2083,(R Z6652 u58 58),Z2083,Z2083⟩,⟨(R u127 Z3250 127),Z7730,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z486,(R Z4897 u126 126),Z486,Z486⟩,⟨Z1403,Z6064,Z1403,Z1403⟩,⟨Z2358,(R Z6847 u58 58),Z2358,Z2358⟩,Z3519⟩,⟨⟨Z704,Z5069,Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6288,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z7112,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u81 81),(R Z5463 u126 126),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1960 102),Z6559,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z3094 u44 44) u58 58),Z7636,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4767 u126 126),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u56 (R u24 Z1201 24) 56),Z5955,(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨(R u42 Z2143 42),(R Z6707 u58 58),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 (R u56 Z3266 56) 63),(R Z7775 u58 58),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4924,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1429,Z6096,Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6883 u58 58),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3591⟩,⟨⟨(R u15 Z728 15),Z5134,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6342,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R Z7144 u58 58),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4492,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z999 82),(R Z5646 u126 126),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z1976 102),Z6592,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u108 Z3116 108),Z7671,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u24 Z359 24),Z4809,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1289 26),Z5996,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6744,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3325,Z7827,Z3325,Z3325⟩⟩,⟨⟨(R u108 Z604 108),Z4979,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1470,Z6135,Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z6982,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3645⟩,⟨⟨(R u79 Z750 79),Z5209,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1796 100),Z6440,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2826 63),(R Z7172 u58 58),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4676,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u86 Z1053 86),Z5727,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2027,Z6624,Z2027,Z2027⟩,⟨(R Z3198 u58 58),(R Z7696 u58 58),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u1 Z426 1),Z4851,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,(R Z6028 u58 58),Z1375,Z1375⟩,⟨Z2326,Z6819,Z2326,Z2326⟩,Z3439⟩,⟨⟨(R u79 Z658 79),Z5031,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1506 26),Z6242,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2572 113),Z7034,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3699⟩,⟨⟨(R u15 Z767 15),(R Z5257 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1856 100),Z6480,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2940 113),Z7381,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4172,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z5441,Z917,Z917⟩,⟨(R u102 Z1905 102),Z6536,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3045 127),(R Z7587 u58 58),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4749,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1171,(R Z5834 u126 126),Z1171,Z1171⟩,⟨Z2096,Z6667,Z2096,Z2096⟩,⟨(R u127 Z3254 127),(R Z7747 u58 58),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4904,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u26 Z1407 26),Z6071,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u42 Z2367 42),Z6866,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3547⟩,⟨⟨Z714,Z5090,Z714,Z714⟩,⟨Z1606,Z6302,Z1606,Z1606⟩,⟨(R Z2671 u36 36),(R Z7117 u58 58),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3764⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4364,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z969 u81 81),(R Z5505 u126 126),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1964 102),Z6564,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z3099,(R Z7642 u58 58),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z328 79),Z4773,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1236 26),Z5968,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),Z6713,(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨(R u63 Z3270 63),(R Z7786 u58 58),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4931,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1439,Z6108,Z1439,Z1439⟩,⟨(R Z2475 u44 44),Z6898,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3613⟩,⟨⟨(R u15 Z734 15),Z5144,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6348 u58 58),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),Z7154,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3861⟩⟩,⟨⟨⟨Z141,(R Z4512 u126 126),Z141,Z141⟩,⟨Z1006,Z5655,Z1006,Z1006⟩,⟨Z1983,(R Z6599 u58 58),Z1983,Z1983⟩,⟨(R u63 Z3125 63),Z7676,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u24 Z372 24),Z4827,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u58 58),Z6003,(R (R u26 (R Z1310 u18 18) 26) u58 58),(R (R u26 (R Z1310 u18 18) 26) u58 58)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6766,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3353,(R Z7831 u58 58),Z3353,Z3353⟩⟩,⟨⟨(R u108 Z611 108),(R Z4990 u126 126),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1479,Z6147,Z1479,Z1479⟩,⟨(R u113 Z2532 113),Z6990,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3663⟩,⟨⟨(R u79 Z754 79),Z5220,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1800 100),(R Z6448 u58 58),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2850 127),Z7340,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4696,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1075 u81 81),Z5738,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u56 Z2038 56),(R Z6628 u58 58),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z3202 u58 58),Z7705,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u65 Z441 65),Z4857,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z6040,Z1389,Z1389⟩,⟨Z2338,Z6826,Z2338,Z2338⟩,Z3456⟩,⟨⟨Z688,Z5043,Z688,Z688⟩,⟨(R u26 Z1513 26),Z6252,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7061,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3716⟩,⟨⟨(R u79 Z787 79),Z5264,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1860 100),Z6488,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2952 113),Z7395,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4100,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z792 79),Z5290,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1867 100),Z6507,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2961,Z7437,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z201 1),(R Z4732 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1111 86),Z5745,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6642,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u63 Z3237 63),Z7715,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4881,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1395 26),Z6054,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2347,Z6832,Z2347,Z2347⟩,Z3465⟩,⟨⟨Z693,(R Z5053 u126 126),Z693,Z693⟩,⟨(R u86 Z1534 86),Z6268,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2610 49),Z7080,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4204,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z949,Z5450,Z949,Z949⟩,⟨(R u102 Z1953 102),Z6544,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z3057 127),(R Z7617 u58 58),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4756,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1180 u88 88),(R Z5859 u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2128,Z6691,Z2128,Z2128⟩,⟨(R u127 Z3259 127),(R Z7758 u58 58),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4913,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1412,Z6087,Z1412,Z1412⟩,⟨(R (R Z2397 u106 106) u126 126),Z6872,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,Z3566⟩,⟨⟨Z719,Z5100,Z719,Z719⟩,⟨Z1651,Z6314,Z1651,Z1651⟩,⟨(R u100 Z2693 100),Z7126,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4448,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z978,Z5603,Z978,Z978⟩,⟨(R u102 Z1969 102),Z6574,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3108,(R Z7651 u58 58),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z341 79),(R Z4783 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1277,Z5984,Z1277,Z1277⟩,⟨(R Z2212 u44 44),(R Z6730 u58 58),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3296 127),(R Z7802 u58 58),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4953,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1444 u90 90),Z6124,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u108 Z2491 108),(R Z6931 u58 58),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3620⟩,⟨⟨(R u79 Z743 79),Z5178,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6408,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u56 Z2764 56),Z7161,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3873⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4548,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1023,(R Z5662 u126 126),Z1023,Z1023⟩,⟨Z2004,Z6608,Z2004,Z2004⟩,⟨(R u127 Z3163 127),Z7685,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z401,(R Z4837 u126 126),Z401,Z401⟩,⟨Z1357,Z6018,Z1357,Z1357⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6777,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3375,(R Z7841 u58 58),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z634 15),Z5004,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,Z6160,Z1496,Z1496⟩,⟨Z2541,Z7018,Z2541,Z2541⟩,Z3684⟩,⟨⟨(R u15 Z760 15),Z5243,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6456,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u56 Z2871 56),(R Z7352 u58 58),(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4120 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5306 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),Z6526,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7473 u58 58),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z232 65),Z4738,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5752 u126 126),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6647,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u63 Z3247 63),(R Z7722 u58 58),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4892,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1400,Z6059,Z1400,Z1400⟩,⟨Z2352,Z6837,Z2352,Z2352⟩,Z3501⟩,⟨⟨Z697,Z5061,Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6282,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R Z7106 u58 58),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4248,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z953,Z5459,Z953,Z953⟩,⟨(R u102 Z1957 102),Z6555,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3071,(R Z7631 u58 58),Z3071,Z3071⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4763,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u56 (R u24 Z1191 24) 56),Z5911,(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R Z2134 u106 106),(R Z6700 u58 58),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3263 127),Z7766,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4919,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1426,Z6092,Z1426,Z1426⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6880 u58 58),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3578⟩,⟨⟨Z723,Z5123,Z723,Z723⟩,⟨(R Z1656 u88 88),Z6336,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2719 49),Z7135,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4468 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z989 24),Z5628,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u102 Z1973 102),Z6587,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u108 Z3113 108),Z7667,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z349,Z4805,Z349,Z349⟩,⟨(R (R Z1285 u81 81) u90 90),Z5991,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u108 Z2219 108),Z6736,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3317,Z7820,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z595 108),Z4962,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1452,Z6130,Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z6979,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3641⟩,⟨⟨(R u79 Z747 79),Z5188,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),Z6435,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2806,(R Z7169 u58 58),Z2806,Z2806⟩,Z3878⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4636,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1048 u22 22),(R Z5704 u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2022,Z6620,Z2022,Z2022⟩,⟨(R Z3175 u126 126),Z7693,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R Z405 u88 88),Z4845,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1366,Z6024,Z1366,Z1366⟩,⟨Z2312,Z6806,Z2312,Z2312⟩,⟨Z3433,(R Z7851 u58 58),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z648 79),Z5010,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1501 26),(R Z6166 u58 58),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2568 113),(R Z7026 u58 58),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3691⟩,⟨⟨(R u15 Z764 15),Z5252,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6467,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u56 Z2880 56),Z7368,(R u56 Z2880 56),(R u56 Z2880 56)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4148,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 (R u82 Z903 82) 86),Z5431,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z1899 102),(R Z6532 u58 58),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3024 63),Z7574,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4745,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1130 24),Z5828,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 Z2084 42),Z6659,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3251 127),(R Z7731 u58 58),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z496,Z4899,Z496,Z496⟩,⟨Z1404,Z6066,Z1404,Z1404⟩,⟨(R u42 Z2360 42),(R Z6855 u58 58),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3524⟩,⟨⟨Z708,Z5071,Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6290 u58 58),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z7114,Z2645,Z2645⟩,Z3761⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4340,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z965 u81 81),Z5499,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1961 102),Z6560,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7637,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z300,Z4769,Z300,Z300⟩,⟨(R u56 (R u24 Z1202 24) 56),Z5956,(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R u42 Z2145 42),(R Z6708 u58 58),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3267 63),Z7779,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4925,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1430,(R Z6099 u58 58),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6889,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3593⟩,⟨⟨(R u15 Z730 15),Z5136,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6344,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),Z7150,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4496,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1000 82),Z5648,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1977,Z6594,Z1977,Z1977⟩,⟨(R u108 Z3117 108),(R Z7672 u58 58),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u24 Z365 24),Z4811,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1291 26),Z5998,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2274 108),Z6745,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3326,Z7828,Z3326,Z3326⟩⟩,⟨⟨(R u108 Z606 108),Z4980,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1471,Z6136,Z1471,Z1471⟩,⟨(R u113 Z2528 113),Z6985,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3649⟩,⟨⟨(R u79 Z751 79),Z5210,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1797 100),Z6442,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2846 127),(R Z7331 u58 58),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4680,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u86 Z1057 86),Z5728,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2028,(R Z6625 u58 58),Z2028,Z2028⟩,⟨(R Z3199 u58 58),Z7698,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z4853,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,Z6031,Z1376,Z1376⟩,⟨Z2327,Z6821,Z2327,Z2327⟩,Z3451⟩,⟨⟨(R u79 Z659 79),Z5032,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1507 26),Z6246,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2573 113),(R Z7035 u58 58),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3707⟩,⟨⟨(R u15 Z768 15),Z5260,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1857 100),Z6482,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2943 113),(R Z7382 u58 58),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4048 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4176,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R Z5442 u126 126),Z934,Z934⟩,⟨(R u102 Z1906 102),Z6538,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3049 127),(R Z7596 u58 58),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4750 u126 126),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1174,Z5853,Z1174,Z1174⟩,⟨Z2109,Z6668,Z2109,Z2109⟩,⟨(R u127 Z3255 127),Z7751,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4906,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1408 26),Z6074,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u102 Z2376 102),Z6867,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3550⟩,⟨⟨Z715,Z5091,Z715,Z715⟩,⟨(R u24 Z1617 24),Z6304,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u100 Z2681 100),Z7118,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4368 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,(R Z5508 u126 126),Z970,Z970⟩,⟨(R u102 Z1965 102),(R Z6566 u58 58),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u108 Z3100 108),Z7645,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z331 79),Z4776,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1238 26),Z5970,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),Z6719,(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨(R u63 Z3271 63),(R Z7793 u58 58),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z565,Z4932,Z565,Z565⟩,⟨Z1440,Z6110,Z1440,Z1440⟩,⟨(R Z2476 u44 44),Z6899,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3615⟩,⟨⟨(R u15 Z735 15),Z5146,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6402,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z7155,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3863⟩⟩,⟨⟨⟨Z158,Z4524,Z158,Z158⟩,⟨(R u82 Z1010 82),Z5657,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1989,(R Z6600 u58 58),Z1989,Z1989⟩,⟨(R u63 Z3127 63),(R Z7677 u58 58),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z383,Z4830,Z383,Z383⟩,⟨(R (R u26 Z1311 26) u58 58),Z6004,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R u108 Z2278 108),Z6767,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3357,(R Z7832 u58 58),Z3357,Z3357⟩⟩,⟨⟨Z612,Z4991,Z612,Z612⟩,⟨Z1482,Z6155,Z1482,Z1482⟩,⟨(R u113 Z2534 113),(R Z6991 u58 58),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3665⟩,⟨⟨(R u79 Z755 79),(R Z5221 u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,Z6450,Z1817,Z1817⟩,⟨(R u127 Z2852 127),Z7341,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3976⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4704,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5739,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2039,Z6631,Z2039,Z2039⟩,⟨(R Z3203 u58 58),Z7706,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4858 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z6044,Z1390,Z1390⟩,⟨Z2342,Z6827,Z2342,Z2342⟩,Z3458⟩,⟨⟨Z689,(R Z5046 u126 126),Z689,Z689⟩,⟨Z1516,Z6254,Z1516,Z1516⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7065,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3718⟩,⟨⟨(R u79 Z788 79),Z5266,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6490 u58 58),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u113 Z2953 113),(R Z7396 u58 58),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4104,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z793 79),Z5299,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z6508,Z1871,Z1871⟩,⟨(R (R Z3012 u106 106) u126 126),Z7440,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z213 1),Z4733,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1112 86),(R Z5746 u126 126),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u102 Z2058 102),Z6643,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z3239 63),Z7716,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z455,(R Z4882 u126 126),Z455,Z455⟩,⟨(R u26 Z1396 26),Z6055,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2348,Z6833,Z2348,Z2348⟩,Z3467⟩,⟨⟨Z694,(R Z5056 u126 126),Z694,Z694⟩,⟨(R u86 Z1540 86),Z6272,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2621 113),(R Z7081 u58 58),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4208,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z950,Z5452,Z950,Z950⟩,⟨(R u102 Z1954 102),Z6546,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z3061 127),(R Z7622 u58 58),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4757,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u24 Z1187 24),Z5864,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2130 u106 106),Z6692,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3260 127),Z7763,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4915,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,Z6088,Z1413,Z1413⟩,⟨Z2401,(R Z6873 u58 58),Z2401,Z2401⟩,Z3572⟩,⟨⟨Z720,(R Z5101 u126 126),Z720,Z720⟩,⟨(R Z1653 u88 88),Z6320,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2695 u120 120),(R Z7127 u58 58),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,Z5604,Z980,Z980⟩,⟨(R u102 Z1970 102),Z6575,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u108 Z3109 108),(R Z7659 u58 58),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4800,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,Z5986,Z1280,Z1280⟩,⟨(R Z2214 u44 44),Z6732,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3297 127),(R Z7807 u58 58),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4954,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1445,Z6126,Z1445,Z1445⟩,⟨(R u108 Z2492 108),(R Z6970 u58 58),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3632⟩,⟨⟨(R u79 Z744 79),Z5179,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6410,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7162 u58 58),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3874⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4552 u126 126),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1044 u22 22),Z5682,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2007,Z6616,Z2007,Z2007⟩,⟨(R u127 Z3164 127),(R Z7686 u58 58),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4838,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1362,Z6019,Z1362,Z1362⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6778 u58 58),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3378,(R Z7842 u58 58),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z645 79),Z5006,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1497,Z6162,Z1497,Z1497⟩,⟨(R u49 Z2542 49),Z7019,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3686⟩,⟨⟨(R u15 Z761 15),Z5245,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1850 100),Z6458,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z7359,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4124,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5308,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),Z6527,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z7485 u58 58),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4739,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1122 86),Z5823,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6648,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u127 Z3248 127),Z7727,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R Z4893 u126 126),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1401,Z6062,Z1401,Z1401⟩,⟨(R u42 Z2354 42),(R Z6838 u58 58),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3505⟩,⟨⟨Z702,Z5062,Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6284,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z7107,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4252 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,Z5460,Z960,Z960⟩,⟨(R u102 Z1958 102),Z6556,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z7632 u58 58),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u86 Z290 86),Z4764,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u56 (R u24 Z1192 24) 56),Z5942,(R u56 (R u24 Z1192 24) 56),(R u56 (R u24 Z1192 24) 56)⟩,⟨Z2135,Z6702,Z2135,Z2135⟩,⟨Z3264,(R Z7767 u58 58),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z544 79),(R Z4920 u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1427,Z6094,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6881,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3579⟩,⟨⟨(R u15 Z726 15),Z5127,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),Z6338,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2727 113),(R Z7136 u58 58),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4472,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,Z5639,Z990,Z990⟩,⟨(R u102 Z1974 102),Z6588,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u108 Z3114 108),Z7669,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z353,Z4807,Z353,Z353⟩,⟨(R (R Z1286 u81 81) u90 90),Z5992,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u108 Z2223 108),Z6737,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3318,Z7821,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z601 108),Z4964,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1468,Z6131,Z1468,Z1468⟩,⟨(R u113 Z2525 113),Z6980,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3642⟩,⟨⟨(R u79 Z748 79),(R Z5189 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),Z6438,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z7170,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4644,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u86 Z1051 86),(R Z5707 u126 126),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2024,Z6622,Z2024,Z2024⟩,⟨Z3186,Z7694,Z3186,Z3186⟩⟩,⟨⟨Z406,Z4847,Z406,Z406⟩,⟨Z1369,(R Z6026 u58 58),Z1369,Z1369⟩,⟨Z2317,(R Z6817 u58 58),Z2317,Z2317⟩,⟨Z3434,(R Z7852 u58 58),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z656 79),(R Z5011 u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,(R Z6168 u58 58),Z1503,Z1503⟩,⟨(R u113 Z2569 113),Z7031,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3696⟩,⟨⟨(R u15 Z765 15),Z5254,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1854 100),Z6468,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2912,(R Z7376 u58 58),Z2912,Z2912⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 (R u82 Z909 82) 86),Z5432,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u102 Z1900 102),Z6534,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z3025 63),(R Z7577 u58 58),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z244,Z4746,Z244,Z244⟩,⟨Z1167,(R Z5831 u126 126),Z1167,Z1167⟩,⟨(R u42 Z2089 42),Z6660,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3252 127),(R Z7732 u58 58),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4900 u126 126),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u26 Z1405 26),Z6067,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u42 Z2361 42),(R Z6862 u58 58),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3525⟩,⟨⟨Z709,(R Z5072 u126 126),Z709,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6292 u58 58),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z7115,Z2647,Z2647⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u81 81),(R Z5502 u126 126),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1962 102),Z6562,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z3096 u44 44),Z7639,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),Z4771,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z5960,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u42 Z2154 42),(R Z6711 u58 58),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3268 63),Z7780,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4926,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1437,(R Z6100 u58 58),Z1437,Z1437⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6894,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3595⟩,⟨⟨(R u15 Z731 15),(R Z5137 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6346 u58 58),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R Z7151 u58 58),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4500,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,(R Z5649 u126 126),Z1004,Z1004⟩,⟨Z1978,Z6596,Z1978,Z1978⟩,⟨Z3119,Z7674,Z3119,Z3119⟩⟩,⟨⟨Z366,(R Z4812 u126 126),Z366,Z366⟩,⟨(R u26 Z1294 26),Z6000,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u108 Z2275 108),Z6746,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3351,(R Z7829 u58 58),Z3351,Z3351⟩⟩,⟨⟨(R u108 Z607 108),Z4987,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1473,Z6143,Z1473,Z1473⟩,⟨(R u113 Z2530 113),Z6988,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3651⟩,⟨⟨(R u79 Z752 79),Z5211,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1798 100),Z6443,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2847 127),Z7333,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3883⟩⟩,⟨⟨⟨Z184,Z4688,Z184,Z184⟩,⟨(R u86 Z1058 86),Z5730,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2029,(R Z6626 u58 58),Z2029,Z2029⟩,⟨(R Z3200 u58 58),Z7702,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4854,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,Z6032,Z1382,Z1382⟩,⟨Z2329,Z6822,Z2329,Z2329⟩,Z3452⟩,⟨⟨(R u79 Z660 79),(R Z5035 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,Z6248,Z1510,Z1510⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7036 u58 58),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3708⟩,⟨⟨(R u79 Z785 79),Z5262,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6484,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2946 113),Z7385,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,Z5443,Z940,Z940⟩,⟨Z1923,Z6539,Z1923,Z1923⟩,⟨(R u127 Z3050 127),(R Z7611 u58 58),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4751,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),Z5855,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,(R Z6669 u58 58),Z2121,Z2121⟩,⟨(R u127 Z3256 127),Z7752,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4908,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1409 26),Z6075,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2378,(R Z6868 u58 58),Z2378,Z2378⟩,Z3553⟩,⟨⟨Z716,Z5096,Z716,Z716⟩,⟨Z1629,Z6306,Z1629,Z1629⟩,⟨(R u100 Z2683 100),Z7121,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3769⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4424,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z975 24),Z5587,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1966 102),(R Z6567 u58 58),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u108 Z3105 108),Z7646,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z334 79),Z4778,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1261,Z5978,Z1261,Z1261⟩,⟨Z2189,Z6720,Z2189,Z2189⟩,⟨(R u63 (R u56 Z3272 56) 63),Z7794,(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨Z579,Z4933,Z579,Z579⟩,⟨(R Z1441 u90 90),Z6112,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R Z2477 u44 44),(R Z6900 u58 58),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3616⟩,⟨⟨(R u15 Z737 15),(R Z5147 u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6404,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z7156,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3864⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4532,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u82 Z1011 82),Z5658,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1990,Z6603,Z1990,Z1990⟩,⟨(R u63 Z3128 63),Z7682,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z392,Z4832,Z392,Z392⟩,⟨(R (R u26 (R Z1313 u18 18) 26) u58 58),Z6008,(R (R u26 (R Z1313 u18 18) 26) u58 58),(R (R u26 (R Z1313 u18 18) 26) u58 58)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6769,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3359,Z7837,Z3359,Z3359⟩⟩,⟨⟨Z618,Z4996,Z618,Z618⟩,⟨Z1490,Z6156,Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R Z7000 u58 58),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3668⟩,⟨⟨(R u79 Z757 79),Z5235,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1845 100),Z6452,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2855 u120 120),(R Z7342 u58 58),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3980⟩⟩,⟨⟨⟨Z188,(R Z4708 u126 126),Z188,Z188⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5741,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u56 Z2040 56),Z6632,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u63 Z3232 63),Z7709,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4877,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z6050,Z1392,Z1392⟩,⟨Z2343,(R Z6828 u58 58),Z2343,Z2343⟩,Z3460⟩,⟨⟨Z690,Z5047,Z690,Z690⟩,⟨(R u26 Z1519 26),Z6256,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2594,Z7066,Z2594,Z2594⟩,Z3719⟩,⟨⟨(R u79 Z789 79),(R Z5267 u126 126),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6492 u58 58),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u113 Z2955 113),(R Z7397 u58 58),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32150 ok32150)
