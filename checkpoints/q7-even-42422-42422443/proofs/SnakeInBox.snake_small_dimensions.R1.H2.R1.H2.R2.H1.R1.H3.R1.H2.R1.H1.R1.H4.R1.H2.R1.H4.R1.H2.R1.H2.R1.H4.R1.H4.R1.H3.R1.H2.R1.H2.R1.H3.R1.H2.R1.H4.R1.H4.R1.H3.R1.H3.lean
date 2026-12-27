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
private def s21787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265069178910537269288) (lf 57349) (lf 57349)) (node (lf 4362346513) (lf 1044942872669577284) (lf 4362346513) (lf 4362346513)) (node (lf 15906513037) (lf 1044928579018031146) (lf 15906513037) (lf 15906513037)) (lf 3375385)) (node (node (lf 1138699) (lf 630578720997998600) (lf 1138699) (lf 1138699)) (node (lf 15772115115) (lf 6936642379230459625480) (lf 15772115115) (lf 15772115115)) (node (lf 1843415) (lf 8707746006181656166450) (lf 1843415) (lf 1843415)) (lf 3375457)) (node (node (lf 5570256915) (lf 122605479002132) (lf 5570256915) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 801717702841729036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876165) (lf 1008926176385433690)) (node (node (lf 10537361555) (lf 122608163455024) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151776) (lf 7231952420594004721684) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 7986667575) (lf 7084306412609045069848))) (node (node (node (lf 872488965) (lf 105564793733166) (lf 872488965) (lf 872488965)) (node (lf 1384581) (lf 1062958370959122502) (lf 1384581) (lf 1384581)) (node (lf 131405666967695) (lf 882806686598234160) (lf 131405666967695) (lf 131405666967695)) (lf 3326247)) (node (node (lf 1206980094371930122) (lf 909801897895477256) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 131403384971431) (lf 882780298319101960) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675210) (lf 8117513249515194957880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178861)) (node (node (lf 1946361877) (lf 1004423673115541524) (lf 1946361877) (lf 1946361877)) (node (lf 136902151184553) (lf 7231970430594467725324) (lf 136902151184553) (lf 136902151184553)) (lf 16712016103) (lf 8264843985735028801552)) (node (node (lf 85837127663781805736280084) (lf 127556167467056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736546106338197510) (lf 7748524305053594992660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16846315739) (lf 7896071238244798824472))) (node (node (node (lf 4764803079) (lf 1116998273186922554) (lf 4764803079) (lf 4764803079)) (node (lf 1035923583082487942) (lf 1044949469739343952) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1843409) (lf 909834881834975280) (lf 1843409) (lf 1843409)) (lf 3522881)) (node (node (lf 9731956871) (lf 105012756086796) (lf 9731956871) (lf 9731956871)) (node (lf 3959873587) (lf 8707691939896383438856) (lf 3959873587) (lf 3959873587)) (node (lf 778319) (lf 8707800054874742849596) (lf 778319) (lf 778319)) (lf 878301992559493136)) (node (node (lf 10268893331) (lf 1004410480183771174) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150619963546) (lf 747678905225494548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16846250155) (lf 1116988374763552784)) (node (node (lf 8117414157133615939724) (lf 1044940128856637490) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1908933) (lf 882796790993518630) (lf 1908933) (lf 1908933)) (lf 2023615) (lf 6420223628153316507676))) (node (node (node (lf 9740061023700435124228) (lf 1117010369157185614) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11342766217) (lf 1062977062656868447) (lf 11342766217) (lf 11342766217)) (node (lf 6241804309) (lf 990906273405468720) (lf 6241804309) (lf 6241804309)) (lf 3342667)) (node (node (lf 44533509398537) (lf 1004417075508805644) (lf 44533509398537) (lf 44533509398537)) (node (lf 417813) (lf 8560235080896750436360) (lf 417813) (lf 417813)) (node (lf 1594332549051072546) (lf 8707800060372300988486) (lf 1594332549051072546) (lf 1594332549051072546)) (lf 11274616867)) (node (node (lf 10330428896601853558792) (lf 882810541734133802) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581247) (lf 909808493555744788) (lf 1581247) (lf 1581247)) (lf 1076488969238724782) (lf 113259361976336)) (node (node (lf 1564827) (lf 1004418178241675324) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 7674728331454972461094) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3227907) (lf 1117015863359963164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123156577386536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 1062972120760156228) (lf 10805813393) (lf 10805813393)) (node (lf 15906611341) (lf 8707746001783609655338) (lf 15906611341) (lf 15906611341)) (lf 3522841)) (node (node (lf 5033517067) (lf 860280996443275272) (lf 5033517067) (lf 5033517067)) (node (lf 1941675) (lf 8117233999950018412552) (lf 1941675) (lf 1941675)) (node (lf 1843353) (lf 7748479288848530505784) (lf 1843353) (lf 1843353)) (lf 3490145)) (node (node (lf 12013707411) (lf 1004403881905946644) (lf 12013707411) (lf 12013707411)) (node (lf 3825655833) (lf 891789696731316236) (lf 3825655833) (lf 3825655833)) (lf 6912794663) (lf 6420151563962208682000)) (node (node (lf 12550627475) (lf 122608700391472) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 8560117993903508357140) (lf 614467) (lf 614467)) (lf 16577880279) (lf 92369177608216))) (node (node (node (lf 4630618117) (lf 123156980039726) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 1004423676739420234) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297806) (lf 945857082320945200) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3244331)) (node (node (lf 10537246859) (lf 990866691188293640) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260750) (lf 990866690986606600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810525) (lf 8707854095871248138296) (lf 1810525) (lf 1810525)) (lf 3457393)) (node (node (lf 237589) (lf 1062954525352886292) (lf 237589) (lf 237589)) (node (lf 1116998273120780456) (lf 7674728317161321299980) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 16712016041) (lf 6715371526736136437776)) (node (node (lf 86322065875085) (lf 129749620613168) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893165191) (lf 7748569341049868779540) (lf 13893165191) (lf 13893165191)) (lf 1056887) (lf 105563317338136))) (node (node (node (lf 11208302727) (lf 8265069192104676802624) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061863) (lf 1062972121565462608) (lf 31339370061863) (lf 31339370061863)) (node (lf 6107619411) (lf 1044942872669356080) (lf 6107619411) (lf 6107619411)) (lf 3227973)) (node (node (lf 13892706443) (lf 1004400582834143244) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 8117414143935113560072) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827023) (lf 7674737355146901635140) (lf 1827023) (lf 1827023)) (lf 13087408144)) (node (node (lf 14429642899) (lf 1004418176765280294) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 7674593213570546450452) (lf 35738222026781) (lf 35738222026781)) (lf 24428519530) (lf 1116992772810129424)) (node (node (lf 270359) (lf 860290895269298232) (lf 270359) (lf 270359)) (node (lf 1908873) (lf 1044926379994775590) (lf 1908873) (lf 1908873)) (lf 2105473) (lf 7084333436405832597532))) (node (node (node (lf 9731907719) (lf 123159127523406) (lf 9731907719) (lf 9731907719)) (node (lf 12416524425) (lf 6789032397843495747592) (lf 12416524425) (lf 12416524425)) (node (lf 761925) (lf 1044950569250865200) (lf 761925) (lf 761925)) (lf 3539279)) (node (node (lf 82209907429036952849072136) (lf 1004423672578670604) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 499733) (lf 6124985642184786214924) (lf 499733) (lf 499733)) (node (lf 1876163) (lf 8707809073069113884752) (lf 1876163) (lf 1876163)) (lf 136352529498158)) (node (node (lf 10268893321) (lf 936853737262678058) (lf 10268893321) (lf 10268893321)) (node (lf 1581121) (lf 1044916484390125588) (lf 1581121) (lf 1581121)) (lf 7315529777) (lf 119856431841296)) (node (node (lf 1826967) (lf 891820491177246788) (lf 1826967) (lf 1826967)) (node (lf 14027415693) (lf 7674737338654227218470) (lf 14027415693) (lf 14027415693)) (lf 3178761) (lf 7084333443002902364200)))) (node (node (node (node (lf 1597573) (lf 1116992774823395374) (lf 1597573) (lf 1597573)) (node (lf 12953329817) (lf 936857580520210502) (lf 12953329817) (lf 12953329817)) (node (lf 1062970472298791052) (lf 846774590507466800) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 3522845)) (node (node (lf 11476885643) (lf 860288693024784392) (lf 11476885643) (lf 11476885643)) (node (lf 1941645) (lf 6789149491433807593480) (lf 1941645) (lf 1941645)) (node (lf 51133398278219) (lf 8117450199120411656248) (lf 51133398278219) (lf 51133398278219)) (lf 3195235)) (node (node (lf 12013756563) (lf 882786897200971796) (lf 12013756563) (lf 12013756563)) (node (lf 3825541145) (lf 1062926485121531916) (lf 3825541145) (lf 3825541145)) (lf 16040911047) (lf 8043465042451602014224)) (node (node (lf 14698373275) (lf 122609103093808) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 8117414150532183326740) (lf 1663171) (lf 1663171)) (lf 16577650871) (lf 95667712540696))) (node (node (node (lf 1122437) (lf 1116998272918487094) (lf 1122437) (lf 1122437)) (node (lf 96218610196615) (lf 1062960575552520266) (lf 96218610196615) (lf 96218610196615)) (node (lf 6510223439) (lf 882808885621522480) (lf 6510223439) (lf 6510223439)) (lf 3506479)) (node (node (lf 1187981) (lf 1044957718224109576) (lf 1187981) (lf 1187981)) (node (lf 35737416622097) (lf 6936777487219280986120) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101305051) (lf 8117450201319434911804) (lf 15101305051) (lf 15101305051)) (lf 3252619)) (node (node (lf 702645114753925252) (lf 105014500917286) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1531963) (lf 7674737324360576057356) (lf 1531963) (lf 1531963)) (lf 7181262891) (lf 8264898028930557345808)) (node (node (lf 103914654638229) (lf 860290894866645042) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630405) (lf 8117513229723985657876) (lf 1630405) (lf 1630405)) (lf 2105583) (lf 8043744270026546003992))) (node (node (node (lf 11208417415) (lf 117660629778496) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 1044957723190165586) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605361344659) (lf 945864778902454320) (lf 133605361344659) (lf 133605361344659)) (lf 3211591)) (node (node (lf 7600842263877932630150) (lf 882810539720867852) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133053122240658) (lf 7748515291257270468616) (lf 133053122240658) (lf 133053122240658)) (node (lf 12987084341976450695200) (lf 8560226106682844512324) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 963877532842246168)) (node (node (lf 1253401) (lf 1062954526560845862) (lf 1253401) (lf 1253401)) (node (lf 106115557187741) (lf 765693303735009300) (lf 106115557187741) (lf 106115557187741)) (lf 909391) (lf 7896071233846752313360)) (node (node (lf 86441664369572614215221262) (lf 1004413779926663224) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175256455500754599946) (lf 6936804525309719674918) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17249018081) (lf 7600923335263932383260))) (node (node (node (lf 9731907717) (lf 119861129461846) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 8117197971152999383048) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 1062977062656868400) (lf 1761367) (lf 1761367)) (lf 3359063)) (node (node (lf 720655664502898824) (lf 1062954524816015372) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957927) (lf 7674512144379207122956) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990891) (lf 8707908153360427843666) (lf 1990891) (lf 1990891)) (lf 13087719478)) (node (node (lf 10268876937) (lf 1004423674591936554) (lf 10268876937) (lf 10268876937)) (node (lf 96718788228421268288176160) (lf 7231925398996240449556) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 13577380159482921353264) (lf 6198808653873847435288)) (node (node (lf 1318945) (lf 909834883244310596) (lf 1318945) (lf 1318945)) (node (lf 15906611403) (lf 8707908129171172032550) (lf 15906611403) (lf 15906611403)) (lf 3326217) (lf 7084369471799921393704)))) (node (node (node (node (lf 1204363) (lf 7600923345159537033262) (lf 1204363) (lf 1204363)) (node (lf 8265006124671490523280) (lf 1044943978019749958) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 44535523139655) (lf 990889780730806320) (lf 44535523139655) (lf 44535523139655)) (lf 3162407)) (node (node (lf 1155085) (lf 882780300131205128) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 8707610875103090622472) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439131) (lf 7748569360841078079544) (lf 121510733439131) (lf 121510733439131)) (lf 3178857)) (node (node (lf 1220629) (lf 936830092729516052) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 6936804511016068513804) (lf 136902151184567) (lf 136902151184567)) (lf 9076870068535266164902) (lf 6198808649475800924176)) (node (node (lf 51129237020685) (lf 115461539381296) (lf 51129237020685) (lf 51129237020685)) (node (lf 1876165) (lf 7748515297854340235284) (lf 1876165) (lf 1876165)) (lf 17249018041) (lf 7084387477402337886232))) (node (node (node (lf 13221666949) (lf 1117015865104793654) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774343) (lf 1004418179583852624) (lf 127004935774343) (lf 127004935774343)) (node (lf 1513262256791076880) (lf 990895278289027120) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3506487)) (node (node (lf 3154255887) (lf 860268902083624972) (lf 3154255887) (lf 3154255887)) (node (lf 3288670225) (lf 7674674271766769500168) (lf 3288670225) (lf 3288670225)) (node (lf 123160135155868) (lf 8560199080687033729084) (lf 123160135155868) (lf 123160135155868)) (lf 3416479)) (node (node (lf 85772108734596) (lf 1004403883113906214) (lf 85772108734596) (lf 85772108734596)) (node (lf 102816351084699) (lf 8707800028486463782924) (lf 102816351084699) (lf 102816351084699)) (lf 15906726059) (lf 6862972500923845558288)) (node (node (lf 121508719730837) (lf 1004411580500721714) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630345) (lf 8707908119275567382548) (lf 1630345) (lf 1630345)) (lf 2056431) (lf 119856968712216))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 1044957723861254236) (lf 57727649128457) (lf 57727649128457)) (node (lf 1089990970752647314) (lf 936859778536783920) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3162443)) (node (node (lf 26939175854089) (lf 891789698409218060) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825623061) (lf 8117504215927661133832) (lf 3825623061) (lf 3825623061)) (node (lf 17248821469) (lf 8560280149878373056580) (lf 17248821469) (lf 17248821469)) (lf 878301993364799516)) (node (node (lf 31338296188937) (lf 860288695306485802) (lf 31338296188937) (lf 31338296188937)) (node (lf 532543) (lf 828743699055116308) (lf 532543) (lf 532543)) (lf 16040943791) (lf 7896134284241535614992)) (node (node (lf 1564833) (lf 1062972119954849848) (lf 1564833) (lf 1564833)) (node (lf 15772278987) (lf 7231970444888118886438) (lf 15772278987) (lf 15772278987)) (lf 3162371) (lf 105563585773596))) (node (node (node (lf 10268844169) (lf 123159932829786) (lf 10268844169) (lf 10268844169)) (node (lf 12550791339) (lf 6272559592575707807752) (lf 12550791339) (lf 12550791339)) (node (lf 12618104422856248573974) (lf 7674692309255023198258) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3539287)) (node (node (lf 936836693155233928) (lf 1004393986301149204) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7010591510958326464662) (lf 747674507178983436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906709733) (lf 963883583041880142)) (node (node (lf 12416393353) (lf 122607492284464) (lf 12416393353) (lf 12416393353)) (node (lf 141300197695649) (lf 8117369114535909539860) (lf 141300197695649) (lf 141300197695649)) (lf 16846315731) (lf 1116978479695626264)) (node (node (lf 6509830173) (lf 1004418178778546244) (lf 6509830173) (lf 6509830173)) (node (lf 15906513093) (lf 882798990016774186) (lf 15906513093) (lf 15906513093)) (lf 3293453) (lf 7896071247040891846696))))) (node (node (node (node (node (lf 90117) (lf 1117005968560472104) (lf 90117) (lf 90117)) (node (lf 6509830161) (lf 1044957722250641476) (lf 6509830161) (lf 6509830161)) (node (lf 15906611397) (lf 8560118005998136262698) (lf 15906611397) (lf 15906611397)) (lf 3424537)) (node (node (lf 1812045835) (lf 1004384089891045384) (lf 1812045835) (lf 1812045835)) (node (lf 1053944579064422538) (lf 7231790284410349322248) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 2040023) (lf 8707854092572713254962) (lf 2040023) (lf 2040023)) (lf 3408225)) (node (node (lf 5570453523) (lf 860285395295158292) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 828739301008605196) (lf 1515577) (lf 1515577)) (lf 1892455) (lf 2031811)) (node (node (lf 10537361547) (lf 107756703440944) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231119008) (lf 7674674278363839266836) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16712130803) (lf 7600815246673852039192))) (node (node (node (lf 1409359877) (lf 8265105211006091182126) (lf 1409359877) (lf 1409359877)) (node (lf 1876137) (lf 936859779543466058) (lf 1876137) (lf 1876137)) (node (lf 113813078204559) (lf 891813885987192880) (lf 113813078204559) (lf 113813078204559)) (lf 3424553)) (node (node (lf 1206980094170578948) (lf 936853734980976648) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403384938639) (lf 909801896485978120) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675162) (lf 8560235107285029503032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244397)) (node (node (lf 1946361877) (lf 1044940126843371540) (lf 1946361877) (lf 1946361877)) (node (lf 136902151184537) (lf 7674692288364302270476) (lf 136902151184537) (lf 136902151184537)) (lf 15638257833) (lf 1116978479158755344)) (node (node (lf 85837127663781805736280076) (lf 127558314950704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504384708614) (lf 8707754996888236507156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846315707) (lf 8043645190834743672856))) (node (node (node (lf 4765048839) (lf 105565599039546) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981128999046) (lf 1044957723055947856) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1712273) (lf 936856480001851440) (lf 1712273) (lf 1712273)) (lf 3547567)) (node (node (lf 11745239183) (lf 76972189679628) (lf 11745239183) (lf 11745239183)) (node (lf 3691405331) (lf 7231970428395444469768) (lf 3691405331) (lf 3691405331)) (node (lf 1843423) (lf 8560280145480326545468) (lf 1843423) (lf 1843423)) (lf 927820693310300176)) (node (node (lf 10268893319) (lf 1004411579695415334) (lf 10268893319) (lf 10268893319)) (node (lf 9224227823600260169882) (lf 6789149498030877360148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15772246187) (lf 95667175669776)) (node (node (lf 8117414155484147122316) (lf 1044957721042681906) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613961) (lf 891803990382477350) (lf 1613961) (lf 1613961)) (lf 1958111) (lf 7084306414808068325404))) (node (node (node (lf 9740061028098481635332) (lf 8265123242996786741326) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15637749927) (lf 1062977070374420584) (lf 15637749927) (lf 15637749927)) (node (lf 680005) (lf 1044949469739221040) (lf 680005) (lf 680005)) (lf 3359055)) (node (node (lf 82208726765350394861289480) (lf 945860934504169484) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094107669) (lf 8560280116893024223240) (lf 4094107669) (lf 4094107669)) (node (lf 1892581) (lf 8707908146763358076998) (lf 1892581) (lf 1892581)) (lf 11274838056)) (node (node (lf 10330428900450345598984) (lf 1004410480452206634) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564859) (lf 936830091722620948) (lf 1564859) (lf 1564859)) (lf 7449976937) (lf 8265105194513416765456)) (node (node (lf 1826971) (lf 1044940129527726140) (lf 1826971) (lf 1826971)) (node (lf 14027415749) (lf 7748515307749944885286) (lf 14027415749) (lf 14027415749)) (lf 3293443) (lf 123155772080156)))) (node (node (node (node (lf 1106053) (lf 16644374568) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 909835989198389318) (lf 12953329821) (lf 12953329821)) (node (lf 1062970472298791108) (lf 7748569353144496685098) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 3375389)) (node (node (lf 9597722763) (lf 105012487651336) (lf 9597722763) (lf 9597722763)) (node (lf 12684976269) (lf 8559955857719852957704) (lf 12684976269) (lf 12684976269)) (node (lf 2039961) (lf 8560136028093227171896) (lf 2039961) (lf 2039961)) (lf 3514795)) (node (node (lf 14161191059) (lf 860290892853379092) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 936825693676109836) (lf 35737953558553) (lf 35737953558553)) (lf 16040927463) (lf 6715299469142098378768)) (node (node (lf 14698111123) (lf 108864469516336) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 8707691946493453205524) (lf 680003) (lf 680003)) (lf 16577880247) (lf 7084333434206809341976))) (node (node (node (lf 4630683653) (lf 16644423726) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 1044946177043005514) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 990893079265738800) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3309867)) (node (node (lf 1155211) (lf 1004423672310235144) (lf 1155211) (lf 1155211)) (node (lf 1071961176664227982) (lf 1044909887320358920) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510321755) (lf 8707908139066776682552) (lf 6510321755) (lf 6510321755)) (lf 3482023)) (node (node (lf 86321931657363) (lf 1062930883168428052) (lf 86321931657363) (lf 86321931657363)) (node (lf 1116998273120780440) (lf 7748515293456293724172) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1117020816129425576) (lf 7084306408210998558736)) (node (node (lf 103914386186389) (lf 129757338239024) (lf 103914386186389) (lf 103914386186389)) (node (lf 15503909063) (lf 8117504222524730900500) (lf 15503909063) (lf 15503909063)) (lf 1007735) (lf 7896134288639582126104))) (node (node (node (lf 13355786375) (lf 113262583201856) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 990907373118521426) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605361377491) (lf 1062957271447273520) (lf 133605361377491) (lf 133605361377491)) (lf 3293509)) (node (node (lf 11745222791) (lf 860288693293219852) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 8560136001704948105224) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843297) (lf 8707755023276515573828) (lf 1843297) (lf 1843297)) (lf 878294296514854936)) (node (node (lf 12282159239) (lf 1004423674323501094) (lf 12282159239) (lf 12282159239)) (node (lf 4094124061) (lf 7748380189865518874644) (lf 4094124061) (lf 4094124061)) (lf 1941739) (lf 100065222246416)) (node (node (lf 270351) (lf 1004406083345154104) (lf 270351) (lf 270351)) (node (lf 1044949476048404616) (lf 1062940778772693030) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1056865) (lf 95667980976156))) (node (node (node (lf 92919001325703) (lf 16644685902) (lf 92919001325703) (lf 92919001325703)) (node (lf 15637881001) (lf 6936606350433440595976) (lf 15637881001) (lf 15637881001)) (node (lf 6241689621) (lf 1062964968028782640) (lf 6241689621) (lf 6241689621)) (lf 3178833)) (node (node (lf 82209907429036952849055752) (lf 1044940126306500620) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 666609713886167052) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 8560280156475442823248) (lf 1925351) (lf 1925351)) (lf 878304194132918326)) (node (node (lf 12416393367) (lf 936842187357421610) (lf 12416393367) (lf 12416393367)) (node (lf 35738222010417) (lf 1062930883168043028) (lf 35738222010417) (lf 35738222010417)) (lf 8657903697) (lf 1117015862554656784)) (node (node (lf 1564815) (lf 891820484734795844) (lf 1564815) (lf 1564815)) (node (lf 14832722117) (lf 8560226090190170095654) (lf 14832722117) (lf 14832722117)) (lf 3211529) (lf 8264925063722461151272)))) (node (node (node (node (lf 1138823) (lf 7084387489496965791790) (lf 1138823) (lf 1138823)) (node (lf 12953329809) (lf 1004418178912763974) (lf 12953329809) (lf 12953329809)) (node (lf 1062970471896088716) (lf 882803388063301680) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 3359007)) (node (node (lf 13624369291) (lf 1004403881100640264) (lf 13624369291) (lf 13624369291)) (node (lf 15906349197) (lf 7231871349203642138632) (lf 15906349197) (lf 15906349197)) (node (lf 104576584825608357357961242) (lf 8560172056890246201400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3228003)) (node (node (lf 14161240211) (lf 1004410478975811604) (lf 14161240211) (lf 14161240211)) (node (lf 35737953443865) (lf 6936777489418304241676) (lf 35737953443865) (lf 35737953443865)) (lf 16040911015) (lf 8264825971336519286800)) (node (node (lf 8043618171440365453450) (lf 114362027737136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 8560136008302017871892) (lf 1728707) (lf 1728707)) (lf 136905775456441) (lf 7084369463003828371480))) (node (node (node (lf 10000375941) (lf 105565330604086) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 1062960569982378058) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412305) (lf 891816085010481200) (lf 53331750412305) (lf 53331750412305)) (lf 3244337)) (node (node (lf 10537246853) (lf 1062954524547579912) (lf 10537246853) (lf 10537246853)) (node (lf 4362477615) (lf 7231925392399170682888) (lf 4362477615) (lf 4362477615)) (node (lf 123709890977949) (lf 8560172059089269456956) (lf 123709890977949) (lf 123709890977949)) (lf 3449251)) (node (node (lf 85772108734610) (lf 860285396503117862) (lf 85772108734610) (lf 85772108734610)) (node (lf 33539064487979) (lf 7748569336651822268428) (lf 33539064487979) (lf 33539064487979)) (lf 16040960235) (lf 1116985076228620304)) (node (node (lf 121506840682645) (lf 1004406082942500914) (lf 121506840682645) (lf 121506840682645)) (node (lf 15637995717) (lf 8560235087493820203028) (lf 15637995717) (lf 15637995717)) (lf 2105567) (lf 8265105198911463276568))) (node (node (node (lf 13355901063) (lf 8265123235300205346880) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 1062964968028889170) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089990970954113218) (lf 990900775847247920) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3227975)) (node (node (lf 1187857) (lf 882782499154460684) (lf 1187857) (lf 1187857)) (node (lf 133053390676114) (lf 8117450172732132589576) (lf 133053390676114) (lf 133053390676114)) (node (lf 106390194929471084095471648) (lf 8707800059272789360708) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 981891931351760920)) (node (node (lf 13745439023113) (lf 105014769352746) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 7674611227969055965204) (lf 12685107357) (lf 12685107357)) (lf 909359) (lf 8265006115321614434320)) (node (node (lf 1319067) (lf 1004418177973239864) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 7674674288259443916838) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 17249018049) (lf 8043645193033766928412))) (node (node (node (lf 10268778629) (lf 123159664394326) (lf 10268778629) (lf 10268778629)) (node (lf 10994520702000933650442) (lf 8559919828922833928200) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12618104422856248672326) (lf 6936804531906789441586) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3408215)) (node (node (lf 7674566190327676371080) (lf 1062926485121916940) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669491) (lf 7748299120674179547148) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925315) (lf 8707908158857985982556) (lf 1925315) (lf 1925315)) (lf 1008913531397734458)) (node (node (lf 12416393365) (lf 1044940128319766570) (lf 12416393365) (lf 12416393365)) (node (lf 96718788228421268019740704) (lf 7453286327881157722132) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 13577380159482652917808) (lf 6420169582758764707864)) (node (node (lf 2214830105) (lf 936856481008582724) (lf 2214830105) (lf 2214830105)) (node (lf 14832722061) (lf 801734195516145706) (lf 14832722061) (lf 14832722061)) (lf 3178765) (lf 7896026211044618059816)))) (node (node (node (node (lf 1597587) (lf 7896071250339426730030) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 1044943972181205062) (lf 319523) (lf 319523)) (node (lf 44535523106831) (lf 1044932977064558640) (lf 44535523106831) (lf 44535523106831)) (lf 3211559)) (node (node (lf 9887580933094851559428) (lf 891817738707189768) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91277957943850287122169870) (lf 801715503818473480) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138003542139083) (lf 8117504242315940200504) (lf 138003542139083) (lf 138003542139083)) (lf 3211625)) (node (node (lf 15944596496403) (lf 1004417076045676564) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107875993) (lf 7674674273965792755724) (lf 101717107875993) (lf 101717107875993)) (lf 1908841) (lf 6420169578360718196752)) (node (node (lf 51131384569877) (lf 122609640030256) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613957) (lf 8117450179329202356244) (lf 1613957) (lf 1613957)) (lf 16712016057) (lf 8264979098121896673304))) (node (node (node (lf 1613957) (lf 123157516910646) (lf 1613957) (lf 1613957)) (node (lf 100617059360903) (lf 990906273606893648) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712335) (lf 1044938474622779440) (lf 1712335) (lf 1712335)) (lf 3350935)) (node (node (lf 5301739535) (lf 1004384090159480844) (lf 5301739535) (lf 5301739535)) (node (lf 4362477585) (lf 7748461248061741924360) (lf 4362477585) (lf 4362477585)) (node (lf 794719) (lf 7748569363040101335100) (lf 794719) (lf 794719)) (lf 3383707)) (node (node (lf 3691192343) (lf 860290894061338662) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 8117513225325939146764) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040943819) (lf 7084333429808762830864)) (node (node (lf 6936696433977169445004) (lf 1004413779524010034) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15637995657) (lf 8560054953404329705510) (lf 15637995657) (lf 15637995657)) (lf 2056415) (lf 1117015863091527704))) (node (node (node (lf 22541666230281) (lf 16644571200) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999369) (lf 1062970465587028060) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056095482002) (lf 990902974870536240) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3195211)) (node (node (lf 26939175837705) (lf 909804096918732812) (lf 26939175837705) (lf 26939175837705)) (node (lf 466995) (lf 8560226073697495678984) (lf 466995) (lf 466995)) (node (lf 9445746397716005126304) (lf 8707854102468317904964) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 13087506460)) (node (node (lf 84626873552489231146975240) (lf 1004403883382341674) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516155) (lf 846758097833033748) (lf 516155) (lf 516155)) (lf 16040911055) (lf 8043708236831480463376)) (node (node (lf 1826977) (lf 882810542942093372) (lf 1826977) (lf 1826977)) (node (lf 13893197963) (lf 7305757421183091310630) (lf 13893197963) (lf 13893197963)) (lf 3187075) (lf 8265069172313467502620))) (node (node (node (lf 11342585993) (lf 16644784218) (lf 11342585993) (lf 11342585993)) (node (lf 11745452171) (lf 666607514862911496) (lf 11745452171) (lf 11745452171)) (node (lf 14430134471) (lf 8117414167024857743410) (lf 14430134471) (lf 14430134471)) (lf 3359067)) (node (node (lf 936836693155217544) (lf 860280997248581652) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653869361651925158) (lf 6936723446222775697420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1908965) (lf 1008919579315667022)) (node (node (lf 6789122479188201341064) (lf 105015708942384) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 869299194305118368) (lf 8560090972305744085012) (lf 869299194305118368) (lf 869299194305118368)) (lf 16846315699) (lf 85772107743256)) (node (node (lf 2214797329) (lf 990899676537126980) (lf 2214797329) (lf 2214797329)) (node (lf 14027366541) (lf 909820588183650346) (lf 14027366541) (lf 14027366541)) (lf 3326221) (lf 8265006128515753967656))))) (node (node (node (node (node (lf 548869) (lf 117659019165736) (lf 548869) (lf 548869)) (node (lf 6510092321) (lf 1062957277017636932) (lf 6510092321) (lf 6510092321)) (node (lf 14832672909) (lf 7453367404769078444074) (lf 14832672909) (lf 14832672909)) (lf 3473689)) (node (node (lf 2885787659) (lf 860278797419986952) (lf 2885787659) (lf 2885787659)) (node (lf 1548459) (lf 7674512142180183867400) (lf 1548459) (lf 1548459)) (node (lf 1761433) (lf 7231970454783723536440) (lf 1761433) (lf 1761433)) (lf 3440993)) (node (node (lf 10134659219) (lf 1004400583371014164) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 846753699786522636) (lf 4362543159) (lf 4362543159)) (lf 7047274567) (lf 5756068777307456864272)) (node (node (lf 12550643867) (lf 107764957872176) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 7748461254658811691028) (lf 565315) (lf 565315)) (lf 16712130791) (lf 8264898033328603856920))) (node (node (node (lf 4630585349) (lf 119858445107246) (lf 4630585349) (lf 4630585349)) (node (lf 15302197380) (lf 1004418179181199434) (lf 15302197380) (lf 15302197380)) (node (lf 8781650092566125297862) (lf 909828284765110320) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3162411)) (node (node (lf 1206980094371930116) (lf 1004417075240370184) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 855780147877691534) (lf 936823494652854280) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029609626) (lf 8707809059874974351416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309933)) (node (node (lf 1677893637) (lf 1044916484390510612) (lf 1677893637) (lf 1677893637)) (node (lf 136901614182553) (lf 8560136003903971360780) (lf 136901614182553) (lf 136901614182553)) (lf 16712016101) (lf 85771570872336)) (node (node (lf 85837127663780156267462668) (lf 129749620351024) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14430101703) (lf 7748542319452104507412) (lf 14430101703) (lf 14430101703)) (lf 16846250203) (lf 8265006119719660945432))) (node (node (node (lf 9597689991) (lf 123157785346106) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531652230) (lf 1062963874087403600) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101206673) (lf 945863679390810160) (lf 15101206673) (lf 15101206673)) (lf 3178821)) (node (node (lf 13892722831) (lf 122604942131212) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 7674692286165279014920) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827035) (lf 8707908141265799938108) (lf 1827035) (lf 1827035)) (lf 963877532305375248)) (node (node (lf 12282175639) (lf 1004413778718703654) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 7231871355800711905300) (lf 1548349) (lf 1548349)) (lf 9224444023324234301610) (lf 7084369458605781860368)) (node (node (lf 8117414157133615890572) (lf 1062954527366152242) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1908945) (lf 936839987327270950) (lf 1908945) (lf 1908945)) (lf 1958079) (lf 92369446043676))) (node (node (node (lf 9740061028098951421958) (lf 119860592590926) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 101716168335497) (lf 5460866824533992112136) (lf 101716168335497) (lf 101716168335497)) (node (lf 5570600981) (lf 1062963868517138480) (lf 5570600981) (lf 5570600981)) (lf 3457359)) (node (node (lf 82209907429028706310520840) (lf 1004418175020449804) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 499769) (lf 8707854069482969071624) (lf 499769) (lf 499769)) (node (lf 1925349) (lf 8117513262709334491216) (lf 1925349) (lf 1925349)) (lf 878301994572759086)) (node (node (lf 10330428900450345582600) (lf 891817740988891178) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564855) (lf 945837291111579668) (lf 1564855) (lf 1564855)) (lf 7315726417) (lf 1117010364996435984)) (node (node (lf 1237135) (lf 1044957721713770556) (lf 1237135) (lf 1237135)) (node (lf 14832771275) (lf 8560172046994641551398) (lf 14832771275) (lf 14832771275)) (lf 3318163) (lf 16644276252)))) (node (node (node (node (lf 1138821) (lf 6863008546213539004462) (lf 1138821) (lf 1138821)) (node (lf 15100813469) (lf 909835982755938374) (lf 15100813469) (lf 15100813469)) (node (lf 990906280788394124) (lf 8707800044979138199594) (lf 990906280788394124) (lf 990906280788394124)) (lf 3391773)) (node (node (lf 11476787339) (lf 860285394489851912) (lf 11476787339) (lf 11476787339)) (node (lf 1548429) (lf 8707529810309797806088) (lf 1548429) (lf 1548429)) (node (lf 136354475983000) (lf 7674728341350577111096) (lf 136354475983000) (lf 136354475983000)) (lf 3539297)) (node (node (lf 12013723795) (lf 1004406080929234964) (lf 12013723795) (lf 12013723795)) (node (lf 4362543145) (lf 990868890009862156) (lf 4362543145) (lf 4362543145)) (lf 16577798375) (lf 7084234350616960499728)) (node (node (lf 12550627467) (lf 111063492804656) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 7231970434992514236436) (lf 1614019) (lf 1614019)) (lf 16577781975) (lf 8264925054926368129048))) (node (node (node (lf 9463472261) (lf 7896071254737473241142) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 1044946171204460618) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 1044936275599491120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3326251)) (node (node (lf 10537279629) (lf 1044940126038065160) (lf 10537279629) (lf 10537279629)) (node (lf 26941189333009) (lf 1062924286098276360) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241869853) (lf 7674728343549600366652) (lf 6241869853) (lf 6241869853)) (lf 3506545)) (node (node (lf 86321931657349) (lf 1062972117538930708) (lf 86321931657349) (lf 86321931657349)) (node (lf 1116994424628641944) (lf 8117450174931155845132) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 7315742795) (lf 7600815242275805528080)) (node (node (lf 121506572230805) (lf 860288695843356722) (lf 121506572230805) (lf 121506572230805)) (node (lf 14430036103) (lf 8560226080294565445652) (lf 14430036103) (lf 14430036103)) (lf 2105595) (lf 8043708241229526974488))) (node (node (node (lf 11208351879) (lf 8265105220901695832128) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 1004423677276291154) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410953375891) (lf 909835981346619440) (lf 120410953375891) (lf 120410953375891)) (lf 3342661)) (node (node (lf 13892706439) (lf 1004403881369075724) (lf 13892706439) (lf 13892706439)) (node (lf 102266796662930) (lf 8707709954294892953608) (lf 102266796662930) (lf 102266796662930)) (node (lf 12987084341976450695248) (lf 7674755369545411149892) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 878297595049787416)) (node (node (lf 14429642887) (lf 1044940128051331110) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 8560036929110215540756) (lf 4362575901) (lf 4362575901)) (lf 1941733) (lf 102264245534736)) (node (node (lf 221207) (lf 882810542673657912) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 6789203551122010554406) (lf 1663051) (lf 1663051)) (lf 1056833) (lf 8264961085922410414108))) (node (node (node (lf 10268778631) (lf 8265123247394833252438) (lf 10268778631) (lf 10268778631)) (node (lf 15637749897) (lf 7231754255613330292744) (lf 15637749897) (lf 15637749897)) (node (lf 761877) (lf 1044956066809086000) (lf 761877) (lf 761877)) (lf 3211601)) (node (node (lf 114908697059469) (lf 1044912086343999500) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772796967) (lf 6567707499954620760076) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 8707854109065387671632) (lf 1990887) (lf 1990887)) (lf 963877534855512118)) (node (node (lf 10805780629) (lf 1004418177033715754) (lf 10805780629) (lf 10805780629)) (node (lf 96716463925156082222497824) (lf 6789203541226405904404) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 8657903665) (lf 123154966773776)) (node (node (lf 1826959) (lf 1004411581708681284) (lf 1826959) (lf 1826959)) (node (lf 15906463941) (lf 8707800042780114944038) (lf 15906463941) (lf 15906463941)) (lf 3227913) (lf 1116988376374165544)))) (node (node (node (node (lf 1204359) (lf 8264979110216524578862) (lf 1204359) (lf 1204359)) (node (lf 15100813457) (lf 990900776048754758) (lf 15100813457) (lf 15100813457)) (node (lf 1062970472298741900) (lf 909824986230177840) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 3440927)) (node (node (lf 13624500363) (lf 860290892048072712) (lf 13624500363) (lf 13624500363)) (node (lf 129754989936780) (lf 7748380183268449107976) (lf 129754989936780) (lf 129754989936780)) (node (lf 121510733439179) (lf 8707746009480191049784) (lf 121510733439179) (lf 121510733439179)) (lf 3309923)) (node (node (lf 14161436819) (lf 1004411578487455764) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719529) (lf 7674647252368028483596) (lf 106115288719529) (lf 106115288719529)) (lf 16577781927) (lf 1116976280135467024)) (node (node (lf 1286173) (lf 114355585286192) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8707709960891962720276) (lf 1613893) (lf 1613893)) (lf 16712130745) (lf 8264961083723387158552))) (node (node (node (lf 1155205) (lf 8265105215404137693238) (lf 1155205) (lf 1155205)) (node (lf 100616656707719) (lf 1062972121162809418) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436465169) (lf 909830483788398640) (lf 5436465169) (lf 5436465169)) (lf 3309873)) (node (node (lf 1286285) (lf 1062924286098661384) (lf 1286285) (lf 1286285)) (node (lf 3288719377) (lf 6936804508817045258248) (lf 3288719377) (lf 3288719377)) (node (lf 14832853149) (lf 8707746011679214305340) (lf 14832853149) (lf 14832853149)) (lf 3187075)) (node (node (lf 83572884127876) (lf 1004400584578973734) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399648923) (lf 8117504218126684389388) (lf 103916399648923) (lf 103916399648923)) (lf 16846266603) (lf 92368640737296)) (node (node (lf 103914386137229) (lf 882810542271004722) (lf 103914386137229) (lf 103914386137229)) (node (lf 1712327) (lf 8560280123490093989908) (lf 1712327) (lf 1712327)) (lf 2105535) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 119859653066816) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061833) (lf 1062972121699680338) (lf 31339370061833) (lf 31339370061833)) (node (lf 981902380672499858) (lf 1044943972181000240) (lf 981902380672499858) (lf 981902380672499858)) (lf 3293511)) (node (node (lf 9346855575561) (lf 1004410478438940684) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376620322962) (lf 8560172030501967134728) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12987084341976450596896) (lf 8117513256112264724548) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 1008913529116033048)) (node (node (lf 18143619751945) (lf 122606955397162) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 8707628896098669903892) (lf 12953559197) (lf 12953559197)) (lf 7449731119) (lf 1116998270368350224)) (node (node (lf 1319063) (lf 1044940129259290680) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 8560118003799113007142) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 17248821441) (lf 8265006121918684200988))) (node (node (node (lf 11342520453) (lf 16644751446) (lf 11342520453) (lf 11342520453)) (node (lf 10994736874783047434250) (lf 8707493781512778776584) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12617996332616565440534) (lf 7674674294856513683506) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3424599)) (node (node (lf 936828446616682632) (lf 1062972117002059788) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107859607) (lf 8559955859918876213260) (lf 101717107859607) (lf 101717107859607)) (lf 1990851) (lf 13087752250)) (node (node (lf 10805780617) (lf 1062954526829281322) (lf 10805780617) (lf 10805780617)) (node (lf 106115557171361) (lf 7674647256766074994708) (lf 106115557171361) (lf 106115557171361)) (lf 16577880275) (lf 7084252369413516525592)) (node (node (lf 2214830097) (lf 1004417079266902084) (lf 2214830097) (lf 2214830097)) (node (lf 15906463885) (lf 828755793683021866) (lf 15906463885) (lf 15906463885)) (lf 3195149) (lf 1116992774420742184)))) (node (node (node (node (lf 873778601320824964) (lf 8265006131814288850990) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 352291) (lf 1044957722384859206) (lf 352291) (lf 352291)) (node (lf 100949364644900102929465358) (lf 1062947375842476080) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3227943)) (node (node (lf 9887580933094851559428) (lf 891787499385962504) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91277957943850287122137102) (lf 828737101985349640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510733373595) (lf 8560226100085774745656) (lf 121510733373595) (lf 121510733373595)) (lf 3228009)) (node (node (lf 1677893651) (lf 1004418175557320724) (lf 1677893651) (lf 1677893651)) (node (lf 136901614297257) (lf 8560117989505461846028) (lf 136901614297257) (lf 136901614297257)) (lf 7047274537) (lf 7084252365015470014480)) (node (node (lf 51131384569869) (lf 120952655151152) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 8560172037099036901396) (lf 1630279) (lf 1630279)) (lf 1153058410315186360) (lf 102264782405656))) (node (node (node (lf 1105927) (lf 16644489270) (lf 1105927) (lf 1105927)) (node (lf 819750800968704134) (lf 1004423677142073424) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15101206735) (lf 1062952873400696880) (lf 15101206735) (lf 15101206735)) (lf 3440961)) (node (node (lf 5301985295) (lf 860278797688422412) (lf 5301985295) (lf 5301985295)) (node (lf 11215908654132681310224) (lf 8117396129536604045320) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 778331) (lf 8117504244514963456060) (lf 778331) (lf 778331)) (lf 878285499884830736)) (node (node (lf 5838675991) (lf 1004406082137194534) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 8560280119092047478796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040943787) (lf 7895990169053459496976)) (node (node (lf 8117288054694580748428) (lf 936846585403932722) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1712325) (lf 828753594659766310) (lf 1712325) (lf 1712325)) (lf 2023663) (lf 123155503644696))) (node (node (node (lf 79790579942186610048679940) (lf 8043744299713359953998) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724719606218145800) (lf 1062972122370768988) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6241804357) (lf 1044946171204288560) (lf 6241804357) (lf 6241804357)) (lf 3244363)) (node (node (lf 44531361882121) (lf 936853735249412108) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094058517) (lf 8707800026287440527368) (lf 4094058517) (lf 4094058517)) (node (lf 876647) (lf 8707908145663846449220) (lf 876647) (lf 876647)) (lf 878301994170105896)) (node (node (lf 10330320810210796666888) (lf 860290894329774122) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516151) (lf 882786895388868628) (lf 516151) (lf 516151)) (lf 16040911023) (lf 8265069165716397735952)) (node (node (lf 1269911) (lf 936852082962071612) (lf 1269911) (lf 1269911)) (node (lf 15772377291) (lf 7674692302657953431590) (lf 15772377291) (lf 15772377291)) (lf 3195139) (lf 8265105201110486532124))) (node (node (node (lf 11342651529) (lf 16644833376) (lf 11342651529) (lf 11342651529)) (node (lf 15772016811) (lf 6567707497755597504520) (lf 15772016811) (lf 15772016811)) (node (lf 14430134423) (lf 8560136024794692288562) (lf 14430134423) (lf 14430134423)) (lf 3391835)) (node (node (lf 1204243) (lf 1004396185324437524) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 7674593209172499939340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906676933) (lf 13826023502)) (node (node (lf 3959660571) (lf 122607894986800) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151800) (lf 8707664924895688933396) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16309182643) (lf 6420223625954293252120)) (node (node (lf 4362346521) (lf 1004423676336767044) (lf 4362346521) (lf 4362346521)) (node (lf 15906611409) (lf 936842186350526506) (lf 15906611409) (lf 15906611409)) (lf 3457297) (lf 1116998271978962984))))) (node (node (node (node (node (lf 90119) (lf 119858042454056) (lf 90119) (lf 90119)) (node (lf 10805813401) (lf 1062957271447494724) (lf 10805813401) (lf 10805813401)) (node (lf 15906414733) (lf 7674728333653995716650) (lf 15906414733) (lf 15906414733)) (lf 3490073)) (node (node (lf 5033271307) (lf 1004393985495842824) (lf 5033271307) (lf 5033271307)) (node (lf 1400973) (lf 7748299118475156291592) (lf 1400973) (lf 1400973)) (node (lf 2040033) (lf 7674692312553558081592) (lf 2040033) (lf 2040033)) (lf 3473761)) (node (node (lf 10403094675) (lf 860288693830090772) (lf 10403094675) (lf 10403094675)) (node (lf 3825655849) (lf 882782497342357516) (lf 3825655849) (lf 3825655849)) (lf 7047274535) (lf 6198790635077291409424)) (node (node (lf 14698127515) (lf 107758515421232) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 8117396136133673811988) (lf 581699) (lf 581699)) (lf 16712130743) (lf 1116985076765491224))) (node (node (node (lf 1409392645) (lf 1117015864567922734) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 990902975072010314) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 936849882931986480) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3195179)) (node (node (lf 86321394720907) (lf 1004418174752014344) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 945830694041813000) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956382669815962) (lf 8560280143281303289912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342701)) (node (node (lf 204821) (lf 1044957719029415956) (lf 204821) (lf 204821)) (node (lf 864792845495894168) (lf 8707709956493916209164) (lf 864792845495894168) (lf 864792845495894168)) (lf 15638241449) (lf 6420223621556246741008)) (node (node (lf 85837127663781805736230924) (lf 129755190755376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15503843527) (lf 8707773011286746021908) (lf 15503843527) (lf 15503843527)) (lf 16846119099) (lf 1116998270905221144))) (node (node (node (lf 10134560903) (lf 16644522042) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 1062963868517261392) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 990899676335603760) (lf 1728595) (lf 1728595)) (lf 3195205)) (node (node (lf 11745222795) (lf 860285394758287372) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 7748479262460251439112) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827031) (lf 7453376426261984362564) (lf 1827031) (lf 1827031)) (lf 1008913528579162128)) (node (node (lf 12282159251) (lf 936839988334166054) (lf 12282159251) (lf 12282159251)) (node (lf 4362575931) (lf 7453232284685629177876) (lf 4362575931) (lf 4362575931)) (lf 1941613) (lf 7600878292670588829712)) (node (node (lf 270363) (lf 1062972119552196658) (lf 270363) (lf 270363)) (node (lf 1712265) (lf 945847186716229670) (lf 1712265) (lf 1712265)) (lf 9445859000902036996286) (lf 6862972507520915324956))) (node (node (node (lf 9740061028098951421956) (lf 1117015866715406414) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 128105521160359) (lf 630578717843881992) (lf 128105521160359) (lf 128105521160359)) (node (lf 679957) (lf 990907372917112880) (lf 679957) (lf 679957)) (lf 3490127)) (node (node (lf 82209907429036952849072140) (lf 990868890211549196) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 466965) (lf 8707908112678497615880) (lf 466965) (lf 466965)) (node (lf 1990885) (lf 8560235120479169036368) (lf 1990885) (lf 1990885)) (lf 1008913530592428078)) (node (node (lf 10268893333) (lf 1004413778987139114) (lf 10268893333) (lf 10268893333)) (node (lf 1564847) (lf 990873288056373268) (lf 1564847) (lf 1564847)) (lf 7315726385) (lf 117657408552976)) (node (node (lf 1564823) (lf 1062954528037240892) (lf 1564823) (lf 1564823)) (node (lf 15906513099) (lf 8707745999584586399782) (lf 15906513099) (lf 15906513099)) (lf 3350935) (lf 6862972514117985091624)))) (node (node (node (node (lf 1204357) (lf 7084369475098456277038) (lf 1204357) (lf 1204357)) (node (lf 10805780625) (lf 936857586962661446) (lf 10805780625) (lf 10805780625)) (node (lf 1062963874826322060) (lf 828760191729549360) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 3440925)) (node (node (lf 13624270987) (lf 1004400582565707784) (lf 13624270987) (lf 13624270987)) (node (lf 1941693) (lf 747672308155727880) (lf 1941693) (lf 1941693)) (node (lf 1794139) (lf 7748515317645549535288) (lf 1794139) (lf 1794139)) (lf 3162467)) (node (node (lf 14161207443) (lf 882810540257738772) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 1044912086343614476) (lf 4362543129) (lf 4362543129)) (lf 15638257831) (lf 7600743184681767469072)) (node (node (lf 14698111115) (lf 111057050353712) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 7674692292762348781588) (lf 1630403) (lf 1630403)) (lf 16577781943) (lf 1116988375300423704))) (node (node (node (lf 10000343173) (lf 8265006136212335362102) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 1044957722653294666) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712209) (lf 1062950674377408560) (lf 1712209) (lf 1712209)) (lf 3359023)) (node (node (lf 10537279629) (lf 1044909887320743944) (lf 10537279629) (lf 10537279629)) (node (lf 3288719401) (lf 6789203534629336137736) (lf 3288719401) (lf 3288719401)) (node (lf 6510321693) (lf 7748515319844572790844) (lf 6510321693) (lf 6510321693)) (lf 3539313)) (node (node (lf 702645114753925252) (lf 860280998456541222) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1116998273120665752) (lf 8707745985290935238668) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 7315742763) (lf 7895963147455695224848)) (node (node (lf 88521223348365) (lf 1004403883919212594) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 8707800032884510294036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2105591) (lf 8265069170114444247064))) (node (node (node (lf 13355835527) (lf 1117010368217661504) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 1044950569250971730) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605092909203) (lf 936857579513495600) (lf 133605092909203) (lf 133605092909203)) (lf 3162439)) (node (node (lf 13892968591) (lf 860290892316508172) (lf 13892968591) (lf 13892968591)) (node (lf 133053390700723) (lf 7674728314962298044424) (lf 133053390700723) (lf 133053390700723)) (node (lf 12986944728738600452128) (lf 7748569367438147846212) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 927848735823216664)) (node (node (lf 14429905047) (lf 1044957720237375526) (lf 14429905047) (lf 14429905047)) (node (lf 12953559227) (lf 8707610881700160389140) (lf 12953559227) (lf 12953559227)) (lf 1957999) (lf 7600923328666862616592)) (node (node (lf 188431) (lf 1004411580903374904) (lf 188431) (lf 188431)) (node (lf 12175328519692063694914) (lf 7231925408891845099558) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 8657838145) (lf 102265050841116))) (node (node (node (lf 11342520455) (lf 1117012568717344854) (lf 11342520455) (lf 11342520455)) (node (lf 1044936279962468488) (lf 7674476113383164837896) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 565269) (lf 1062970465587003440) (lf 565269) (lf 565269)) (lf 3244369)) (node (node (lf 114909770817677) (lf 1044957718492545036) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104730989123407855638) (lf 7231790286609372577804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892547) (lf 8707908152260916215888) (lf 1892547) (lf 1892547)) (lf 1008913531129298998)) (node (node (lf 101715094446217) (lf 990885382885965866) (lf 101715094446217) (lf 101715094446217)) (node (lf 96718788228421268288241696) (lf 6936777493816350752788) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7047094321) (lf 16644177936)) (node (node (lf 8191210140627507527822) (lf 909834889686761540) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13624713357) (lf 8560235097389424853030) (lf 13624713357) (lf 13624713357)) (lf 3293449) (lf 95668786282536)))) (node (node (node (node (lf 1597575) (lf 102266258800686) (lf 1597575) (lf 1597575)) (node (lf 15101075617) (lf 1004423676470984774) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 936846584397054000) (lf 1695823) (lf 1695823)) (lf 3522847)) (node (node (lf 7453250302387237781643) (lf 882810539452432392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 8560036922513145774088) (lf 1433647) (lf 1433647)) (node (lf 138003542139091) (lf 8560199078488010473528) (lf 138003542139091) (lf 138003542139091)) (lf 3342691)) (node (node (lf 7748434236364146507923) (lf 1004413777510744084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719513) (lf 8707664920497642422284) (lf 106115288719513) (lf 106115288719513)) (lf 15503777959) (lf 83572547584016)) (node (node (lf 33537050976269) (lf 122609505796144) (lf 33537050976269) (lf 33537050976269)) (node (lf 178125514752004) (lf 7674728321559367811092) (lf 178125514752004) (lf 178125514752004)) (lf 141303956185273) (lf 1116992773347000344))) (node (node (node (lf 1220741) (lf 119858981978166) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 945870277333106768) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223377) (lf 936852081955274800) (lf 6510223377) (lf 6510223377)) (lf 3359031)) (node (node (lf 1171471) (lf 1062972116733624328) (lf 1171471) (lf 1171471)) (node (lf 4362477609) (lf 7231952413996934955016) (lf 4362477609) (lf 4362477609)) (node (lf 15101304989) (lf 7748542341442337062972) (lf 15101304989) (lf 15101304989)) (lf 3219847)) (node (node (lf 85771907383428) (lf 860288695038050342) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001394393259) (lf 8560226075896518934540) (lf 138001394393259) (lf 138001394393259)) (lf 15906726091) (lf 6715398548333900709904)) (node (node (lf 121506572181645) (lf 1004410480989077554) (lf 121506572181645) (lf 121506572181645)) (node (lf 1908935) (lf 8707854076080038838292) (lf 1908935) (lf 1908935)) (lf 2056439) (lf 8265123213309972791320))) (node (node (node (lf 7305658333200028598407) (lf 1117015865775882304) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 1044956066809110620) (lf 57728186064937) (lf 57728186064937)) (node (lf 1089988771729391762) (lf 1062958370958917680) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3342663)) (node (node (lf 26939175854093) (lf 891817738975625228) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094107699) (lf 8707745983091911983112) (lf 4094107699) (lf 4094107699)) (node (lf 15101305041) (lf 8560235113882099269700) (lf 15101305041) (lf 15101305041)) (lf 13087473688)) (node (node (lf 31337759285257) (lf 860285396771553322) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565801365660) (lf 801722100888240148) (lf 105565801365660) (lf 105565801365660)) (lf 16040943823) (lf 105562780467216)) (node (node (lf 1319055) (lf 1062954527768805432) (lf 1319055) (lf 1319055)) (node (lf 14698537163) (lf 8707691956389057855526) (lf 14698537163) (lf 14698537163)) (lf 141303889002688) (lf 1116998271173656604))) (node (node (node (lf 92919001391241) (lf 1117015867520712794) (lf 92919001391241) (lf 92919001391241)) (node (lf 10994736881380117200906) (lf 6124985639985762959368) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248672278) (lf 7231970451485188653106) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490135)) (node (node (lf 936836693155233932) (lf 860278798225293332) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 135801968418983) (lf 8707529812508821061644) (lf 135801968418983) (lf 135801968418983)) (lf 1089999768121016514) (lf 13087801408)) (node (node (lf 12416458905) (lf 105015306240048) (lf 12416458905) (lf 12416458905)) (node (lf 141300197728441) (lf 7748434233061047418900) (lf 141300197728441) (lf 141300197728441)) (lf 16577880243) (lf 8264843990133075312664)) (node (node (lf 4362346525) (lf 945863680263340100) (lf 4362346525) (lf 4362346525)) (node (lf 14832771269) (lf 846770192460939306) (lf 14832771269) (lf 14832771269)) (lf 3244301) (lf 102265856147496)))) (node (node (node (node (lf 1089541) (lf 1116998272381616174) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 1062958376529264710) (lf 417827) (lf 417827)) (node (lf 114912858300559) (lf 846777889042399280) (lf 114912858300559) (lf 114912858300559)) (lf 3309863)) (node (node (lf 1206973497100812292) (lf 909832137216704520) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 96218744414351) (lf 846751500763267080) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855819) (lf 8707800052675719594040) (lf 138003407855819) (lf 138003407855819)) (lf 3309929)) (node (node (lf 172051) (lf 990873288258060308) (lf 172051) (lf 172051)) (node (lf 106115288604825) (lf 8707691942095406694412) (lf 106115288604825) (lf 106115288604825)) (lf 197919140266024) (lf 7600761199080276983824)) (node (node (lf 85835946946058649289785356) (lf 122610311200816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736550504854511682) (lf 8707745989688981749780) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8255135803) (lf 7600923333064909127704))) (node (node (node (lf 2617319431) (lf 8265006138411358617658) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531660455) (lf 1044949475577888848) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027448465) (lf 891820483057057840) (lf 14027448465) (lf 14027448465)) (lf 3506497)) (node (node (lf 9731956875) (lf 1004393985764278284) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 8560117987306438590472) (lf 1466419) (lf 1466419)) (node (lf 778327) (lf 8560226102284798001212) (lf 778327) (lf 778327)) (lf 878297594512916496)) (node (node (lf 5838921751) (lf 882810541465698342) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 8707908114877520871436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16846250187) (lf 8264925050528321617936)) (node (node (lf 8117414157133615939732) (lf 1004417078058942514) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15638077637) (lf 846767993437683750) (lf 15638077637) (lf 15638077637)) (lf 2023647) (lf 16644243480))) (node (node (node (lf 9739988966106397196292) (lf 8265105228598277226574) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416524455) (lf 1062977068226936936) (lf 12416524455) (lf 12416524455)) (node (lf 761939) (lf 945870276460675120) (lf 761939) (lf 761939)) (lf 3293515)) (node (node (lf 44533509398541) (lf 936825694683004940) (lf 44533509398541) (lf 44533509398541)) (node (lf 499763) (lf 8117513223126915891208) (lf 499763) (lf 499763)) (node (lf 876579) (lf 8560226107782356140102) (lf 876579) (lf 876579)) (lf 1008913530189774888)) (node (node (lf 10330428900450345598996) (lf 1004406082405629994) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516143) (lf 891794094777827348) (lf 516143) (lf 516143)) (lf 16040714415) (lf 1117005966949859344)) (node (node (lf 1269903) (lf 1004417078730031164) (lf 1269903) (lf 1269903)) (node (lf 14698504331) (lf 8560136018197622521894) (lf 14698504331) (lf 14698504331)) (lf 3219847) (lf 119857237147676))) (node (node (node (lf 6198790635083801870468) (lf 860264503768612872) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12550758539) (lf 6789068426640514777096) (lf 12550758539) (lf 12550758539)) (node (lf 9076798001593970114710) (lf 7674728338052042227762) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3318163)) (node (node (lf 5570207763) (lf 105013292957716) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 8560036924712169029644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1941733) (lf 1008923977362178134)) (node (node (lf 6107389979) (lf 105015977410608) (lf 6107389979) (lf 6107389979)) (node (lf 9445602264933595545760) (lf 6936804515414115024916) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1126035163082014898) (lf 6715371531134182948888)) (node (node (lf 6509830169) (lf 1044942878508122180) (lf 6509830169) (lf 6509830169)) (node (lf 14832771213) (lf 990885382684278826) (lf 14832771213) (lf 14832771213)) (lf 3490065) (lf 105564391079976))))))
set_option maxRecDepth 524288 in
private def p21787 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9d2269c4bb09a50e7e1c3839e87470e1c1d1422d843608b2115c21b04550a761af829c87a70e241e9464386b233d21b7c35906dd0db61ac836c87430e1c1d0441d898210720e8c64303a1190632186408c13190c304463b8d16199a2ffc68b0bfd181e34586068bf718ec2fd45f18c7617c2004c67f001117e633f85f88d1f1aac35446658d56199233ac6b30ce919f635c867c8bc71aec2f1467b8d7619ea338c6bb0ce1198e35d86628c6f1aec31b466f8d6219ba32ec6b10cb918ce35886328bef1ac42fb466d8d6e19b230bc6b50c2d176635a85d889c31a4427046178d1e138230ac69509c1074630b81d08c2718540e845e38c260742004c5e3001117862f080088bbb177400445d98bb20022249c4bd092511ce25f847288ef12fc23b4475897e11d223cc4bf08f10f461c483d087ab0e241ea43cf87120f3a268c4bb09a1133625d84cc899f12ec2674d8d840a367234bc2610d2d0e0e10b83829ad70e4c6c64d578a2e355a6b4c2031ad1350e2e78d4284ef14c413b4d41842635aa1aec57d06b934261c38d40854f0d9c153442d899210b2250c4c509410f861c883e0884f1324213442589921092215c4c908550bee1b282fa85ff0d9417f430186ca0c02229c39308a50d0e1b18342867b0d8c19e433b86c60cea22ac39308a911fe263847e85f30d9417c42fd86ca0bf2063c0c71a110ebe1c783ae88b30e4c22c437d86c20df21bfc36106fd0dee1b0837a894f131425344a3898a128a252c4c50949136e26184da9b430e3c6d04d858726361269ac3651a6936c60af8daf8d0a180e35986029b5b110c07a4dab854a032c061807e8cef06ac0f746238d66188a31cc6390d1619da6d4c1850375369e11e823f0016138c1124da584220e026d1c04d1b3e090228ac5150a1e16726d0c0550a2e0eba6cfc0cb018e00726cec4bb0b9e13425f1cb671872065c58644578726115a5a5cd9d169611bc5f14d9d88ce118c5a24cd588ce3352308c46f08ce335a2cfc1f90d1a0684321861082ff05fc2cf84490925135625d84d49b370d940a282f89b2f12ec0fc84af09a12a266cb8a89033606745324a899512065c5384d998a1e14aa6cbca8114d6066456444578afa115a6cac183015206ea22bc11508ad364e1c8854309ed0cfe1b1833e9b23074c0ee817a8d2f00c4024807e8c5b14bc04284e104ea1a5c31d862c9b1f076c0f4817a9b1b042c22c4d8b8022005c03f4d89802a01fa6c3c0490485361626284c708a5360e28a85130b8d360613c833c9aff081c0bd481f856a207a6bec3930216115a6bdc39308ad35e634f85ef8cfe17ba6bbc50f047d35d605c829c86830d8c1a04d73830a07026b8c209015a03da155c367055535be1b0820b06f509ce10e808504e5349615385598aba156427b43838baa0e0a534ca69153a03745814a6981be03845344d0d806e04ba56fcbc104a63122569c3890a62349413bc21d011209da325c67f0c951a4e280803b044918be56f846315a518a628b8d0c8bfb0d842ea821706fd0cc621b82030b96154c1af80b906621a0434386bb0d5618bc2fe86a905360a7407385710ae6141c042852f04ee18a4358869309c135b62ea821707010a6e2a9835f056a02e414d4d6b818603da6b4c4bb0b9610dc2694d6784260e021cbc385072d35960428d3a8b2f0e3c26484c7075d164e2c985970b8d03ee044827481eb03ec0eb80f49ac700dc112445b855e0adc39d435d822a116a177c35d05dd3586012839700be357e2f586469abb00940108b289a870d646a14d5b804a0e5a6acc38f009e033c1d74d5785e234326aac01d1a1e0b2417e4d538d7618ba6a8c6830c1b1ae43064d4f8a7615826a6c3610ba60c641c14d4b86c20e0a6a4c21301f5351e2a982af0ae510a626480cf0851351631f86898d161a226a1c20506e507162be811505a1070e0e181d3038934e62708d390a9135062848043074517ae35b85ea9a7f057c69ec6710d76180269dc02101ba027a69cc6a10d6a1a3a69bc3970a921924351c6b10d4534d62c8814f05f9196632c86b50c8934ce32c86b50be504e60eb81d5055616f417f41338272003c09942678a1e099c17a8d3180a2090a697c52d0a9134b6083810503dd186628f8d2d0c3110a62af842885530d9c1544d278992157c2164005800a000c6934621899210a22f3c5e70c41195630f867f0ca9193e35a86588bb7176c3274d2d8d6a1a62312c6b50c4934ae328865a9a5314bc2968c048d37001400085050741177e2ef869a8ca3177c3284d278a5a0f4a692c3d31a4717943154d218a92196435a86a08c371adc30d4d1f960a0a3c588465f89f6140427f8cdc854b0d9c15245e58bca197a68ec61b0d6e189a68dc6b50c31346635886289a2f042c09b4d158d0e344e35585fc9a2305240a6801c9a1f052c0a3801c8283050c0a0801c87030d841c04d0d80aa090a1b8c35906e1342e08482d09a1316d42d8827b055120c64188305061a1fd2418c831060e1ff2683cd0710620c243d34d07860a0c3c3cb4d058ade15a46554d0383aa07740e04c759a060b9416f8c749a0731e416d8c869a03075c0ef81c099ff042400e84f505a51ce615d873899fb33f42b48565187533f661e856f19891afe15982bb0d7d33ee2da85b3009a01440f74cf985660aec3a04cf7806604da67ac20506dd) (ReplayFast.packedGroup 6 0x17b42fb8e5c941f1a9c72189371cb60fe45074e5b912e01044f44a0f8d4e390c49b88a30082262c2b78a0e9147222c2b788a2941734ac1e9489f8d4e0d9c1b28da691131a9c7218d77141622b444583970c8a193431285fb0ace15bc45988a305120f9c2008889113e21fc2988089013e0ad413a4a0b8d4e0d941b38e5b1cca1a9c1b98937141639b44c54a0b9cca1a9c1b9864d0bf624dc7378e7314162592739c6a7126e0a242b38a1e94171a9c49b85670ade287c50783e70802282c46b80891ce3036c04f4e6f9cca39b41b94e658d4e35dc1b9864d0be21914312893714322684732897300820874737806101b603844758a3f07d228ac15a80fa9cdf1a9c1b283671cb7091c6d3478b856a0aec3c54d778d4e0d941b382631aed27be042808712c2396c4f74e6d8a0a381a735c93713d21414123851e9ccb24dc50c8e43115a010401281eb03b20d9c1b083970c9a17c414388eb134203c422d8e649c8709847214e69892a114a733c04100c5399606d80609cc7002c00a81349c930d941b08e489cc301040ab80629cbf0b3c16684ed002a091272ec085013d396e1b183671cb3150c04a828289c3138428f4e4b8a5e185a4a8c53107a5253612f8d62927f036c06e8992927723ac2b788c0926f0d941b389338a2e015412249318a0a0e7a497c0890a620f5247bc087014522f61b18365110b04542be82d48d4f1a9c47b88bd004200a444283c3127d23de4988e4b06c60d94148828d12a224ec17488f71c4a24cc16b89368d4f1a9c497895111ee392c49882e7126f253449b492f91ee0a3c174893a8d4f0d941b18e2512663964353836306c20d5a353c36506c6389449986a712a20a3c72c46a786ca0d8c71289331cb624bc0ca852f1cb20a3445e80850a921a9c0514e5b850a396616f893a9caf0214051494d84d6159c4a64cf7836e33da72ac505074701041d14e538a0a147a728c47b1af9393e08581349c9b06541ab4e49865216d41b285c106c239242ce4e4b9c8e24cc1b2836105c20b6c47b89371c9305cc1934e4786c60d9416782cd1c8b139c00782249c870d941b38049047938ae2a98e2a9c4f075c0ef8e2681cf173410082bb01cd3906227847e8aef15ec2bb4e13803a367c7094e3f85520aac13e823309ed022e047808b081d199610180bb0cca135271ec0af0412070271dc21106f5030605f80c10039387610b8e1c9c730d541c04cfb8b6233ec1554e378642174c6a54e35829e11fa719c1ff02c506060c081ba821f044c08781ee9bcf07fc6f34e3186c606140f7476b830a0d023afc75f086e10d4433475f8ed610c43af4e2f8abe033c2154dc78192371a177c13f05dd36d60d88d2c8c1f381c1cb460b840a36d20cfc3050e91056e13c834081b3032c11d82aa81af05f41ad81f501b2067c06b80db0c26180c0ad40d98c1e182c30185e301b2056a714ce2903160b32716c03f0459387e2af8e1e9c53071471482ce834304840f981a09c570ad42b84e298af6128a0a3c14705f1199620e86650d0d35ce05a83531ae5389e05a81ba9c4b04241664e23855608c411d832c9c43367c1554e1f819e0aaa177c58105dd386e00a812e8cd30f5c70d41d183a219a270ec5d509b5386e2d685b1094a077c3104e19862a352c2d785b11c21385e0b981329c2b096c2b94e1384f60aa2270c5df09c1383e11782a7054a16f47074e11845e0aac707c1e505fd37ae1a78dea8aab033c2aa4e0d872e382e04f85fb0c9938263268396801300243154e078a3e177c3234e058d7601fa701c6030c7a0d62700c3a9084d37d60fc81231bea365a259c187096607026ffc059079537b627d826b1ac537ae6f682790702074c0eb8dea9baf16e46eb4dfd83ae0e026fdc261054937e60c08183003937de26a8df59b5e0592353c5fb0d4d37ce2c485c68aef15dc2e34df18b620aaa6f7c63f0d1213526f6c2790b5a16c41a081df1bad351e343868f1a261a046a982b90172154c6a3835f04a603a2198c2b5066137ae6eb85b9068137a6096812b00391ae625b820d0baa1ae26bacd750ae1371621d8dc49bcf13546d781629a2b345426a4de583ca05ea6f1c36f0c0e058a6f0cd0f05fd377e2d384a69bbb084418f8d4a9b3b1604107c13f08f101de03b820f01e117fe21b82bb1b390dc615880b901cf0dc42ff80e69bb7168c0c482cb068537660618dd784f20aa26eac3e1081d374e03d80f49ba3030c6b84dcf828a0bfa6e6c0490481372e28782409b93154420e4db9815e08246dc4dc787b6025a6e2c3d70851370e10684b70d7137060c885a7094936fe1d284269b7b02c407b4dbb8b9a0dc26dcc0c501ed17fe2ff863e9b6f030c1544db58b9e0dc26d9c031044936762e783711a8a134a357c6410d5d36060188cf49aeb35d426a46078c0e18fa6bac6890d5915562af82a8853b155414e4d619a2a03a26adc4431a810e0e1b083829aab02bc0de4d378c961852692c03719eb13ec1124ad38416352a35dc045008e07ba35cc44109b51ade00486148027004c03f46b589f23662359c46316b91ac608a857d05a51aae0058015026d18b610e862c8d530d946aa4695870a34da348c3671a491a2e1c28d6082ff12f40bf467f81122b4a1afc35f1ae9199e1b38d8088b70ae422d4373870a356a07dc53101f504e60ec813886b30d641b94275843a)) (q (ReplayFast.packedGroup 6 0x1eb44e18405077a0ec41e18a63043e0fac4778a43143a22c451783870082021c20c85e10cba26324d1c1ed03b638d4528845f14b210141de83b1078623bc52180f3143a22c406e886308320fac5174863898e1314264875908921d6a42ec109006e04d2427c1b902651cbe6d884d08e23012c2cb4461909e2174528872f0892268c42e8a5108c228bc38881ed0986076c26284c908ce249c0b883b1077a2874521841910c6101421b80f30eb5268e42e8a5108be296242ec4c5098e38d4493838d10b921c606e84190eb521761ae88708f5b11bc2018a0288c3131c262846114a213243d683e1003211523d6c46114a213c46c2446188c223bc1f783f30f5911866de872f0b8607b40ed81e3098a026442e846103820d544d182a90892279642a82b3104911863888dbd08c2249c42e8a59006e1cbc2dd85b303c613142648e6d13ca04dc00c810907c20d0c27283571bba0892736c19d08921f7a42ec461124e2174732ce65037239ae26184c5097139966de8099052936f626284c90a8702542a183e090bb0fb41f887ad9406117452c446188ca280c1f5846114b11c4639781ed03b613146de8a511cca23bc3d68a2f1cd628741da83b9148603cc45880dd08921c423d6c72f1b7a29443d6885d098613141f28a43089210c43db4e6b8e5e36f452887ad1cd6280c73288ef10ba39b420c8a6307fa290a3d6c4c5099211243d64e6d810e00a429683970c8a193c22483d49cd73994477885d03da076c26483eb07ee0f0c1d88a2f148622c40798a1d01ba10643874e659b7a294426184c510ba12e420281b7140611944934dbd898e38d4493845710e30b844e1485d94b2130c26287b909561ef23dac4c7098a35da3d8c03902691eae0848134837f076c0f181bd051a06fa3b1c2ff059d1cbe39784c3098e13143d58a590f621ed4436885d1c6a2944248845d145e280c1f1876290bb249c6c7846b0786280a3dac7b514b11ec626184c7098a1ec425587b28f571eac427ca030ff311bc4938e3508c629423b1ca430986131c26487f910ba217c21a80b10ec51eae1fb840514861eac3fcce651cd51eae26184c709921eac21887b28f6b131c26284ab10e11d9607f86b68ea317dc2f6472f8f6a268c397831f0ea20ae439781db064607b43b284431b791d4626388048e5f268c0f684c703b6213c3fc8751056e39b43974751898e268c42787f903da076c3a88e6d816201e407847f985720aec3fc484f83da131c1928e6d0eca0aec4274e6f85661d423b2c4c70ec939b605880769ccb07b426381db099210c421b8e650eb139ae0f684c3098e076c264885f086a1d8c732c07901e5217652184c70992217452c8405140610c421b875900f20f2c6d088b1129e00fc345485d8956130c26384c5099221b4218885c8f6b131c3da4e5b853208aa723c4ff1ac5390e721846f1175390e71a846311c938d626384c51c5934360848d0c9c5b042c22a4d7787260d72695c4ff1b65227e44f80609a43169c0c88340948b08441918d4a947f0c6c17f4a31808608aa50fc4ed0485286606e80a48bb3021c04f41018716040404185d8931b021c4c64a0f8a0a01041d0498d8a5a0f4a4c5c2f1048525962838e2c92a70bc41684093812602541a0493b8b2238d2471c0870a5a34841e948cb84fe063419d48b9892a35aa456c2ed1195228e17689d6913f0ad411545e78bce193244dc1570efd2226353888905ce22e414682e51215222672388890d4e226c483826b11fe159c491489b88de234414682e913b522263538889113611bc494489b917a0a4423188e2911328fc46846a786c60d94712469b8a5e1522002cd770d4e2224002869b11d6390c01088ac8d371a9c7218889000a226c34d802112a51a6e34d889a800b226c4448d771146001401288ad0d37159c44540059146226c6bb86a7126e1a6c00283ef07d20f2a34dcd77113e2682002c89b0d4e24dc34d80051276262a34dc93b1319001644d8889000a1a6c1fd856713091a6e49d8992800b10640028d2b0d35228e72186a6913722243538e431136259445188dd91ba009401088d091bb225c014887e91471a9c7218d7707f2237445188ac91bb35dc01088dc92cb23c401088b29137000c6bb86a7126e226c1fd83ef080e29145188a5f143e106434d86530cba0f4c298828712e9226e3538e431136009414888b291371a9c7218d77126e281420083ca9113222444d8965141e286451fc291140928666bb83fb080e29142b78a5e941f261420389a692cb22246bb89651342283c4c249659136222449dc567113f35dc4ff83fb0ad228fa44dc89f048e22246bb86a7126e24ec721889b13fe286445689a114be23ac02080db0ad228fc1f18a2b010e027c46bc5f50bd6018244dc89b140a269c2b783bd1489226e3538e43048e396c34f85ef0bf2226c2b38985111623040208061077a24fa44dc6a71c8624dc44d898b1ce6235c06d8e5d12c9396e3538e6b141f159c4b4c565077a264a4a9c567118124ee444893b1aee0a244a9896112e60fe42b789689277227c4448d770d4e24dc721893b13fe286445688eb07f20fb449f8085147e28ac72e84190a6217cc32783d29277396c1fc86a71c86091c507893a9cb71a9c7218897130a39ac46880db0d3e17e472e493b9aee396c46ec93b11b9396e451893f00c2) (q (ReplayFast.packedGroup 6 0x25124fac5591c7d27b60ff8df693cb032c71146a989ea1aa24efc029072d273e0108a188ccb10cc332437184020dc24a0c0cb19f517fe10185fe8297052c4a0496584a62592334c145147d16262c48e408967083425940fb843a03ea321c5cf0c8510f621e8668929f03f44a749bf83a6077c07b49b98a0a141c5f44275810a14bc13a49ab806e06e409b49a39a5a04da4cbc3db0192109a4c8c02f02e204d24c4c20b1c71260613c8d2092bf061c251494b83ba07540de49458a760f824a1c04f03dd250611a82fe925b11a42378bb4922f09b46c048f59ac613ec72448e18aee0b4a45fc4c9018a07ba443c1fd02bd1b4636884f68ef3049c3bc46c38252049c3ba45578aae13da334c4b107ae19a426d81d303ae12942dc86208d1b174c52241a383f2068a320c68d0c82350a092c2b901d103f628d80a301fa146c233812508de131c262894113f2097c22a8e451b090d762738224824b04640f484c70b7e1314237894113f20e4c1ae8d85024a0bf427688f481fb0f0c07e45e18046398207ec1190a3611b423380fd122e252a07ec1190a3610141f5840307ee04944a481ed03b603cc44388bf128a008c07e41258b66130c26385bf11c103f6043838d024a03f406d80dd132d03f60208387098e1314264892d14aa292422a841901fa1b0c2f0492d870e255426384c50a5a159451c835d08aa26fc07e821f0d6d1c4600c83e0824b146c0518711024a250c237892c9287028c4a18119122f16cc26184c70b7e2524470cd8f11c1049628d80a3024a245c232895e92db119c051495f876224b626384c913d9246e08481368e230ee438848d58232028a388c9430e22138c1308db28e23146c496891b0e22258c46a492d85c2257a388c7111259259e00a82d092ab146c051895508de280a48dc4c70992246a4aac5050a0e255446a851b12c70b9c051495587621414283895492bf146c05149559286252612f8692925b250c13280491315246e4dc8da11269245e26384c91292368450948f584c2361a470c59d0919235626384c9139e368449c48c59a3617a23fcc21d053203ea32bc5f10cad107617882ce814710743fc80a3036e39aa3fcc0a301021fe4721840311a922de10e8e4a8ff3047447a8567118909de05a8132814710740518081023a09dc45b87f90ace297245bc5c303da16cc0ed84c50ace23d4146828707020aa44f247f984ee159c2b788f514920fa471a87f8914f0c3c0af860706dd09de46289ab133e0a34143898112aa09dc4c883e912cd09de2978d2f01121a84312864f04ee0f54199849112f21ed44cd487b895621ea3fcca350922295220ec0a3125a1fe408e40a38102028c1488e4311aa0fe447040a381020474148856f1189020626284c9083a36f445383f10a6e0f9c1f683e1010222dc051897112c60a3c1cb891712bd22de08e8029116d028e26284c90a6e0f8404083ed07ce0fc40518a3d13ea0a3c1cb89df122f19342fd891681471314264853707c202041f683f112360e5c32685fb1cba037c14780a3130206744cf491b823a15bc4c44917833a028a453c41d12da245c6de88fd07d6244c01488a6922f25b420e8dbd11fa245c49084690d36244c35283e3078617e448d8d65110525b648b841d1cca25b2453c397010a00a4453496d941236f44d1897112c638d422e896c934704745048e3514a211a44d14a518a5e08744fc8a03071634e2504c3e307d638d408e85651472117c51e4917823a107448b83e314122922521c2470d2528262b789aa922f24b45048e3508c62952477c64d0bf639723aec1b902de04ca3adc109025d107620e875b00521d74201811d07fa22de47789888ebb0084014875d14120f0c45b475d823a245c01083f707861d7248bc029122d285e1e1840e922b1064230475b922a107450b840314861d6c4c44a43883a245450b811d08060ff43ad88ef8ade27d23adc8ef0eb5285e08e89ab146a021c2b78a4907ee282450b83c7116d285e06d8e0c922b107408e8a170aca159c4cb83f7122a0e5c4c44a178ace26424b3c565132d245e2b38988922b021c453c4c3098a19342fd80a3032a12e2452c02f1b1204d2438c507007e094c115475d8aca22923adc4c3098a12e40ca80a31cae021c14489668b2f08142e783591a8a363220ec41d1242245c2cb84691225165e08e8597123a12441de891b013207b40ed84c509920ec41e18915110603cc4384597871a021c1c484c7098a0d744828d8508aa087c27680fd002a0f0c2cb83bd1106245448d8021083201042f0c5dd0ca2283a20ec09903da130c0ed84c50992178420e8e35142e0ef41d883c301e6290c51c8a13114e106406e875d09561d6a521c45f0bc1285e71a845f144910762f08469142d07460e8841c945f18ec20e4a1d886602ec1018d1501d1285e71a845f13f1280e26384c90a0e14144f6c9411b4227b204ec8d70139178604c85e11387104c1de84108bc338d45268a29013207b40ed89c313fa0fe451e83c3076203cc2f049c39c6a268e2318a4c924f00a405188ef8bf63822458ca5d0ace267a2f0c8ab0bc2285a431c4af10f11fe62b389008f5b042416945e181ba10644314461808614241d0411d8ff204745014125898e131422a8d85002a13b42cb411d871a118426384c51346249c092846708da04745288a5906ba) (ReplayFast.packedGroup 6 0x125423d845287a3118c4928edd08123b8a001c6530bb6197432283d100060e5a771c92509523b94498846f1dc53b9626084bd0ca6176c32e8645072e159400183d11dc13b8e273856514a624ac7288a209dbb13fc2b288f2945b130425e8edc924b3b8c27d8924935303844d44925915e24942348a56924b118c52784e711da35ac237892491db130425e8495145a0dcc322864f079e0f445308087081223b2771c4fb006211bc2318925149e05c47274ee194b623cc1f98a329dbf037c4c343cf898212f429683ce9263130425f89309dbb021c1e8427386660a641394edb8a5a0f5276cc02100c13b5e6d984e31b993b561b285870b8d3b4e2bb82ce853b0aa40658242817b02f414e45838b0a160c27b4d338512383a2ecc5d91a662632768c2bb06b11fa62e98a488c0f181c1ac40678b96080c21b84d480cb1144253400180ce000403245378a6e0f82395c72b05760acc393472b8fd20ad43954ecf825a04ac1b38d9f03de060c6f44ecd803a367c02482aa9d97184468a4e498ffa0aec39946af84021aba035c06b1c913b260a2817a906b20d4623846f16cd039e21a80e69d8f02d40e14ec584be0cba761ccfd186d03f607e811c9d731f0415987c2903306640ce8b5a86930d2442c47fb855e20623e9c4af09561f4a3f5c7fb0fd53ac6124825717bd3606124825717d506de0db8eb0839316440e445898a2e36020a4c1490b11074626081d091df00a44778396983b0b8460e4ead80923ae2595c46716551ace75686b2906b11b42348b5c8a27144c11f482d827604f4416481d827604f441a47fb856e20723f5c7eb0ff53b063c082b30ef915c62b883589d7f24ec2464e23953a30b41298bbc8a1713ec2854dbb83f2048c71146af9b7615c6357857092a302244a84a09807e282235bc0430d6d3af614c8a129d772e042318b849d73144c1204eb788de2daa509c25314253ad62378467191d2a1e75a8a8308c62a1a75ac46f08ce2b42759c56515593ac60198e749d5f191432783d49d5b119c2378c44903b0abc40e47eb85661faa5fdc52d17f5357e1b980251abd3a66020803f17851dd62be8e988a7b14f42b041f39d5a07ca0d1c1f9034507ce3ba81f29763043c22a4b9b9762118c5cd43598b9a0d622b8c5cd0ae11ace3598b649aeb172c6ba460b840a173c26a8d450c153ab63ba81fd03ee1dda1a4c84506921f8a755c10b0afd3aa603e826e9d4f07740f28097028139be15d8e6e9d4b2c6c06d8ab89d471ac449d4ea1808608b267cc3a508fd1cde67c87368fb30d2c3ec4e9f876a24ea74ec20509a9206e40d875699f30aec67c4e9b9d363a2c3b74e9b856a20aa38dc2b30e353a6608a84589d2f1d541878714833f067c3aa4e93856a1f22737c2b510411cde39b874499f30ad4407481f869a1c9239bc2b30e6d206e15987428e7b206c737873c8e7f207c39f481b856a206a40fc2bb1d2d206e15d881a8f173a4c67c881e8e131e2c38682b30e113a5e15a881c9d2b14b469c473f8e7e0acc3a94e9399f21d52748c3a900ad3a3e6a581d505fd3a365c182e9190d068e0be81a29d1701ec56e4e8986962102743c27f012d0dbe2e6836e9d0b09a413082fe84cb0bf4132830099e715a46794cc188f60f2a288c511075d32fe3618bae95cf33042b38cbe95bb110c7424adb95b615bc2b38adc95b72b6c2b48ae69d030314213477982521de23bac20503f207fc3ba4c7389c63a02354cb7f05c231ca0a5c14b0d511f3e1a3834d0f9d07ce3d281f30fa93a1605880f49d070a5419f82829d0313942b04e778b8a16e42e185b11ced39fe1a18356888b111407a4e7d85820bba73dc451094539e61e58485075d39de6c182449ceb042c0974e6b83aa39aa711c4af1c45206621888189ce7080c21984d49cdb13b427885608bc705f42f14e6b83ca03da732c34b01ad39861da847e815f082406280af087e03da285c50b0a55155e2ad85569c97159c5c44e498462015a70cc22f063a09ba6d8c3930afa13da09cc3151c3208bc09c4d9783fe048c6d88d969c8b061c22c4e43830e06f2720c1091355133e0fc871c8347068c2674e3f83fe04ec7114e39803200540684e239b62133a706c14f060111de09f84768b3f167c2694e0982761fce09e87f29aa30c642ce473183fe07ec39841a39aa2068a6fbc0411caa37be32b80609bc7012c2134d8f8b6216f4190859c9a7b0544090877882c734f40b14c0b8276379a2eec0610bd61772266c5cb099928c60c8818908b10cd62f780608393053c17f41c788c6302a0d3c50914610696088833482cb06940e381a682c305940e481609ab336846ac82a48fe30c243f847498e920c2438a472d8e5a363621887309b0f341455fcc9f0ace3272548cd87157e09345484d8784b2092c5ea4d8583fa378a6c0c0550481357e6af8066866b0cd41694d438bd2018269fc56719a52ebe5dc8bae9a2b24b45ce4bb98ade15a45dc4baf975e159c5d64a59840a296267dcdb109a92fa669f847894c734b409746439b1a35143214a598b9e37bc3214a519af20182524c2131a952916283860e947f10fc07c4669824e057a052c22f0cd102860528003014128e60128061146b357c1b94a1981860a92509c025007e21c4504c8c500c1179e2f3839692cf0bc44b3898a913f00fc322864d1a3617c444f4a038abe)))) (q (q (ReplayFast.packedGroup 6 0x80c6b046e7817602e437d842d0dcd1ba615d82b505161bdc366868d0dd128d605b84269443161c17d4a19830a0cea502c5d31acd27f62e9837c8dfb098c12146f5946a018a378c35506fd10fe2848ea085ab0e3c1c8843f1d010a2e16a86f70516084c37883808517084c00b84ef0e0638dc6a6824314320a2c6ad46db80f60f2a16ac6f705aa1b6c4c486f18ba61c0a092c1fb00b6049236bc20b1c6d0b5637b82d509d2004451086f085ab1b5c6f586c9085a006c27a82eb05aa05440ca86fd0dea13044fe499f84220c5c0a2899f05f91b5e50286d6946716f41534a298b5e11fa510c13904492816346870293ff15446ba49fd85821b6c00d80110dae04bc09d8121061239945ab442d8abe0e3c1c880cf085927be0678d2693d70c641be49e98632161c17e81d51a99276e3148e1e939b081c71849b5840e390a3f8c3531b5115060c68e86866f150419b82828efb0c3c3f845338a6614d42e347078efa0ad4383496192c20ae415b870c935315342a584f6933f16bc6a5498f8b5a15fa053cdf9041207bc07b80a71a1d083e24a84b882c7160409e8163041d26160eb85b1055125c600c813492c31c1c15d878092570d546b74925924a15bc69f492599a215a466e4215842a03da408c3091021248672482b9056e1d52487ccfd15cd23d63f682b50e6523b625c84148ff31fe4603467d8cfa1c22455c4f1115523a6015839691bb09345e948d9852e1622468c1451a61230e2c88e0c916b381c1b948b1892a1dd2457c2111d9122ae13e8690832712740c948a1892a116244ec46f1961225e18f8e3a86ff174c1bf48819d4634d243bc8770e6a0aec3ff4877856e0ae43ab486f853209d2436c0b50381219e01f80db147119de10881791a95072e2638df281d734b409a813702ce19da072c0e5039603aa073c0bb01cd21862c5832f05fd206624b8452901b3ad475d47e78eea24ea3e3c16103fa380a3acc5bd1d5a0bfa29bc40d0a6e1052313c4eb09ca14aa30dc58705f90eee6fc81ba84e700141b1836506ce26143e389610eb20eec4688889136a09cc30d889704960a344ed8333101a1f9c176826b139909ce4c28273140a159c4ff461b8c360eec44489b511a226143e3875912c20d8c1b3828d04da276c19987e68c372614002824d10310eee4c2800510c21f1c4b08273140a26143ac82750c4e186c00281a713d209cc50289850ace27fc1dd87c712c209cc50289850eb209d431585f913de026444b88dd1ce12186125824d112e206648b89fe8f8f0a144ed87c7136a0a1416f89da84e720644c28289052225843ac8273136a1f1e35382e9121d09ce4688345000a0d8c0ec81e106ca0d9c1998273101a189c176861b139a218447a890f0376065c3e34861800a09a4135889710e227fa40cc28f13b51d66002829912c119ce0fe82010e250efe40c8aeb03362c1204fc09f023a0efc2b7899e813f267c04f83c91155027e1df867311d2037c1e089fd00521d6432685fb013d1d661e0837313f919ce339829114b919ce1df8569133d0efe51e83bf0ce627f233ec3090e6d0efe33e83bf02391ade10d86b68cfb0fe4458409f813e397404389711b7a28a2339c46f08c6248471a8a4c8cdf382c1b9465d88de118c5bb46538316045a2d3c0671a8a3b4221ec67d0ce5063e0c7843c8977084c1bd41918322169c19f437f864608441bf43d187220f4221ec18b003910e61eb862087a30f6427b4003897a12fc25d843d000610e443640038ca6000c217866f07a2197421284270b72077c25343d18cde194c217875907a210923acc003076e0ec41dc8a01115e11a44768a5687a319bc21e83d1097e12ec43983930eb1217e0c88dde8cdf10f425f84bb098219bc42f47598896155a21ec487090212f425f886f090210f426084bf10c116962d085a509ed194e26084bf0976194c1eb875910be121c43047598ca60f5c26084bb090219be24188668cd711b44fd46538ca619aa336c0c5085519ae25f84bd10de12f425d84bf090e21b232ec3b1076e28042318a4e8ca712f425d84810873120c43b40f38ace261a001c5650ca603cc503846908de118c52d892b14a610e423d8a211262176c001864514660e5c0148ee08873042c25f84bb08aa12c443940f3852203ca001c4c1097a000a079c65301e610e44c7865c8873234c4f88a2d0cb61944336866f11320ee449240f38ca60fc444089fb08be27dc23689110216234c26084bf097610bc76f84390cd6176c49889eb08f6394422a84ed07ae0ee43ac885f042a03cc02783ae910311a44738029072e191432385db0cda24c44d483b91429194e329840707da227433585db0c9e2284516888091430f0c25f88b5114122761e188c30cb61944440866f076224c444e4881878612fc4408e5507622362461c3c3118526a6473866f1151230e461866f145a2282461c4c10976220421c80e1118522d672a83b1141919be26084bb1dc5194e26084bb078622d41d88a211262194c33789a908713b8e06e84389dc30f34770498f852219644c74edd8ca224c24c7c56f118519660148a2d0cb20e5a32ec56f131d0f461cc83d10cba13ec500465d87a21972492c93113d519762b284ff140d0f4649283d109fe15942348a5a87a3249427383d10052118c1cb86450bb6193c4988a2d0aca13fc5298a211466) (q (ReplayFast.packedGroup 6 0xd0413f801d076e1caa41bc8370d26131c26282e705b6244c4828d7710bf118c48e483783b607a44b18917060605ec2df8825044e0bfc2d98d4b0a52341a412c96300ee027c17382db05ca20643e389351c8224f240cc4fb0b8607b447c890d04c6143c14282250552201e00582408f8f13ec1318d628dfb143c37e47b9861220ba097c02f025d1b3e2758dcc8993037433744c3898e13144dd8d77144906fe26384c5138e35dc52a40a58a4613da03bc077098613140fb80a509561f8a052c4c5098607dc3ef408180da007203bc077095206fa03bce3510c606d408c84c90986131c42f835511ca020403b89d302e6166c2464077898621640f685bf061e0c1418687bd1076202405280770e7e266a0fec1fd0f8d132643184c5095613241aa8854899312ac431834503da131405a881914b21b3c181830f061a1a043dc88071aa601dc3b484c9060a20da264c4c9098a21942e181e90b7e0bfc7088227017a209240cc1ed085e35c440c486d9bda2352431c4a903b6078c436485f8986131c2628873089221e240cc4ab098a13243b4843310c91f6609e8a4e8f6b27e43da89b688ef160423b47c7827a229a397c8c3065517462e88dc28e5707a40f680568e071684228895e8e0312d40c3870080a7014c4a147018412355237fc2071b2206ea07ec2271b06143c07e46fb819a007237cc4351b1910b62de85b10b3905fe01c8e4e814f05fc21640118022029a37bc01113511bce0088e208ddf004445545a5802216920c7c011031d0eee00883ba8ddb004476646eb802237e22c1c0110b051ba60088ece8dcf00446f046e580223a9a2abc0110aad1b7e0088e128183004406046dd802227d236dc0111bd1156600885588db300446d1469180221a4236ac0111a1d050600881408da70044688401d8022007227bc01109ed13a6274840e8da3128c29b45a7840a169a035c0cb00d51b3e2e78e9c8d9b174c4f546c98af22062363c317115d19ce10286728317098476b406583160192001c00312311b1600189948d7f000c4f946bd8006290235bc0031475190600189468c6f000c4de4607800625aa302c00311bd179e0018a468b3f000c5114585800628da2b5c003142115460088d9e83f307e42cf414b8b16052a27ac3470fb113ce0668e9089df15546ac44e9882a12d41f044cd937e38f2256c17900fd10f600189dc88170c844fe43bf8b6237f21c9c2a50b62075c6a54391896e34020bfc43d02fd0e3e01282ed0bce10fa1c6c1d703be0fac1f781bc86b7161428c42d584a62d2a145c5090d6d07de256886283eb0efc5f14161964632f40cc8b8e82bb07e40fb81f50ea5006e22d872a802f07f430388868023005c381801b00221afc14584a9090e122c09a840b02ba1bfc1ad812709d1057620580110e060b54245801b026a121c1c9839110be005c0ae838d071e04f426686f3024e20342cd83cb00b213bc0b086f70c020c6431b8e7d0ddd13be0ae85cd0c8113a61c6839314ae2ea2266c40b0e061afc145848b09520d6c2778daf0999102e00887030916121c00b84e9071a0e3c36a840b079601642a886bd0db60892277c01702ba0e341c78e33081637fa16ac703090e1afc00b815d0e06006c1c68011071e0e441c984ef0dfe1c0424581350daa049c2248a53170a2ea437d859b05aa10941e58bb31b16363c02c856f0ad61f1c37b44ef851612a435f80170e0613d400d84e909e60e342778011071e122c09a835b08160f2c02c86cd0aa21b443698a4d0892296c529440b8e0613a4008852904490d6e2188437149a0d6c37c82d50d890d6e2e5815d03fe04f4093872e85170e441c68017081a0a4420540178e06121c1ad842f02ba1c0c35f848b078e1bfc36a813d024e110c36386e703f6057c30286031a2618f40928ed10dbe0a2c00b86f686b71b3c02c8443002213a4364828b0dee089400bc703002e13bc190835b048a1b02367c70300360e34008839309160f1c09a8a868d9b172c0ae812713d91b2e1e386c08d93057410285a70d9119061a38d848bc7173c320435b8e06174c1be834f06b510b62c08ae682bb05745d0842c82bb1c0c245815d0d7a05743748bd28aa3080c1c783910b96019c37484370d0e2e9468986cf146a03a2216c703090e178c381848b02ba1b2c36a86bd00ce10dc10186e90b961a1c6a3868f0d9a10b43678ba50aa238522f1c5e30db2122c38146d982ba0c3436545e386062ddc37b415d82ba0c0c38187e90bc51afe241870282bb0c0c381801709de057435f830f0516091436e86c18a5209ba35fcb3b06b6178e18786f686b71c0c27a801b05a627a20aec703167605441818d8b079232c40ae858714421afc37b85d30b39057602c8703090e120c18486ed0dde1b0425f813d03fe2cec375835b06060c3c093828b0dee0574372892b0c0202e42f186d8996305445e9c01b071a00441c981350d652e9605d84331ac239ca510c70309ea006c11782d314412cee1878b3a97432e8438140bd856202f25d0c52908861b6a5bbc7e90e052cee18187030dee174c1a7837c8dbb0c2418886dc9667009437a4b2d9652118c5994ae7889211da36dc38d071e1b6a52ecb2d08c62cea52dc38d072611bc6674a5788c62e5a529c38f07220e4c5d28ba908322e82320c6411d39293e0ff8cfa949b1af416a86ce947b) (ReplayFast.packedGroup 6 0x6442a1428b810a14bc14548e5881e239420a40a389da028a510c4951d7d27b65ac846f184123d66108b5908ca30a2376c01313ba1bb400d449f8fd6172c24f8eb9136612bc6fa86430f011fce6f38c0b0fe51cb601889ed00351be637c88f4855f0abc15c87428df30abc15c8740823b1cb437c811c9423155c2154a0b960e009c5ae49f5991615bc643449f856e27d224bc49f092e10324fcc2ff078e39aa4fac2af104127ce75c82af0f9120062368cd886df0dbc6c28a590c7e073c517880093db1a5c6d549eb918612324f0c8bb0dcd25ae4b58c1093bb003c6c449d98b1224be28b84ee81f703ec691892e8ff70c6474746ef83aa06ea334c1ff0cd1131e10384c683b715f40ed45a189ca1bba1aec03706b901ae0a1806a80cb168403240fd844e03f2337c0250cdd1abe15b87fa85030aec3574013801a004a0c4c189050114e6278853893a732b42378b8e893b127420741a182fa06824e8c6d505f9224e36d889286bb0d743d649cd806e33fa3c7c3130f1d272e3f1834d10b1271e5648c3904b2330a3dcc7b9061e0c143ca428185020d024dec11103c526ee6458c1f04b22ad24dbca911c4523767588bbf04a230ea19fcbd1183e093464542cb993a2374613428185020b2c19f44f589ea210a489c91319aa170a4d9c7cf0ffd072e0e581e8935f0fcc25149a9891a12e4226893a934716241e545a98eea076c22c4123827a07fc6cb81230b522fa24cdc46f08ce32ba11fc227047e03f600280fc81132fdc61b8bbf1866022461a499583ba025c36a490d895e1f123d3c311061a1e9a3efc58d121914c65b182e1182d14460298510895712ac3ef449d87c2127420a40898a62022420c8a0b122925f6020803f17b525e6043828b870e0a2a305c8090c161ffa4b6c0570dd525ae1708b5a92c722ec17e495b87921ba2133c1e504ce0aaa46ac8d5082925562588dd4929f103c20a89478962150a4a1c8bb06012046408878e927b092c5a54773824e04a43b943438b460d0a49ccb8308de323228ac5150b3a161c12240f183b207ac07849359a6a12321a8c5d306a1247600c80d092330d9c15382a9009a2462288c3cb0906144248cc0fd0485244e23785c28f731ee43d245358a6a168c27b41cb8396163427b490d87561462484c83308ee2142462c8c500c5113e227848c920b12ac42a490189561da247ec1ff0e1923e606d8d5e8003036c00048e5892a150a470c10f1af5237e577846315e52356107840e919b11b42378c90919311a45c348bb8b1e162c27b48af8b4a22ae0c784a4914f16542cc81e8913f02340684893840e06ea447c89512ba3af44f1467b8b06167232fc16702da078a31cc37b06fa075c6f845338cbe118c67843d39646037c06d8ac485ef089c00283d305ee14cc27b45c78b6e16b42ce45ab8b8e0dca249c6391b390b2e16584f681ef084c07b417585e224ca0b4c16902ea078a23ac6eb03c511ce084801c839b1a1434086750cf611cc23a85ab039a124a443c0451bc51c1609381290e09220e2d2885e90f307640f580f689431694250486d8dde13da432c38707163142431c3d305a1217e29f83e0906f169425248078d6237046bb45d9883217623dac0f7137e045c060418d831a1c9e0c4801c8e27008473846e983ae379229ccd930a72103a028c051009a078a35dc4310e25132601284c88b8f0964283889e8b872e6c22f84691731024604881e286a3161c6a84077841606141a881ba80a701dc02945bf80ee38122ddc0771da516ce03b8a628a6701dc299459380ee2732008c077002103ae03b80ea8aef01dc5d8457580ee2382263c0770dd1131603b8ed4898701dc4d143d380ee15da132c0771b69043e03b810e845301dc35d41ef80ee164a0f6c0771a5907a603b85c683c701dc0f741db89da15d418082651b9906fe26e83d2823b10dc400410381ba1a2a051c4e70a55027e1aa832e80ef076c051834510da1c9c0818077013e078c1e083eb12920474201894f12aa086c23381bf09860e2474a41e383b6028c1a2886d0e4e040c233846f0f69028e26284c703b621b40f68d7703c607a405141ed820626cc174890483c7078c0f4c2e908ce27820f1c1db04d621b4349885f1225076e08185b30b8616ec0f681e9098e076c0f185bf098a26bc6bb89d30716201c4e582e91212028c48b87c711260bfc49c82ab12fa389410d83411b7a0a2414389d113b22334078852d01b634e43a582290e85201e14285b3106e245c4498103135e21944848023098a131c6bb89d301fe13ec14688cd0716170c0f6895b051e27644be82a9001224e4131850f100e0892004c085043a00fc00448378b6613142638103135e35dc4b689d282070b7c1708102903309bc349472b824e1c22081c5b30e56040c48487278146170c0f681db122e09ac1428883051a206415488fd1176240407882990496036c3934103843e16cc71a88d510da274c1c58103122e0a3c3e38893051a0a144ec8939119a256c4be803f00420214004c00910dd20960058e1a8e5724342d989cb1bda2354486470b8e160c1438645b392c613ec48b830303da07a42d981db0b7e209411382ff106e358c6a582db05ca1cac14680f110ca23244bc8863111d219603b8e41013d218e06d8529033d1cae18180370b7e07a417f89170b76078c4d981091c4a))) (q (ReplayFast.packedGroup 6 0x33d40348d2b082a36cc3d38303085a1bb433684e5059204cc2738011142e120c7348095015e045c4f940af9bb236dc14289b313a5025612b8611175901a66958069006233d408a83b9015e02546c340af9c5e02bc4f98133022f04a45d74095829e34ac6d98069090e13940188cf5022a0b240f98133175e1b2436182b30ee639ac4df8d2b006233d40088a17079a01640c58095022d062e2e682951b6e0d142a7836f14b21e120a7cd2b006233d408a832f1b0d01a66d984e51a5600c408a8a170026006c034872d00fe0d9c274849d082a251c10c41158022310c50b8db309ce11bc234846316c6318445c8c5e80231a4c1e48011142e04541c1814f1cd6350425d8a4901ee030c0c5414f83fa053c1dc8011022a0e0c0188d2b0d2e01fc4958045104a085c717842b085a1be210bc11d11aa09245a541fd802204541c18a17042e0f5c49581fc842f004408a8383142e0bc40088115070627744c88d2b12562354406414f802204541c1814f018627741dc8e2f042e00c434b807f1256011c022812f08561d642168749146e10dc40442178186105c10b414f802204541c18a17029e0bc67358d410976292407b818b8b5e02fc6958415109e00c46d9818b018224ac1a784e509ce27e41f088d5059e194a0a7c0110706285c4ee89910ebe120c5294115802204540a783b905e219b4695842d0f4e3412178c14f022a285c6958db309ca105410a82c905e236cc3d384e71a56120c73485690ade14ca178c0111a5610540998a17041e2032164cd71017e13a2162cd15125a20020a7c1150022053c6958a350f4e10b41dc866c829f00446958db309ca139c51a87a7142e120c20a8e690d66053c4c8411580220ee408a841700d20b14018807f008a10b421542c58f4e085e6108b03184600a41cb86450bb6118434b8bbc822b2774008811512c2085c2438991023a049c188856f1711085e08a80110f4e34ac39688e5114a203208ac011058a121c08e8115042d0b1600887a7042f34ac51a42098aca30ba0a7c53f02650456188830d0e1a10d43cf4069877238bc00d4011942e004408a8d4100d2174c10980f7017e0d8473589bf117e16541e183b90a7634ac6d98c7310f104560088069090e174c50b83c3029e04520fecd2b11d9045603488a5142e00441b0853b0786166c2438115002604741f08d2b1b661a5c20a849508a1064e1b08863059a291c1684115802201a42e98a17022a0f0c0a7c3d71a562624476411593ba004c008806906c2285c1e1853b13221abc1f04071891a053c2d44069802201a403880c3818a03da038c011142e01c470e8d6d0baa085c061407193ba01a41dc832d142e0f5c246814f0b2216a2034c3c3065a00441b08a1700d238746b685d5042e12043ae81151cd601c407b80bf07e212c44aa885f128a13c40f4845305e61ed208ac0111c3a35b410b85d5142e030e4ee801306c200c42df8989069e064a034ca1700d20044196848d01ee02fc6a080711cd60ee42c8847f0182113408a83e10d9e230a034c3b907860cb450b80131a5636cc20a84e514420f82008c91701860cbc193858706ca285c24b83b9041239ac0348071058a03143368e2f00223ab47608eb906020f5c09083c30eea1d6c0fe8bb8858b0cbc243807100d239ac4df832706ca285c1e18483022e006405f83df1322115400888ed03fb0fc42b78eca822f0cbc19383650a76120c1e1848700e201a41dc805907c2007408b81191c2e12d42668dd1068a1fac76085cb0ffe07f44024117865e0c9c1818701022e0bc416482c506b60d5c4d9890e86b71bdc24f855d06b508261dc801b1c5e082224bc32f064e161c50b84971cd601a403884c5015e0f6c00e83c3077219b471781331d5a0c042ccc1150d6513161978327142e0f0c24184c500320f7c4c88228898b0d9429d83c30b3213143578e171a5613a2357ca571069125e19780c3142e277410483d70786120c452822988aa1aca104c4870239076e16483008187245c34981db064e0d941978487045226fc735806900e2125c70b8209002222fc06186af0fd5125e0ed832f090e08a40388069064e0d9424b80c51405125e0ed832f090e120c114807100d20c9c1b28497017e280e0088d2b0d930adc65f44979cd626fc50b832f064e166400e84c5022e0bc422b8d2b1b6611465a5824d0ad214ca08bc5990b0e0c0408b8495092e114420a80fd0ded08a650b832f064e0d9429d81db0772004c00d8e2f006234ac03f84e9093a086610c8228898b217c4a284c48b5338bc2d4847e83b71a4c1938365065e285c2418a550a7634ac0ed8e17132236e429fc01909d1076e73584150d660d9424a86c91cd2293c45381db0032280a29dc53b0a7e229a52bc4950d6529561978483142e27744528a539a5610543598a4f892a1152505ca0b005600a45754a179a56285a3d3c7a70f0e0c3c3fe4a4d8ba6262235dc6bb0e1d291e6f58e6c8ff7174c2c387fa9397272c21b8431103e1d3a520ccbd166a065c5d549db93b638ba4f9c9f3056e3ae251bca3714770b9c5b4487990f21054207866d03d2126c1f0453989d6139429c4a3784a20b9c5a04215882a085405f8954946b30bc6138565185906460c88294945f30745b5419183223962060c0c101ed28962158a238b7a16e42bf85568a872d6c2378c308323) (q (ReplayFast.packedGroup 6 0x6943ab4177864e2764180416b82d6097c3978177090a06041144349895212e4690834882d70cbc194816b090a22ec180892f0dd90ce627f83031c2e05cc6b18037129a091c09a870d020e0424085833b0e5e1654241831d0a961d542bc85cb06720f2c2b884d1074e0822268c57909ee15fc2d284d112021c040d2c0dd15f22c3c0d28b0689a315e42cb86ff03fe13443428603105a19a22b8cc4318c62a940d28bc4867315e42a3842f07fa07040f8857106722082397c72f09191cb624f872c8cab232c32a475598762a7c61881a5177d1cb668f8a9f17ee30c4042866e8e3f29ec1708a9a8e030b7c54d44c58e020014139897f098a223a38ac1df03ae06ea0edc32f0656088412f8a3303b51c361538691054a16f42dc855102123aaa140c1f705662164140872083b71a4415281e503b61542380c36106c613d237fc7a9068e1e7237dc0870cdd1996279866489eb1f3c27a4431886210dc3a74349869210dc2cb87568d7710d442441e98d7610d43d740fd81fa07a2377c0c90df51bb66cc89a28ae30d1c2f1857110291b56218871e8d9f06cc0d681e28d932a1c29d896516951abe00689708cdb12344618591127503f607e85608ccb371c00e465f9c4a342c2bd876a8cab1b541804653976a065c59e45bb810a1322210c2cd0b760b3c08684211cd91846234845f19ad17562348cb28b8711a422f8ad08af321641a38844867b34843ba833d067615e451845c1913a2e422dfc7930f321e8c05387a08b531e543db879b014e1eca2b8c5530ae116463ba8d210d6115d66908e288abb1dd44c086b08aaf195421f453f8e4210d43ed41cb8b6e16f42e081ca842b085469a40b381661bfa29dc6111766118c5ce45338b4a129a047c08f0db514ae46f846f16551336095812d035a154432f449b89360702262c89512fe036c46744bb983e2ad406d8b1889630b9c16d8b6e89572b0c06d8b20805700ac0128a808947215c182883887a70f4c06f80e114d5127e5828c3701ba2a7a24ec8bb1b9d071e0e38c06816702cc05481411afd0246046809088531054214840e86270c4c399449b9a0225b224bcaeb01ba2d8a248c81f0ead115646688c91701114e0f2899488a3118c56340c385be0ba45b640c181860302189c71506261d520a7c03519e901a6034814e88530f5c25c43f589f614aa1efc03909850eb621d89da80af0eb402b43d1892203ea1bcca691d4a309a1b7c8bb05fd0d6e5ae82e11825069628388b4818303043c3414f829e069219cc5531ae90c1e088834085f3043416940c38622030a179c34b108d0bc62ab842485931f8421b8722856707dc255421784fa22ea104c2090eda10d44344209886210dc3b041dd905e214c42680a7107d04be1d383d0822f077437740e388523682016c2091859004e20284da80230044009802d19e9012e21b86ba8027012c009407f8b4a128a024c56518dd004e0248013002200b44ee807f008a0f0c1e38483042e174c4c4812f01c60a4414382a5022e2eba071c5d31312277409780e2843315945b54217802200b44ee8217016a04c210bc01309060f0c4ee82b301c736cc2738d7b0d650126008802d009202c403f40138d26004c025c0b10021004e0258011005a01fc10c8013065a012414686390df1012e1e38011005a004c1968219070601fc02280490096026402c821706f60df431c81f10b6210ac1648749102202e40718d130d0e019c40483110f750b263af8c2684330864159c011005a01fc024804500360a1c1524219878e1e9c009832d002200b403f8049184230b45de804b1846309c05a882516b223a432285db122a30941fa8208802700440588011002600b403f804500920a1c15286f8842b1f9c246407185a639b42ba4013802202c41b28011005a004c4ee807f0daa012410a807105f21b9c2d785bd06fa0d3c2ba4071878e36cc27384e500220a1c016807f0026277410a8217016a012c4128d6d00920acc17982d31a4201c444380890ebe0862038c07107c10ace0248d6d13d508661748b62842f0a340084215802200b403f804900261b544ee832f0f4e218417c86e718420b4c2db858f051a085441286f716b223a461786490d460a1c34d8bf4842b0044143876a821b04344de41fd922611b42e141a58efe0c143c04011878e00420a7c3110ef9045e04a8116822b07b409a40f7834a0b4c19c829481870c1c3cb40c186220c243fa40bf96b20b8460740af91ee2d82034c311061a0c1c3c940118d26004403480f7017e0d840618d411cd634ac1dc8a17006236cc06084e518e613a41f08415042a235424d80af0fd22924514848c815f229c4d4832c8023245c00840478fb22012008c115077227740098d2b00d200440238991006236cc34b807f1256139402280af029e00c46d5818b850a18e2023c115077227740098d2b00d200440188db30d2e01fc2728045132202bc0238e2f085616c44c4814f975e045e38381210e320ad43e04047822a0ee44ee8d2b082a264403f804709ce1394181801300d20d840088a17079a0164274849d07c2255445085bf09360de41ba811718e63a0c0f482f30325045e3798deb0b7a153c169847f06022ebc38288090b961fcc3328782815f02bc08b842b0b62262404a411789d20252057cbad049a2d2204ac2b90e0901a608a83b90062) (ReplayFast.packedGroup 6 0xaa206cc0d9047616f437341818f16153a040c207016636540c0807380e60202366c7a71a66341a0e5c5af039518be61584691841156e3d3855a8c0336640518690871f093c1c744cf8406133a2a7c6010a9d170e2e1862e8d932adc2318aba8d5313d419e880c896312c435446c3983e0b7c607468f8d860aec382460185ca0b9c5ad455b826624842a7cc1f05d22d62086c10d059913f665e845f19750e9e1d3855b0849127e0c1809682c30a3c0b0439b97fe19fc62d428188da117c5d4416182c2121c24f86711d8e00ac20383f907da058427e839b0d2625241448269064a0a041c081f50b1a1c9421b87e28503151c34882a70e7e153c6ed806509ea180414086688ce3100c015466d8542372a32ac2bb1d25194e1298b4082c30a3c0158161093e100c763840707f212242bc82c983ea0b242c646019c3e08222d5c591067116365b1846d18c1076e2128427009a39da0b0c02b0806101c24f84fd051e076c763878b03ea1f92091c12302c115b66728467175514ce55480dd16190c06633846716cd061e7168187060112ae554845f154d127e147849e814f1d343b3874b014e1da224fc02b093e05cc0bf449f893e00ac20383f907da100c0b98039026604d46808107038208341d88427088b0824222449f805613f4144813f07011116630845f18bd10c600783d392a613b44c543438d220a940ef8342877f163437b41ff88da07fa1d5c1790755063e0c78532875b09ec39f402b80560eb403e8d2a875b00ac1d5c269002101ee03d807900210abe15787ef056a1cd21c0ce6f1035057e3488ddb0e7d00ae015859b02be09ac1478d6d09120cba1bfc24b15050bbe07080df14d907c615283bf054d057e015815f0b360edc35a80a31bda0a241478cf5001e07c42428d7b008e202a163c3d3093d07c6336832c834b0b1c32a419b953e30c424f8e990d15058e2188752811b023402780d082bf09ac0154123833606745784117801633d2015c11700560a3c6b6402b851e2b74148802a808f1acc49e8a868057045c015837f008e21f421b876e808f045c015804706fe21f2023c11700560c5c6d285c9112e0dfc3b7854704061354343868f1c56202c15c882b13fe0eb4435402b822e0c0c015842f07960e740d286cd0ba60c842418989070207c40918437008e1ef4090881d02be1804338883b1b3a21ca023c7c50f9a011c3ee805b02c5048e3b687250e2e048c3b341a58056066621783cb091a0e943af4047886e1dda015c1170056174c4c483210d9a0eac18181a507fa120c02386c90e0a1c9454481f50ca609640cc8af4808f1cd43c487c5151207d409080db15ea15b402341a58a8e0f2c3148289088906660cc819d172500ae01583ab05de3b1c376880a80570eac177828904be06942a38ec7088a0ed412382f30ede19e43aa8b9109562b244be8d3d00561bd2222c5ab088a1c123acc69102921cfa334cbab0cd21c1239fc55105490bbe1d583fd07960ce414482ef0b560ba44e9473d84160eea222c2e9088916ae5d68b9716a62a145a48b63004a16ac75e433986722e3c1708c7887570eac08b8361006e04cc1058d0102290bce17987e48e3f08c400e470190f621f21d5c11707fa0f2c09989890b5e16b42e9848d08f60eac37b816b0afd16ae06d8b370b562ca2376c6790ca61c8c364c2b91069194e4e38a8903ea09643294047808e1e2233cc7e5095e21f2023c047101119be3378b9105be2de2337c2e905c231ea334cc61166a036c56c444587a61cb208bc11709121112304c6ab0986247409b4445851e11122c0ca8701b614aa2bcc85b05761dba298ca9f18762efc1298754888b0a442228117090e0cba222c117088a088408b8531041a12dc23cc4791d8d14c62988289022e151c220848702661e2c396857189ea0cf4359453189fe045c24381da8a2339bc24844d1896e070a249cc4508be311a071c0e3079511e609a81070381076e14481da8693001c33741178512045a193c62f01b6297208bc2911b5a0a3c08b43019afa38b42768836857f11ec22b41c792660f2a0bbc9d9064d05d623d8da0827f00dc4a6870c822f13fc08b813f0b2205ac0bb83cb02ea0bbc15f845b0a562a1c29d8b4b01b600fc2838ed90bd2346c11582990ade071a177c25f1aad0afe1b383cb0d220a9415384ed03be075c06585111cf2076a0bac39d057e0c0c2aa83a502ea116c39e852b150e2d2c06d803f1db217a468d86c909260bba0bbc16b0b220ff40fe416b82e6217209fc16b079605dc104839d060615541d2801b0e7e1cf412f83010e6e04fc6ce86790c1219a4384848b0f1505de0b5817713a60ce616f82e916e90c9e34884ed09dd0c0618d831d0e5d05ae0bb842f076a0ff41f381c302d608a627a81a5867a07f20b5c4ff0a8e0c0c0d28483091608a4110825f0b820c0439f873d0e121cac0b543018d220a9415384ed0196153c4578280845325842e0812703ff11a45c641a59242088412f878b0e5e01ac34882a709da153c45782810b8105de27f8303023205cc6b18037129a1c34397873f0e12120c18e81ff0e7a1cdc09e858102be18043388479073a0f2c217816b8b961f6208bc339022e16443594117867213fc2a383030a9620d425483fd07961cb42988349143212d438f85790b2e05ac2ca84830916045c0bb824704be))))) (q (q (q (ReplayFast.packedGroup 6 0x1c424282890442225c0b0807d048e05441da83c507ce10ec137803d098a020411986f7018e15e42a740c7826e345c6ed84f50af230cc54f8041077d022606380890d2600aa063c08906420582044c0c7019202244fe84830916121c091828905221a4c0e184530a9e0e042aa820913a5048e1de82890522070c22981fd09620f9c40340c7819202244fe85290916171c2168487035a152c2a68ec70cf60a2414880c707da0f0c1d884250d82083409784ed041216442508123056619a2097c6f7046e04ba106c339139612c2063cec70a96114c206854f070234cc2aa80c707c215d425841ad8192122c04489fd077a1b2c14484ff0522070c229854f070208cc2a581fd1b6212c2064ce47011227f4294842d0916121c09981ad0192101c1f6817f1a02083414482a907021112064c1ad09161abc0998529085a171c044854b0a9a02d42c18d031a02088414481351c9e0ea4154810702120324368857f077228420d6c48b026614a42168247011227f41de83c70d9608841448291026a393c6818d01002a042430d82a90702091428185c3092622d40d64089811214a44fe82fb10ee153a17dc08902ef14a469240898a9a100c1fe89fd0906122c17d808900220f2c14481770036153a044c2fb090610b4243840307e20ff420489fd0a8e0a2417f84b91a4213d425283b904c202241538380894b27f4360872d01c60e0217fce2705520e042a742fb9c8e122c241842d0b8e152c2a685830266100c1fe854d096a38b411086af026a041408483a90afe1bdc17f82fa89230a7c44f41f783ee0aca229c1330451076e4f781da819b0334700433f80f62b72004c0210011061e46e833e8103114c44b8161030100f603e8221112e091c0a882070102061c0a4803d00d61e2c1dfc493166612aa0d6c61118d906960388489112e058403e848507e20ff420181a5097206b469982fb0dee019414482210e7e098c04941ad80e212240d284b908060ff41f8889702c201f424282890442024c69083b704c613d43c58088834b100c1fe80710912225c2eb816100fa15342a5848501020efc0b3812d035a04ac14480930a460edc1c88263060e06943328e250ebe31d2159c2b30fc5114e0b68608877f0d9c26680808753152c1b7814b046e1bda1c8c4f90149061e0c384e71af90c1e29a876a85ff0ee434b851885f7148c137823301910bde35a80e285930df44c2837a841b10341d88424833307d42c681758a7e10dc36a853e82931bac0e0412f85a20c1c167412382462902038c0710d2601c41e1840707f2100c0978d6d02921ec40998107041a07020a4c1611d8e0524366818082930de4382849116fd04be03883b1091a04bc3d8817f020a05241df847e825f01c420383f9080604bc0cc8174842b038406f8a7083333b1c144825f03e23a6c1644175825e01c4201848d07da0ec41e1840707f20df41bd82890a9e16b42d881d303ae12941548215038e05d2097c07102c20ec41fc81810d9a38bc17d4097820a11fa038c0711c8e01c42a680970882120409986af016a08341c884b70966370c29b840d1ae638b42d785ad0b6210ac09783a9139a15fa04bc0710056025c6b78132812f01c4015854d012e114c1488289006e066438686970af203f20ccc07108a600ac17f807108a600dc144802b0332197c17b445380e2341c01b819980561eac49a40978bae01c4015854d0a9610ec1fe83c7078a0f9c200826f051200dc04b81991a6608cc11886f70266340432f849f055200742de85b91d550bfe68682f78f161b0a0ccc02b0f1618ba04bcd070d9a22ec11b86ed0ac20bda038c02b00e2025c2fe829109a2156a04bc0710056025c1be837b0b62075c14482a90df2153a04bc071002200ac2a687a705220a2437a80fd00363a34300819880e300ac2a68071088217f404b83c905220a24110826305fe341c1bc8181054a057c71384f50e0a2dfa04bc02b00e217f4240844105220a24110809300de0bfc68380970d5227d460f42ff805601c42fe8d330301024e2a3826f0796015428b83af09de1bdc049814b0489025e10683ba80e300ac337828900e20df41bd85af0b6207540eb82a9012e0edc131842b05fe114a04bc02b00e20df42d8828906f6075c154866f012e03241dc842b08a7153c0e382fb84123a320e3c811056a1d22064c1c704dd025e015837d05120dec0eb81d503a616bc11082910a9a152c17f82fd046e36c437b814b012e0fc40fe407184420a44337802b0bae01c429183c9076e098c37b80c91a0e05d61bc876e81fb30845818bf5153a16ec61340c98a9a152c69981a480e3175c1108289052219bc015854d01920ee434b80711a0e03f46fd815f1c4e13d44fa854e81fb00ac0c040719a6601c2064c5d704420a24148866f005609bc1e580c91a0e24cc2aa817510190326015826f0796145c37b89370a9a152c2a388bb1a66052c04980fd1b4215ec69a409387b6371c064854103063a6c27a872c80e315342a5836513c222ec0d282ff05f600644cb86f708a601c428c85b9012506961b289e11176069400c899700e20bea337c02b07fa0ed476382890dea0df41bd85af03aa123423f85910cf219ba37ac02b07fa3b1c1448401078e08a42a7878b0d9a2dfc25d87048ddb114c17e455b865e156a2c9c7ad1a1605142c945598ab2) (q (ReplayFast.packedGroup 6 0x2d3c2cd8d988a7b245c6f68a8d04d6053c57b81bd16d6036c12580a10bea0edc2f5853d174506f6135814f1bda245c0948a8d15ee06f406d8b6a837b37b4094826b0d262e7c48b8a8d16d606f45a7803f049628e20decded025206f41db8ba2837b37b4094858316aa09ac291800b1b9615fc3498917151a053c57b8b95033a2edc5cf8929073a06f42d286fb174d16961358523001619b4287800d09f6220c0f78d98837b06f4717458384d6053c2bf8271052915fe135814f1bda04a457b8693173e245c546828516d62d5406d88ee8ab30f142a04557878a31922a0c0db01c22ce2284c3b71995133e02085090496396a265c25f0c51129e21d8e2e864b096419244a580821292248c3e51069017e06e80210be217ec02f80071a750fce1278b40834701040d143898b720fcc73d894483f714bc010869483b707ec26581da84530134248418187120602102c24309da138c2ac823c83e7081426581f300f2133a088c345045103de08880f68833155c23043e98206001c26443d18072345a052c52701490e8655580dd18c50d2600d802b06f50c9606d82768347021c01080dd0346350a13bc349147106fe4fe867c837b0f944f741af91fe11944cc41a983be075c0de41a38c9e176c0208419037e0e820a0c5b912be2512073c0e71942118c64840e788d2117c64740e384be35ba029c0e7051a014c44b827680a7014c13b40cb987230641998bfe80a705cc1468053019615fc06340cb80660c94146805306e1031e60f82db1821014e055838101ce0a1c01980c700a6077c083871f0549031e0b6827680a7039c1c0827700a600cc0a082871c1e155414b822305220a34009809903c6154406581090216031c0d4826304c208cc2448485091606bc0d180e307a20fbc1f48e7887a30f441fd8d8687a3129c2a08567192e328c1e88c028a83325422e8ca4894f329c2b38ca881c710141f980e2835f16944d784a68347067c25181a305761f4a0d4c28701ce0e0401982230e19068e0cf84a3035217fc25187d702c6068c42041a986d602a674487d680a7004c0d481af01521b6c029806a81cf09dc0b9857f006633d42458171051a38ec143829101321504073837185ca1b0a073ca9f183e30ec12d87fd0e6633f42e6837101ce1fb42aa88028a830a3471d8920818f031c06585408aff00cc192c0b5123507ae32a871c81f3321416d8c7680270264009888906ce0d8414680b1070225dc16f897e80270c9400981eb03b20fec07c401380260d9c1b0832500360fbc2e281eb07f6264c3108208864b15fc1b08365064a05cc19543258afe0c9413b40138b6a07641fd80128aff0f0c0028227078209ba16bc2d712ed15ee1b2836706c2272433e897e85830014160829912ea159c4b942c186ca0d841b387370af60b044e28567138115ee1b1836706c21ce44094577891620c22bac2530c322592150c27b054216f411086e68adb08dc24e456188ba30a22adc0b509d106261a981888a9b0b9c5b540e387fe038a2a0cdd70ccd14fe1fe8294805f00bc0b88e748a7b010476c453784c6045e08b8dca8a6b03746b287511db114ce19f803c8a4709ac67a451980f600f228ac6c70f5a267a281c0371c9d13f63778dbe89f315dc103848c89270ba4542445b88b6078a040c49308d20202277c087124d134627384e312cd13361c588b688930c3c2f141cd8892073207ac0791ba6004407a40f980f2004407c44c5862238ca022c04501a112ce730848c89573adc62544a580c235e472944a18b5e263a024c56f00910a06140856c893f15bc679449b8ace2b8a23eccc10919116e23e88e088a70e1c02085dc804f00840138a7a845b141c11644458a5e2fea206ca510a3d01e603c8adc87db243c76143bf821633da1d4c5210a7a07ba1c8c53b04b22a1a19dccd90ace336a165c2cb1b02318c1288bc486732da43298a7a860f021c76d42ff9912118c64242fb895e07e20e5c1cb08fd0bde1748b9e847322dc32241db8ce6076a0fdc673047207ec3a942d598ee0b845c642b3806a089211cc67303b61e9210acc09010a2cba106caeb05c22c02101c3a505e1058e0b184370d75076e10188fc835b2a8406e8b0682df05bc00841a582f200420cdca8705aa14ea0ccc253178d06061c28387198d05862168e370ba6075c154851482931efc184883c825f2434404403d851e00f2091c01903120a0a05ec6811aa602f2064c885046e36c2063c33b11961c9a049c0db15e1022610a853280e304d47278096807b01c401e869280e30a2401e8d2b019200ac044807101661ba40638489090a38ec01e809307e2102425c8d2109ea0b1c39a854f08b60bdc15240c9807a391a063c08900e2121401e83c705120ff40158e3b0a9a358c0598093805608a40fe8457096102062318c66807b0224038803d08061224148822105120fb41fc889702c201f41e083b104de020437480b3084e15e40cc40818dca225c0b0854d02da02042768093026e345c00c8ddb075213d40ed820909f9024e37281610a9a3404183849f0256109c1d482cd041231d2040c227000a153437b82f1046608e40a48608807b0a441448221011201c444b816100fa15342a58485034a00f4049839104c60edc040895b054a0602040c15102da059c386849b026e376c27a878b033500f60448291034a) (ReplayFast.packedGroup 6 0x61e0068186849b097c111822102bd0666002820708e9061e00c83ac82d32a8422e8aa681ef021c2968eae808b091c0cc81a5048e0664008806d008a16f46e7842d0b621a4c1268171090a19dc161883108ae23d2022c2470332011400882a705560a1c142827904f6077c0c38e3b112613d2045c48900210116123869303320f1c00282cb051e0a341278199006209341238011008a022c161822509ce03dc0b485990ddd022e0cc824702e20042022c199048e00440b8824f05960a3c14681990062091c00882c3044a139c07b800500f205a404580448597093c0cc824d048e00440b8854e8587093451b80be8583121422b42ad88761052126c247033200440bc824c84a30bac0e2424d848e1a4c0cc824d048e34ac1288cab04922fc2128c251049a0b041248be515fe00a41cb86450c9a18942fd82c3050a2eec13a82ad1cb90b0e1728bde8583091c0cc8251049a004403c8c9317aa2c7401483970c8a18944378c03050a38ec43b425183320934123801100f2014c128824917120a34174818684a309340cc829117e20f1c2b482ca849b09441264273840e0eea128c2471a560662126c24d04ae093c2b38bd6849f066412381a48333093c0cc825104aa096412589b708de2d3401b846303ce2fba128c24f0332094454b8249136e09cc2378a8a84e700dc23181e715c10946127819904ae09344db846f14ee00dc23181e71529093e0cc8247049e0964125869317c9093e0cc8247049e09343498a92849f091c3498ad483330944123869315be09cc128824f136e00dc23181e70331093e12d824f179106660cc8c6884a3091c3498aa104a209ce237833884a3091c5478aab04a226dc34980371542118c55381e782e6393a0f0c25f09a20892091c4f70506168c09141d98a662e545ad81d90ace2e4a0ecc1d9078a2e3a0ecc533172a15a45ad41bb84c636620d7c0f50079065e221803c82bf09e40af417b87fe14fa078c5070ae9034e118873e818f0dc4063402b984e0b9c5b1401398c61414627400982521dc2002c005067e0d9c1b08380800b0024002897b0652268419f803d12d2269a002c00513420f040044005800a25dc35382e711fd001600282510a360c0c004822706ca0bb4015801311820f0c1de826f111603c449f87288057001417680d311fe0014128851b060600aa069c3c3001100ae11381e703b20d94137888b02f6226a004c273005600244bd82db12ee22f435381ae80130eac01580050012141c139888b04a622d2015c0090a3600ac04c828711120a44160802b0012065c14883ab000a093413980d3081a159c4594197805602640098889050e00241468291032e0b0a015c1e1037601ec01542c38ace279a015c36700560a2400481e106ca0d84161836706c2006c0f0807d037507861d5802b001200141268273051207844788867116507862b38008805700ac0dd807b005607841b081bb00120d941b3807d007a0b0e33e856713ad07861b38361003506ee004851b000a089c1b3836104de03c400d402b80120eac078802b0ace00f44ba402b875606ec147802a8377002400282990a0e09cc1c280f1037621fc31688b28377002428d8273000a284c06d8889058100ae0158294832f169447d82dd12ad00260048197037607841b189e306c213d41398009032e06ec0f0897306ce0d8c72c8a2b050e23ac0438195124d07860f0828706ce0d8c72c8289078a103a0f0c95d03c20b0c14a857f0d4e15ea0f0c099111202c42bf41bb801226840dd8ded12fe06ec4bd86a705ad065e0048583032e26840ddc97f11fe0ca428441978692001414c8583095a00240ec81e106ce0d84171892314be0a440dd88eb0056065c4ea836b0f910b8e194857b12520b8c4eb457b86c607640f08361052206ec27a43498b0612b400481e703b20d9c4f189e706520a44161834904da05ec2bd4583895a160c009836706c20b0c1c045838026269c161803c895b09c40048547095a004c14a44ad8a8e09c400485830652278c49184ad0132222416e89c08b07151c13880090b0612b404c88890b4a242c4e482d91361169600282990b4a241c16e89ac8b4b00141b2836706c20dac171880f05da240a2c1c00911fe25fc284c2e312f512b614a80098a120024256828d0586160a2bfc32912ae15fc4ac45838652079c0ec836506ce0d8400d826d02f61c2433e8127120d15fe002836506ce0d841768736895b002447f850905ce25ec194c26b0651002628480090d4e25dc6f682db12f5002600982c30d4e09cc1c2800506ca0d9c1b0828f1bda245c14287370afe12b400482ed060a255c446829901b61cea004c005135a256400488908aff001445688c6858701ec07840098586002229ec78b00f2341a284c2730a1200a44d0800506c60d84147828514be25cc437862b0bf2393472b4509851a23aa267cd0700f2067a206c03f004a141c20644ad800a228c4e2432986ca0d842cd8328884f096c729400180021d4438943d38dde109a17bcb1101ba319210ac031095906f605880528137245c13585230d26053c005800f003e06f42bf8ad7165e0bdc1428c4b1812085406d809b0be6346c29e8c8107a62f9c26785088a7b0b8429e42f784d61a4c2bf8ded05ee32d22acc8d70141155e2ac8b1101ba155a2bfc46f0a7b09ac6f684fb0a7a))) (q (ReplayFast.packedGroup 6 0x40608081d082d7159c54640ff8b12144c21540fb884a0f4c0848a2281ef09a40b7401381fe004c5b180f704aa05ac613821308ae11ec6278471154a055c0118247049217a407d85db04c634245e2416b81ee09541358c63057e03dc12f8bc504d6318c0b58255154a0ec420183eb189e319462c852d03d105ae2c680ff802603fc22b8c170586045e01b81e681ff004c01b84851c9d03de07f83c1188603dc2348c6081ef045c00980ff01ee15f460b816b0b360b0a0b5c0f7014603fa07bcc6502d603fc1e08c43002609545528d7d1ad622e4242848f18b206dc1b980f7161505ae07f83c1188611bc5b140ff84aa318c34982be805719d414c401398be004c2318c428027004c6328407035d004e1d8802b16c60f040098c630a0200dc62f838b01fe30dc142822517fa091c10e852f09c103fe0158b630a020b94613894d00562d8c01b8501044a0f0412a826f02d60b7c60b402b80560f04149402b98be095455280230232318c01582bf0d26252474583b1178a00f46278c6501fe2c2c14682e9186d03fe07f82e9186e0a141458bfc8493092455242558756309c16d8255182d0afe28d83cb18860a4c5b1803708c6317c0f382bf182e0b0e16d8c2684ab09545b1810913210a4e2378c4284ab0b9c61342499cce313a109c2d9182d03d603d8696816302c407a41ef83e605743ea41e984a6086c282838709c1012e02581e8832f252c6bf4049809231b2089c1131c89064e3468010818b2d640628b83032e2e2c0628b83078a392a062c0c5171610bc08bc291035d03162b48b58812b138c275856c801b0efc2e9859b1a96075c1c18ad3012a03140068247007a045c21584390766053c47641178876003204ac59b018a0034123855f0ba626243468011012a04cc08b82c314fe092c5a140c5801a091c3468011018a084c51f400d8526091c34680110ba60efc67a800f079e045c3fd8193001a026c165824904aa2a62006c247022e349434981ef001a0dfc1708ab2801b091c08b8cf5003e0034692814f08de0b0c53e8a6514ee29fc1cb86450c4a21bc16f8a7903b20cdc1b241ef848e045c67a800d1a4a1484292824b04aa0f7c6a7888303de2d0c1708bcc87bf092c12381171a4a053c34983df08de2ba45a380db0df50f7e125837f05c22f3a1e7c3bf0ba60f3c2cd835d9a960df40eb835c879f091c1df8deb0d1a004467a800b1a4a1a4c37e831913d21ac4543825510190efe12386930d1a00442e9804506a226242418133079e138c2738243002a0efa1e7c5d3008a091c1a889890d1a04cc3498011044a002c007824309da0efe6bd839086ff0dfc5a24293832e091c3468011007a35241498a04875b11bc62441c988ae07240e2439f8ade15a459f435d850a0a92004c127001108fe2ce85c70b0e08fa1a6c5a113c10bde2a082f68127125c0708092867308c426343338caa1c6a176c121069a076206bc3d905e1000e00180d68533000c30940fb984e2d8c0098aa5189e0e8c32b85e081e7141c70340ef825a0662076c145033102b62828bc280672cdc2b38b38805f00cc029807901de03b40568338800700bc1de8002805f03cc01780fb0532234c4fd846d00a6244214cc0fb005e03cc23483ad00a6239a07dc0fb00f200bc00180f30532234c48880ef01da00cc002429980f203cc2348463075a239c52580331c9d03ee017866b02320eb2017c00301e600bc1ff83e511e6236c29683cf0c9e1a84079802f0a9223ca001c0f30c0a03ec14c858505da1afc23783bf00050bb60798605080a03ea14cc463080a1afa07dc6b7005e0a642f340f3805e03cc2f380fb0d6e0a6623486bf07821af42b386c481f703cc01785e7098203ec23786bf07d60ec42cf83c10ad6263435e8edd0cb503ee079802f0bce03ec2c284c100060a2421e88e30b3e22c416f86368513042c4d540fb88c61afc07d859f08be0fac35b40fb88c61afc260898d0cb619441e086bd076224c42b540f3805e03cc1de8a07078a03ec53040f3877a0f1426084bf01e6280401483b5072e286c32286490bb61a8c1cf84dd0a9103ce07980fb876a196401483970c8a176c4988a0d07ca11a450a40c989320bb2017c3df005e0fe40d7402f87e60f7c01786bf07fa0f7c1f9802f11a627ec236845f122227dc08586bf07ce27c40438a2d0cc217ec3898991113100be234846301920eb435b88e7149600a41f38a27005e0a244b7402f898202144a886610bf623dc3898195005e22a2064c0c907fa0a2430340c981920a3c1fe843c8193118c23784ff068a09c426084bd07fa000c2c2833d0a960fc42cf867f01f60ccc14c86370c8203241ae43f38d8a0fe44c3846907fa26721efc4010812101c35f84690d6d0eb6234846f123d01a6034861b0f4d0ea628d804486e32b9424d8aa883430d2c0d04301941e01046f741158602045422f8b64822b11b41804005800a04521b5c00509f10d9e00283de86cb00141d4410d800a04321b1c0050d9d0d8600286088693001421042f9800a0be2028c00500a10ce600285b281d700140754329800a130a132c00504c9043e002810e83df00140f741ed800a07b20f1c00503c50bb6002845a85c7010459942dd82520762048c00501220a0a16bc15703b10b2e560824b17ad0b0e16183f314f50b0e12a824914ed093e556815716d5) (q (ReplayFast.packedGroup 6 0x174c1ae877280a71b5c3958e1f0b42061c2ad403180a604d43578031020a04cc20a81470dae06e41b18273052a033c077c53909d1010e6708cef01de327c5f685050d32010c68d8e5b045608b4606829705d60a140df40ef99c2394c67740eb8442088c117812a8193032416f865d047903264cd81d8816f13b4287876281630d5c27a81d8812f29ec51c8b5c80f3032422c4069826239d404b848c80bb14cc1e083ec8073006c02e8949051e006c02e87c707620f0c03480b109120a3403c8039007a04dc00c80ef13a2041c4cf82850b6e39fa03cc039016200f40b680eb00f203bc0bf80b70026055c151829f033e004c6a585ad09421404349823309ee15141ee810882af004c01c86ab048a0d841d383d702130fac0fb8ced0ace33aa05bcabf002502c601c80ef02fe04cc3d886af109e06c408280b1091a387426d85af13a2341c64d845f193102c649d847f0b5e004c6a58d07157d01a601c80ef07620f0c245848702661ec40828265016e186c0d881b5109e10441e6869300262afc71b87b90b961ee40348e8b03b6135434086631b92004c019867d1c5e05e202ec01b007201742808285067e1c340098e1706aa0e0202ec01b07820f0c40c401b85160edc00d4031806e11ca00dc0130a66249402e801b016200c437c80128037004c058803100ba042400d859b001a1a345268c8d0e0e04cc0ab4109802600c4058805d03261be202ec05d002600c4058838080bb017408482691919042602e8109034a0c0c02e80310162004c205837d06f6071c2d781d51d09069603e805c8213004c147826d19a6159c668405d879614cc1358c8d01620b9c17282db172e32b463f8053021226ac20a4031802600c4299805d04d6249202ec03100ba0694567405d8a66004c49280311bda2e5c0a78b290a66334c17082e918fe32b407682850496301a018c05d00620f2c6468d2505ce2e5a018c05d002600c467a8d2b124901766468e2f052e332400982470442088c145826304da2f840c38acf007e069c30f861d0bde3464319805d050e1cfc1528691054e07040ef838880bb004c5948d5d01b6017418782bc8517334400985670a66334a125c24b17c109d668e8274849700fc010801301b6092c43783350c5509fe6c38a3482bf13d40af851084e719f46c340bf817e0b9c16d8b56833f00cc0cf4249925638ec099423d85aa0b7c1748b70846b2f741748b48842f0e4c15342158f7a016c3b641d183a2067a052c0d7014907b600d801282af2b3c0ab8b9683d715a454e41e3826605b40f641e1807a35fa0e0cccd0ff22f820d7c03d04e505fe0bf803d07a106ae0998705018903fe4ed823d009a03fa0cdc2e916f9064e0098193003506661f783fb084906167598aaa80672b6c06d803283070ccc0f541798e9e1c3c185874682cf00dc48d803d0f55053670882171c1d05061508e0e825b159c009412b9c1e09ec1a6411382260ef459b4113961e10bc0d7839e81df04243d8803d026d03b60f0800b0861036654580db15e902f606184b0816700f4059409595d611bc5834091875a2da2047c2e916ad01ae16f896a809f013c495831f0d260c5c01e820706aa1bc424481951d8e389c25a80b507ca36a4086848506d6023c03582e915da2dc42778b7280d7023c0358b12811f0b7c17081d880d7076416a8465124e021c65b404f92560c7c3498317009e00f410383551b2a1bc42448ec71c4e12d405a8da9021a05e4242836b00d60f2c314819b101501ae31384fb076e2894274405180a2076416f8b7a80a30b841748c7c809f00f402786711255013e1aa8ec6807b00f4027812b025a081c03c822500a6391c272806b02ce0142035c12d009e089427384e51c8e01e40298693007a04ac035808f0356060c089829505061bcc70f81410825023e03c8053040e0704095804f1a4a04b40b9892b00d60a1439f8345008a1224103807901d61bbc00d811d0c1501ae0b9892b025a013c11284e709ca138c723807900a61a4c01e812b040e234436c81e3033206ac0c18113052a0a0c06c857701cd01460dc8363052a1544048403d80f200f41a9807900a2014c14a405189160614027820704fe1b6c028880b1a4a0112027c1731256122c03c803d049202d40968207017a013c0dc81ab01d6023c208404f809e059c035809500f21e2c07640bd809e059c0358249012a01e41de878b017a03b661782e5187902f605a812d040e06e40d580eb0826023e028808e812b02542a3804f091201e43b7885b10fa059c05a806b10560ac42cb85e309521c04217843308220f5c4354095891221f403c812b025a0254124823501da1bbc1178227029a21ac3b7885b105602f4739409590b60c1441e404f890a01f40b3828b012a03bc10a8d9b1b9e0ebc2c5804f0b2503be095812d00aa03bc6d0428b82ce092419c8932849301f4124826e81df1bbc077425587b610ec207424980fa122403c8167078a0edc035824904aa0e04104801284ab059c29b8214849305cc4954215825604b437784f3033101ae03584c6829b173c42d40d98016036202bc14d00ad034e00580d2842709a410a40c385ca030a0ddc4fb0375025618d809482c30c840b041ad85de06b20f4c1d503ca0be20f3c3a1161d074621b84a2836f0bd414f81e282df08141524049893e012200bc13d002d) (ReplayFast.packedGroup 6 0xdc207ec0fd055e0a1c14682b309c6139c14c81f1062636944cf85b10539042e094824b05720adc0da40fd89160a3444b82be81ef0a3407e8d6d01ee102c14381f30aaa082207ec0f7050e0a340de80b501f603f40ec80b105ca093406240fd8aaa0b64094848902e903ee15882dd030503de146828705320abc2aa8d6d041101260de8049106a01241468287037a122c7638111066d0126024828d037a0fec05a801309160b6416581d9016209341728e8c80930a441468223006a06f421780f707de02d424584870a520bb41d380cd115e07dc02440f7851a06f40ff828d050e06f47638110813b107c17740838a660f040de80370a4613ec04e801301f61f1c1428cf50d821c3407e8083082a26ac4278167028e12240e84083837a1054207808301ed01a671d806881f700dc2918167013a031a077c3d3021603ea04ec4fb1ac60f040de80370a6610542078167013a13ec29182630a5203dc07582190e1a061c07788e5050a18e427a82c7099e0bfa07bc167006e06f407a884f032103d601e82c2813b148c1db8e2f055e14a4147808392560e0c091402b8056020c556809d02e203d204ec083155a0f0c01581bd1622312c0148bcb079231c40228a448107020c638809d189603dc61783730c8e177c12d8e5318ae00ac0de8b1104ee0ed417b40f7813a312c015811708c631aa04ec693048e00ac0de8b110042020c63883bd05ee0ec42528c5681070f0428d802b076e315c12782471a4900ae255834d16d60d845568023134a026c349894918e2091c5e5821b007e0ec462b836502a605541b583bd00260dbc5888343060237dc07b841b08ee0274041802a813b008c229811b01390dbe5b5828d05d230f21b5c46716d50d965b5836508ce31aa1b2c361155a0ec462b834d013631c4349824712922f2c5b580231cce17a468d896505d607145174361878612aa1a6c54d185d093e6388041189601645998a39013630bc12781bd0aad0d0e17b8bcb16220ea41de85070042183c62540ad8a0e02b219fc52f0ec90276010809c80d327f41be85af00d10a262dc88ab03ed07ae1448ab703d60ef455c41eb8a6607ac5604289872a2adc2348abd067e0a24062433f88de2ada144c6c902ce0a2455782df02550b0e0b682c286730b6410042ed809605d4176816286630cc42694253832e26ea06bc5330529034e27280d6802b0054069409b8a66026a0f9ce9b055d03ce12980f2824714cc21440198032048a06bc4f101ad07be1f286e4834b05740f981a503dd0cde16c81d8866b0a4c0d541ff83fe170211bc58f001e006411282370dcd0bd621b8a3d00cd06fe17a830f061206fa199c3b9078e38ba100cbaf04022da218dc02f0256159c06d8b26862737ac0f8841d05910036004880a801700dc1614009855e002c29983030b360a64526868d001a0d440048e171772121c24187890f8a20247048dba859f12d4763400b80160a62166c2cd059e005450f400b801610b42e385d306fa0d4414289188017002c14c85d306b9002e14c8cf500161bf46928693122e053c6f5800d13d21ac42c082128497092c15d87c2861704ac12c802e860b339c2b38ce8843309e41a142018432004a0d2c201034907b619f81ec842b0cfc10a42f5867e1c2a0afc33f02bd074619f81d083570cfc0d541ef867e07ba177c33f1c710b6619f868e811b0cfc0464183867e060a16ac33f0cf9076e19f81da82c70cfc0b140a7867e029a114c33f0451071e19f81c685970cfc1c042af867e0aba025c33f00950b0e19f8360857f0cfc2bc42b1867e1442151c33f0625082619f820882eb0cfc0ba411d867e0472150c33f0e090a7e19f872a82bb0cfc0ae4299867e21da149c33f1d2d0a3e19f878a85170cfc3984273867e1d22136c33f0ebd034619f80d084970cfc38c4245867e1d3211ec33f0e8508b619f871684570cfc3a04213867e1cd20efc33f0e95070619f876e837f0cfc3a241b5867e1c720d8c33f0e45069619f8720833f0cfc3ab4197805e096c095410f8c4e36641b7407988aa2034087807882f32f0461f8c411a5225e2098c3c3082904ae098812b158605e41fc8acc82f32a7c0bc8567005d04ae095846f03b2045c228412b956a0b6c55881670255064e04388f7032a14b4322864f07aa123c25c4179878a04c20abc57d1af504c65628a9f0ad214cc566412d870a34dc4ef4109861a202a07bca0912c900be0848c8b01ee2b2c01781931966277c32685fb02ae00bc0bc8cc301da021c09640f781ee04c20bcc1930ba900be59280ed005e0fec659402f81da0ffc0bc802f03b1064e1de80ec82af1c4c61d40ed82ae03b20bcc46b1985055e2a383ec826304ac1d58c8a825b0f9465c4109821204ae17381d882130b6c0b38c7c81db14cc66240dd88c611bc5d4407b806a148a03ac07500f603746f680ec81bb01ec06e80ed88de2bc206ecb1b00f60e5448b8a6f165a0edc59887c715fa0e3c0e48b14819f097c076407b96520f0403ac533167204b459b406f807a065a029c03d1369010e54380dd0a5500c61e5848700f6122c008806f042603d4018853300860e0470f85a1030e012c2ad812702662ee2021c2231256174c1be828d081e105425c83dd0cf500c61e5851909160f2c07a807b002201bc1098075048e010c2b38031175a014c382868f056a)))) (q (q (ReplayFast.packedGroup 6 0x277a072c01306d20afa02fc4b70829000e0728441002a00b424484870a661a4c20a84b700be000c14c405f8026017c0128383054601ac0f340e58a66110400a848707820edc717894f017313ec30040998212014e0988053086e067a029c19f00a62154098806710b61ffc482809910960474091839d039a214204cc0670d0e344c05d812509161ea2029c13b00a61ffc0cf805b0f51014e3ff885b001204c4074819f0172047c2e58a1d00ce10dc17a86850d0e073c3018d1301ca026425a8dc500a613143cf411f8b9628746e287d08173216c0048131033e208405c82f481d3067c09884370262172c42d8009143a047c0ae84d50d0e344c07480b910963714410413b8916216a098c11f10b1048e1d2811c823f121c42d411d894e10ec0f6411b85b62c5a08ac4a707620ab2089c31110150446243880a821f0ad42a986310d5a0d7c2b982270a3603fe016826e816b02d4105804f06aa3b1c01b847881fb09e407640fb8816002207bc02d03d502ae05582548007121c1c18d6d068a0d3c18187790382211c3df87e50572000c405813b062a20f2079c871007e2312076c0150529022e299841480e704a417d404b80960c3c0b1406d8316085a016c02d048e34ac1e383c300da0054207406d80da00b41238011090a05c41e483ab078601cc069883508aa095c1624073901a1acc12b853a80db00b4123801100da0f2402283ab07720f1c4cb833301fe01cc12084e3046d00b600a8533078e0f0c1e480ed005a24940358c48805b03b429983c3078e022c03e83ab07720f24130802d00d60e7c587402d8a6601ac0168d05006215a406f829304e6338c5f8838305d6106420b826c805b14cc0358029005a31545e483970c8a176c68d8461087e10d417581bf11de09cc6008285081501ae2b7806a81db14cc1e183c7011601f41d583b90792006c03a8029002600c41308d8701da26e430740ed99be2fac4ef86451a3610fc0d382eb01630a5c0e3408b878e022c0588333055e004a058c3c3078e022c00d8d2b079200440098171090a2ebc00a8131081e034c2328304811702c4045811c816300440b88333055e34ac1e183c9016200aa06ec4f10e060f82069c4951cd2293c278871080d335bc03440af837a1052050c3c9078a020a04dc25f01e62d0204bc489012e17443df4097812a1ae42e8848110b621d400bc127061e005a04ac6b900f7121c15f405f946a009600985330056159401280131556312400a8949022601145e483b1074200fc62a8ed90a6a068c2f68c0118ba17dc14283eb139e03b40ce8c6c804b14cc0158013004a0e5c32685fb0aca061400a8b0f00be273c0a88195024204cc10040258052009400a8a6680f3021419f401987a6034c71783a70031011e06583bd00260f0c5558c2d076231540208a43002a2c3c29a8c011476059c14280c6804f00ac1a2854f05d22bac0238b6900f20f0c03d80270aca004c04a85490d4a0f8c2fc80ae812b14b41f18b6080f30ba41a2854f008e2da400e80cf1682141c0228a0b00f101ee015801d03ea0ba40678aeb1682009c0238b690a0e1594009804507ee01e63078b5c808f09ac3498046803f037400f807904c601ea049c0f716a101ee0e486b280f3037400f854f19ea003c03c86b30906055a03cccf5001e13ec05181bb07ea0b44169850d021e373c1a781d503ca1e9c03c401f81ba148c03d809b019e007c0238093106a0edc359811f012a11bc45881788127011c17482850a85011e04d80dd019e01ec48b8b5d14f62bac5a089df007e193432485fb0d4603dc5a882850a9214b45b08093012e02840fa88b1008d024e5b08491012503de4ef86490d461a6a06ec917003a0d6c05f828d050a026c10689df0c921a8c06e869b16a103761708a9b03f62fca066c5071a3613344b282511889032e1de808f802614cc035c5650055012615a81de806b210c15d8244803b25ac035808e802b007424480b5003a00541438035051a06f40248835022a0fbc1fd83b10582004c10484170332033414480ca809306f41468287002a02d4024801d052200ac01a840507fe004c2a184f5112e33d4058c5650121007605a801d0d2606f400a8835003a0a44015814f01220ffc2b28012803b06f41468287002a01241488223003a02c441a85430d6613d46b684b907fe1234107844b0026080c10440b1806a06f41f7840507f6045400983b1078202c46b68209091a0bc422784fc8197032c1cd40b189ea33f2024c33d0d66101408a401d802a0a1c14681bd0816012420285710a8500561438035051a06f405a80fd003a088c06e840b05b203ec0ec80b1002a057c126818d04c6171c1a040dd837a0a3414380b501fa007407b803501ba0054088811b05b216e4058818d02b503760de828f1ada051c1be837b0b5e16b40e981d50682054c06e83c30782048a06ec01b127203740e3859105f9054e24681bd07f60ffc1da84551102071a0a3c1bd006a148c134812307f60ffc0fe81ff067a0bca091c1bd024610142d582808247006c23e80dc8237044415382d904be08bc68380c4822307c412f82c8803b03f40de829900120a344058d6d0d26053c008839108fa02d407e81bd0532002414382af051a07c440580110d26053c1c882c9065a08ec6b68035052202ac1ff801d058a123412c844d03ee) (q (ReplayFast.packedGroup 6 0x5c01b87bd002208b429980ed04e20a6c3188689081635a425480b50cf100de00b8345069e0d543de877b045a10dc2e5879d02fa01ca00bc48709121efa008c017104200dc00b882100221fbc205882a806f0d3c01b4017905608f415d84870916120c021878d002e208a021c5a7061e1e4201bc03700861e4201bc0371056121c41440379056205c01b86830c1a00443f7832112561f2c25781a0806f019c11e4011848e00dc3f7801100b2012c02a80451b4e00043634055855e0004014401f8782007a025c0110fde08f402d879080231fbc025882b00220c443c84011806e00443f782af03d60c646d380451a4a00a200fcded003d012e01b80438d1a20aa01bc043006e014c157804b09161e3400b84831045012e11e80530fde0c342d340438086026402985a70455010e4138037890e122419780530fde1e3c0088441002a0de4115403580020312018c529001205dc014c3c1003d00360a0814c801714340f480b6800f0004374400583821efc15a8309022620ac075883c8003001c000800502e60254099400580020e0c03d80068003000400280070142011407f800c800b00042998167037a001c01b81730a4604cc357800b0446001419082cb027e387c1268285005200c41de8209037a00b402e8035068e00cc0cf403182e6165401b807106420b2c18e86af026a14cc018842f009600dc0b98479096a12a418180430dfe01362df86430b51012e0eb81b30dba0374209404382e60c0c01b811908f212a425a8039814e0aec0ee8e3f106500a61d883b51c3e16842744005800e05cc09981670002002c1118037026a041408b8523037a123439783551312082c06b85af0b621284002807119f21f7c436808c801700244f5832c800314cc0038037000205cc099825f1cc61bac004832f065a0abc04f820b036e03b2000c02d000e00dc0148001044a138c2738299006e24ac034834f02661aac28a824280031f1c2998001077a09fc000817f07320ef401487c70a66059c0de80070016270c021811507b20f5c51281e512c600e401e892b05a900e61ca85330266122c29e8249007207dc24f4043872a14cc01b8043045203b401c804b0266122c136404b807a24ac0254043808604d409982651256012c63a400b80020e641de8029006e0fac077800b008604cc0d98004808700f40b68366801705fc29981d7009a08a407681b900be002a000c055000e00dc0218d17005a1f1c01483cb048e039c01681eb006e04cc0b6832902a21f1c29981bd08760f94114806101b600046af8087010a3012030cb1f0ace2c7202ac007006e010c099816d0652088c09b810702a2345c01687c700520f2c0b381bd00aa00dc09986ab1a2e10ec1f280f500bf08cc0c784b880ab091c2998413013a08cc03f81f7067601542b38ae311f22cf202ac2db1905010e3e3853302ce06f40168007006e00f47278135020a010c1b1826501ce0b9401780f902560c942b3811a808700f473186af005a1f1c01483cb008608cc21d80d08087001c01687c700520f2c29981bd0086104c21d81b9045205ea021c037007a04d40838e4f037a027411783e5044624ac03f80e7005a1ee40df82bb120a0c9a014c7c70a6606f40168037076a0ec402a8517082a103c014803d037206cc0028423045203b2014c3b1076a04cc09b8e790846078a003c029019606f4003808b008600dc02f803d1a2d017e2818043805a001c0508533008605a41b84043800e0ed40218c53187e117462840438a6600ac0148043000e158c217805f18561584610405f8052141412d88b50052096c02085050a6606f40158983160e3114010805f0d321a7c34e85db0bde1a8c50783a300c601842a48d2f017604f40ac84df0201017e21380288087045c003802d014200941de8080805300b40148007077a010c08b808080870284616816705b6306a014c0a1000e14cc0128047015d001e00384870912028426b802d004a00a46168383037a2c3c1d082928053001c26b808e800f00a400980430a6606f40148013005a0284012802b15562c3c61680210742001c62483b107d631542ec8c5c800f06f4587802d155613240038103062228e2014c3f7037a00b4299802b0142017c6248b0f010600a41f28c5c80bf0fdc1da83e5030214cc0b381bd005a00ac0358c4115422c1c61f8c130a5a0084282821f00be17cc47b81950972123c18385e50c2901ae0de802d0106191c03585df189a059c60a802d1546109c6128173109e0b7c61a408393be0dcc533406b8a6600ac2968167037a19140148b011612017e10f85050c2d00a632685fb0052064a021c53300d5000e00a802d00be025c00180430882122424380e5004a037c29980e114ea1594539405f890e0702021c02d0902121c00a84410a66000c04b83c101060edc71780430912105402f84d9037609ac1ae8334808706b402184690112034c20740e5870604241bc4097800611042998015090e122401680e506060e0c04b840f082a04741db8e2f128e383c683411d86060426683822f04dd025e22080130a660054016809681cb005422080130a6600b40728097878200cc04b83c10882004c299848902660a845d740e5800611042998015090e1224016805f01ca09ac074c3790355039600d80750026091c299829701ca00cc15e86350c96) (ReplayFast.packedGroup 6 0x14cc010804f0d7229341aa80ed00460074070802d002a038c1108715004a1cf200ec3550416365400e801500ee1c5403584f105f1008e0098021149a26242d8820b06aa013c0478027005a005438a83bb010a088406780230095009e00e8015019e1c5404240218026008401380e106420ad40e04027802600cc18f8321006e005429980270ef2076201bc01300660c8418a831f0a6600ac010834f06ea0ddc0168015050a097c3bc8aeb16d22d045a882010436141c29780b5025a02cc1ad4033806e00cc0258045019e0072019c033004100de299802b0042004c1a280150d260a1401780330096011404480cf063208341ad87790a3a277c1c2823916a100ce0098151062e005c04480448043004c2998021006e03b401c825f013e0884111831f00e201cc07d8d6d002a00b410481c100660c6c16f848d076a1b4c0e580b700a2159c0cd403980b203ec405802d05e60c2a01bc015005a00840098533050a022c01b831f0642097c11182210382020c0658081010e07942de8003041200cc22784b2806f00240e082b91015009602b848c804300840098533063e0c8412f8015005a00ac013877915d6076453d8b6916820a14438827516a10086299802b002600b400a869314160094191802100960f2c02280cf106a00741ad83e50d2a0a1422240258a6600543498a0b005a00ac4058045019e00741ad8285106a1a54073802480470144185825905be0ba453e402186460c8418c804b0996011200cc2b90459004e000801300460024010802d0442005400c8223090e171c2168483006e00f4068807f00f6025c04a80390f7206fc2c082bb00ce111c3428675121100e6062880d08aa0b6409381c5095212d40c480c30099008e299802b0042006402a89ec8043004c0108009063a006401b8483090e0884111825f002a00b4123830301a2037404f8209007601f40e182cf095200e437f80228077034404f8209002a0d141428357010606a425484b5009a00e60938038804300540168533006e004c0138487004a0ed421780210a6600ac00c8015004e00bc505802d008a14c405682850a3e183c34c8aa117822fe4066835a8043076c181822704be012c029836d14b218f4311821504b9006600080190a660ef413f82e70401006601b80130a661a4c123802d002a140401d8949090602cc24383bd07620194076809100fa06540e183eb0032082403a8235092600fc06d80210ab101964a4803b0a02005418e8303068a0a1419c83530402029c04180cb010e06a41c680650952049c026409183b20b1c037407d85b2057c0ec406f824e08b201bc48b0027000400980d3006e01a629980618056015600a8303008e153c173828515d6024c5ae4013800200dc0098303007a1e9c0348d06802700dc18185330026026403e8ea90442037c03f8489002a133c25182bb00ce1a0c3068055035e0044054831a80ab0c0c04c80df099e0aec0e880150066128c1108345050a01543eb81e103de01ba02ac129095e059406c80db02d5004e0a8803706060264123807d01be12240e88013077a0ed41738a7b16ba0b8c5af403d81fe015201bc2bf007a00dc01ac119006900de01b803d800200f41978ec5002a0cac17580d50a6600ac013809b005e11bc0168090805f0054016802f050a018204dc02d14f62da45758b5d0136277a06ac02d01670ef40124091954203c45e0406198922c3c55581fb180100f615f8001006e0afc000803d04be00b41238015004a0ed41de8a0b0002024435980ad0582183c1ad4023825600bc0ec802301e62bec1928bd8807b005401680d500c2078410380b3007a1fc40f28143028a043414280e501c202fa030c0d5002a00b40a88533091200040628693021603dc581806118420fa400940d580a60054016853301aa122401e8299004a009c2178a5910f9035601680d50532009206ac693002a00b40a8853309120a64030c1a500020ed4217805300560184505835914f62da45af8aeb16ba18fc02089df0c761a54322868b0a5a176c06a8dc9141d039e1f28444802303f400840b98172004200bc297002d000e0018010801b0034008406d80da0042072c16f0021038614b82ae81bf03ac00840dd849a004206bc6010021034e14b828e81a30a5c16540cb8e7e004205dc759002102de2ae8010816b0a5c1a440af84ce0042053c297053d028614b8e5e813f387c008409d8272004204bce190021025636f8010811f2794008408d92820042045c5550021022614b8da6810f1a44008408585560042041c2a500210206153801080ff08c4008407b84660042039c27d002101c613d801080d70a5c1414069845e0042031c2d702550186029842f0bc604a43f0405f817a0b04406405d8062028a02ac0450097012c02a87c5149a202a02ccdeb0021015602a87f7069601543fb817d0222084c40484370b9606543c4812f024207e202ac1110426202421b85cb0dc21b8c0ca87890516012c6f580550021012e08882991012012c217805308921e22025c013086e084a021c2470ba6352c02281d7050a010c21682a88087174c11f4007848e054471d8ddd002e0a142d88007055100de02389ec802f005c008803700861a3443e868d1bba172418f81c1086e012c0874055825e0cc2021c043006d012e344806680871a3440540378f12))) (q (ReplayFast.packedGroup 4 0x3e68380d30019000e000800f050a00641108005006206ec27d801d076e034c00180bb091900760078285000a002401881bb0dd2034c0414019800a00c407080b8801f00a40024009800a003c2948008801f006400283c11bda09ac27d8cf50a1606ec00f86270146038406b800f015e016414282d312860cb42428d7b01910066002826b00310026004801e8033001414c801e8027001c09940058002004c00e892b005a00740098005008a00f40a882110dd2005c6a585b10109001600e80130032001c01089fd0a9e001400e854f002627f400a80070a66027401182e5063609ca011c013003a27f400a80c503820ba425d40218032091c00e8013069e008c00b802106a2028405f8127018a0c24024402180260064011801d000e00140348020800b0ad400281aa8047007400c82850026001c04e807f02c20524010c7790189006600e8013003238ec025825300420ba40624019803a004c2998345069e006407088d9005602fc023802f00aa005414286b101ee03145818c2317ea30a450588650082141410e80788033004c1a7801d070614cc011804b0086009400c848d04fe220423d8e9e803314cc188801900c10096025834f059a03040e080bf01ee016c00c4023842236443748ec91a960234142820480430b940cb401d8026) (q (ReplayFast.packedGroup 3 0x1c03680170162018c00480010706001401881bb00da00a4123801704420054293892b078214cc14283c5076e003413680ab02960292006c01b00ea0ad447781b102422d4a005c009000a0004001892b002a001c1e280e8800700240028001006200a407081bb00d90006016800b000a3494004803109f6000c000800f1a0e0a4c00682b510ba031a007c009006a002e0028009006213ec00a8003000200a405e800b001e03141e2837900dd002e0028009006214cc02e83f501c2004400540018006001400480310a66005427d81bb01da000401883c1078a0b941638539093a133a000c0050012000c00083c100bd) (ReplayFast.packedGroup 1 0x2d0006000400280091256004a002c0031a4a0012001c001000a00240188003048e00a400582e50376))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21787 : (runProg 6 (evenMask 217) (s21787,get4 s21787 0) p21787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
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
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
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
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h42 h56 h58 h82 h86 h88 h90 h100 h102 h106 h108 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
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
  have u122 := (R u58 Z2965 58)
  have u57 := (R u58 (R u42 (R u26 Z2975 26) 42) 58)
  have u60 := (R u58 (R u42 (R u26 Z2981 26) 42) 58)
  have u62 := (R u58 (R u42 (R u26 Z2984 26) 42) 58)
  have u50 := (R u58 (R u42 (R u26 Z2985 26) 42) 58)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5288,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),Z6559,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1966 102),(R Z7408 u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3432⟩,⟨⟨Z194,Z5955,Z194,Z194⟩,⟨(R u86 Z1058 86),Z6737,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z7595,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3758⟩,⟨⟨(R u1 Z424 1),(R Z6116 u88 88),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1393,(R Z6946 u88 88),Z1393,Z1393⟩,(R u113 (R u82 Z2577 82) 113),Z4696⟩,⟨⟨(R u79 Z645 79),(R Z6360 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1656 u88 88),Z7108,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u63 Z3037 63),Z4926⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5463 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 (R u82 Z902 82) 86),Z6595,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2013,(R Z7502 u88 88),Z2013,Z2013⟩,Z3506⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5999,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1168,(R Z6796 u88 88),Z1168,Z1168⟩,⟨Z2342,Z7674,Z2342,Z2342⟩,Z3810⟩,⟨⟨(R u26 Z471 26),Z6156,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1438,Z6982,Z1438,Z1438⟩,(R u100 Z2681 100),Z4764⟩,⟨⟨Z694,(R Z6390 u88 88),Z694,Z694⟩,⟨(R Z1788 u36 36),Z7139,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3162 127),Z5006⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5661 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z966 u81 81),Z6643,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z7523 u88 88),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,Z3619⟩,⟨⟨(R u79 Z331 79),(R Z6046 u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1236 26),Z6827,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7716,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z4000⟩,⟨⟨(R u79 Z539 79),Z6256,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1497,(R Z7054 u88 88),Z1497,Z1497⟩,(R u113 Z2744 113),(R Z4811 u60 60)⟩,⟨⟨Z721,Z6438,Z721,Z721⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z7310 u88 88),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u127 Z3259 127),Z5058⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5826 u60 60),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u82 Z999 82),Z6703,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u42 Z2143 42),(R Z7548 u88 88),(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3670⟩,⟨⟨Z372,Z6076,Z372,Z372⟩,⟨(R u58 (R u26 Z1298 26) 58),Z6871,(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨(R (R (R u49 Z2524 49) u50 50) u57 57),Z7780,(R (R (R u49 Z2524 49) u50 50) u57 57),(R (R (R u49 Z2524 49) u50 50) u57 57)⟩,(R (R Z4249 u62 62) u126 126)⟩,⟨⟨(R Z589 u44 44),Z6310,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7087 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2855 u120 120),(R (R Z4882 u62 62) u126 126)⟩,⟨⟨(R u79 Z749 79),Z6512,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,Z7355,Z1923,Z1923⟩,Z3321,(R Z5188 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5309 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),Z6564,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1970 102),Z7451,(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3439⟩,⟨⟨(R u1 Z213 1),Z5970,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z6744,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7637,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3762⟩,⟨⟨(R u65 Z440 65),Z6124,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1397 26),(R Z6950 u88 88),(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u49 Z2610 49),Z4736⟩,⟨⟨(R u79 Z656 79),(R Z6364 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7115,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3056 127),(R (R Z4936 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5505 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z6616,Z935,Z935⟩,⟨Z2027,(R Z7506 u88 88),Z2027,Z2027⟩,Z3521⟩,⟨⟨(R u86 Z281 86),Z6015,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1179 u88 88),(R Z6802 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2348,Z7683,Z2348,Z2348⟩,Z3829⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z6162,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨(R Z1442 u90 90),Z6994,(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u100 Z2693 100),Z4771⟩,⟨⟨Z702,(R Z6395 u88 88),Z702,Z702⟩,⟨(R u100 Z1798 100),Z7152,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u63 Z3233 63),(R (R Z5011 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5728,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z975,Z6648,Z975,Z975⟩,⟨(R u42 Z2084 42),(R Z7528 u88 88),(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3635⟩,⟨⟨(R u79 Z341 79),Z6052,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1277,Z6835,Z1277,Z1277⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7734,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R (R Z4048 u62 62) u126 126)⟩,⟨⟨(R u79 Z551 79),Z6272,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,Z7061,Z1503,Z1503⟩,(R (R (R (R Z2778 u22 22) u38 38) u50 50) u62 62),(R Z4836 u60 60)⟩,⟨⟨(R u15 Z727 15),Z6450,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z7317 u88 88),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z3264,Z5091⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5834 u62 62) u126 126),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u82 Z1010 82),Z6719,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u58 (R u42 Z2153 42) 58),(R Z7554 u88 88),(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,Z3688⟩,⟨⟨Z378,Z6088,Z378,Z378⟩,⟨(R u58 (R u26 Z1307 26) 58),Z6885,(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨(R u113 Z2528 113),Z7821,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R Z4364 u60 60)⟩,⟨⟨(R u108 Z600 108),Z6322,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1606,(R Z7092 u88 88),Z1606,Z1606⟩,(R u56 Z2875 56),(R (R Z4897 u62 62) u126 126)⟩,⟨⟨(R u79 Z753 79),Z6534,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1954 102),Z7363,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3351,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5441 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z790 79),Z6575,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1974 102),(R Z7490 u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,Z3458⟩,⟨⟨(R u65 Z237 65),Z5982,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z6767,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2300,Z7648,Z2300,Z2300⟩,Z3767⟩,⟨⟨(R u65 Z449 65),Z6131,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1408 26),(R Z6957 u88 88),(R u26 Z1408 26),(R u26 Z1408 26)⟩,(R u113 Z2632 113),Z4746⟩,⟨⟨(R u79 Z660 79),(R Z6372 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7124,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3063 127),(R (R Z4965 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5606 u60 60),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z949,Z6622,Z949,Z949⟩,⟨(R u56 Z2038 56),(R Z7512 u88 88),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3542⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z6020,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1190,Z6807,Z1190,Z1190⟩,⟨(R u102 Z2376 102),Z7693,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3854⟩,⟨⟨(R Z507 u106 106),(R Z6238 u88 88),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1447,Z7002,Z1447,Z1447⟩,(R u49 Z2719 49),Z4780⟩,⟨⟨Z709,Z6406,Z709,Z709⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7159,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u127 Z3250 127),Z5042⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5742 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,Z6664,Z979,Z979⟩,⟨Z2128,(R Z7533 u88 88),Z2128,Z2128⟩,Z3644⟩,⟨⟨Z349,Z6062,Z349,Z349⟩,⟨(R (R Z1285 u81 81) u90 90),Z6842,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2477 u44 44),Z7751,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z4100⟩,⟨⟨Z565,Z6286,Z565,Z565⟩,⟨Z1529,(R Z7068 u88 88),Z1529,Z1529⟩,(R u63 (R u56 Z2814 56) 63),Z4853⟩,⟨⟨(R u15 Z741 15),Z6464,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1893 u38 38),Z7332,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3296 127),Z5140⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z5856 u62 62) u126 126),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1023,Z6727,Z1023,Z1023⟩,⟨Z2189,(R Z7564 u88 88),Z2189,Z2189⟩,Z3716⟩,⟨⟨(R Z400 u88 88),Z6094,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1369,Z6894,Z1369,Z1369⟩,⟨(R u113 Z2534 113),Z7840,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R (R Z4468 u62 62) u126 126)⟩,⟨⟨(R u108 Z606 108),Z6336,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1630,Z7097,Z1630,Z1630⟩,(R u56 Z2883 56),Z4904⟩,⟨⟨Z758,Z6539,Z758,Z758⟩,⟨(R u102 Z1958 102),Z7395,(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z3359,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5456,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z810,Z6590,Z810,Z810⟩,⟨Z1978,(R Z7497 u88 88),Z1978,Z1978⟩,Z3498⟩,⟨⟨Z247,Z5991,Z247,Z247⟩,⟨Z1130,Z6777,Z1130,Z1130⟩,⟨Z2328,Z7667,Z2328,Z2328⟩,Z3793⟩,⟨⟨Z459,Z6143,Z459,Z459⟩,⟨Z1427,Z6971,Z1427,Z1427⟩,Z2645,Z4751⟩,⟨⟨Z689,(R Z6378 u88 88),Z689,Z689⟩,⟨(R u102 (R u100 Z1750 100) 102),Z7131,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u108 Z3116 108),Z4991⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5648 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z953,Z6632,Z953,Z953⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7518 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3578⟩,⟨⟨(R u15 Z308 15),Z6030,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u56 Z1201 56),Z6822,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R Z2397 u106 106) u126 126),Z7709,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,Z3875⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z6248,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1490,Z7020,Z1490,Z1490⟩,(R u113 Z2733 113),Z4801⟩,⟨⟨Z716,Z6416,Z716,Z716⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7170,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u127 Z3254 127),(R (R Z5050 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z5749 u62 62) u126 126),Z141,Z141⟩,⟨Z989,Z6692,Z989,Z989⟩,⟨(R Z2134 u106 106),(R Z7539 u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3661⟩,⟨⟨Z359,Z6067,Z359,Z359⟩,⟨(R u26 Z1291 26),Z6865,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2492 108),Z7763,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z4140⟩,⟨⟨Z582,Z6302,Z582,Z582⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7083 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2847 127),Z4877⟩,⟨⟨(R u79 Z745 79),Z6488,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1900 102),Z7343,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3317,(R (R Z5147 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z5865 u62 62) u126 126),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u86 Z1051 86),Z6733,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2214 u44 44),Z7581,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3724⟩,⟨⟨(R Z404 u88 88),Z6108,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1388,(R Z6918 u88 88),Z1388,Z1388⟩,(R u113 Z2568 113),Z4628⟩,⟨⟨(R u108 Z611 108),(R Z6352 u88 88),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1651,Z7103,Z1651,Z1651⟩,(R u113 Z2955 113),(R Z4919 u60 60)⟩,⟨⟨(R u15 Z762 15),Z6548,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1962 102),(R Z7401 u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z3378,Z5262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5290 u60 60),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),Z6560,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1967 102),Z7431,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3434⟩,⟨⟨(R u1 Z199 1),Z5960,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1075 u81 81),Z6738,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7628,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3759⟩,⟨⟨(R u1 Z426 1),Z6118,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R Z6947 u88 88),Z1394,Z1394⟩,Z2594,(R (R (R Z4732 u60 60) u62 62) u126 126)⟩,⟨⟨(R u79 Z646 79),(R Z6361 u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1657 u88 88),Z7111,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u127 Z3045 127),Z4929⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5495,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 (R u82 Z903 82) 86),Z6603,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2016,(R Z7503 u88 88),Z2016,Z2016⟩,Z3510⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z6002,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1174,(R Z6798 u88 88),Z1174,Z1174⟩,⟨Z2344,Z7675,Z2344,Z2344⟩,Z3813⟩,⟨⟨(R u42 Z472 42),Z6158,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1439,Z6985,Z1439,Z1439⟩,(R u100 Z2683 100),(R Z4766 u60 60)⟩,⟨⟨Z695,(R Z6392 u88 88),Z695,Z695⟩,⟨(R Z1789 u36 36),Z7143,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3163 127),Z5007⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5662 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z967 u81 81),Z6644,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z7524 u88 88),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,Z3620⟩,⟨⟨(R u79 Z334 79),(R Z6047 u88 88),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1238 26),Z6829,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7727,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z4017⟩,⟨⟨(R u79 Z543 79),Z6260,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1499,Z7056,Z1499,Z1499⟩,(R u113 Z2745 113),(R (R Z4812 u62 62) u126 126)⟩,⟨⟨Z722,Z6440,Z722,Z722⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z7311 u88 88),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u127 Z3260 127),Z5062⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5828,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u82 Z1000 82),Z6704,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u58 (R u42 Z2144 42) 58),(R Z7549 u88 88),(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,Z3680⟩,⟨⟨Z374,Z6078,Z374,Z374⟩,⟨(R u26 Z1300 26),Z6878,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u113 Z2525 113),Z7794,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R (R Z4251 u62 62) u126 126)⟩,⟨⟨(R Z590 u44 44),Z6312,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7088 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u56 Z2860 56),Z4890⟩,⟨⟨(R u79 Z750 79),Z6522,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1951 102),Z7356,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3325,(R (R Z5189 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5312 u60 60) u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),Z6570,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1971 102),Z7468,(R u102 Z1971 102),(R u102 Z1971 102)⟩,Z3451⟩,⟨⟨(R u65 Z221 65),(R Z5974 u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1110 86),Z6745,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z7640,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3763⟩,⟨⟨(R u65 Z441 65),Z6126,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,(R Z6952 u88 88),Z1400,Z1400⟩,(R u113 Z2621 113),Z4738⟩,⟨⟨(R u79 Z657 79),(R Z6366 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7116,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3057 127),Z4955⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5508 u60 60) u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,Z6618,Z940,Z940⟩,⟨Z2028,(R Z7508 u88 88),Z2028,Z2028⟩,Z3524⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z6016,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1180 u88 88),(R Z6803 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2349 42),Z7685,(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3830⟩,⟨⟨Z486,Z6163,Z486,Z486⟩,⟨(R Z1443 u90 90),Z6995,(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R Z2695 u120 120),Z4773⟩,⟨⟨Z703,(R Z6396 u88 88),Z703,Z703⟩,⟨(R u100 Z1799 100),Z7154,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u63 Z3237 63),Z5030⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5731 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z976,Z6659,Z976,Z976⟩,⟨Z2121,(R Z7529 u88 88),Z2121,Z2121⟩,Z3639⟩,⟨⟨(R u79 Z343 79),Z6054,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,Z6836,Z1280,Z1280⟩,⟨Z2454,Z7739,Z2454,Z2454⟩,Z4056⟩,⟨⟨(R u79 Z555 79),Z6280,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1506 26),Z7062,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u102 (R u86 Z2789 86) 102),(R (R Z4837 u62 62) u126 126)⟩,⟨⟨(R u15 Z728 15),Z6452,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1867 100),(R Z7318 u88 88),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u63 (R u56 Z3272 56) 63),(R (R Z5101 u62 62) u126 126)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5837 u60 60) u62 62) u126 126),Z175,Z175⟩,⟨(R u82 Z1011 82),Z6720,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u42 Z2154 42),(R Z7555 u88 88),(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3689⟩,⟨⟨Z379,Z6090,Z379,Z379⟩,⟨Z1341,(R Z6887 u88 88),Z1341,Z1341⟩,⟨(R u113 Z2530 113),Z7827,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z4424⟩,⟨⟨(R u108 Z601 108),Z6323,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1617,(R Z7093 u88 88),Z1617,Z1617⟩,(R u56 Z2876 56),(R Z4899 u60 60)⟩,⟨⟨(R u79 Z754 79),Z6535,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1955 102),Z7380,(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3352,Z5218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5443,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z792 79),Z6580,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1975 102),(R Z7491 u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3460⟩,⟨⟨(R u65 Z238 65),Z5984,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1122 86),Z6769,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2318,Z7649,Z2318,Z2318⟩,Z3769⟩,⟨⟨(R u65 Z450 65),Z6132,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1411,Z6960,Z1411,Z1411⟩,(R u113 Z2633 113),Z4747⟩,⟨⟨Z669,(R Z6374 u88 88),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7125,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3106,Z4980⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5607 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,Z6623,Z950,Z950⟩,⟨Z2039,(R Z7513 u88 88),Z2039,Z2039⟩,Z3547⟩,⟨⟨(R u86 Z290 86),Z6022,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u56 Z1191 56),Z6808,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2378,Z7694,Z2378,Z2378⟩,Z3861⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z6242,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1452,Z7016,Z1452,Z1452⟩,(R u113 Z2727 113),(R Z4782 u60 60)⟩,⟨⟨Z710,Z6408,Z710,Z710⟩,⟨(R u100 Z1847 100),Z7160,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u127 Z3251 127),Z5043⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5743,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z980,Z6667,Z980,Z980⟩,⟨(R Z2130 u106 106),(R Z7535 u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3645⟩,⟨⟨Z353,Z6063,Z353,Z353⟩,⟨(R (R Z1286 u81 81) u90 90),Z6844,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2478,Z7752,Z2478,Z2478⟩,Z4104⟩,⟨⟨Z567,(R Z6294 u88 88),Z567,Z567⟩,⟨(R u86 Z1534 86),Z7075,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u63 (R u56 Z2815 56) 63),Z4855⟩,⟨⟨(R u79 Z742 79),Z6472,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),Z7336,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3297 127),Z5143⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5859 u62 62) u126 126),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1044 u22 22),Z6728,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2210 u44 44),Z7567,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3718⟩,⟨⟨Z401,Z6095,Z401,Z401⟩,⟨Z1371,Z6895,Z1371,Z1371⟩,⟨(R u113 Z2535 113),Z7849,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z4500⟩,⟨⟨(R u108 Z607 108),Z6338,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1631,Z7099,Z1631,Z1631⟩,(R u56 Z2884 56),Z4906⟩,⟨⟨(R u15 Z759 15),Z6543,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1959 102),(R Z7398 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3372,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z6591,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1984,(R Z7498 u88 88),Z1984,Z1984⟩,Z3500⟩,⟨⟨(R Z268 u22 22),Z5994,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1153,(R Z6793 u88 88),Z1153,Z1153⟩,⟨Z2329,Z7669,Z2329,Z2329⟩,Z3794⟩,⟨⟨Z460,Z6144,Z460,Z460⟩,⟨Z1428,Z6975,Z1428,Z1428⟩,Z2647,Z4753⟩,⟨⟨Z690,(R Z6380 u88 88),Z690,Z690⟩,⟨(R u102 (R u100 Z1751 100) 102),Z7133,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u108 Z3117 108),Z4998⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5649 u62 62) u126 126),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z960,Z6639,Z960,Z960⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z7519 u88 88),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,Z3613⟩,⟨⟨(R u15 Z309 15),Z6032,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u56 Z1202 56),Z6823,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7712,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3881⟩,⟨⟨(R u15 Z518 15),Z6250,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1494,Z7023,Z1494,Z1494⟩,(R u113 Z2738 113),Z4802⟩,⟨⟨Z718,Z6420,Z718,Z718⟩,⟨(R u100 Z1854 100),Z7304,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u127 Z3255 127),(R Z5052 u60 60)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5752 u60 60) u62 62) u126 126),Z158,Z158⟩,⟨Z990,Z6695,Z990,Z990⟩,⟨Z2135,(R Z7542 u88 88),Z2135,Z2135⟩,Z3663⟩,⟨⟨Z365,Z6071,Z365,Z365⟩,⟨(R u58 (R u26 Z1292 26) 58),Z6866,(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2504,Z7764,Z2504,Z2504⟩,(R (R Z4188 u62 62) u126 126)⟩,⟨⟨Z586,Z6304,Z586,Z586⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7084 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2849 127),Z4878⟩,⟨⟨(R u79 Z746 79),Z6494,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1901 102),Z7344,(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3318,Z5168⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R (R Z5868 u60 60) u62 62) u126 126),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u86 Z1052 86),(R Z6734 u88 88),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2217 108),Z7584,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3733⟩,⟨⟨(R Z405 u88 88),Z6110,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1389,Z6921,Z1389,Z1389⟩,(R u113 (R u82 Z2571 82) 113),Z4636⟩,⟨⟨Z612,(R Z6354 u88 88),Z612,Z612⟩,⟨(R Z1653 u88 88),Z7104,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2956 113),(R (R Z4920 u62 62) u126 126)⟩,⟨⟨(R u15 Z763 15),Z6555,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1963 102),(R Z7403 u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3380,Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5302 u62 62) u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z768 15),Z6562,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1968 102),Z7445,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3436⟩,⟨⟨(R u1 Z200 1),Z5966,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z6741,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z7633,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3760⟩,⟨⟨(R u65 Z434 65),Z6120,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1395 26),(R Z6948 u88 88),(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u49 Z2597 49),Z4733⟩,⟨⟨(R u79 Z647 79),(R Z6362 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7112,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3049 127),Z4933⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5502 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z6608,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2024,(R Z7504 u88 88),Z2024,Z2024⟩,Z3517⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z6004,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),(R Z6799 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2345,Z7676,Z2345,Z2345⟩,Z3816⟩,⟨⟨(R u42 Z474 42),Z6159,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1440,Z6989,Z1440,Z1440⟩,(R u100 Z2687 100),(R (R Z4767 u62 62) u126 126)⟩,⟨⟨Z696,(R Z6393 u88 88),Z696,Z696⟩,⟨(R u100 Z1796 100),Z7146,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z3164 127),Z5008⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5704 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z969 u81 81),Z6646,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z2071 102),(R Z7525 u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3632⟩,⟨⟨(R u79 Z335 79),(R Z6048 u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,Z6832,Z1273,Z1273⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7730,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z4028⟩,⟨⟨(R u79 Z544 79),Z6264,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1500,Z7058,Z1500,Z1500⟩,Z2750,Z4827⟩,⟨⟨Z723,Z6442,Z723,Z723⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z7313 u88 88),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u127 Z3261 127),(R (R Z5072 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z5831 u62 62) u126 126),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1004,Z6713,Z1004,Z1004⟩,⟨(R u42 Z2145 42),(R Z7550 u88 88),(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3684⟩,⟨⟨Z376,Z6080,Z376,Z376⟩,⟨(R u58 (R u26 Z1301 26) 58),Z6879,(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨(R u113 Z2526 113),Z7819,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z4320⟩,⟨⟨(R Z591 u44 44),Z6314,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7089 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u56 Z2871 56),(R Z4892 u60 60)⟩,⟨⟨(R u79 Z751 79),Z6524,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1952 102),Z7359,(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z3326,(R (R (R Z5192 u60 60) u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5431,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),Z6571,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1972 102),Z7472,(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z3452⟩,⟨⟨(R u65 Z232 65),Z5978,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z6746,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z7645,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3764⟩,⟨⟨(R u65 Z446 65),Z6128,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1405 26),(R Z6955 u88 88),(R u26 Z1405 26),(R u26 Z1405 26)⟩,(R u113 Z2622 113),Z4740⟩,⟨⟨(R u79 Z658 79),(R Z6370 u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7118,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z3061 127),Z4962⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5602,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,Z6619,Z941,Z941⟩,⟨Z2029,(R Z7509 u88 88),Z2029,Z2029⟩,Z3525⟩,⟨⟨(R u86 Z287 86),Z6018,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1188,(R Z6804 u88 88),Z1188,Z1188⟩,⟨(R u42 Z2355 42),Z7690,(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3831⟩,⟨⟨Z496,Z6164,Z496,Z496⟩,⟨(R Z1444 u90 90),Z6997,(R Z1444 u90 90),(R Z1444 u90 90)⟩,(R u49 Z2706 49),Z4776⟩,⟨⟨Z704,Z6402,Z704,Z704⟩,⟨(R u100 Z1800 100),Z7155,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z3248 127),Z5031⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z977,Z6660,Z977,Z977⟩,⟨Z2122,(R Z7531 u88 88),Z2122,Z2122⟩,Z3641⟩,⟨⟨(R u79 Z344 79),Z6056,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6837,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2475 u44 44),Z7741,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z4064⟩,⟨⟨(R u79 Z556 79),Z6282,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1512 26),Z7065,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u102 (R u86 Z2798 86) 102),(R (R Z4848 u62 62) u126 126)⟩,⟨⟨(R u15 Z731 15),Z6454,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,Z7320,Z1871,Z1871⟩,(R u63 (R u56 Z3273 56) 63),Z5123⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5853,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u82 Z1012 82),Z6721,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u58 (R u42 Z2155 42) 58),(R Z7561 u88 88),(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,Z3690⟩,⟨⟨Z383,Z6091,Z383,Z383⟩,⟨Z1343,Z6888,Z1343,Z1343⟩,⟨(R u113 Z2531 113),Z7828,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z4448⟩,⟨⟨(R u108 Z604 108),Z6328,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1627,Z7095,Z1627,Z1627⟩,(R u56 Z2877 56),(R (R Z4900 u62 62) u126 126)⟩,⟨⟨(R u79 Z755 79),Z6536,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1956 102),Z7381,(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3353,(R Z5220 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5450,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z6587,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1976 102),(R Z7493 u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z3463⟩,⟨⟨(R u65 Z239 65),Z5986,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z6773,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2326,Z7650,Z2326,Z2326⟩,Z3773⟩,⟨⟨(R u65 Z452 65),Z6136,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1425,Z6964,Z1425,Z1425⟩,(R u113 Z2635 113),(R Z4749 u60 60)⟩,⟨⟨Z671,(R Z6375 u88 88),Z671,Z671⟩,⟨Z1712,Z7126,Z1712,Z1712⟩,(R u108 Z3107 108),Z4987⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5639,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z951,Z6624,Z951,Z951⟩,⟨(R u56 Z2040 56),(R Z7514 u88 88),(R u56 Z2040 56),(R u56 Z2040 56)⟩,Z3550⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z6023,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u56 Z1192 56),Z6818,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u102 Z2383 102),Z7695,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3866⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z6244,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1479,Z7018,Z1479,Z1479⟩,(R u113 Z2731 113),(R (R Z4783 u62 62) u126 126)⟩,⟨⟨Z714,Z6410,Z714,Z714⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7167,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u127 Z3252 127),(R (R Z5046 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5746 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z987,Z6668,Z987,Z987⟩,⟨(R Z2131 u106 106),(R Z7536 u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3649⟩,⟨⟨Z354,Z6064,Z354,Z354⟩,⟨(R Z1287 u81 81),Z6845,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2479 u44 44),Z7755,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z4108⟩,⟨⟨Z576,(R Z6296 u88 88),Z576,Z576⟩,⟨(R u86 Z1540 86),Z7080,(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u63 Z2826 63),(R Z4857 u60 60)⟩,⟨⟨(R u79 Z743 79),Z6482,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),Z7340,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3300 127),Z5144⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R (R Z5862 u60 60) u62 62) u126 126),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1046 u22 22),Z6729,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2211 u44 44),Z7571,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3719⟩,⟨⟨(R Z402 u88 88),Z6096,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1375,Z6898,Z1375,Z1375⟩,(R u113 Z2537 113),(R (R Z4512 u62 62) u126 126)⟩,⟨⟨(R u108 Z609 108),Z6342,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1644,Z7100,Z1644,Z1644⟩,(R u113 Z2952 113),Z4910⟩,⟨⟨(R u15 Z760 15),Z6544,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1960 102),(R Z7399 u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3373,(R Z5245 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5460,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z830 1) 49),Z6592,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2001,(R Z7499 u88 88),Z2001,Z2001⟩,Z3501⟩,⟨⟨(R Z269 u38 38),Z5995,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1154,(R Z6794 u88 88),Z1154,Z1154⟩,⟨Z2330,Z7670,Z2330,Z2330⟩,Z3795⟩,⟨⟨(R u42 Z463 42),Z6148,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1429,Z6979,Z1429,Z1429⟩,(R u56 Z2654 56),Z4757⟩,⟨⟨Z691,(R Z6387 u88 88),Z691,Z691⟩,⟨Z1765,Z7134,Z1765,Z1765⟩,(R Z3119 u122 122),(R (R Z5001 u62 62) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5652 u60 60) u62 62) u126 126),Z88,Z88⟩,⟨(R Z964 u81 81),Z6640,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z2058 102),(R Z7520 u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3616⟩,⟨⟨(R u15 Z320 15),Z6038,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1203 u22 22),Z6825,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7714,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3976⟩,⟨⟨(R u15 Z519 15),Z6252,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1495,Z7031,Z1495,Z1495⟩,(R u113 Z2739 113),Z4807⟩,⟨⟨Z719,Z6423,Z719,Z719⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z7308 u88 88),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u127 Z3257 127),(R (R Z5053 u62 62) u126 126)⟩⟩,⟨⟨⟨Z162,Z5823,Z162,Z162⟩,⟨(R Z991 u18 18),Z6696,(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R u42 Z2141 42),(R Z7543 u88 88),(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3665⟩,⟨⟨Z366,Z6074,Z366,Z366⟩,⟨(R u26 Z1294 26),Z6867,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u49 Z2514 49),Z7766,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z4204⟩,⟨⟨(R Z587 u44 44),Z6306,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7085 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2850 127),Z4879⟩,⟨⟨(R u79 Z747 79),Z6507,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1905 102),Z7346,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3319,Z5179⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R Z5871 u60 60) u62 62) u126 126),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u86 Z1053 86),Z6735,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2219 108),Z7585,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3735⟩,⟨⟨Z406,Z6112,Z406,Z406⟩,⟨Z1390,Z6925,Z1390,Z1390⟩,(R u113 Z2573 113),(R (R Z4648 u62 62) u126 126)⟩,⟨⟨(R u15 Z621 15),(R Z6356 u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1654 u88 88),Z7105,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2958 113),Z4922⟩,⟨⟨(R u15 Z764 15),Z6556,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1964 102),(R Z7404 u88 88),(R u102 Z1964 102),(R u102 Z1964 102)⟩,Z3395,(R Z5266 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5306 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z785 79),Z6563,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1969 102),Z7446,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3437⟩,⟨⟨(R u1 Z201 1),Z5968,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z6742,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7636,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3761⟩,⟨⟨(R u65 Z437 65),Z6122,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1396 26),(R Z6949 u88 88),(R u26 Z1396 26),(R u26 Z1396 26)⟩,(R u49 Z2598 49),Z4734⟩,⟨⟨(R u79 Z648 79),(R Z6363 u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7114,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3051 127),(R Z4935 u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5504 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z6615,Z917,Z917⟩,⟨Z2025,(R Z7505 u88 88),Z2025,Z2025⟩,Z3519⟩,⟨⟨Z275,Z6008,Z275,Z275⟩,⟨(R Z1177 u88 88),(R Z6800 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2347,Z7682,Z2347,Z2347⟩,Z3817⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z6160,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨(R Z1441 u90 90),Z6990,(R Z1441 u90 90),(R Z1441 u90 90)⟩,(R u100 Z2689 100),Z4769⟩,⟨⟨Z697,(R Z6394 u88 88),Z697,Z697⟩,⟨(R u100 Z1797 100),Z7150,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u127 Z3166 127),(R Z5010 u60 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5707 u60 60) u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z970,Z6647,Z970,Z970⟩,⟨Z2083,(R Z7527 u88 88),Z2083,Z2083⟩,Z3633⟩,⟨⟨(R u79 Z340 79),Z6050,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,Z6833,Z1274,Z1274⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7733,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z4036⟩,⟨⟨(R u79 Z550 79),Z6267,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1501 26),Z7060,(R u26 Z1501 26),(R u26 Z1501 26)⟩,Z2753,Z4830⟩,⟨⟨(R u15 Z726 15),Z6444,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z7314 u88 88),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u127 Z3263 127),Z5090⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5833 u60 60),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1005,(R Z6717 u88 88),Z1005,Z1005⟩,⟨(R u58 (R u42 Z2146 42) 58),(R Z7553 u88 88),(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,Z3686⟩,⟨⟨Z377,Z6087,Z377,Z377⟩,⟨(R u58 (R u26 Z1304 26) 58),Z6881,(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨(R u113 Z2527 113),Z7820,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z4356⟩,⟨⟨(R u108 Z595 108),Z6320,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7091 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u56 Z2872 56),(R (R Z4893 u62 62) u126 126)⟩,⟨⟨(R u79 Z752 79),Z6526,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1953 102),Z7360,(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z3328,Z5210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z789 79),Z6574,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1973 102),(R Z7489 u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z3454⟩,⟨⟨(R u65 Z233 65),Z5980,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z6765 u88 88),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2295,Z7646,Z2295,Z2295⟩,Z3765⟩,⟨⟨(R u65 Z447 65),Z6130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1406 26),(R Z6956 u88 88),(R u26 Z1406 26),(R u26 Z1406 26)⟩,(R u113 Z2624 113),Z4743⟩,⟨⟨(R u79 Z659 79),(R Z6371 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7121,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3062 127),(R Z4964 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5604,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z948,Z6620,Z948,Z948⟩,⟨Z2030,(R Z7510 u88 88),Z2030,Z2030⟩,Z3536⟩,⟨⟨(R u102 Z288 102),Z6019,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u56 Z1189 56),Z6806,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u42 Z2361 42),Z7691,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3832⟩,⟨⟨(R Z506 u90 90),Z6234,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1446 u90 90),Z6999,(R Z1446 u90 90),(R Z1446 u90 90)⟩,(R u49 Z2707 49),Z4778⟩,⟨⟨Z708,Z6404,Z708,Z708⟩,⟨Z1817,Z7156,Z1817,Z1817⟩,(R u127 Z3249 127),Z5032⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5741 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z978,Z6663,Z978,Z978⟩,⟨Z2125,(R Z7532 u88 88),Z2125,Z2125⟩,Z3642⟩,⟨⟨(R u79 Z346 79),Z6058,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6841,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2476 u44 44),Z7748,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z4092⟩,⟨⟨(R u79 Z557 79),Z6284,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1528 86),Z7066,(R u86 Z1528 86),(R u86 Z1528 86)⟩,Z2806,Z4851⟩,⟨⟨(R u15 Z735 15),Z6460,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1892 u38 38),Z7322,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3274 63),(R (R Z5137 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z5855 u60 60),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1021 u88 88),Z6724,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u58 (R u42 Z2156 42) 58),(R Z7562 u88 88),(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,Z3691⟩,⟨⟨Z394,Z6092,Z394,Z394⟩,⟨Z1364,Z6891,Z1364,Z1364⟩,⟨(R u113 Z2532 113),Z7830,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z4456⟩,⟨⟨Z605,Z6335,Z605,Z605⟩,⟨Z1629,Z7096,Z1629,Z1629⟩,(R u56 Z2878 56),(R (R (R Z4903 u60 60) u62 62) u126 126)⟩,⟨⟨(R u79 Z757 79),Z6538,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1957 102),Z7385,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3357,(R (R Z5221 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5453 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z794 79),Z6588,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,(R Z7494 u88 88),Z1977,Z1977⟩,Z3467⟩,⟨⟨Z244,Z5990,Z244,Z244⟩,⟨Z1129,Z6776,Z1129,Z1129⟩,⟨Z2327,Z7664,Z2327,Z2327⟩,Z3774⟩,⟨⟨Z455,Z6140,Z455,Z455⟩,⟨Z1426,Z6969,Z1426,Z1426⟩,(R u113 Z2636 113),(R (R Z4750 u62 62) u126 126)⟩,⟨⟨Z688,(R Z6376 u88 88),Z688,Z688⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),Z7130,(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,Z3115,(R Z4989 u60 60)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5646 u62 62) u126 126),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z952,Z6631,Z952,Z952⟩,⟨(R u56 Z2050 56),(R Z7515 u88 88),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3572⟩,⟨⟨Z300,Z6024,Z300,Z300⟩,⟨(R u56 Z1200 56),Z6819,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u102 Z2389 102),Z7706,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3868⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z6246,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1482,Z7019,Z1482,Z1482⟩,(R u113 Z2732 113),Z4800⟩,⟨⟨Z715,Z6412,Z715,Z715⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7168,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u127 Z3253 127),Z5047⟩⟩,⟨⟨⟨Z139,(R Z5748 u60 60),Z139,Z139⟩,⟨Z988,Z6691,Z988,Z988⟩,⟨(R Z2133 u106 106),(R Z7537 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3651⟩,⟨⟨Z356,Z6066,Z356,Z356⟩,⟨(R u26 Z1289 26),Z6846,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2491 108),Z7756,(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R (R Z4120 u62 62) u126 126)⟩,⟨⟨Z579,Z6298,Z579,Z579⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z7082 u88 88),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,(R u127 Z2846 127),(R (R Z4858 u62 62) u126 126)⟩,⟨⟨(R u79 Z744 79),Z6486,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1899 102),Z7341,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R Z3316 u120 120) u126 126),(R Z5146 u60 60)⟩⟩,⟨⟨⟨Z184,(R Z5864 u60 60),Z184,Z184⟩,⟨(R Z1048 u22 22),Z6732,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2212 u44 44),Z7578,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3722⟩,⟨⟨(R Z403 u88 88),Z6106,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1382,Z6899,Z1382,Z1382⟩,(R u113 (R Z2540 u81 81) 113),(R (R Z4552 u62 62) u126 126)⟩,⟨⟨(R u108 Z610 108),(R Z6350 u88 88),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1645,Z7101,Z1645,Z1645⟩,(R u113 Z2953 113),Z4917⟩,⟨⟨(R u15 Z761 15),Z6547,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1961 102),(R Z7400 u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z3375,(R (R Z5257 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5462 u60 60),Z35,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z6594,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2007,(R Z7501 u88 88),Z2007,Z2007⟩,Z3505⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5998,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1167,(R Z6795 u88 88),Z1167,Z1167⟩,⟨Z2338,Z7671,Z2338,Z2338⟩,Z3799⟩,⟨⟨(R u42 (R u26 Z469 26) 42),Z6155,(R u42 (R u26 Z469 26) 42),(R u42 (R u26 Z469 26) 42)⟩,⟨Z1437,Z6980,Z1437,Z1437⟩,(R (R (R Z2671 u36 36) u50 50) u60 60),Z4760⟩,⟨⟨Z692,(R Z6388 u88 88),Z692,Z692⟩,⟨(R Z1786 u36 36),Z7135,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u63 Z3140 63),Z5004⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5659,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z965 u81 81),Z6642,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z2060 102),(R Z7522 u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3618⟩,⟨⟨(R u79 Z328 79),Z6040,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,Z6826,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7715,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3992⟩,⟨⟨(R u15 Z531 15),Z6254,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,Z7034,Z1496,Z1496⟩,(R u113 Z2743 113),Z4809⟩,⟨⟨Z720,Z6424,Z720,Z720⟩,⟨(R u100 Z1856 100),(R Z7309 u88 88),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u127 Z3258 127),(R (R (R Z5056 u60 60) u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5824,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u82 Z998 82),Z6702,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u58 (R u42 Z2142 42) 58),(R Z7546 u88 88),(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,Z3668⟩,⟨⟨Z369,Z6075,Z369,Z369⟩,⟨(R u58 (R u26 Z1295 26) 58),Z6870,(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨(R u49 Z2520 49),Z7779,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z4240⟩,⟨⟨(R Z588 u44 44),Z6308,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7086 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2852 127),(R Z4881 u60 60)⟩,⟨⟨(R u79 Z748 79),Z6508,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1906 102),Z7350,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3320,(R (R Z5186 u62 62) u126 126)⟩⟩,⟨⟨⟨Z188,Z5954,Z188,Z188⟩,⟨(R u86 Z1057 86),Z6736,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2241,Z7590,Z2241,Z2241⟩,Z3756⟩,⟨⟨(R u1 Z415 1),(R Z6114 u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,Z6929,Z1392,Z1392⟩,(R u113 (R u82 Z2574 82) 113),Z4680⟩,⟨⟨(R u15 Z634 15),(R Z6358 u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1655,Z7107,Z1655,Z1655⟩,(R Z2961 u122 122),Z4924⟩,⟨⟨(R u15 Z765 15),Z6558,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1965 102),(R Z7407 u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z3397,(R (R Z5267 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21787 ok21787)
