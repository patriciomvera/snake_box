import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s34365 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 1098968476816900132) (lf 57349)) (node (lf 8486322024707295297670) (lf 927827290380009496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906414733) (lf 981890277923520576) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 909834883244310596) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3449251) (lf 93462246850602) (lf 5033271307)) (node (lf 131403384971407) (lf 1080981565829988376) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 105015306608690) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130803) (lf 6272631650169745866760) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691192343) (lf 1135014318951071772) (lf 108857020432432) (lf 3691192343)) (node (lf 66524279136297) (lf 7600842277067709333544) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767837) (lf 860290892853379092) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 666609713886167052) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778263) (lf 1080971125435793466) (lf 1062952873400860732) (lf 778263)) (node (lf 96718788228421268288241696) (lf 1135002771931168814) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 945860936517435434) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 846758097833033748) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3490127) (lf 8707709969688055742500) (lf 1335435)) (node (lf 11342766217) (lf 1116985074618007576) (lf 11342766217) (lf 11342766217)) (node (lf 1071978770998051014) (lf 9150666030031676768320) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722499121) (lf 945864779774967878) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537246853) (lf 3506559) (lf 990885382684344362) (lf 10537246853)) (node (lf 1466419) (lf 7084333436405832597532) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 882810539452432392) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710259286072) (lf 6936741458422261956616) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 84628054252196339615170568) (lf 878301994572759086) (lf 1098997064119550000) (lf 84628054252196339615170568)) (node (lf 103916399648939) (lf 864783493069537320) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 1004421474092253204) (lf 778331) (lf 778331)) (node (lf 974943) (lf 8707610877302113878028) (lf 974943) (lf 974943))) (node (node (lf 1826959) (lf 1116999922857476160) (lf 990899676335702084) (lf 1826959)) (node (lf 11953940565910645915652) (lf 864791189650931766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1958119) (lf 111057050353712) (lf 1958119) (lf 1958119)) (node (lf 3522845) (lf 9002857866071852417044) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 8117513238520078680100) (lf 10000343173)) (node (lf 4094042155) (lf 963870381587218456) (lf 4094042155) (lf 4094042155)) (node (lf 102158438020455122562727954) (lf 8855446074954330406990) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 972892981051457618) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970460827784) (lf 117658683621400) (lf 7969939289228668715050) (lf 87970460827784)) (node (lf 12685041813) (lf 8855274910680699322396) (lf 12685041813) (lf 12685041813)) (node (lf 66526963769369) (lf 666609717040283660) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980598971) (lf 891787497708126216) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 1116988376039227438) (lf 891820483057057848) (lf 14698373275)) (node (lf 8389107771) (lf 8265105207707556298792) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564942040) (lf 891817740586237988) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445859000902036996286) (lf 972854491231944716) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 303139) (lf 123158389325908) (lf 990900775847329862) (lf 303139)) (node (lf 4765294601) (lf 8265105215404137693238) (lf 4765294601) (lf 4765294601)) (node (lf 136355549855972) (lf 105015306289202) (lf 136355549855972) (lf 136355549855972)) (node (lf 3326247) (lf 1062930883168305172) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 1098969576328527910) (lf 13355786375)) (node (lf 7315365925) (lf 1135012667535654936) (lf 7315365925) (lf 7315365925)) (node (lf 64327135158341) (lf 1135030259721961556) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681428) (lf 1062970465587028060) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12013723795) (lf 878304192388087836) (lf 120952453529648) (lf 12013723795)) (node (lf 31339772796967) (lf 9298086840443081441308) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 945832893937762316) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 7969876220142187741192) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386137229) (lf 1116992774085738550) (lf 990907372917112888) (lf 103914386137229)) (node (lf 1564735) (lf 7600923345159537033262) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 860280998456541222) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 1062926485121794060) (lf 17249018097) (lf 17249018097))) (node (node (lf 56628540137479) (lf 1135026965952036954) (lf 1098993765584617552) (lf 56628540137479)) (node (lf 99740291233317385788735498) (lf 981886979388637242) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 129755190755384) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 7231889378995314442276) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 891802890870915108) (lf 155659)) (node (lf 22542605918217) (lf 1080949679992307736) (lf 22542605918217) (lf 22542605918217)) (node (lf 129755929673868) (lf 1135012667535818816) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449731119) (lf 972885278027612228) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 3187075) (lf 93463857463338) (lf 11476770955)) (node (lf 1071961176664227982) (lf 1135026961187029016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415303) (lf 118760074371160) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 7231862342004387381256) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 878304193193394216) (lf 972888576092618800) (lf 12282159251)) (node (lf 66524816023577) (lf 9150368779262130241576) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101305051) (lf 1004410478975811604) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513900345000124) (lf 738667307924226060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319063) (lf 927847087293972544) (lf 9003002003250161090620) (lf 1319063)) (node (lf 1153027620231151776) (lf 9298140893534214635566) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2007269) (lf 1004423674591936554) (lf 2007269) (lf 2007269)) (node (lf 3277077) (lf 990873288056373268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 7969876235535350530084) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 864786790262095896) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092016033906830) (lf 981897974504915022) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991998988336) (lf 990900776048754758) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301985295) (lf 107212852920344) (lf 846770193803214890) (lf 5301985295)) (node (lf 12550856883) (lf 8264925057125391384604) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348761) (lf 1004411577682149384) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018101) (lf 801715503818473480) (lf 17249018101) (lf 17249018101))) (node (node (lf 3959660571) (lf 878307492130979886) (lf 972875381952938034) (lf 3959660571)) (node (lf 138001394393243) (lf 8855301938875533361192) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827035) (lf 1098983322371915796) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 7231889365801174908940) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 963883583041880142) (lf 8117513256112264724548) (lf 4362346525)) (node (lf 6912925767) (lf 9150449851752004452406) (lf 6912925767) (lf 6912925767)) (node (lf 16040911047) (lf 115461539381296) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 7748515297854340235284) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 8707836070477622345764) (lf 11074117765)) (node (lf 2885984269) (lf 1116992771199516696) (lf 2885984269) (lf 2885984269)) (node (lf 133605092909203) (lf 9298239990318203011150) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 990907373118521426) (lf 16577880243) (lf 16577880243))) (node (node (lf 10738581640) (lf 123158389325848) (lf 9003001993354556440618) (lf 10738581640)) (node (lf 16443138197) (lf 864776895999770652) (lf 16443138197) (lf 16443138197)) (node (lf 15034163414) (lf 860280996711710732) (lf 15034163414) (lf 15034163414)) (node (lf 16846250171) (lf 990866690986672136) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 878304194132918326) (lf 990899676335603768) (lf 51129237020685)) (node (lf 68723839311901) (lf 8855446054063609479208) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 105014366961700) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 882782497342423052) (lf 8658067553) (lf 8658067553))) (node (node (lf 1351843) (lf 981902379597906006) (lf 9002956972751445442630) (lf 1351843)) (node (lf 5973352517) (lf 9298167919530025418806) (lf 5973352517) (lf 5973352517)) (node (lf 136355549855912) (lf 972875382422962226) (lf 136355549855912) (lf 136355549855912)) (node (lf 3391789) (lf 9002983966861419020308) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 990883183661088806) (lf 13355901063)) (node (lf 11068532865974057385996) (lf 1008919572671741976) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 51133264076821) (lf 8855419057754612645974) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104933028083) (lf 1099008064269221996) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 927848736091652124) (lf 891816085010481200) (lf 14161436819)) (node (lf 93696104730988573316399126) (lf 1080949679992766492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191345281055680184474) (lf 990896930777956364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 891787498379329544) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117288054694580748428) (lf 864793393975787578) (lf 1062970465587003448) (lf 8117288054694580748428)) (node (lf 516143) (lf 8855301942174068244526) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 122606687027238) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 738671705970737172) (lf 17248952513) (lf 17248952513))) (node (node (lf 88859811120682653817520134) (lf 1117015865977405536) (lf 1062970465587003472) (lf 88859811120682653817520134)) (node (lf 15772377291) (lf 8265105217603160948794) (lf 15772377291) (lf 15772377291)) (node (lf 8389501035) (lf 882808887433527356) (lf 8389501035) (lf 8389501035)) (node (lf 3277113) (lf 7969759141945038684196) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1062939679261130788) (lf 1204357)) (node (lf 31339370061861) (lf 819747494782369816) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695823) (lf 9298122889031309770816) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1062957277017636932) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 3416479) (lf 6936777505910978658346) (lf 11476885643)) (node (lf 7583703087) (lf 1117024657037197336) (lf 7583703087) (lf 7583703087)) (node (lf 9076798002144061571270) (lf 860277697908342792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 747672308155727880) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 107213658685480) (lf 129749620490288) (lf 14429905047)) (node (lf 11511308765289750265880) (lf 819747496795750440) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832853149) (lf 909832138022010900) (lf 14832853149) (lf 14832853149)) (node (lf 1056891) (lf 7305649320498383061004) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 963877535526600768) (lf 8117459212916736180292) (lf 1269911)) (node (lf 581699) (lf 9150666020136072118318) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 105015306240048) (lf 15906676933) (lf 15906676933)) (node (lf 3408153) (lf 81369229623316) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 891802891542118436) (lf 4630585349)) (node (lf 102816082649227) (lf 1008901980485435416) (lf 102816082649227) (lf 102816082649227)) (node (lf 7584096337) (lf 1135020364117213262) (lf 7584096337) (lf 7584096337)) (node (lf 17248952557) (lf 1098987168514957382) (lf 17248952557) (lf 17248952557))) (node (node (lf 1695887) (lf 100066497314840) (lf 882798990822244394) (lf 1695887)) (node (lf 16308986035) (lf 6863008536317934354460) (lf 16308986035) (lf 16308986035)) (node (lf 6510288981) (lf 972882532000006152) (lf 6510288981) (lf 6510288981)) (node (lf 1153058410315284696) (lf 891787497708060680) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537361555) (lf 107214061338670) (lf 9003001997752602951730) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 8265069178910537269288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555800657) (lf 860280998322323492) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056431) (lf 8707628891700623392780) (lf 2056431) (lf 2056431))) (node (node (lf 6510092321) (lf 1080977173353726030) (lf 9002983993249698086980) (lf 6510092321)) (node (lf 118211393151111) (lf 8855364996966898057270) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 122610042732592) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 7748524305053594992660) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 6936741474914936373286) (lf 13221798021)) (node (lf 7315218445) (lf 1135009369000722456) (lf 7315218445) (lf 7315218445)) (node (lf 1089990970752647314) (lf 1080981565829988436) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9224480056519836713138) (lf 1098993765584724050) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1812111379) (lf 136352529055768) (lf 972875381952888880) (lf 1812111379)) (node (lf 16443023509) (lf 9150449837458353291292) (lf 16443023509) (lf 16443023509)) (node (lf 16644833497) (lf 860290892316508172) (lf 16644833497) (lf 16644833497)) (node (lf 68727732084845) (lf 846751502105542664) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280076) (lf 927848737836482614) (lf 945864778902454328) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 819750795330633774) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 972867685841567780) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 7305757406889440149516) (lf 8658034753) (lf 8658034753))) (node (node (lf 1351717) (lf 1117010366271782998) (lf 9003002008747719229510) (lf 1351717)) (node (lf 1477229061658427400) (lf 7896071256936496496698) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 7181262891) (lf 105015977410616) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 6936723459416915230756) (lf 3408175) (lf 3408175)))) (node (node (node (lf 22541666164743) (lf 3178869) (lf 8117414160427787976742) (lf 22541666164743)) (node (lf 61026184060967) (lf 117653516222488) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327672045637) (lf 9150593984532266614870) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980582645) (lf 630578718380752904) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182981046451145187346) (lf 981874339434151964) (lf 1062952873400696880) (lf 10182981046451145187346)) (node (lf 1107989974220161190) (lf 8265105201110486532124) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 1098955282677751820) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 972852292208951304) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414157133615890572) (lf 102265520816186) (lf 7969876248729490063420) (lf 8117414157133615890572)) (node (lf 1564847) (lf 8265069182209072152622) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1098983323579875366) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 9002749779680795328532) (lf 3195139) (lf 3195139))) (node (node (lf 100616656707719) (lf 1135039060579942512) (lf 9002984000946279481426) (lf 100616656707719)) (node (lf 14832722117) (lf 927847081992372288) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091627) (lf 945859282216828988) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473723) (lf 90163711967268) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 846766895268331556) (lf 1204359)) (node (lf 10920724719606218145800) (lf 92364614205464) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 100949364644900102929432590) (lf 9298140903429819285568) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 1098986069003329604) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 3359103) (lf 846770192461004842) (lf 1155085)) (node (lf 4362477609) (lf 756690504942682140) (lf 4362477609) (lf 4362477609)) (node (lf 9076798001593970114710) (lf 105012487651336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515480) (lf 7969741112153366380552) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 48932092846101) (lf 1080971124227833896) (lf 1062964968028782640) (lf 48932092846101)) (node (lf 67624059232307) (lf 9297978760649094119464) (lf 67624059232307) (lf 67624059232307)) (node (lf 16980353181) (lf 945837291984273428) (lf 16980353181) (lf 16980353181)) (node (lf 1007735) (lf 8117306059743079727116) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 1008913531800387648) (lf 8117477227315245695044) (lf 1237135)) (node (lf 1630403) (lf 837769591886659638) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 107764957872176) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 1098959680723943444) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3473751) (lf 972867685371740196) (lf 2483200005)) (node (lf 1053937981793255562) (lf 837769590141796376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033618214931) (lf 9298122896727891165262) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 122609640030288) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 107215269134360) (lf 891806190077001770) (lf 13892706439)) (node (lf 133602945163411) (lf 7084387479601361141788) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973385241) (lf 1004423672310235144) (lf 5973385241) (lf 5973385241)) (node (lf 8255135803) (lf 1062924286098276360) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 1008901984982138926) (lf 972880879511109688) (lf 12550627475)) (node (lf 4362575931) (lf 1008898681950863400) (lf 4362575931) (lf 4362575931)) (node (lf 106390194929471084095471648) (lf 860290893927120932) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023647) (lf 891789696731316236) (lf 2023647) (lf 2023647))) (node (node (lf 1581217) (lf 117660831105108) (lf 7748542346939895201862) (lf 1581217)) (node (lf 1035945575395639430) (lf 1080963973643927606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712081637) (lf 129755190755376) (lf 16712081637) (lf 16712081637)) (node (lf 3162407) (lf 7748542319452104507412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 882796790993518630) (lf 4765048839)) (node (lf 4094042125) (lf 981890277923356696) (lf 4094042125) (lf 4094042125)) (node (lf 64327403610195) (lf 1117012562409111636) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867109) (lf 1062968266563772504) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10134659219) (lf 783715955829489692) (lf 108856349229104) (lf 10134659219)) (node (lf 134152365310100) (lf 8043708243428550230044) (lf 134152365310100) (lf 134152365310100)) (node (lf 104576584825608357357961242) (lf 891817738975625228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 9002857859474782650376) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230805) (lf 1008906383028650038) (lf 111056043720760) (lf 121506572230805)) (node (lf 16980123837) (lf 7084387489496965791790) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1062954526426628132) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 8707745985290935238668) (lf 17249050873) (lf 17249050873))) (node (node (lf 15369314469) (lf 1008926176385433690) (lf 8117513259410799607882) (lf 15369314469)) (node (lf 12175328519692063694914) (lf 9298023806540972556346) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906726059) (lf 115461539381304) (lf 15906726059) (lf 15906726059)) (node (lf 3195187) (lf 765702099828031524) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11342520455) (lf 3252619) (lf 972868784883367974) (lf 11342520455)) (node (lf 91277957943850287122169870) (lf 136347495596056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632900) (lf 9298167939321234718810) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 666607514862911496) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 1080953531236483100) (lf 972885277557686320) (lf 10537312403)) (node (lf 35737953558569) (lf 8855446047466539712540) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 860280997248581652) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653501) (lf 8117540244724680163336) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778273) (lf 981891933633462330) (lf 8707755018878469062716) (lf 778273)) (node (lf 35737953509409) (lf 981880382318870574) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876069) (lf 105014769418282) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7969759133148945661972) (lf 3350935) (lf 3350935))) (node (node (lf 6715398561535624495238) (lf 783712100156669976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832722061) (lf 8855365002464456196160) (lf 14832722061) (lf 14832722061)) (node (lf 16175177957) (lf 990895278490615868) (lf 16175177957) (lf 16175177957)) (node (lf 3375425) (lf 90165322580004) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 6936777502612443775012) (lf 90117)) (node (lf 1384489) (lf 85767544340504) (lf 1384489) (lf 1384489)) (node (lf 15906611341) (lf 1008911876090396736) (lf 15906611341) (lf 15906611341)) (node (lf 7584211023) (lf 122608700489796) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3473785) (lf 846770192460939306) (lf 5033517067)) (node (lf 855780147877691534) (lf 1117010363385823256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748167) (lf 12818571320) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 738665108900970504) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838675991) (lf 783718705078321192) (lf 972886377069330480) (lf 5838675991)) (node (lf 66524279136281) (lf 783718699776720936) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 846758100181942292) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104127525053) (lf 8707529812508821061644) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 516111) (lf 1116999922454822970) (lf 1098981670956695612) (lf 516111)) (node (lf 96718788228421268288176160) (lf 8043744282121173909550) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852564517) (lf 972882534281707562) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 882786895388868628) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3539279) (lf 9002857874867945439268) (lf 1597579)) (node (lf 11342749833) (lf 1134999473395925016) (lf 11342749833) (lf 11342749833)) (node (lf 999912930287337614) (lf 9298239982621621616704) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242064) (lf 972886383981690950) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1155205) (lf 3539327) (lf 1062942977796014122) (lf 1155205)) (node (lf 11289668611578869858322) (lf 7600842270470639566876) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 48934106603545) (lf 882780300131205128) (lf 48934106603545) (lf 48934106603545)) (node (lf 13872528070710125068344) (lf 765686708812726280) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 84628054252200188107210760) (lf 837765199141748782) (lf 1062970465587003440) (lf 84628054252200188107210760)) (node (lf 103916399648923) (lf 7896071247040891846696) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 990896931314827284) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 765688905688498188) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8191210140627507527822) (lf 1135012670153392192) (lf 1062957271447371844) (lf 8191210140627507527822)) (node (lf 125357547602052) (lf 8043645207327418089526) (lf 125357547602052) (lf 125357547602052)) (node (lf 2023655) (lf 5369225264) (lf 2023655) (lf 2023655)) (node (lf 3359007) (lf 7305793440084505690132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 8707809048879858073636) (lf 11074084997)) (node (lf 3288686605) (lf 981884780365135896) (lf 3288686605) (lf 3288686605)) (node (lf 102158438020456222074355730) (lf 9150593980134220103758) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 972892974609006674) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970460827784) (lf 117660831105048) (lf 9002956957358282653738) (lf 87970460827784)) (node (lf 16443220147) (lf 9150422815860589019164) (lf 16443220147) (lf 16443220147)) (node (lf 8120901657) (lf 860277698176778252) (lf 8120901657) (lf 8120901657)) (node (lf 16846315739) (lf 74772159856648) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 1116999921649516590) (lf 107757508788280) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 8855401018067335692328) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714764448) (lf 891802892548751396) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105473) (lf 1062926485121531916) (lf 2105473) (lf 2105473))) (node (node (lf 319523) (lf 131954482479188) (lf 1098987168514834502) (lf 319523)) (node (lf 5973352519) (lf 8265123229802647207990) (lf 5973352519) (lf 5973352519)) (node (lf 1117024664420122792) (lf 882810542271004722) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3424553) (lf 1098959680724140052) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 846767993437749286) (lf 11208351879)) (node (lf 7315169293) (lf 113255335444504) (lf 7315169293) (lf 7315169293)) (node (lf 46734814781461) (lf 1117024657037197396) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316500) (lf 1062972122370768988) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161207443) (lf 864780749122306076) (lf 129749620293680) (lf 14161207443)) (node (lf 65424633258023) (lf 963856087936303132) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 972882532268441612) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 8117450172732132589576) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572181645) (lf 1116999922186387510) (lf 1098993765584617528) (lf 121506572181645)) (node (lf 532543) (lf 864786791604420654) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 105014500917286) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 8707836057283482812428) (lf 17249018081) (lf 17249018081))) (node (node (lf 88858040197222780681601030) (lf 1080987066810892384) (lf 990910671452045392) (lf 88858040197222780681601030)) (node (lf 14698537163) (lf 1008908577555513402) (lf 14698537163) (lf 14698537163)) (node (lf 15772246187) (lf 134153237332024) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 7305676355290286866468) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 90165322645540) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 1116978477548142616) (lf 31339370061863) (lf 31339370061863)) (node (lf 129757137682572) (lf 8043744292016778559552) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194347) (lf 1004421477313478724) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 3219847) (lf 972870983906361386) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 1080987063388209176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 120959097626716) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880247) (lf 738665111048454152) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 864783498371137576) (lf 115454224498736) (lf 14429642899)) (node (lf 66524279021593) (lf 9297942731852075089960) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218715) (lf 891817739512496148) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513899808129212) (lf 738667308461096972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319055) (lf 927848738507571264) (lf 891820483728162884) (lf 1319055)) (node (lf 140750441922720) (lf 8855446057362144362542) (lf 140750441922720) (lf 140750441922720)) (node (lf 1876165) (lf 1062954526829281322) (lf 1876165) (lf 1876165)) (node (lf 3293461) (lf 1062930883168043028) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3227987) (lf 8117450188125295378468) (lf 1089541)) (node (lf 3154468875) (lf 927837185984806936) (lf 3154468875) (lf 3154468875)) (node (lf 6510223439) (lf 1008919572671791182) (lf 6510223439) (lf 6510223439)) (node (lf 13577380161132323012656) (lf 1004423676470984774) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1171595) (lf 107213658325016) (lf 7969840210036866383914) (lf 1171595)) (node (lf 12282388627) (lf 8855220867485170778140) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 105012487913480) (lf 8120901719) (lf 8120901719)) (node (lf 141303956283609) (lf 74770549178376) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107144219) (lf 927837191689322542) (lf 8117414167024857743410) (lf 6107144219)) (node (lf 138001260109995) (lf 9150449844055423057960) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 1098959680724262932) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 7305676342096147333132) (lf 2105567) (lf 2105567))) (node (node (lf 6509830173) (lf 981897981551394894) (lf 9002956971651933814852) (lf 6509830173)) (node (lf 56630687948871) (lf 9298023804341949300790) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 115455096930352) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 7969876226739257507860) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 9002983975657512042532) (lf 13221601413)) (node (lf 7315218469) (lf 864793387331960856) (lf 7315218469) (lf 7315218469)) (node (lf 1089990970954113218) (lf 9298276019115222040654) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 1062964973599031378) (lf 16846315731) (lf 16846315731))) (node (node (lf 10738565256) (lf 131952334995480) (lf 97860293378096) (lf 10738565256)) (node (lf 12684927125) (lf 8043645193033766928412) (lf 12684927125) (lf 12684927125)) (node (lf 136354476007638) (lf 105012756086796) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846119099) (lf 1062924286098341896) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 864791194952532022) (lf 1062957271447273528) (lf 51131384569877)) (node (lf 8389107741) (lf 9298167911833444024360) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 945860936114782244) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 972854491232010252) (lf 8658067521) (lf 8658067521))) (node (node (lf 1368227) (lf 1008923975214694486) (lf 8117540278809540624454) (lf 1368227)) (node (lf 5436383241) (lf 9150666024534118629430) (lf 5436383241) (lf 5436383241)) (node (lf 136355549839528) (lf 990896933328093234) (lf 136355549839528) (lf 136355549839528)) (node (lf 3457325) (lf 9003001981259928535060) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 1062940778772758566) (lf 13356032135)) (node (lf 1433647) (lf 1080977167783411736) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 9150566962934502342742) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712114419) (lf 1099008059235991647) (lf 16712114419) (lf 16712114419))) (node (node (lf 7748434236364146507923) (lf 89620667334684) (lf 103359462211632) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1116978477548601372) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 1004423672578670604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 7748524298456525225992) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615939732) (lf 878307492936286266) (lf 1098999263142838328) (lf 8117414157133615939732)) (node (lf 1581247) (lf 9150449847353957941294) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 860290894061338662) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 738671706507608084) (lf 17248821441) (lf 17248821441))) (node (node (lf 100617059377319) (lf 1135030262339436640) (lf 1098999263142838352) (lf 100617059377319)) (node (lf 14698504331) (lf 8265123232001670463546) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 1004410481660166204) (lf 8389533805) (lf 8389533805)) (node (lf 3309881) (lf 8117333094534983532580) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 7231970443788607258660) (lf 1335429)) (node (lf 26940786647049) (lf 837761893560287256) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523139655) (lf 8265123235300205346880) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 1062957271447494724) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3441021) (lf 7231925411090868355114) (lf 13624369291)) (node (lf 35737416622121) (lf 1135039055815114776) (lf 35737416622121) (lf 35737416622121)) (node (lf 8191327264458147414166) (lf 738665112055087112) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 747672308692598792) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 963877533915988008) (lf 134148203872304) (lf 963870385950048390)) (node (lf 11511308769138242289688) (lf 8264961092519480180776) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16980386013) (lf 1004413777510744084) (lf 16980386013) (lf 16980386013)) (node (lf 1056887) (lf 7453223273088327909388) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 981890282822516800) (lf 9002902928456405270596) (lf 1269903)) (node (lf 614467) (lf 9298239972726016966702) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 12818251824) (lf 15906676901) (lf 15906676901)) (node (lf 3424537) (lf 945837291111645204) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 7969885242734605287460) (lf 1409392645)) (node (lf 129205167055019) (lf 1080959575597105176) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271053890756686) (lf 8043744299713359953998) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140753663541484) (lf 972888583004946506) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222795) (lf 107214597963800) (lf 7969876238833885413418) (lf 11745222795)) (node (lf 16308920467) (lf 7084369465202851627036) (lf 16308920467) (lf 16308920467)) (node (lf 66526963769429) (lf 972852292678778888) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056315) (lf 74772159791112) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 963877534318641198) (lf 882808885621522488) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 8855364989270316662824) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537232) (lf 105014366699556) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056415) (lf 76969572433932) (lf 2056415) (lf 2056415))) (node (node (lf 1319069) (lf 1117005968225271886) (lf 9003002007648207601732) (lf 1319069)) (node (lf 1035945575865442498) (lf 9150512902146787754038) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16712081639) (lf 120959097602096) (lf 16712081639) (lf 16712081639)) (node (lf 3260709) (lf 7969885233938512265236) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3490145) (lf 7969759143044550311974) (lf 1105927)) (node (lf 4094042149) (lf 927847081589604376) (lf 4094042149) (lf 4094042149)) (node (lf 8929206034056095482002) (lf 1117010363385823316) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 990910678095855704) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 138549404860440) (lf 1098976173398310960) (lf 3422724115)) (node (lf 103366039732372) (lf 9298023790048298139676) (lf 103366039732372) (lf 103366039732372)) (node (lf 1794139) (lf 882810539720867852) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 7748479262460251439112) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663780156267462668) (lf 107214598209590) (lf 972886377069330488) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 8264961095818015064110) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 1004421475165995044) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 846753701128798220) (lf 8657969249) (lf 8657969249))) (node (node (lf 6778331173) (lf 1117010368419266646) (lf 9003074066341757288518) (lf 6778331173)) (node (lf 1477229061658411016) (lf 8265006138411358617658) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16040960235) (lf 107764957872184) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 747687703466000420) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1677795333) (lf 3277173) (lf 8707709970787567370278) (lf 1677795333)) (node (lf 25841409253391) (lf 119852807913496) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 9298167937122211463254) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114405) (lf 6936606350433440595976) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981044251920580612) (lf 981891931620196380) (lf 891820483057057840) (lf 10182981044251920580612)) (node (lf 1107989974220161174) (lf 8265123215508996046876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555817045) (lf 860277698713649172) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719085) (lf 1062924286098538504) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270363) (lf 107214866645050) (lf 8117450201319434911804) (lf 270363)) (node (lf 1581121) (lf 8855364992568851546158) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1098969576328912934) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 747678905225494548) (lf 3285391) (lf 3285391))) (node (node (lf 127005875314855) (lf 1135043456478969976) (lf 9003002015344788996178) (lf 127005875314855)) (node (lf 15906463941) (lf 7896134310629814681664) (lf 15906463941) (lf 15906463941)) (node (lf 16175177963) (lf 1004418178241675324) (lf 16175177963) (lf 16175177963)) (node (lf 3506491) (lf 846766893926055972) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 7748479277853414228004) (lf 1335431)) (node (lf 10920724719606218129416) (lf 963862685005709336) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 131405532717255) (lf 8855446067257749012544) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 909835982755938374) (lf 16040714415) (lf 16040714415))) (node (node (lf 1206980094170578948) (lf 3383707) (lf 882798990016839722) (lf 1206980094170578948)) (node (lf 7583703081) (lf 8264898035527627112476) (lf 7583703081) (lf 7583703081)) (node (lf 1777753) (lf 105012487716872) (lf 1777753) (lf 1777753)) (node (lf 13872528070710259515448) (lf 8707610875103090622472) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 48932092846089) (lf 1116999921246863400) (lf 1098993765584617520) (lf 48932092846089)) (node (lf 67624059232299) (lf 837761895305265192) (lf 67624059232299) (lf 67624059232299)) (node (lf 1135030266232520860) (lf 1004418175557320724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007727) (lf 8707601870102859120652) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 1080969474624847936) (lf 9002920942854914785348) (lf 1564823)) (node (lf 1663171) (lf 9150422830154240180278) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 107758515421232) (lf 7449927719) (lf 7449927719)) (node (lf 3391773) (lf 7231970434992514236436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 1062939679261327396) (lf 4630683653)) (node (lf 1053944578863022218) (lf 864791188308672536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020456222141603906) (lf 8265123242996786741326) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 122610042732624) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 113260637044760) (lf 8707755008982864412714) (lf 13892968591)) (node (lf 133603213598867) (lf 837755298235498524) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426865689) (lf 1062924286098661384) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599027) (lf 1098953083654111240) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 1008913530592428078) (lf 990895278289027128) (lf 14698111123)) (node (lf 35738222026781) (lf 1080956277062533160) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471083827036192) (lf 882810541331480612) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023615) (lf 909804095509233676) (lf 2023615) (lf 2023615))) (node (node (lf 1843361) (lf 119857706909780) (lf 9002920943954426413126) (lf 1843361)) (node (lf 8486466157489704943750) (lf 1116992771199762486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175112361) (lf 129749620613168) (lf 16175112361) (lf 16175112361)) (node (lf 3211559) (lf 945837291111841812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 91264834207782) (lf 9597689991)) (node (lf 7315365937) (lf 1008911876090232856) (lf 7315365937) (lf 7315365937)) (node (lf 51132995625029) (lf 1135026961187029076) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 1098997069152944216) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403094675) (lf 878297595318222876) (lf 5369167920) (lf 10403094675)) (node (lf 1098981675118133396) (lf 8265069172313467502620) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 104576584825608357357895706) (lf 891789698409218060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 7305793433487435923464) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186381) (lf 1008913531129298998) (lf 118753162035256) (lf 103914386186381)) (node (lf 139101174472861) (lf 837765193840148526) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925349) (lf 1062939679261450276) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 7969885229540465754124) (lf 17249050865) (lf 17249050865))) (node (node (lf 1026913085091496068) (lf 1080983768276009050) (lf 9002956974950468698186) (lf 1026913085091496068)) (node (lf 12175256455500754599946) (lf 927843783457488954) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943819) (lf 118760074313784) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 6567806592340562624548) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11342520453) (lf 3375481) (lf 1062940778772955174) (lf 11342520453)) (node (lf 91277957943849737030778894) (lf 138546787287064) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 9150666047623862812768) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 6936642379230459625480) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 1080971123422527516) (lf 990899676335603760) (lf 10537312389)) (node (lf 35737953558553) (lf 9298167905236374257692) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 105013292957716) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224522429) (lf 8707836055084459556872) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 221207) (lf 1008908582051905594) (lf 9002902924058358759484) (lf 221207)) (node (lf 70922862534705) (lf 1008901980485746734) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852630117) (lf 860290894329774122) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 8707628896098669903892) (lf 3178761) (lf 3178761))) (node (node (lf 8486322024707362447522) (lf 819740897712504856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906463885) (lf 9150512907644345892928) (lf 15906463885) (lf 15906463885)) (node (lf 16980517101) (lf 1062954528037240892) (lf 16980517101) (lf 16980517101)) (node (lf 3408193) (lf 972867685371478052) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 846766893926121508) (lf 155653)) (node (lf 26940786663461) (lf 981870486713761816) (lf 26940786663461) (lf 26940786663461)) (node (lf 129757137682628) (lf 1080969471202066496) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584210991) (lf 945863680263340100) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3506553) (lf 882798990016774186) (lf 9597722763)) (node (lf 1071961176664260774) (lf 1008926169741606936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415315) (lf 107764958093380) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130775) (lf 738665109437841416) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659603) (lf 878297596123529256) (lf 1062958370958917680) (lf 5838659603)) (node (lf 35737953443865) (lf 8264925063722461151272) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718556701) (lf 882810540257738772) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 6125057699778824273932) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86441664369572614215221262) (lf 1135009371618508858) (lf 9002956967253887303740) (lf 86441664369572614215221262)) (node (lf 96718788228421268019740704) (lf 8265105211006091182126) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6778560549) (lf 972870984376451114) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 81369229557780) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3211601) (lf 882795692287361060) (lf 1335443)) (node (lf 92919873962120) (lf 819750793317302296) (lf 92919873962120) (lf 92919873962120)) (node (lf 1071978770998050958) (lf 9298276011418640646208) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242032) (lf 972886377539240006) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1286285) (lf 13086916643) (lf 7231970447087142141994) (lf 1286285)) (node (lf 11289920813158002606098) (lf 783712102706954268) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288983) (lf 891817738707189768) (lf 6510288983) (lf 6510288983)) (node (lf 16712130805) (lf 7969759126551875895304) (lf 16712130805) (lf 16712130805))) (node (node (lf 84628054252200188107194376) (lf 878304193596047406) (lf 1098999263142838320) (lf 84628054252200188107194376)) (node (lf 103916399583387) (lf 8043645199630836695080) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 990873288258060308) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 765688906225369100) (lf 2105595) (lf 2105595))) (node (node (lf 1318945) (lf 1135014321366990912) (lf 1098986069003206724) (lf 1318945)) (node (lf 1630279) (lf 8265006136212335362102) (lf 1630279) (lf 1630279)) (node (lf 1892551) (lf 12818448432) (lf 1892551) (lf 1892551)) (node (lf 3408159) (lf 7453367392674450538516) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 9002956954059747770404) (lf 13221568645)) (node (lf 7315267627) (lf 1008906378532012056) (lf 7315267627) (lf 7315267627)) (node (lf 133605361377491) (lf 9298167932724164952142) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 1004421478253002834) (lf 16443662515) (lf 16443662515))) (node (node (lf 9530605704) (lf 119859854393368) (lf 8117540263416377835562) (lf 9530605704)) (node (lf 12013838485) (lf 9297996768450533867548) (lf 12013838485) (lf 12013838485)) (node (lf 136904298930391) (lf 738667311078342668) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315707) (lf 945830694041878536) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 1135002774548742190) (lf 945863679390810168) (lf 1286173)) (node (lf 4362575901) (lf 8265123222106065813544) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564941984) (lf 909832139095752740) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 1098955282677366796) (lf 8658067577) (lf 8658067577))) (node (node (lf 352291) (lf 136352529055828) (lf 7969939304621831503942) (lf 352291)) (node (lf 5436399625) (lf 8855446061760190873654) (lf 5436399625) (lf 5436399625)) (node (lf 131956832239784) (lf 945860937054306354) (lf 131956832239784) (lf 131956832239784)) (node (lf 3162411) (lf 7969939277134040809492) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 91264834273318) (lf 13355835527)) (node (lf 7315365901) (lf 963883575726948376) (lf 7315365901) (lf 7315365901)) (node (lf 64327135158293) (lf 1135039055815114836) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 1098999268176199772) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013756563) (lf 878307490923020316) (lf 134148203675696) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 981870486714220572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 972854491702034444) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852565098911132447113276) (lf 8707745983091911983112) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121508719730837) (lf 1135007172595253302) (lf 1062968266563715128) (lf 121508719730837)) (node (lf 516155) (lf 8043645202929371578414) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 860285396503117862) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 9003074034455920082956) (lf 17249018049) (lf 17249018049))) (node (node (lf 88859811120685952419553314) (lf 1080987068958376032) (lf 1062968266563715152) (lf 88859811120685952419553314)) (node (lf 15772278987) (lf 1135009369000935482) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 134148203995192) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178809) (lf 765702101975515172) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 972867685371543588) (lf 1106053)) (node (lf 26940786663433) (lf 1134992876326060056) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970471896088716) (lf 8265105220901695832128) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194343) (lf 990899676537126980) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3375485) (lf 990885382684278826) (lf 11476787339)) (node (lf 3288719401) (lf 1117015860944044056) (lf 3288719401) (lf 3288719401)) (node (lf 135804116164807) (lf 134153237332063) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 7969732104954111623176) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 878307491728326696) (lf 118753162035248) (lf 12282159239)) (node (lf 11511056563710617518104) (lf 7084369471799921393704) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 123709890977949) (lf 891794096455729172) (lf 123709890977949) (lf 123709890977949)) (node (lf 9335178535360133824700) (lf 6936714439023520940044) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1564833) (lf 105564055699520) (lf 7748524331441874059332) (lf 1564833)) (node (lf 1597507) (lf 9150593962542034059310) (lf 1597507) (lf 1597507)) (node (lf 1876133) (lf 1098983323848310826) (lf 1876133) (lf 1876133)) (node (lf 3326229) (lf 1098959680723877908) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3277139) (lf 8707745998485074772004) (lf 1409359877)) (node (lf 32438747488267) (lf 95663149137944) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583965263) (lf 1080977167783460942) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188794928) (lf 1062958370959122502) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1171591) (lf 95668450738200) (lf 8117414162626811232298) (lf 1171591)) (node (lf 16308953267) (lf 9150368772665060474908) (lf 16308953267) (lf 16308953267)) (node (lf 5973401625) (lf 122604673957896) (lf 5973401625) (lf 5973401625)) (node (lf 16712114393) (lf 846751500763267080) (lf 16712114393) (lf 16712114393))) (node (node (lf 6107127827) (lf 927848737299611694) (lf 945853783786258482) (lf 6107127827)) (node (lf 7010609527555859234970) (lf 9298023796645367906344) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 1099000914557960212) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 765688907835981836) (lf 2105535) (lf 2105535))) (node (node (lf 4362346521) (lf 1008919577168183374) (lf 8117540277710028996676) (lf 4362346521)) (node (lf 47834057990151) (lf 7896134305132256542774) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 118760074313776) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 8117450179329202356244) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 9003001990056021557284) (lf 11074183301)) (node (lf 4093992973) (lf 102260219002904) (lf 4093992973) (lf 4093992973)) (node (lf 981902380672499858) (lf 981902372551442516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315699) (lf 1062964968028889170) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 131954482479128) (lf 882803388063301680) (lf 1204243)) (node (lf 16443220133) (lf 8265006121918684200988) (lf 16443220133) (lf 16443220133)) (node (lf 16644776150) (lf 860285394758287372) (lf 16644776150) (lf 16644776150)) (node (lf 9298289549712696230074) (lf 1098953083654176776) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127537679366701088780) (lf 878307492667850806) (lf 1098986069003108408) (lf 85837127537679366701088780)) (node (lf 12953559227) (lf 9298239969427482083368) (lf 12953559227) (lf 12953559227)) (node (lf 942181) (lf 945846088077295652) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 1062926485121597452) (lf 8658034801) (lf 8658034801))) (node (node (lf 1400995) (lf 1008923977362178134) (lf 8707836089169320017990) (lf 1400995)) (node (lf 5973254153) (lf 7600923351756606799930) (lf 5973254153) (lf 5973254153)) (node (lf 1925227) (lf 1098983324385181746) (lf 1925227) (lf 1925227)) (node (lf 3506477) (lf 747687701318516772) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 846767994779959334) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 1117005965339246616) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933972254741) (lf 9298140915524447191126) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549875) (lf 6051162634893771505672) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220629) (lf 107212853379100) (lf 972880879511109680) (lf 1220629)) (node (lf 135801968418983) (lf 1134992876326518812) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 1062954524816015372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 7969885227341442498568) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117414157133615939724) (lf 927843788759089210) (lf 1099008059235991608) (lf 8117414157133615939724)) (node (lf 1564859) (lf 9298023799943902789678) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 882810541465698342) (lf 1925315) (lf 1925315)) (node (lf 9482761497348356702400) (lf 7969732111551181389844) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 96218610196615) (lf 1135030264486920288) (lf 1099008059235991632) (lf 96218610196615)) (node (lf 129207314800843) (lf 9298167921729048674362) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389501029) (lf 105015977574460) (lf 8389501029) (lf 8389501029)) (node (lf 3359035) (lf 8707628904894762926116) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 7305757420083579682852) (lf 1597573)) (node (lf 31338833158153) (lf 864783491727163416) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028331806795) (lf 8855419045659984740416) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943791) (lf 1062972120760156228) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 3506557) (lf 7748434245155675324458) (lf 13624500363)) (node (lf 62125695688745) (lf 6420223628153316507676) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061571222) (lf 860278797419986952) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393785) (lf 6936723444023752441864) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31337759285257) (lf 981891932425502760) (lf 972892974139195440) (lf 31337759285257)) (node (lf 1531963) (lf 8855256902879259574312) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 122605479264276) (lf 15101304989) (lf 15101304989)) (node (lf 1056879) (lf 738667310071709708) (lf 1056879) (lf 1056879))) (node (node (lf 1564827) (lf 981891934036115520) (lf 909834882237677636) (lf 1564827)) (node (lf 680003) (lf 9298276001523035996206) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 105015977410608) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 972858889278521364) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 8707755005684329529380) (lf 2483134469)) (node (lf 837765199679471754) (lf 1116988373152940056) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 8265105228598277226574) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 972888576562495562) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 107214866432024) (lf 8707746001783609655338) (lf 13892706443)) (node (lf 102816619585683) (lf 819740899725983772) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287332377) (lf 1004421473286946824) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389615707) (lf 972852292208689160) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 981880387217866798) (lf 891816085010481208) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 963862685006069800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106389051217826615441096736) (lf 860285396368900132) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056383) (lf 846753699786522636) (lf 2056383) (lf 2056383))) (node (node (lf 12953329821) (lf 1117005970372755534) (lf 9003074065242245660740) (lf 12953329821)) (node (lf 963883583311200390) (lf 981884780365381686) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175128745) (lf 120952655151152) (lf 16175128745) (lf 16175128745)) (node (lf 3309861) (lf 8117459186528457113620) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 801731996492890150) (lf 2617319431)) (node (lf 3288637453) (lf 105558753935384) (lf 3288637453) (lf 3288637453)) (node (lf 51133264076883) (lf 1008926169741606996) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867123) (lf 990910671653404760) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570207763) (lf 138551552344088) (lf 103358120001584) (lf 5570207763)) (node (lf 134153036513444) (lf 927827290783072284) (lf 134153036513444) (lf 134153036513444)) (node (lf 51133398278219) (lf 882782499154460684) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 7969840191345168711688) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 963877534855512118) (lf 1062958370958917688) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 8855256906177794457646) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 990896932388569124) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 8707709956493916209164) (lf 8657969217) (lf 8657969217))) (node (node (lf 10773348921001831055364) (lf 1135024766928781398) (lf 945866977925791818) (lf 10773348921001831055364)) (node (lf 1663051) (lf 8855301948771138011194) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 107758515421240) (lf 16846266603) (lf 16846266603)) (node (lf 3522863) (lf 7969741127546529169444) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2751668233) (lf 3309941) (lf 7969876236634862157862) (lf 2751668233)) (node (lf 61026049810471) (lf 123151745450008) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045589) (lf 8855446081551400173658) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549861) (lf 8707493781512778776584) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981046450943836164) (lf 1008895937198424092) (lf 107757508788272) (lf 10182981046450943836164)) (node (lf 1107989974220062870) (lf 8855419025868775440412) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725987057755) (lf 738671709124853780) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 8117513223126915891208) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270359) (lf 963877535123947578) (lf 8707746011679214305340) (lf 270359)) (node (lf 35738222010417) (lf 9150512897748741242926) (lf 35738222010417) (lf 35738222010417)) (node (lf 1597603) (lf 105014769352746) (lf 1597603) (lf 1597603)) (node (lf 3293443) (lf 7969741118750436147220) (lf 3293443) (lf 3293443))) (node (node (lf 100617059360903) (lf 1135043458626453624) (lf 8707854113463434182744) (lf 100617059360903)) (node (lf 13624713357) (lf 8043708263219759530048) (lf 13624713357) (lf 13624713357)) (node (lf 16980484331) (lf 972882535489667132) (lf 16980484331) (lf 16980484331)) (node (lf 3522875) (lf 882795691481890852) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 7969840206738331500580) (lf 1597575)) (node (lf 92919941079177) (lf 1008898681950502936) (lf 92919941079177) (lf 92919941079177)) (node (lf 113813078204559) (lf 9150593972437638709312) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 108864469598278) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246859) (lf 3408255) (lf 93463857528874) (lf 10537246859)) (node (lf 7583834161) (lf 8855193845887406506012) (lf 7583834161) (lf 7583834161)) (node (lf 53332287348821) (lf 122604673761288) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950812216) (lf 765686706665242632) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054144109948558278664) (lf 1135014319756378152) (lf 990910671452045360) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665754) (lf 8855274917277769089064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 972882532805312532) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 9002749775282748817420) (lf 1007711) (lf 1007711))) (node (node (lf 1826967) (lf 1080971125838446656) (lf 945863679390908484) (lf 1826967)) (node (lf 1728707) (lf 9297996782744185028662) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 122608700391472) (lf 7986798631) (lf 7986798631)) (node (lf 3440925) (lf 846758099175309332) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 1098968476817162276) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 927841584031383576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102157552558725185994768402) (lf 9150566958536455831630) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 122610311200848) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722761) (lf 113262784528408) (lf 972870983906623530) (lf 9597722761)) (node (lf 8929061901273685835922) (lf 8043618171436002656284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967257) (lf 1098953083654496264) (lf 8120967257) (lf 8120967257)) (node (lf 16980599019) (lf 846751500763332616) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 1080959579020197934) (lf 1062952873400696888) (lf 12550627467)) (node (lf 68723839311931) (lf 1116985074618368040) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474265) (lf 882795693293994020) (lf 141302345474265) (lf 141302345474265)) (node (lf 1958111) (lf 76971183046668) (lf 1958111) (lf 1958111))) (node (node (lf 15101075617) (lf 119859854393428) (lf 945864778902536262) (lf 15101075617)) (node (lf 5436399685) (lf 1135007169977679926) (lf 5436399685) (lf 5436399685)) (node (lf 16711983273) (lf 134153237332016) (lf 16711983273) (lf 16711983273)) (node (lf 3260711) (lf 972858889278717972) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 972868784883105830) (lf 10134560903)) (node (lf 7315267597) (lf 1080969471201902616) (lf 7315267597) (lf 7315267597)) (node (lf 64327672045651) (lf 1080987063388209236) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306045013) (lf 1098997064119607384) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013707411) (lf 878301993364799516) (lf 115454224302128) (lf 12013707411)) (node (lf 134153036398740) (lf 8855364982673246896156) (lf 134153036398740) (lf 134153036398740)) (node (lf 121510733439179) (lf 909832137485139980) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 882780299124572168) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682645) (lf 1080963977066709046) (lf 129749620490296) (lf 121506840682645)) (node (lf 16980091037) (lf 8855274920576303972398) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 1098983323445657636) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 8707754992490189996044) (lf 17249050849) (lf 17249050849))) (node (node (lf 1368103) (lf 1080983770423492698) (lf 9003002010946742485066) (lf 1368103)) (node (lf 12175328513094792527882) (lf 7896134307331279798330) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 122610042732600) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 765702100364902436) (lf 3326259) (lf 3326259)))) (node (node (node (lf 92368171745412) (lf 3408249) (lf 7969939287029645459494) (lf 92368171745412)) (node (lf 96218744414351) (lf 981902372551442456) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366625961301253300994070) (lf 9298240000213807661152) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147447) (lf 8707529810309797806088) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771907383428) (lf 1116999920441557020) (lf 1062957271447273520) (lf 85771907383428)) (node (lf 66524816023607) (lf 9298239962830412316700) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 860285395295158292) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 9003001974662858768392) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221199) (lf 1008913531397734458) (lf 8707773033276978577468) (lf 221199)) (node (lf 96716463925156082222497824) (lf 1080959575597416494) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315693637) (lf 882810541734133802) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 9002776801278559600660) (lf 3211529) (lf 3211529))) (node (node (lf 8486285992611741450374) (lf 837755296490422296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611397) (lf 9298086860234290741312) (lf 15906611397) (lf 15906611397)) (node (lf 16980484325) (lf 1098983325056270396) (lf 16980484325) (lf 16980484325)) (node (lf 3440961) (lf 990882084149395492) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 882795691481956388) (lf 155655)) (node (lf 31338833174565) (lf 1008892084880637976) (lf 31338833174565) (lf 31338833174565)) (node (lf 120959836651660) (lf 1116998268757901376) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449927759) (lf 1004418178778546244) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 3539321) (lf 891806189405732906) (lf 10403029131)) (node (lf 1071961176664260750) (lf 1117012562409111576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748119) (lf 115461539487826) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 6936714436824497684488) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 878301994170105896) (lf 111056043720752) (lf 5838921751)) (node (lf 66524816023593) (lf 8855220874082240544808) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492374438441861204) (lf 882786897200971796) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131196) (lf 6272631652368769122316) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319067) (lf 1135014320964337722) (lf 9002983988851651575868) (lf 1319067)) (node (lf 106115624304800) (lf 8265123225404600696878) (lf 106115624304800) (lf 106115624304800)) (node (lf 1941733) (lf 990896932791222314) (lf 1941733) (lf 1941733)) (node (lf 3227925) (lf 972858889278455828) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3162451) (lf 7748515306650433257508) (lf 1597587)) (node (lf 1400875) (lf 837765192095219736) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 963883575726997582) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577312605488510795824) (lf 1004421477447696454) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1171471) (lf 89620666875928) (lf 7305757423382114566186) (lf 1171471)) (node (lf 11289920815357025861650) (lf 8043564128240474112028) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769431) (lf 891787499385962504) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130777) (lf 8707628889501600137224) (lf 16712130777) (lf 16712130777))) (node (node (lf 1269787) (lf 864786796906020910) (lf 1099008059235991600) (lf 1269787)) (node (lf 138001394393259) (lf 8265006128515753967656) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 1062954525352886292) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 6936741460621285212172) (lf 2105591) (lf 2105591))) (node (node (lf 2214830105) (lf 113262784577614) (lf 7969939303522319876164) (lf 2214830105)) (node (lf 5839118407) (lf 8855301946572114755638) (lf 5839118407) (lf 5839118407)) (node (lf 1892519) (lf 6375997488) (lf 1892519) (lf 1892519)) (node (lf 3440927) (lf 882786896194338836) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 8117540260117842952228) (lf 10000375941)) (node (lf 4093992997) (lf 1080963973643681816) (lf 4093992997) (lf 4093992997)) (node (lf 120410953375891) (lf 9150666037728258162766) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 990907379560972370) (lf 16577880275) (lf 16577880275))) (node (node (lf 10738581644) (lf 123156241842200) (lf 8707836073776157229098) (lf 10738581644)) (node (lf 16443138213) (lf 7600923335263932383260) (lf 16443138213) (lf 16443138213)) (node (lf 136354476007638) (lf 860278797688422412) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846250203) (lf 972852292208754696) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 1135014320159031342) (lf 972885277557686328) (lf 33537050976269)) (node (lf 8389140541) (lf 8855419032465845207080) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564909216) (lf 909817291058266148) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067569) (lf 846753699786588172) (lf 8658067569) (lf 8658067569))) (node (node (lf 417827) (lf 138551552344148) (lf 8117513257211776352326) (lf 417827)) (node (lf 5973270537) (lf 9150593966940080570422) (lf 5973270537) (lf 5973270537)) (node (lf 136354878750888) (lf 972882534818578482) (lf 136354878750888) (lf 136354878750888)) (node (lf 3375405) (lf 8707836061681529323540) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3441009) (lf 972868784883171366) (lf 11208417415)) (node (lf 11068316686594471133196) (lf 981897974504865816) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 51133264076869) (lf 8265123247394833252438) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724936103172250566740) (lf 1098999263142862940) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161240211) (lf 927831143905607708) (lf 882808885621522480) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 1008892084881096732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 1004421473555382284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 9002893888271801679880) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730829) (lf 1135014320695902262) (lf 1098997064119550008) (lf 121508719730829)) (node (lf 516151) (lf 8265006131814288850990) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 105014500982822) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 6272631656766815633428) (lf 17248952545) (lf 17248952545))) (node (node (lf 88859811084653856798556166) (lf 1117015863829921888) (lf 1098997064119550032) (lf 88859811084653856798556166)) (node (lf 13893197963) (lf 8043744288718243676218) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 882810542942093372) (lf 1941613) (lf 1941613)) (node (lf 3211577) (lf 7748398213060121411620) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 990882084149461028) (lf 1138821)) (node (lf 31338833174537) (lf 783718697226534936) (lf 31338833174537) (lf 31338833174537)) (node (lf 129757137633420) (lf 8855401031261475225664) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194319) (lf 1004423676336767044) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 3391869) (lf 1062942977795948586) (lf 13624270987)) (node (lf 4362477615) (lf 1135030259721961496) (lf 4362477615) (lf 4362477615)) (node (lf 118211661586583) (lf 666607518017028104) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 8707601867903835865096) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 927848736896958504) (lf 120952453726256) (lf 14429642887)) (node (lf 11511308769138242404392) (lf 7600878305864728363048) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16980353243) (lf 1004411578487455764) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 7231862344203410636812) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1826977) (lf 107215269298240) (lf 7969885260326791331908) (lf 1826977)) (node (lf 565315) (lf 9298167915131978907694) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1098971775352168490) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 882786895388934164) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3342675) (lf 9002893903664964468772) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 963865983540641816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192783) (lf 1117005965339295822) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194349) (lf 1098987168514752575) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433743) (lf 107214061027352) (lf 8707709972986590625834) (lf 1433743)) (node (lf 12550824083) (lf 9297942725255005323292) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882073) (lf 945830694914506760) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018073) (lf 882780298319101960) (lf 17249018073) (lf 17249018073))) (node (node (lf 6107389979) (lf 95668451049518) (lf 1062947375842721842) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 927833887852838952) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 860278799299035172) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 7969759128750899150860) (lf 2056439) (lf 2056439))) (node (node (lf 6509830169) (lf 1008919579315667022) (lf 8707836088069808390212) (lf 6509830169)) (node (lf 127008023109831) (lf 8265069186607118663734) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 118753631862832) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 8707745989688981749780) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 9003074047650059616292) (lf 13221666949)) (node (lf 7315365931) (lf 1080966172666970136) (lf 7315365931) (lf 7315365931)) (node (lf 1089988771729391762) (lf 1008923970718318676) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 1098993770618060882) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 136350381572120) (lf 97861903990832) (lf 1543675923)) (node (lf 16443220117) (lf 8855301932278463594524) (lf 16443220117) (lf 16443220117)) (node (lf 136354476007638) (lf 105012756152332) (lf 136354476007638) (lf 136354476007638)) (node (lf 2072701) (lf 7231970428395444469768) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 927841589735833654) (lf 108857020432440) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 7084369475098456277038) (lf 106115557187741) (lf 106115557187741)) (node (lf 827459) (lf 972882533879054372) (lf 827459) (lf 827459)) (node (lf 8658034785) (lf 7231970430594467725324) (lf 8658034785) (lf 8658034785))) (node (node (lf 1466531) (lf 1080981571400237142) (lf 9002983994349209714758) (lf 1466531)) (node (lf 5973352457) (lf 864793388674187322) (lf 5973352457) (lf 5973352457)) (node (lf 7315742795) (lf 1098976173398679602) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 747687701855387684) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3539313) (lf 7969840207837843128358) (lf 1122313)) (node (lf 26941189316623) (lf 1135020364117164056) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327403610133) (lf 8855446079352376918102) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028069) (lf 630578717843881992) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46731190542357) (lf 963877533110681628) (lf 990895278289027120) (lf 46731190542357)) (node (lf 855784546461073558) (lf 8043744272225569259548) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956382669815962) (lf 1098983321835044876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180221) (lf 8117459179931387346952) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117414155484147122316) (lf 927848738104918074) (lf 882808886426894396) (lf 8117414155484147122316)) (node (lf 1564855) (lf 927837186387722286) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1062954526560845862) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 8707601874500905631764) (lf 3162371) (lf 3162371))) (node (node (lf 127005338443943) (lf 1117024662070427760) (lf 8117540285406610391122) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 9298239979323086733370) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 945860937725395004) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391803) (lf 9002776810074652622884) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 7453331372673524531236) (lf 1138823)) (node (lf 31339370061833) (lf 927833887449874456) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028197556295) (lf 9150566950839874437184) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 1098986074036666436) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 9002812842170206535722) (lf 7453250302387237781643)) (node (lf 62126769446959) (lf 7084306414808068325404) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061472918) (lf 860280996443275272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 747672310303211528) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48929945329673) (lf 1008913530189774888) (lf 990907372917112880) (lf 48929945329673)) (node (lf 33539064487979) (lf 9150404808059149271080) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 945860935041040404) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 7969732107153134878732) (lf 1056863) (lf 1056863))) (node (node (lf 1826971) (lf 1008911880586788928) (lf 7748542345840383574084) (lf 1826971)) (node (lf 1614019) (lf 7084387493895012302902) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 103360468844592) (lf 15369543845) (lf 15369543845)) (node (lf 3522841) (lf 1062930883168108564) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 8707773020082839044132) (lf 4630618117)) (node (lf 1053944579064422562) (lf 1135002771930857496) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618231379) (lf 9150548944137946316878) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 1098989367538212938) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 105564055535640) (lf 9002893906963499352106) (lf 11745222791)) (node (lf 133603213631667) (lf 9150404801462079504412) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901717) (lf 990866691188293640) (lf 8120901717) (lf 8120901717)) (node (lf 8389615675) (lf 990866690986606600) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 981891932828155950) (lf 103359462211640) (lf 14698127515)) (node (lf 1548349) (lf 981877083783987240) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537184) (lf 105014366765092) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023663) (lf 882782497342357516) (lf 2023663) (lf 2023663))) (node (node (lf 15100813469) (lf 1135020368882270286) (lf 909835981749305414) (lf 15100813469)) (node (lf 1035941177349128326) (lf 1008906378532257846) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16711999657) (lf 122610311200816) (lf 16711999657) (lf 16711999657)) (node (lf 3326245) (lf 9002902902068126203924) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 91263223595046) (lf 4764803079)) (node (lf 7315267621) (lf 963875879145439256) (lf 7315267621) (lf 7315267621)) (node (lf 48933972369477) (lf 1080983764853276756) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306159701) (lf 1062968272133914712) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5570453523) (lf 878294296783290396) (lf 107756703383600) (lf 5570453523)) (node (lf 134153036513428) (lf 7896134290838605381660) (lf 134153036513428) (lf 134153036513428)) (node (lf 67626072694859) (lf 1004410478438940684) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 8707709954294892953608) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86322065875085) (lf 981891933365026870) (lf 1098987168514752568) (lf 86322065875085)) (node (lf 12953559197) (lf 9150404811357684154414) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 1004423674189283364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 7969876222341210996748) (lf 8657838145) (lf 8657838145))) (node (node (lf 11342749829) (lf 1008926174237950042) (lf 1098989367538090058) (lf 11342749829)) (node (lf 58829979639883) (lf 9150449853951027707962) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 122608834625592) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 8707610890496253411364) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061028098481635332) (lf 3342709) (lf 8117450189224807006246) (lf 9740061028098481635332)) (node (lf 91277957943850287122169894) (lf 131948912214040) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135043605) (lf 9150593986731289870426) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 6051198663690790535176) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046451145187332) (lf 1008913529384468508) (lf 945863679390810160) (lf 10182981046451145187332)) (node (lf 9076653868811560468630) (lf 9298140883638609985564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 860278798225293332) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653533) (lf 9002956938666584981512) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270351) (lf 981886984287633466) (lf 9002893916859104002108) (lf 270351)) (node (lf 35738222010401) (lf 9298086850338686091310) (lf 35738222010401) (lf 35738222010401)) (node (lf 8929278100447367282850) (lf 860285396771553322) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 765693305882492948) (lf 3326211) (lf 3326211))) (node (node (lf 127005875364007) (lf 756690501989793816) (lf 9003002018643323879512) (lf 127005875364007)) (node (lf 15906611403) (lf 8265069192104676802624) (lf 15906611403) (lf 15906611403)) (node (lf 139104396091621) (lf 990896933999181884) (lf 139104396091621) (lf 139104396091621)) (node (lf 3350935) (lf 891802890870849572) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 8117414159328276348964) (lf 1204363)) (node (lf 11342766245) (lf 1080956277062172696) (lf 11342766245) (lf 11342766245)) (node (lf 131405532684431) (lf 9298167925027583557696) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 122608834707526) (lf 1974385) (lf 1974385))) (node (node (lf 1155211) (lf 3441023) (lf 972870983906426922) (lf 1155211)) (node (lf 62126769446953) (lf 6715398554930970476572) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973401685) (lf 860290892048072712) (lf 5973401685) (lf 5973401685)) (node (lf 13872496543863466033208) (lf 765686707202113544) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 84628054252200188107210772) (lf 819750800632234030) (lf 1062968266563715120) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 7600923341861002149928) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 972858889748545556) (lf 794719) (lf 794719)) (node (lf 974959) (lf 747674507178983436) (lf 974959) (lf 974959))) (node (node (lf 1564815) (lf 1116998271643877440) (lf 972885277557784644) (lf 1564815)) (node (lf 1613893) (lf 7600923349557583544374) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 108864469516336) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 7969840197942238478356) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 7969939285930133831716) (lf 9463472261)) (node (lf 3288686629) (lf 100061195714584) (lf 3288686629) (lf 3288686629)) (node (lf 102158438002440724053245970) (lf 9298140911126400680014) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 134155384815696) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805682313) (lf 13086916632) (lf 1062942977796210730) (lf 10805682313)) (node (lf 12685041829) (lf 8264979100320919928860) (lf 12685041829) (lf 12685041829)) (node (lf 6510288921) (lf 860268902083624972) (lf 6510288921) (lf 6510288921)) (node (lf 16980599003) (lf 882780298319167496) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 1080971124630487086) (lf 1098981670956531768) (lf 14698111115)) (node (lf 4094124061) (lf 1134999473396285480) (lf 4094124061) (lf 4094124061)) (node (lf 123709890961569) (lf 1004410480049553444) (lf 123709890961569) (lf 123709890961569)) (node (lf 1958079) (lf 945832893065068556) (lf 1958079) (lf 1958079))) (node (node (lf 1335331) (lf 123156241842260) (lf 972886377069412422) (lf 1335331)) (node (lf 5973270597) (lf 8043744286519220420662) (lf 5973270597) (lf 5973270597)) (node (lf 16712081577) (lf 134148203995184) (lf 16712081577) (lf 16712081577)) (node (lf 3309863) (lf 990873288056635412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 1062940778772693030) (lf 11208302727)) (node (lf 4093943821) (lf 1116998268757737496) (lf 4093943821) (lf 4093943821)) (node (lf 51132995624981) (lf 1117015860944044116) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681444) (lf 1062970471157170268) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161191059) (lf 837759151358033948) (lf 118753161838640) (lf 14161191059)) (node (lf 1499191) (lf 9150512887853136592924) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 945860934504169484) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 7748515291257270468616) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638221) (lf 1080971125167358006) (lf 972892974139195448) (lf 103914654638221)) (node (lf 1135012671898730652) (lf 9297996778346138517550) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 1098968476817285156) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 972854491232206860) (lf 17249050817) (lf 17249050817))) (node (node (lf 30239724216359) (lf 1117012567442522202) (lf 990907372917112912) (lf 30239724216359)) (node (lf 12175328519691862294538) (lf 8265069188806141919290) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250187) (lf 120952655151160) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 6936741473815424745508) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138699) (lf 3424633) (lf 9002983976757023670310) (lf 1138699)) (node (lf 131403384971431) (lf 1008923970718318616) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 105013293342740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 6125057697579801018376) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 1134996726765027356) (lf 1098986069003108400) (lf 1237015)) (node (lf 31339772715033) (lf 7084333443002902364200) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057749) (lf 105013293023252) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527037) (lf 6051198665889813790732) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 778267) (lf 1080966176089964602) (lf 972880879511273532) (lf 778267)) (node (lf 96718788228421268288241712) (lf 1116988373153251374) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693605) (lf 1004410480452206634) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 81367618945044) (lf 3293449) (lf 3293449))) (node (node (lf 8486322021408760414342) (lf 864776894657298456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832672909) (lf 963875879145603136) (lf 14832672909) (lf 14832672909)) (node (lf 1135039063399416036) (lf 891820484734795844) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473729) (lf 1062939679261065252) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p34365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe641dc44998a56126224bc52b092d1256295849485df0dbc17742f386de0bca15ec1cf057908f60e6823c876f0e641db43b387320eca1dac399076911461ce8450892314ac24844938a56124a1c3c36b070d4c4e307921a89df14a427744eb8a5213aa274c52909d113b629484ec8a87149c2a145418a4e15022a2c5270a890eee1cc83baa59f164c94352b9873a4b3a58bc1cd257115d62ba8b1686b706d41ad524d8a564932929c36f24a54c46064806303f94c3e08f930d909e1e4e44087928f4b1e940c247c391021f0a3f1c7e31077215441d47e191021f82985c6632613203443a53078f1621d2982c5f10bee15da1ddc06b0b620eea981c0b7016600a2980c0150abe076a97fc567003a07f297ec51f0eae14da7e2c757096a140407792e125024bd27d4cfc508b211bc2358fa89f8b3f1423284611f553f167e28477234d113e1ce844ea5f70d1428092d8a5f30dc40579238a5ef07242d3928b001a07fa97ac1a9067604a40a752f38e9e148c9758437107a20fc44d8891109620d4952817508fd4bc62c385c6a5df1d3c259850125c206ac976c857029e1e8640287a0a5b306c496c52eb825e1ae421b84d8a5d31b04197453b8a3e14ea1d1c04507454b9e2d385c6894312ec25984a114fd4b96306860b0aed4b8e427887f910221fa970c51f0356140429b52cda59a4b8450a82fd14214b86184830316194b361858301060e28ea8f9d1f311560c2448651f386160c1c45c4fcb8b4e170a77ac5971de929267e591b308c647ca227c64f089d28865248a2095874b345688339158546167d0918508c645da96fd0ff1f1a118c88d444f81d2113a96ec75b24ca16bc2bb52db9236268418288d0a5b3147c3ab853724de0e0a96bc39b0bc615da58bc567003a07fa198c36d06612926524830505f62c5a524cb2b05fe2ea2510ca4914420be452f52d581be1142969c5af25a3017c0ff52cf8a5214ac22545af8b5e16ac3a042a5838e0a92966c33f068a2f5a965c25b04ca3c22964c39d01be113a963c6c1066149963ad9264a58b0e74227477f90921dfa961c04100f94b0617a810d00f94afe1cc85a5076d464e8c9919b082646920fdc1cb0b4e07ea95dc1b306aa146495d433386da0cca95ec36d0d820cca95dc13502d94ae62f1809504750a261b88288a3fb0dac0da83869e634ae47988f27048a3d52798d1fd04823cc295ccf231e6a093c7a1520b84b2482a95bc285256b186430a857687171dac1c552b39efe3aac08b90dea5631d1c37052af86da19043228334a55b00dc955c57d07412036424880c8f1721243c54efd8616198a3c6c7f70f193bd602881da9dc73bd477e84611dc54aa62ad855d0d9948762d8921ca54f161c2d3927ea54b12cc29b44258a4e02c421252a38ed61512950c76b037a0e2294fc0af018d0d6e1ad929d8ebe0e2294dc74b07014a660dc8388a52f16342c3902ca52b18ec23780d301e60a94949c0cb0f094a4693f87590e814a3e0dd927a8a8f1dac2a347d7a1ae08547fa40cb91121f5a062c0cb031603122a3c527037a151a946c0b1018546d694685830afe46d2946d02d0af640ba229c0e908a50b961b382e48efb1df4404528b8b1a076a936c36324d90ae6014922105720bca944c58d250f01240ed52858a56488c014813103451f3e44d87cea50706340cf80c2a50321343cdc8910f3549fe35e86bb0aed49f60dc927b815e032293cc5db0c39076e0e481da83fb072c0fe521d8396487293bc36b0eca0e2a93ac36b071549ce09584daa46314b405d9230a4e3147c0d8926d0a7249be400885390aa214a936c1b1070949ae023926981b200a2933c36d0d9249963058740a4c714a41b686cb0e8105c605781b9018105be0b7818702e149863d7877d91161df292fc6110c6549763608740a4b720cc44d878ea4b31c0c1af5257817e02f406c486190f2218292ac6d70cc91dce3b988730cc9494e348811105e549462c0803b08ee0e82927c6310c5e1d02926c69102221252925c1ab030a14dc3d1889b1095492607a92478f661e264318788a48b061441f88910f49490e35286a90e81490609186a1247f1e5442a8884a47b183c319523b83160624144873705e948e63088288a46f0d9c080867d05ce1a843ef889b10f539b6736825704aa39d2736ce6d04ba3a3a91ac5270a8d48ce35386af0e81036606d80d9034548c630d8424a45f0dc430d8288850f0dc4143470f8a5a186c214470d8e1a1c9438747c18a5a10923bcc7790f81205644488148f8b22243e2482d8ee620b2916c81710f220aa3ddc7bb11161f6242fc8151112217a915c2c51f0948a644587ba85070dc414152278b1a162c78747b991121ee2912c3970745488e085810f00514886086810900510e261b58388a43f161c319521d80d607fa90dc52907c610920c1c18302fa1adc18f86e324331fb444d888c87070d8c1c1521780f201ec0145215a4263c8c131908ea427095c12a823f1e6148467848fff04a23f62907c1cb04fa08d2906d0491ff6097478b4f1da09e400412e8f1c9e8b098c12b8f44a417097412190aea41312d4259849d1505481e0c4819102d948160e5801d0ace0802901c47108b6458a15bc1cb0aca0adc10052018e5a1c9409a8330a3ff018c03381a2a3fb099412d824f1e4547ee127825b04c23f628fcc1b10701) (ReplayFast.packedGroup 6 0x4ec0d153ef8e4a1ca427693ed83261f029f5d36b02a14fa63cf87f2a6db04a435b936d02a14f9e3c987a2a7cb4dac37053e3832613b29f0c1eb050a0a0c39b819905e94f7e2d8806b07714c6605d9318a7bb0fdc31953a5836e4e929edc0a525194ede1b693b6a30f010402d8028a2e3461c7cf847722e14f669668536a7af064c06453d58f261ff413c53d38bc61f029e8c5ad07714d2e35f934aa66706c49995371847208d42f19370a79f03bc0a653cd907e21329e5c38302a24f263cf88008a2f1d7428b53c78ed24a629e2c1310266485a9e1c0a125094e9e09493a6a78304c40998028a77f04e40d153a786864e9a94ec1b925394ef609a92bca77708a484153b98d121d029dbc6c5066219263248740836b06d43b48388a76b182411753b39002214c29d53b182520cec0a853af86921d2c1c153ad8a061d2429c53ab8e620cca9d4c129274f1adc18f53a58ece15129d1c5d9046d4e862ca92249e5b0954796539f8ece4b029cec74b27370e0c371939990e61fea9cbc7f709b1204e4098850a72b08a418f5393906e12029c8c13726954c8e9918628a71f14ec9868122a6eb1d549ba538d8eba144c994538b85060a2430a823aa71301bc064538787024c840915385a4420bd29c1c0a908314e0636584eea6ff03bc08f537d874e19fc0838480a6f73c54796823f1e794dde3629376a6f302b4064537782720aec19a5375a67e4dce4378628a6e30504276536f87de10229b6c6e326d71e8444b5369837602c4064536784c63cb29b2c12f0d720c7a9b1c05f03f94d8611c8334a6bf180431952d3a5a614e29aec5a703f9145e0db85170a894d6e2898544a58306dc96053598b4a10829abc155264f4c9c08e5355826e13b29a9c19301854d4609584fd269f1ad426d534d8fee22529a5c3e309d94d2605281b32675025e1f38096a68f02c49a2c0a5018d060e35b86e3030622343e7822ea6870f8c9a0c1410d9613b2316c0ef029d189e31687150c4d4cfe0d4933d8eaa0e0a99dc0b1018d4ce60578286a66f1d5c1c15335a502054298dc0af26354cce3ab838324de14e2989c0b126254cc62c485c6a65f04a40a8532d8f3e0542995c603074e1062437c80310dd4ca60dd8544a64f1e6c3c85325a1be11ac86b5323a63a14ea990c79510014c7e09586b5086e136298ec85310d94c6e3088286a633186c14352f38b1616942e352eb905a202a96ec6b509b14b6e29b92d38dc64b36439884c87170dac1c552cb814a05a2960c5150a894ade42c884aa55706d493a405b80b601740d147a98eea1ea2953c5870b854a963078426a5471ad4421529b9fea160480052958a0614da737ce6f1d72094474e52738fea215a938ceb90afa3aba932c8730dcd492e04c80c4a477072c96e42b986de0ae291bc51f249547e633d92f2a3e70dbc9604a2186e24ada451c1cb25a522860e39294913f1d3c952489d860648da44dc36324e1224629092ea911f1af4932488ba3e64b6a444c261259522069668a2090f3149c951486b83964a9a42ac363253521261c792aa908714849394385831a48ea151c1c7054509e61b18384845f0da413c41c5838a08ba1f0c39307c114e628f853885cf0d9c17341e9838607a20f2c1c303c9079e0e181e683c7070c0f143dd87260f72174c36705d109ee1b4827a84ef0da413b41d583820752153c1c7054d20161b191f887030d8c1c0437f86c60dfa1bec36306f90e861c783a0887f0e5421f443b872a10ea221c395088510f61ca843c89b7148426d47a7900a1e9a401c80510051fd640287f48fab20143ea4797900a1e5a0c2c85503091e7e42a879e9043215441047f790aa210a3cac8550f29002e3fb800a8f6f1fdc3db47838fee1e0a3eec7f70fb91dd6424877490d321ac434481f90d6207a409c86b10251f4e43587d28f9721ac3e54831910220c241bc881106d2046440881090e72244447483f912220fa3f7c8910fdd1f2644887c890b3226c42c477791361dda41ec89b107920ce44d88329037226c40d47ed91361fb23efc89b0fbd218e4318872908f218c42347e990c61fa240bc879102d1e0643c8780904b222c41247e791161f9a2abc8890aad1dbe444876e904f2224413472391461c8a44cc89d0e452176450872290b7227c391485991321c8a2abc8590aad1eae42e85568f53216c2ab41858f5206123d3c7ab03091e8e3d381848eef1e8c0c2400b8eee002a3bac77500151dc63b8800a8edf1dbc005431d86ca0c7218fc365063d136629084d888ff148c23f447d8a4611f2240c52309011066292841887b70e4c1ed43df87260f7a1ecc39307b111061ca84408a6f147c29b45338a3e14ca29ac51f0a694bf60d892fca5ef087c97b52e986da4ba21d1c39707450e2e0de838aa5a3072c96852d7839a4b5a963c36d258d4aee05292baa5ab0e7496a52978b164a5a936c75724d94c5e0dc929e88a7193c2295251871e494291cc37124714c562c59224850b0dc4142428b86e20a2a214c52d085108d60e682348473073411c4237839a08da273c52909cd0fbe1cd83ee884714b421144218a5a1082213c52d084d0bc61b782f085eb0dbc17a42f786de0bda225c39d08950cd61b68334865f0db4197432d86da0cb20ffc1cb03fd08060e582008477073411d520f811a483a226c39d089907e60e581f88773)) (q (ReplayFast.packedGroup 6 0x11cc7278e411c8e162432286ad0cee0b0c37e8def04c2392aa77c1fb007a5362a76c36f06d653ae1818309174153960cf818d018d3766a6f94d729ca3762a74c80d24a1376667f803d1ade376423194d4a9cf1bf43568676a9cb07ec1028d92a9bf537c66954e3840a3662a70c055022a01daa6fd4df1b314956232863924a9537e663823f1af9535ea63856b0582535c6698de72976091c6be54d783f600f4a6b88770f6e0754a6dc205040e364aa6bc03d059235bc0fd94d719be33bc667846129b1535e16094c70ad618d406e82c91ade011ca6b94bb29b61994a6f8d7b0db253046c354df848e08fc6ca54dd85fa0c245124d2f83f60dd41368d2ea9b737f41238d8ca9770db41b894baa9b3081ca6a54d7808e535c023846108e2530472354d79c9e116ca608e64a9ab528c0ea54b188c23762a56c4610cc5528ea5187b49c3b09b46cc4cab86da0dc42ec94ba994b020426a83de992b007c15e41fb992a0dbc1b885a70402003498a8ca5192a0dbc1b881fb043e34eca568d98994b32ac6528c9499573254a5883c107963872652c36f06e207ec11094b1194a0ef465554ad847e52b46be54d38d5a1702a4fc2d305b21624380949ea9a3034c06a8d351ade352aa67c6930b8152b61b6836f06e208dca568234a99b1f843d14839903e20e2a65c2d502ca03f2a64cd7d048e379aa63c36d06de037415e54c58206512ca61d23f023d53060b180fca97f118c23b84731a9635746aa86430b1e1bf433b54bd90c6198aa5dc089047952e61b68371296f178c04a823ca96b20ec42e54b38a4a02a40c254b186de0dc4a57c5b100d60802a56c563002e0802a55c483295301841dc54a78e0652960b3835ea94720341d0548f82ce0db41b58d618e020d7a697c36f06e20dac5a783031451325664a8d2f1ac232546978cc7293a523aa4fc6ad1ae3190c33b4d6f86da0dbc6b1c0e90c9e0af26b0cd61047e358a6b5cd6b175535b602793149ad70c0c5304d6798420c0c5d34c95992a012494582231acb067c0c680c899ef0db41b8836b149608a45144cc786da0dc4a4b4c959ade331c6b582cb19ee00cc1668d71057e35946b3836b293e528c77a928b1ada010c2c08c950602045450a54a3833e063411180c09adf331c6b582cb19ee00cc1668d71057e35946b3949f293615ec6b7949d1ac2090c6b1549f8b1a0b34a4f54a180a2165c912549f9ae20b2c67b84771ada01449124d6b998e35ac132824d1ade3584a4ec36d06e24e8aa4dc63b01a63bf415287db01961e2c43880f30612198a77ec2fd05f65262180c63b01a60c0415287db01961e2c4388efd01e50c0617f8301293303cc9838662a92f022411a5247807203cc92381d4a593120c96454958906524e2d283b8a923198c43187b2a91f35bc1318cc6a91b013c912548b8c76198aa44c58b074507e61b7837100be07e2a43c3650d6e2162a42c565076e5202a41c1cd03960a12a40c449093119263268648a8ff1adc37140eb856603ac32182d8a8fb1d9c994547b837651e63b39234a8ef0644277416d814a06cc0b65261a4c20752a3ac1410d9613aaa01c749280551ce3b186b0a8e302ac0568028a6b71d749ad546f82521adc18e4879837a21e2a1cc1b924ed4ea61a58229275149f60dc80af24fa50e2a36c50302a150f632982daa6db0d0c9b65419a89200a293ec1b9015e4c5c044943d04fe073493e941924ea0e1c393834d047615b40519467a44200a415582f2a87b0a243948389069a4e2a93ed467262e02240e680af037250f41c487250e520a242ba927d007e017c96880290ac608ec09c946b855e0cc2a1ed467262e0224057834d271608ec2b1943ca8cf519c93e526b8112073493554699d96045c7cb5467837249d4057872928cb08841444c478862311a56ec43108562b72a31c1ab025613dc99ad3350a6d172e0d585ca85cf0c0c080867d05cd5186a308f3304ae3c2aa30c26304ba3fc2a2fcf4d04aa4042a2ec4af0976313aa2dc4ab14fd516625684c318e1515e25f84bd096229e2906d20d28ae098c12b8f40a8af447c12a8f62a8ab17ac3735453822212629c7c1af271d514627a8a0ca89f1ad4969544d835e048aa25c67b0d39512607380e30345511e022807ca88b003c00b807ca88706e4a20c76924e950fe1ac929ca87b4b4493e543b8ed2497aa1cc2870e5249d2a1bc50d0a8950d609a8332a8671da491e54318e4a1b14364921f0aed50be27f84b525b14f4e11c861327a550b62168c42a85702940624c478856311aa14c61b0176109aa13c2491a65025e05a8096a84b3fcc79a824921054fe608393f8a6cb0ce41149364a8470c7c1c194218fde1feaa0fc089283b176411c541b8472023404480c6a77b0d549de53e9983a10ac5fd533783624cda38ac229067209a43e387cb0f9e1ffc11787150705172e09486b909ee0c7c9f481508b9317242ac85caa83302dc0fa8288a82f01540f453fb8c364feaa0ac5e10475504e35a86e2a8234fa40a7540f82120bbaa06c28304624882a05c2b52605502640f8850a80b13fc0d79404a80f044424b5405896a500e29b92cd0dc150060f6938a830708a40c152d38e924b4a9ffc39d073613a29fec199050d4fee05d8288a7f319fc17253f7a4622c5c98c53f587d604fc27653ef87c64fba9c9d39310394fce3d38822a7e3) (q (ReplayFast.packedGroup 6 0x1eb2233d4e303f5079623387ad03aa15342a482a50f760792233c7b901963342116c22b1b8607ec1708dd280a733cc2a7822b03f60dbc01e858508ce333465f80d3045a332466782e1040e07543d687b901960a942a986350c7a07a466f805300b233642a88ce308da046451f455186da0dc424183b9258a158c00f823c845b08b466781fb08970b845cc42a3a75e1ddc3fc422d81a6161401e846308e611b423b8cdf19d2338c6778643199e07ec170820703aa1eb43dc80cb102a0a9415185550aa607940f4822d00a6016466c8483076a112c20884d309ba0f8466e446786da0dac5cd846719fa11cc23b8dcb19fe3732233cb9b19f21544239847108b6119c6948d171a3a162432186ad0cee1bfc1258d268aa32e6c67c855108c611b423b85991cca391c72985890c861ab46a586768b33523c16c455183f6348ca478d290aa2081467d455188d634742308d170b0a00f40fd81d51aaa1eb42a885990b3e2054685848307660ee42088019089a134c26e8d1101060f826aac585007a0e3c0fd81c30c7607543d685570ba20fe46884d4b8dfe092c72f4d4983524f2a6a2c1a90eaa4f2a67cccc706da0dac67c847308ee361c6c68cff82ce35825cdcb9b198e35dc6bc81fb06de0dc41b582e116a22e841478d7497370b645cd8cfd03f62e641708cfe9737161401e81fb06da0dac1258d4501a62e641708de10dfe2e6a5ccc36d06de0dc45cc822916a135162c2803d03f653646e04d35a9662172679c22b05a5330e6638d7c9957200c4434c97854e1f743d5454f845634ec2a78d3697370d7c0a2878981ea1e2440583a08a9f330c2a78cab1736352c231846119e60b3c6ae4b9b99562e6c1b6836b1a6a33cc2398c969a6b011c0b08e4a9957352469a81fb05c20db41b7836b1a720b4c16a8cab1a96037c32184511aaa35146984d55808e1cd40ca94b9298213b2655c1fb05c218f406b82a50fb21f9c699820b06ea0c3a5cdcd491a6a07ec170836d06de0dac6c08d3905a60b5465586711a962e6c5d4845b067635540b18ab6995734e469a836d06de0b4c16a8671173637bc18b8cab1a6136066fd8d4b06ba3bf41678d809dfb0b64734c0471c97037c07e4dfb88c2116c6ae87011aa935263498d81008e352469a81fb05c237ec6ae846108e2352c6aa80df298137ee6ac8def1a96116c6aa81631bf60b3c69c8ab1062e34c4a5d855b1bfb15ac33b4ab186da0dbc1b58b97173a0d245584dfb8e0234e4663824f1a6137be6ac87350e5a065406f864308a237bc6aa84ed297234c46fd82cf0e1537ee1b6836f059e34e436d8317173937be32180df08a2143c6ecc5890ced3606679846308e611b46a58d55293e353a6a4c6931a9252fc6794d499a6a0db41b58d491aba11c46aa816324b20b526a4ccab1a6207ec170836d06de0dac1678d391a8b34cc18b8375172d3506069803b01e64a4c152454f8a9e330a680c5a5295533460f28c9f8aa60a922a7cd331a9234d40fd82e10e7e1cb41b7854f1ab218cc3108bb88a9f34d40fd82e106de0dc46558d3104da2d42115cdd90456330c2a78d5d058634e46638d31048234ca2a7cdd9045634ec2a78cc3193e531c679803b06da0dbc15e80cd1ade352c230863919da198c928880f0f1a03cca768d36993f35bc6a584610c7215aca5d8d31193e35646688d009a5f1dbc3c24d0188060fec6aa8d450106174426a8441245a0f7a668c56b297634c46b78d4b08c218e400294d119e60b0469b8d391a02202c4318cd09a03392c6a54cd18cc634bc6994c9f8ad652ec6988c9f19e60b041278d38993f35bc6a584610c7253a443a86650d9e0db41b586d70daa34e464bd4a51aa908ae64b82bf04560b142a78d6f193e334c6f38cc7299235f264fcc9f197e34046638cf9048233ea64fcc9f1b0235046684d81998e36046bd825b1ae936066a082451b29350692a8ceda9d221d264fccdf1bde331c6d482411b01325e15f82c719de37f46638d4084570b1c6ec8e69292608ac67682bf1bf6331c6c582411b7108ae2a7822b057e3344a4e8cc90482332a115d49d1ade4b3c16282bf045633e46c08d79007611dc06a8c9f01e604541118c96993f1e244059250845708ac6e882411b2508ae967822b1a0237bc01d84770c7203546ca8d0103f60dbc1b8826d0446327c08a8cf71dfa2892115d2cf071e090467d8da9007611dc31c80d5044633ec0fd81c306de0dc464c8055022a03cc67b87851dfa1dbc1158a24a99309046cc454f9bb2153c2c0857b1a76524e70882bf293a36646f38e17848235f22a7cdd91ade0db41b78e170afa39a432282bd058e0b240668d4b0a9e33ca734cd5d1cd20afca4e8dfd1a8336f41208d8c8a9f118c01d857d0af215342a781fb03860db41b78645057a006416182c71a72330c6ac8d37195634c4a648785104e10fc23d83fb1a8a020c3b7805929263502a64c0f301ea04640a58d4f29ce355270bcd3b058e385a6eccdd90b0a160c2bf8cd31c2e38441618cab2991535e01e94d703a9535601e94d4a9af536c0fd4e4b88c20e826ecd4df007a535c6b781fb1bb2081c7258d1729de34a423094d4a9df35bc68b81fb040e00f432282c303aa34043da880d0742162422b845b1a3a348c35686770dfa09846934e4b83f6376410394df007a35bc0ea87b5101a4944a77846d08c6) (ReplayFast.packedGroup 6 0xa641468b68a8b3516462f55498e621ca4aa4553f83660294a9f5559a88a08e29d9c1ad097e10ac9d95009a00e4024742538f897e4e3aa98d2972a623a3aaaac07d0e7e1cf400b805b2aaa54b2aabc1b127655556192938aaaa71a5442c5031878240c2a97d52f1d1d40261e0900883eb4afc1d9848b03ea0bd2409c8130a75550e0dd855b0ab24a3caa15551837648d2aa7c32501224e2aaa3c1ad2a8d55360448282aa970e9c24055498a261c12aa3c4c1276554fea9f954583320302aa1c0c92a8302c430e5535a5fa49bc40253b38eae4ecc4025533837249d2a8dc55f0ab6546c12d82450b1a54748028fdf0b12022411c827f2a6a54cc12d82451fbe156ca8e8089047209fc7e8820b0c36162c809858920461cc43948707169a2ccc36a901f07f2405c80c8413202a4afc1e580611d0d54d612d9534aa7f156c2ac873f19de03049fc80af0c3954f633e86a09a4719f4691553b828213baa9cc061257d54de74383cb203154d63109018aa5304d4198551b8abe156ca9485890b1a546c120951d1fda022411c827f2a67541416e82d501ba485aa8dd5290b12163480883750e524a64398870704823fb4a7d8fd70416546c5945531878240d2a97c3cb207554b60578282aa375474394829b014a546aa95c85110d2188aa94c58d2041549ea938c21051e2e42a93c29d05222daaa92c0af2a4706cc0644d2f9a5e03d2a90c061076d547e30d94f2aa3b547412d82591e355476786825d204153ee2ad855929f5546e14e92992a332cb41a58a96aa2f034ca5254fb84fe07f400b8238a9eb024411c4cbf8e621ca465f53cba796096c12090bea797460412290a8872b0e549e554c5895e531238ac28f0e2950c63989430857315c415c54e1897e53eaa36c20f29c133fe3a28cfea89f13d4a2754558e8e5152a02c1ab28d947e63a494049147129c8fc41f983f2228a904c5a129e9230e0d588c28943128490454c189ee5302a8ac03903a933e61b68cf8aa2700dc1d054b386d252ca995c42d26554c7e27d931e913f147c44f54ef821a53ba99fc345267d52063449480a8df0d0ca375437836e50da9d7c1a9275d4eb60d593aca697143c9a553918a224e42956c38f255920163ab8804a9ff010ca7f52a581624a92a88c1870326031aa87c253047e42a2485c28f051a242aa86c013002a4b92a85d38b046954261f380b50845501e3489406aa0f16842d1874099ff12cc67f42e58cfa0b92a82c58d0449540e28693a4aa0302240428286a9ff088c94554fd826e13aaa7dc07505fe5132a7cc5670abe1702776c6c329f13b8677083cb078a463a770ceed077a3b82a7cc137088a144427554858032042ca4254f78bb60fbaa7ac5d30b0e15daa79c5a9076d53c603281a2a9df07c417a54eda9d2318425c8a8ea9d312c425f8a7aa9cf06cc05681a2a8b707ec104820519314fe629680b103451f8e23f87e327f1230e27b8536918323044618576a8b31a4ca2c945aa897129ca2549d193a212a44f34c718a3e148c6385209a4122a3490484a318e1538e3098576a9bf14241f194dba7de15140c3818b09da536639887c091371d5c44d54d78bd61d1c314533f853a4cfaa68c6450ced5326044823aa7e314a49f854c78376031a9edc1b327b5530609594baa97f06ac0a754bb835605429d8c1a9276152e617e82fb1519512e3a7944aa94f215c401926ca94b18ec1525249807249240ea549f8e9e518a220c4d508823292722c46908be3912a49c00d2449087602f821d291f010c03e4cdf88ca198a153c0cb038e155c15385cd19bd51765a4842b1665375e01c80f29ad314ac2968dd7077635a2a29c089047151461ba890ca797035c31e8c968f431e8439153b585a20b2c383539b8c7a0b8415253998bb208ea9a9c1b10eae09e493792fc889b316462f84f715d510e6295852908990eb621c83ad0edd4c7603092c2a57316449124e0b88b611546f78e0aa52717642ff525d8132101a3c0c7810135216e34c887f10b54966260945ca4ab4c2c1d040038b9e20ac416881710160f7c0018848a45b156c11d444d889a4ae4008855d24493bf6295852d1a951dce3b9880a9ccb10bc62b4e5f8a4e14a45768c5b09ee3182723c5290a5a387604a85e307dd37ee380851a999f00ec66792509bdf149c29584c89b97149c2948dca9bc30bcc17a82ad1b9b07cc2bb4a05940a373454285031511373627b84fd151d372e5398a7509ee280a667cccf101d363605493b49b034c743154d77a7321b826b0c05f00f9355629585291aa9357632192b89aab037c2264453873a114a6a5c061076934a63a486e69a4f1ff4691c87f0d41345e27a8ae49a230d241a18a4a9a171d2c35a939a99ff147c27f865b113e4b8c34e4cfd86a64b1a502ca0528a2281a67cc75b24b933ce069863b01e64a4c1534cef830e4d4a674c7632651337e18a823a83cf01640f344418aaa110266ec6bf09cd33462688cd10ec21d0266cc13709dd3346268868509910f7604085cf07b91eae3bc87aa8ee348a43b84ccf8f1a03ca666c43f0cc611ec34984cc99931cbc3938cbf8cea1c1a5cdc69128a52e6691487ae8f771ed44068599807a16141d044678b0a535a116c36d06d6529a029c54f045607ec0298dc319a63414663803901a635f411684671c3a07922a8c5830c76075415285498196)))) (q (q (ReplayFast.packedGroup 6 0x38416c5009844a09fc8044f638ac207d42e584bf0a5e095411f82570b7a550c2688f62aa8714bc2ad945309a2431aaa0c55b2012514c062515581b2044a897c42d17ed42e6051922087a715842e585bd0e5254cc14e83d3097e126c39484c32aa230721e9c29d052215840fa8255047e095c12985cb2b0216242c590b9044244bcaa0952d015e186c03c87292a6607441e991552a860c0c2168bfaaa87157c2ad873f0e7a3d3489e80bf2ad945562168b9e87a7156430d952100f21ca4a99820303a215e430083d3183a06ec05780c72ae646021e9c74d0c46219c40883d2a0f719f418186a087a701bc8aa83d3007a07543d687b903ce41eaaa0c7292a66156c2ac861d16ce2dac5a780b103760c0c0639453214544be03d80790e5254cc10185610abe15e42ac873705ea553c91083b9225e02cc5cccf211eba55a45cc512f8ab6156430e954116cd42e6394953303a208940ee95430c3607b413f90b9225d550eaa18b66ab03095c300957f835e10c4a95c7532a5614ea9f3d3e7023d4e3e3ab938eaa8306ec03d85610abe156439f873d0e521cdc05892352a8255e490b922105ee55ee07281a2aaf302c4abc5265a4ca1feaabcc08701164fe4a0684228db71b6c36b916aaad300f401a8f589733079c5cc81d4aa9f044417a54fb87823d7244ec74d1139474e01e81d4a2ab45548e9869707a1402675390bf07964022897cea704fe3a6a85cd0b529e655fa0f3c59f03cd42c685890b907823a8a2e5c5cb225e06e4ac3540b83520d2442a512f8b9607d4abc81f52ab6095c2e581f50c3602bc12a912f298e51747b0512f84aa0a7430d912f163d4fc617d93b2a25f10b47b045cbaa7e172a804c58b2169172e0fa823f04ae40242e581f504ae094c394912f165206ec04c80a526524d6c54e84f10a122d340d48b470e964e2609593eb282544be0fa825304ae172c394829d03760264052932926b62a5c2788509165a2c945908747282622543cf815301de28522e5c1f5047e095c2e59009842208141099009013e00fc835855f2ad1402675394fb1d35172e0fa955b014a55ec804823f04a62a748978b2916921d5c057855f0e7e1cf404f80a30b96553c9c5940b034603fc9118b43143e2c542549389270d172e051809f0132157c39f87310e7a1ca406481f900be488401481a327e204e45a385cb163944be50f81891692556c30d8b33165255ec057823f04ae094c39b809f225e54b49c5832105ee2c549d9512fa9f6517485f50098c3608fc12b8253053a0a6c8048b27152e1d4c89781ab015e02642af873f0e621cf404f80a32b020774aa7938b2816068c58680ff2446285459184a90cfe518c29d8b25109e20dc23f843509de0fe4a3a5581a17e53ec83d557f878242ea897c55b0e6e062485f94fb29920c8483d82f7225e2c34170915caaf7556c30d823f04ae094c85794fb20e60814abd945d230155ee8c09009853a40220a9c15302e605523d0c51f0f425012abcc20504ae484c12a94fb1e41049635188850f2a048609281750241547e09492eeaa3705ec0a75257876e02dc1415227aaea01aca8f4a7189de146a0faca7103ea495c0ec8079244e162c78d855b0ab255f4a8d861b076e0ef4ac05227a44e4a5aaa0c55b0ab24a7caa0551b84720254204525794e207d4a8d855f0ab6156439f873d03b201e405e80bf0b12162c110957328a65594abc83c9077a55bcac2940d0346021c90b925701ca0b62ab9c55f0ab61cfc39e952d2adb53249359554aacf09147ee552f8272485a538c72914e254ccaad861b0b1a3c6ca7d952eaaab0c8416c552faa5e55fc105955b015e55f4063956d070a2c52538c1f52a361ca401f95332ab602f405f95550b1a162caad861b0ab653ecab395792a7229c2ab6c29d053610b458f55698e621cf4394873703f2017ca3341f583ea0312a9fc7292a6554c615f82f2aa5f518480841f58e5254cc0fa5031a2ba091484e4d41822a11dc170863b1a8107d60fa95050b1a162c2ad95672af609fcab683cb2af1402658f842f164d07d6a8d952f0e521cdc2c485c90d6216342c5955b0c3615640fa95312ab6186caa1903120121884ab94b15943e2ca417d8b14aa5f16242c6858b2ab6186c2ad95432a5e54fcab4952d29920c8480492bf001a0064ac4c0fd05b1402680490310c42517473fc217041639faab4c55b29f6559c90e957914e30ef4ac244ab895612dc5384f1baad23c6a913c25d244d561e2ad8559262e5506aa080c6a70f06b49c35579aaf240b2ac2cfe3048a40d2ac1d02d04ba3c3aac0cf1104ba40d2abfcfd704ba3c12abed03b04ba3c52abdc58b0ab60314a29956d2aca54bc1e59579848a3f82812c50f0e093a26abc9025079e0f247445025a04a0f3474555799d1a40e41e59028aa5f54bc94b555baab60a74148829b15fd55de0a08334aab7556c594828f160d55d603581fcaae7156caa1956728ba0a64ab8cbf90856306aab7d049048a3fa278dcfed04863c6aaa6d03b2aca0974a648f14816702ccaa6556d9d1e55ae1228e80aad309741228f06aacf40ecab2825d04fe514c78a5565a07609147f255639a4e0e02818ce8b20624092ab0d4f70809553e0c9954f05055036034848b0771502ea0581992819502e39f873d0e6e068ca0582f6aabf196c35a91f8aabb306c1478b8aaab7) (ReplayFast.packedGroup 6 0x1c1a798d20b1e61518613f8384a8bf5184a2f56498e621ca438384030e113dee12b823f1ef554a61a89528ac8f0d74b0f5645ab8e05ec9775529856254a2b21c2b10ca14bbe07792eea5c70c0c971564191720c0c4a6563f886e3ec2b1ed5d7093158ee1569616a81310ac1d394090a7558e62d085c4ac6f0e6c2025409a8124e0ab1ac01b076d27de054842b13ed58ce0e581c9044958c60d4834910aa32acaf1562f8aca15ac30e562d86ae4a82693c1ad0ea20d246938854ac570d4cb09551b834e546c1c05629aba6044426656138c161cc41589612ac4f03bc0d683490a0a2154a8dc7fd10021e4c3cf951aac4b040433e95acac470e9c23e562183121252b0fc0a50a3205b40998131242e33bab0ec0a50a3217ec20794890189586e94381db00860312b0cc5fb0809585e17982f1021a07f2084d5d30312066408480c9018e027c90b54f5865e53d41985615826a0d44b035613ac0e0cbcb08c13d0471583ea0d8334ac1b0664064560b873a1262a9ec199018d4b8e0d795a925c613043a7953cac1317ec38356078c161cc41988333039e0ac411c802325c958162fd8704ac0715b430e4cff835e33fab00c5d30bfd20e641c932aabff04d41a882a9066157f60e581cf05e157ee19a95f98bba514aa8dd51b023d57de398872906ba1c1aafac83f113157cea3881a2abe34e341af55ef8b421702af6d5332ab557ae054932aa9c7185ca7155e989a24932af3c445021d57961588330abc71d1432d869ca61b14040778535261a0472ae1c73f0e7a036407e556dab8655b2af0c09d253d577e32186b0abb707acaed55dd808e03f2aedc2ad05e1043e24a8491021e0edaaecc39d07321242aebc1cf073a193c2bb55d581321022ae9c2ad05e55746410932aab9f0bf4a9e55cd8a121512ae5c50909cd572601f807cab8f12d40d780ef261e4b82ae2c66b0d61570e33d883310f61a82ae0c1cd039654b2351d223092d1a7e35187130d3d55961a69298a7274e4c5b65363a6c60a341478b20a07b40f4ab255bf88562d82adec33d0d6e196c37055bb88562c7aadcc50f09d955be0528511018e102405583ee824b04940fa956f0c2216eca1f8a0ea5db10ac25881ab0a024bb2ab7c1f50b7655baac6c4972b1a1242adac08d047155be092938d03ea54fc30881250bee156c58284bf0b72163426894e0824b54fc09281f50c2216ec585cb0b051e0a345964b0b96da0a64585554da0f209b485e54e1a18e514c90653d989de064424c503d84ae40f2863d0c72add4b4e5bb842b171d2cae08094e093ef041c5954125824a07d4308953f25a504960fa89f728f651f4308855b2a7e162431785b90b7616345848125051a0a3c590874509e21b3c32d939f0a122a5ca8c8b25034e03bc9b5c6b502561b84932d36b029d0496584849b09e24d8c3a2865b024a499412b95b4824b2bfc1858075024a03bc9cf8aa0a7274f645b552658e8a0d1c0d692652b6d4d8e5b18299160540f685f823f20751e969d487ef0f4927de0fa8611207a27dc969c5bb141d27de0fa85bb207a07d430889f7143a0a3451849f783ea4f1c19b903d0c1e18442ad862f0b1a4d8c1468a17085656841a689f725a6284a9b1c337145610acad0834d13f2289c969d54d0a0606ac35b825725a540f60fa85b92a7e07d4308903d0b762c16582828d27252c165b38299160940f6a9f81f50b7607d4307861116124d8c146828f163e0a3c14685f90b121634215903d0cb62c829b1c60f0c224d8aadbc347061221529b1c5f90b1216349b1829916c210ac81e93d98cb62d8a9b1caff06124d8a8f6d3d928fd40f68f68257207956d678e824528a63fbaad9ca31051e296aaa3c3092a8d283e5078299051a28a2507ca0f051e28529c9c28f164d2cae1d3867f27252c265848299051a2daa584cb09051e2caa9b1caff16022c141a393b2a18f08fc12b90c6a6234d8c98855b1847e3a9a909c2371e37484c78d55af835e33fc32d871923f111e632d8478ab5b530c34e55ab864208daad4c4c10e9e14ea976d2ed0a69569e9878534973303bc32d8b98ab4b0aa492955a382220bdaad0c357036934a60d387450a0613049ec8d28ab3f041c23f559d81664e2a940d2810a6d566e15e82d8ab335664785823f1e49566612a82431fb9565e1218f0ea68b06cc9a25393a72610625e5c30905f62f2aacac25304b23c5aac9c1b327f1496e081956d24b6048aac8c42f035e54aaac7c2551ebd56360858450ab17531c2019328aadb130c081956cab0f0aa467e558583220bdaac0c10105c94cbe0d5833f265d55ce27684e702764b12ab6c3a72a3f19ec2404f718ea614ea5cccf7d047e3dc244ec0ef067e547a2e5c50b09d90f4e261889c83eb161c2b085cb07a607d412a823f04ae2e621e9c3d32ad354fcaa1d54305220a74514554394ba0a3c5195261a4c201daaa0c42b2aad40262548c509ec700f41d043d387a615840fa8255047e095c2e58f6317321ca42b0953303ea08fc12b825303a2172c2af855b0ab21cfc39e861d2aba02c4aa081bb0a8a031c91a94532af242bc90b81670b1203649c682d9055e0d7a7b1c56103ea095411f82570b963d8c5ccc5590c360744804952104d6080c2bc858b04422e640e89009044254b42c48079015e15842af855b0e7e1cf405f80b3299249ac90b81390346)) (q (ReplayFast.packedGroup 6 0x9047f242ad89320e740b4c60f0e7e1cf439b92e524465214af941098e5254cc084869f051e05a4569939f0366302425d860f17fa180439b8c1f09a21d3c0d7940908563044ad4884b10364e0c1d29405092d05a6084869f051e594409281690376182ca0d947b06d21ca4960849b0e8a183c39886010e6e2b2456388e311ca196c29292e52c522acc181867d0d3a21ec42c94870d6a2ae45538aca82d305a41a0825904820cdc34f828f154604243059651024a0ab40d980a52836134479742ad91c6239455c961325c905a64c681090c1e1a7c147812502d20ab40d980a5018e031405583a329ee101a156cac9159a557c5654169931a1a7c1478aa30212594439893f526e20ab418a822909a242ac1af81b3014a04dc797816904aa0b2c7f44aa3898212ec60142ad89a61d14307828f024a1cc430082ad15462dd49729259154e2ab25bac4d30e620ab455192e5154e3bb455c498d8212182c307869f051e5944092873f0e621cf439b898d0a3606cc05280c50746493cab74aad97a62f345e881af2811263630587310e6e144456488e311ca2b34ad7865b25ca0c0c5c78ab31572574c5538189283504263949533021251ec24d947d034e183c34f828f06d2049439b898d134a268c5fe8c0925ca149405480ef2c522eac1818101023e1e3c3bb812b0a123062553c2b12aed263634f828f024a594413d81a7021251f42788745155a06ec305941b0a122a9c5ba810903765944305941b028a1a7c14781252a1a19dc97281c9004a263407e8b9896eb1d140d38995131e03bc32d936a954f51ec39b966d179e2a9c584c3032cb12ab69d481292cce1fcc12e932c954f58a45cb4aa3873a0e6c4ca953b12d5042609296510d3e0a3ca9f827b02110ab60e681cf132655dc4b4427b8c16183419b833f069626944d18bd92c2615da084d53f034e1a7c1479651024a1cdc13d8c1f132e26645828c030e8a141432d92e501de4dac60981092cb253145d28c0d088a57a2084c999132e0c0c0848ba484f7069c305860f051e049439886010e6e1d3c2608aa317e226344c78c0901524b94b348503179e14dc427884b109a0ab43c987cf10e6527c1588c0102820cd41139453018209ec062818903ba01bc17b944d02022e82156c7310e6e0c0c5d082ad2ba606440c4960e954713043a781a701de4b8428092ef109e21340bd87930f36047455381548d3f1a7cb28964515462aac0d9893f127a2e44394934725822dcca9f8b8b16d2556c2608309155a2e4cb0f83372a812ab618483472b5e2df2553c06f24952a8e34f96452ca22a8c5c9938d2c8a594434f8b912a7e595c1848b6895471a7cb22965116fa5914b28869f17225994a9f8b688d3f54fcb288125154e1a7c584894312822dac972860f16ea1cdc9c68b77171a5874556834527651a7e553860f2ca24e3434f925b09822de418485fb271a587455184d1276610ac12d91e496f35874550469f954e4e34306860f2ca2049439b869f16ce24e45b8893b0ea20c2497284d109862decab6951b170a579c5c3469f834e17ec39887290e9e13045bc8309068a0e04a9a87fd09e221fc38286530d3d2de62fd81250e621ca4493892925ca2d8c5bc833724152de60928929124e4b9497781292c562d62553c60f2ca2049439b8aa71612250c4a08b75172a2dac972834716f22ab49cf8b77171a515caa04b79972a2dac1a3894312824b943078b750e6e2ddc5bc8b8d28f6126cb138b7e96f34ecc5bbc94112860bec0848b56955f0624a9e4aa796f259445bb947d273e13c42848aaf15422a945538745035a0d1cadb865b0d6a35da5bbcb790c16183cb28925b09824e4c5bb8b6d155e0c240d9941b25a61344aa082412179496e306860f2ca21cdc5b38aa916e206b418481b3014a031c06284c309a254840cc806f24b6125c5c2539389822de43079651024a4e4c18483472b5e55045b753938e62249c494939316c62a849728b8f2a522d625c7c6b7068247e25bcd6512cd62e3ca3e947b09362de25c4c7310e6e1114b214b7989e214245bc8b6d17022e243a883092a352de60d38745069659bc5b18b792b6e04ac40087fb0f3e21ccb308150acdf1d140d380ef0cb659949b58b64acdb15cc2b881bb0c1a1cc41589377066a064c09e80c9242e171a5c7cb67171e2decb32c3092cc959ae3079651098259ac5bb8b6d06120d14aa0566b834e1d3c26085030a6e215c40195b7109a1e6c1a5939316c634a4077825d02a559a628193a92cce1fcc12e879f265d599e1a593a924334864a3f56658976589aaa4c5fb2a91598e00b83b6a46f13dc095923681831cfc39e8239011202ac0d180c101fe01bc091549f8a061d3ca4f966184ba504aa3ac39d28ea27827b3cf67048a3dbaa02c0a52a794a0628192812809595e5c58b7d029b1d3c0a656458c3e595aae3c5dd046d053626081af0a02591407792e12b8e0964426817b0f3605323bcc77910ed597e2668540aa370d1407784fb2a35530ea6186a0acbb1ca496056598e8a5962b2dc25704aa3c0a3d5c7ab03cd59660d384bb01de196cb124f5da06a09547ae537f834e4dfab2bc1252bdd59561818309174d594e03e803f018d594609286112bdd593eb27825b0482428ab27d099048a44f2a00c5730ae20acc1589401005159363369648ac9709147ef520b8cda) (q (ReplayFast.packedGroup 6 0x15dc2249216aaef3d047fd82492115276e47c84f713b52a8e55181c90bf63de41fd85fd271a1ca42e987310e6e168430e85770162108c336964d172a0afc35886512adf120c264556d851e54be17d8b54a8af3aac1e590d6954717ec7bc80a3013e0fec2e9873f0e521cdcab680bf017a16845ca861d0ce21ac4211940d27f2482ca974a8da8ae2a8c53a84b7151955b62fd80a3013e0fec2e985a10c3a02c4211822503963b82ab4c75504f14dae9b583092c81558e3aa8628978b2f1417d8a8aaac3037407e555f91ea25ec4f1833b2a7d4b1e1a992c72abe073ca7150a99d420f2c854555f86a60ac4963554d8ea64c8a458c30905fa22c2aa2c1b124df1d5c29d926f266d2afe1a28339157d18963aa8624aa8319c4358553f8eaa1894437933caa7b392c328553b9bc257f45d490b9813e42e26f0d5fd1bc13736afe81112a9e574c6e652c7a5d25844963542d9aee06b40d48a0697db2fb419e8349157d2fb65f6833b15f549ce35b8129156d4996398813924b60cd255bd2650dc5282e55b82fb141531ee9d69273274d2f1ea5c8bc6988f311ca168c7aaa1f126ca875363a6c62342259c65b096613fca01552fab860b62a94c05903d118b6282862ca52b1d142609294a43348649d3551b8082036e06d80fcaa1f1a8c25054f789ea2b2aa70c0fd05a553160d8853aa93f496c014545981d21142766cecd07824532a1ac8590da21a625bbc2a916ee0cc2a0dc67d05fa3bb2a02c1870a894fd60db9234a7d318bc5ca4aa389862a8a9ecce8d078a40ca9ebc51b2ac130567788c1522b54e4e763915b078a454a9b8c7310e6e4f62525d62715bd27ee4ff82fd13f528e652582fd14714daeb2082fd11654d8e4d082fb12c54cb61cd839708114b4e218842d14d147b628191eca4b71cfc39e80e12af5496609e952ea49706ec99d481390260f424f3c9e7097e233a7d5c03d00723eaa905c1cf01ca485a8f1c5690ade18728e5c75107013de61cc8f78a37f2b345e98343183d3de61cd8aad1df302c42114eed8ea2558a6b3c0ad00d9291e52382fd14b92f2e5e58d669dc30e6439b822518a601ac3064d77836206ac0d789fe98a753bca334a83a35a3be41e091ca895712ac25684c30972314a255c4ab14f2127c5414d299dc23bc48cf83c1237d2aa65548acc982b04547de4c11a80e12825ebc5892bdd2f462d483b297530624aa24b938ab22e4a15cd4ef05711a8eaec86a297330624b064b9794b6069c56644a18942515ca2c4b958b0e57ba554caa915f12e4e2ad861c95530a5c5544aad8ace580a306c73f0e621cf4394860c954f021c04281a2945f01941db4a2bab623a3a44ec5dd04711a7e04881a28c1b16bc100427b8e0a0b343854169ab7e2d9a0a6c257215d0426215898a8183594406095692ca20304084953f141d0426a9f80c12ca205a4ad9860f04f6042430584bd085618340a680a5018a1344a7f8aac8c1b59440928aa70bf6134485e824523c9053630096510182183c306953f02d20534ad9827b0856042425e860b024a1cdc2688aad2bb2043c0e492e5088a281428d91e2829b56cc13d842b021212f426783b3029a46fc1d38a2e84f728ac1478a5282d3594430581bb283651ec09284cd04f605a4156c0c529fe3c6a0b4d47b099a594430581bb283651f4284939f2a7e183c06081250e6e028c04f82ad051e22b44578168855b027c051947b099a51f4284939f0376183c39b88b9116e05a697281692cda52140a1427ba8fa1424394860f0e6e562c2018199015a0314a79807b09320ab4012857308a105363a7828f14a627fc52b81ab097a5022084ca35051e297a060d6510e520424af681090d3e0a3cb2287292a66266c4ce814d2c8e0534084869f051e5914b2887292a663084611874503661cc460284bb0cb6597460d81af09fe2e3c29b8bd5109e04d41a894352bfe1e4c2ee9655018105560c393d6829b042434f828f0e5254ccb228c21159e09ec39b8c1b180a0534b2a815518462e4444e8bd497230aa467e8b7783220bca0aac4c10e9e4b84426879b0a0203bc0d3834b0cb634a412e815484f70a3c3949533159e301413d938d184509ee07781a70e8a0d2c32d850526d64ca42848c14821309ec084860f0d3e0a3cb2881252b4258545eb95c704524e7c60e93e9097e134485e47a5804e00949bb92e484f70424307869f051e594409287292a662b444d08bfb133e301c07792e504f658ac5eb8ac302524bb49c68c1c84f70494b28869f051e0424394953315a209ec60384b901de182c30787a509a24fa45568fbd059645fa3d2c69f051e04243949533184a04944cf89a125ca2b440d3860b2ca21cdc0dd947b283658a45d4810128fa183c5fd80a90a4a267c4d092e506d21424b368c1717ae04ac3d24aa3897e12e462f410982125874a9f81090c1a1a7c147828d2ca2049439b8aa312164d8c54b890d25ca4e34582814d2c762202553c60b046e08e41a980912c0d2a8ea9f81090d3e0a3c5538aa316ee1a7cb2884d10bf6182c307828f0e621ca4111821f018a514caa68b85171a03bc9da8fc7048a3de25c6cbf10856300a5c2cac716f310ac5664b778c16594426885fb29c12dd600f80fc955b40e412a823f1ebe514c85e4aa7a71a0422156c1bb0c1a183c39b94c72a2203140cc80ab2a420ab24c6d50f2032) (ReplayFast.packedGroup 6 0x1dc430d87750fae1efc69447d796ba13223b8c5a10b8a32fc19b87290e62172433887052bee07d42c5858d1726108c91384f10f7e2e2c3b887d71d223a0c1038eaa8faf0f2c3eb47718ee210c45a28a9b164e04ac6a247bf8f7e0f3c1e48eae8f7f3acc1e690f48f7b17ec01a87b18b42161c2e242958f621ef44ce829512511ef614f8293127d1ec648c8905052e24323bac5a9244e1dd23d5cb9902aa1cfc06493f9015e2e4a3d4cb9902aa03249fc8a2e8eeb54b430e427b867655c2098c13104f51dc65a492d9165104c63b881311d151dc610782151fa509ee832900b04123b0a098c2071d2d00d609880350c1a1dc49c68a8d04f653fc906477184f60312336ceb521f20f04881427b826200d430680c1271a080c3988729014a028c33680bd017e2a34ae1911f1f0e1dc4382827b223a19d47fd83a31f56583c87c87b508e62034424477181822a3488f86cf07fe0fe487c91090b9e1dc4a7f8ffa8ee300ec2be960f0f6a1ec4406886124a217bc890861f17ad19b6394873102621dc4382866d0cea1dd405180350c1a1cfc39e87372b7e4894b1b923a8ee304c404f87750ef200d430680c1271a0ffc10f87708ef309fc44e4775806a1834098877507fe00d49c680c1151a197e32f910c8eeb09ec112477197162a3432fceb5079643e2306c7290e6e550203fcf6d022a403202cc1cf293d00d6098938d04061b3c39887290c1a350403d84d109921a4c33885bd0b7e57dc383870507461684a7f822106a62a8c135861b2b8202bc9c5952d2a4201fc00f8023162e03f495a96110c6a00d4b03805904ba095c7878f131e0a3c441c785cf0386167c3d540598ef21dc402c877503ce1efc3de880d10c64ab432f92de8eeb098c7e64059871e3c247808f3b1e7e3c7c0e0803d0b9e035402c859f0f511dc67fb82631e7100d601a8f5d0ee20e440e1805903ce1efc3ba8f5904aa40b23bac80d1d46095401b90431ede03543ba4ea39e0649447b247719e4209547eb4035a20a3ffc7a1905f22323e2c1c881c1006a01640f380d50ee12a8e287813107461cdc2048aaf1ef2176c93c83e708361264abd85731545350630680c48ef343cc87f905903ce15ec3bc865e96bb1264551d2d528b25832306c131271a1cc439480a5013e028c30680bd017e1344ae186710b7e1c1c38294ff04420d4cb06938b039e496c7bc92168c1b027c09887310e52183455180af258e19c4383821f26c52a8e3068131276a09ec0aa83f907fe07640e480a50e5254cc9c687312bf2500410f92c70b7e19c47bc8707057e3a8c77c8aa316ba35047bb4b5d848a550c5ae90b09a8357cc6a083c521e53a8e39b87310992120c32894e315463b847bb82452a863a8c5aecb5d225d3dde9388ebb1d5239e47558eaf1d6600ec23b949b225d3b8677082452a862d748979031022a3dda770cd4121ea43fc7c190cd21ae43dc897857b005a1194a4d4d418796416c86d8f85219e35048894aa395463ae4779912f16ba550a551cee1079643f47d78aa322953b868888fc122ba2a8e08a95428c1b028c04f938d0e6e183430d95c1015e08940f692bf258e19c42de815517322a8cb0584c88c1b028c04f80a502621cc43948737044a072c77092c70b7e19c4383870506a60fe47bc8ef918a658bc306801901fa566ab08c50f2c1a193c228560f8afe07529dac7310e524ed2b06c2d30e020b62b03c57d236956a6ad48accac073a7c1258e84abe73acc87a95ed87824402af4d0d721b20f04755557daafa095c7b082552af9579e7fc95af84c63cf2847d08f2b5d56fe398872917ae1c12ad9d08504963fd2a16cff70496421a5c5d1112112092c7fc4b5d851e0a745ae8aab17163f145be508fa3f6423c1238ffe972f50b45cb55b1849e4222ad7d08321e2092c7f9427b8e621ca413d4d818ea63602ad4c33f17a555c60948d48a97f07240eb8028a8030d4c1994a0ba802282a6bbc7f10fa636325cbcd77172d52e61a283391581500618489faa7e306c40d688c6978f52e45e3830914894d8e1a9938a972b4dac9b148fb825613dca5f4131826202bc2fd87310e5223ec03d94ff04422e5433893f10046009c9c592bb06a6500438453f18bf62e5433888fb02620884a9694ff00f601e405795c10bfa4ad4b2393f1155e5444551801f012a5004a448406a25f55c4218912ea8031c0c07e82dca7e301ec05795c10e7e1cc439e8737013e02fc90b94012892194247dc131015e570430d85fd0bf64e3439495330ba6179c39886010e6e548c06280c902aa2e641fd8403013e028c0d284ed172a19c4358964909360cdc1a994c927164f840f6821f15464d1c47d829d13ca257c4d893f111994d1e4c588b9133a56444cc48fbaa7e279447d89dd09ee4b62551c7310e6e4ad401494010ca2037c0754131954617ec0d9835d014a14640b69347026604c46778aad23c6485a963d38d09a12a8e9638aa32abf53fc06252c78bf63de4963962f23c64822963caa32a222abc2fd8f790ba603142fe938d0e5254cc2f3873f0c021cdc963934b27f206945ca86710d62126cad481cf05aa0cdcaaf88b7133655fc4cb555f8c02557c147829d1279557eaaf953f13b64b62ad4c7290ce21cdc3588617155e01ec2fe938d0ba615dc26495a90e060b5416e82b301f956a61d1840707ce106ca409216aaf7))))) (q (q (q (ReplayFast.packedGroup 6 0xff41f9854b1cce329471b4045808a4ae473592250b2e363c6af443d8a42148c06a843c991b36fc646948d1c3136fe6468e190b2e16446af8e6b1b1f095c6df4d7381be00a2646cc8d2c6a32f2646cdbf191a33c4b1d82551abd32366df8c8d0a3a0f241de8e5d1c624c741cc80612a721694a0694a9044202c433a8d73245e379405f957924d603640d18d8f242e482c136891f05c2373ab1dd635197a0ef47188223263958d61e58d6d1c3158ae31e82a4ac530dbc3438740ac3f130c83d561180d65842b0ec5b90b6615dab0ac7670c1e15140c58426ac27049490f51ffa3fe0802b08c5b1076d58363468496a82b0c9ca0a560b8ac6156c2e35411825250449d356078c96191c3a055f78d121d043258498a04f1174813504188c24102517d2bf0b4a28bc0359238abe7169c0ff55ed8c8218fc3a055db8d6a13e436e55d3868e0e0a6eec76124bd23ee1a488fa9bb737746ed81a2ab87161c2e055bf8d061a042bb471b8e361b7a955c765255556ee19b92a0aa3f066421344af820612bca8f55a98eb21c12acdc2411b59123e2478069077156063428496aaf734a4abac04b262955c62eb83eeaac716b43a0549faa0e17028abd49f0b913b367669156a907438c36a90e497a34f7c144861b17a14c0ea4180292606017c144462b8e9a18aa075c5710ae603ac0144dfd8b1e37f42ff554f87360e5c2b6855f0bfe1012a86d0f5221e11cc7c2549f844a169c2e04f8d8aca17026a0c7710b4a170265fcf8d1a8232faa4dc5692c6952162b28a2e9f1342c487d912508ee3e22a40c5590ac617faa36c5d50bfd516614f8603085a18aaa11c7310e4a18ca3e8c5b90b6649fa117c28f067208a43aa86050fa208bc0bb817d28451f463e887cf0fde1fe418f817326794dce2da85bb24fd0dfe3b1923481ef1d549b9837e81e3161423180d5248d001607b800501e14ed62d285c48b431684a6951bf87324ed2522c30505f229125f6c33d15f92d2e5f691be959714042798aca95eb14042798af495372d145a584fd15354e0e016946c914713cc4514f8f9e363e3a9b1c1631cd1489e2f396068b971afc2e551638d16574a79dc68b2bb5325e18195808faf18249c147bd8d12521233ac6912a9d18362d89574875b042ca40439187220eb20e3c1c7192d07d639b803503ea1f5c30685c90c22458ca2c87bd0b4219d4a7f943f26c62204a2e4b5d84c64ec23ebd38d0fad19d633a8b5c9b0336047b847d78fae3cec9b1803503ea53fc2d087bd0e7e1cf45579511018e4fe402d8a2f00fa4b0c91382d92c725434327949a8faf1ef40fa94ff006a3cec39887290e0a57dc9b3818909a21f5c30785b924f2527ca4d8e4b2c21526e39b949aa93f183c93c8f3b0e6e0104a8682d90c9e526e24c84c88faf1344a7f85a10b8a1574913807d00c21f5a913d4ff0e621ca479d870706a6157426893670b421cdc02082d9057a0bd491387d6a8bb517c8718ff104c63cca9b1c7310e521ef438383530e0a57dc01a81f526ce511439f873d007e02fc03e850f26c551668f982f5007e2aba3d8c62f0f61511e182830714f1500683a820720514ed62d48576a6cf004400c807ca233007403e49d180864462253c4a713a2233a253c4a7118e12bc4e544a78982129c4605215a1f24434908c3bd22053e3e9088f8f242a09247a150658b423eae2c585c49ec33eac8328f61049240ea9b1c14300b53e3665f846b08da3e32787cf0f04c609447f04f0f9e52092c787421984321f0c3fe5321939e277421b89c2a5bf4b7c132824f04c23c1a96fcf771e1a092c7934f7784c63dda00dc013003601f294dc061288d49e603094f28c3b168430e5009a0123172938cc03159213dc600437d82464c841be523b8b52106ca90516380be07f288ed29f03f9026e0a480f50012026a88cc59303b542c68588f8d08e23e0a858c47508e643fa835c359278d41967d590bea0bf06ec9464c0f8952303a804d00914ee2a0624e8a80a01312d48045031974a0bfc52d4b43943e12a45a14fef89462d027e9c5a10b1a17123ebc7290e6219c438287370a1e1f5a7d5cfab04964d9a7d5cf1504a23f9274dce9b20223eac7474e9b9fa63eac1038e9a9fa73b2c104906a9f5708541078fd69f3340447a6824921453e3e908824b24293dde12882651fbd3db60d795a6957f2afcad4486f90de4cf27aec07502453cfea2e842d08622cc279dc67109a121be43795629e433fbc7f084611fcd3bde238845b1ded07d60fa80c49e3f3e3c7cc84611f253a4610a8e909e270b74ab082d49e0b160c8934f03841e3f320fec5ab03f93b8694d85830b0a43fa751c48f09dd3a5e74b847708c6458a74bd14d08ca45126a2d08b0496447a6a0d12108ee3e1a65fd0ff21f211bc7c14b938c7219923d5c43701de3eea0fac035287e1ef40fa860f0c2257e43d58125250e40f49c68b0517260a3414c8168972710acadd8b01851e2c025aec6710b8d1eae0fa86110f7a00d4afc80a325161eac9128b5c8ee32e4c87a87711d5d2e4e5c98771077a3ac25c9d5ed1d652d765c5886107962a8e75c8e8304963a72430d5b321f91eae9c681f50b1616e43df877589a2197a3b8c3c5079643ca0fac5a10f7a50fc04c80350e621ca439b85c90b8a19c42ad855d0b1a32fc2c581f50e0a0d4ca64938d0a1e0fe45cc87ab0316) (ReplayFast.packedGroup 6 0x29cc6008309110a01bc9b4479181261342073c07501cd10ce05884268127023c08e85210a3e131404994391825024e0228003011e0474290851f098a31542928c3b07ce0f944eb8a850d0a0e6c05884330126377c18282fb15ca2d12049c003008a11c422e847508763814683848301be109c0498dfe88770e8c6b68c8f1a320f142418d0c8867148428f84c50a4a30ec4eb92a50866122c1d78c790aee148428f8a850936060438b85bf22c62d145228075270e1b646ef44338ec217ec3e88704823b148c290851f18ce21e460585251866126c3908179023a31ac53e8309271a3bb44428c6d00de0d249ed8aee823b148428f852319d2319a047c5250a42148c28f808f07f20474619924b18cd0fde29085230a4a48f4619411d8a4a148c28f850907c630d2073c30b1109023e1f8808f07ee384c1fc8cd51926148428f811d01ce000c26285c10b9216946ff83c51946088c1318d3c823b023c1f883f707f2324c412839b023a131421980c11b3510ce29e93dc823b126c00180450a4a148428f8c3b0c1e10cc08e85b309a1047628f852113ae04742bb44338a4a148428f8c3b1c26060438b85bf286631dc609923d0eb631e406286d7150a01bc1849386823b3214290851d0a3e2d142e386af150a19246ea925305fe2f0a073c43318e9024eb1c83c5242e328a047cc93104a000c21d808f0326024c1f780e7098a1e5429080451926039c26288250876023c04983cb0a2a0fdc1f7849b0006120c1d7811d14e6316444285c1061250cc600411d88ee118468c951b195d039e1e58c93104a10ec047809307de064c1cd87910906039c213860f0a42147c4eb8003077a04723c8cc93104a10ec047809307de064c0c8839b000601143c8842709120ebc28f852113ae065428e8c55105a11dc23081591a3110ee649839b0006011429285210a3a147c0c4818b031a14fc4eb8c3b08761e442138489075e315423b84611a3205744164ae59b9a2f0a442c72102f2060438b9240905b146c94884d08f231cdc20d84988877000c64985250a42147c29f8c3b0316120c213860f13ae0e6ca7183ad2a120ef41e5811d994e485cb1c408f9926209402285250a42147428f811d090e10ec1f78c3b1852003c047851508ee392c63f81a288770474241843b033e1cfc213443b823a121c9fc411d8876324c412839b0006011429285210a3a147c1fc811d08c2321c41689d71876211c1f387910932488c0208ba8905b0e6c262851510be2dd41f788470f2212640cc8795884e183caf74791891610740d1411d81da13c424d852102fe05e40c087170a3e315426285150a2629cc62c8ae518b60f2c08e87910f2a1e6c442814f2c3e0d0c5da95a517c110ee022858107f232f4230843b105a202c92883a1006e330265ec3f707f2324c02280030a42147c68c8ce11c9a11dc1318d4d18aa13141de83cb1c4232bc2d282230b8d32ee29285211851324e4128003008a32ec6494ca596ea211c91180fd093203742d28ca49977138c26e839b0a4a147428f83f70a12143c1f189ad1856311423b84610cb639346438d191886211c36b86af1be2541c1608ca58ca215da649c4e309ba20941cd8003008a149428e851f07e20fdc284850f07c632147028e13135a30ac62284650dae211c32d8d071bd2310c16086af0ca23236a83857696eb004c01280fc90bf003c5ba48478b461a242bb482587d22092414c75b0c65209602285250a42147c1f28c3b098a144c6148809987a196c61f43e180964892041c5250a42020c2e883e08007162c00145ef8b9e0f6442f85ee8af30ecca908cb3090632ba283ce4909063952247c01901f9000e001804487b7149429083da887b034c17094a48877148429186390875000e001858d1a7a161c70982571b3510ce3108d9a800716342b0855f0aba15e42ac851d07960f241de8829000632cc7128c891aa254e4030803d0866390c247843d074249442388d1f25aa395402080df09c200a405a81a302ba392a21ec061100e20541ec8e35083a32242b0855f0a3a098c672803f011602fca0c40038b1a15742ac80031926329c01e8433195e120c1dc8019258910ce29085230879000e2c685210a46000c6a1803d0866388421ec4610c7210f44244433807a10cc1318cda8867148428f84331092201c4058815108e0f6470d83f91c521b54283443388e211dc71493631a19000e2c685610abe156428e95392952503403084830006321c6a6843308e211dc7248d19263a01042de84d1016214fc9258aa724d110ce01e85592952120c4248809104a149428f84330c4236aa001c0610ac2157c2bc85210a3a148c2308639087620b4001880b07424944956802b007a33d4662854f1a8e022c20e8029017e0362414c58d0b0e15e42ac85210a4638b46ad8cbb1cb252a401e84831c9a118431c83a1087b4bac21d4085810a022c3e043d98a4a14842e783d887b702041ed4045991a34ac0228e1900760f2c1e483bd197a397471885a500c252a42418e5108c610f4416880b074216146af854b8446523a022cc8d1a56011465e83c5079e38c472e858b0b4a4894006804b00a20ee46788d5f090639442a5843d08be399c1fe82631cd5152e6468d2b0b1648940288d5f009633c4292851f105e20a441587b7104a205c219861f0b8a080c1318e6b2a2a)) (q (ReplayFast.packedGroup 6 0x139e07384c9011e14fc242800301ce047421284e70936147c22383990d86141c009897b244a231c039851111e91b0e00180e7023a1094047853f090a111c3988cd909de183c1d8849b0a3e17bc009897b11ea489403988c68bdf04ec09f8187073200a4051928d0af7485c9da453f811e039c21284c909d3120c77c44e7887655bc26fc42108461cc49f1443b89ce13a439893ec884b0474073808f0006011429285230a3e30d44d689af084a311432d8c430d0a137c21d84e709d213940c885a5093110ee02280030a46147c29280e7186a04742128c4509be29a4047849b086a14fc1d1843b08ea1f441e28cb68a7f149428f934117be01cc56d80a5080d01ce282807289bf149428f80e70a4630d4022811d084a311432d8c4314d21a144d789ad011e126c001851d02fe1c5c278853f09c2111426f857b0a222b6c0398bdf06da17bc62086af2a0e498c2bb9209256a1774a1c840916e20ccc5fb8099066e0a5c6a445efa5ca3342039c0ef00e515ee29f84350a4a147c0738523186a047453480030a222b6c077843a8a7f13c4292851f01ce04742128c4514d2023c24d800302f21c5c2888adb01de12145ef834324e601cca0883ff244a013c1288cc0890b05049c0407382fe05e40c08717068649cc0a78073264d1096073808f0a1e1afc27384ed032a148c28f8525186a111424286bf135e26b428e84d10d5e1c149048740823b039c292851f1856039c291851f189e109408e80e7011e000c28f89bf1382318428386bf29c6111429ec50f09cd109607383f78a420fa628f8c54823b039c290851f18aa039c292851f1856000c04780e7023a147c1f48421073226fc28343e98e621cdc001808f01ce047438e87170a3e26fc4e094e3088a4dc42738cd909de194405883b109e22b9c0c3813f02820a8402c8be328de028c1a187ed251a22341d186e30bce10221ecc44529c5047607385230a3e313a073c08f0a4a148c073811d07d20f64a6f8c2687d31094292852329be30e21ecc3e90ec60474a1b80e7011e126c292852307b2061c0c4818b0a7e06f427684e90e5e1cc422787c105e6299456b8bf3175a0becb1343d9823a0fa43b195cc80e70f2c03980751c02341c6f483d90596206469e87b72c1d04761f4876301ce023c38e85250a4205fc0bc87170a4630cc6268a7d24622e0c08e851509e214fc2898aef18da03bc29e8c0b069218b455b879b0bce1fec1fb8383052e31a229ec52102f2148c1c4834d066e2f9c1149410884b1d7429e43e981ce01141f485090a42148c6358513189a196c63643e981ce047404794db011e4d0443c80e709361c8429281790a4630dc5ee8bf314ca0c24776833d271a30e2073c08f0936000c0228525098a0fa49c6857b084a21e42f785cb0d8653e42e085c90ac6168c0738a6d18962fec9948dcd0e4a2ecc9aa82fb14951b0e02284c507d2000c24d808f271a15ec21285ef0b9614949d287670a8a061c9ff84ed09d21b1c21a848301ce29b456f8c4b01de141421d8e0d077a38a22f7c7c10842062c1d785450ece1702212c57b008a023c26283e9271a142421285ca8af70114001808f098a15ec1f445cb8a4a1484404457b8a4a1484af793e90c3e183c0608da11b7615ec2f7865b0daa30f42848db48a7b142ca0285ca8a0f10843e08483075e064c27284ee888f4dc421043e987d214f4a99844689cb1b0c3638576888f0fa426285090f290fa6262852510f21e541f494df185d0fa624d84c510f2023c3ca93410e4214940bc94df17e2298c5ed83091dda0cf49c68c308127183c3e0408f8a4a148c1f4809307c6023c22384e5186e147c61a887917e6126c00180450e4214740bc87911872299418488851dda0f2c36b8e0d07e63982272c5230a3e14946748c34888f148c28f852501260f8c1f48c35011e000c0228ce90a46149428f8c3510f22fcc24d87210a3a05e461b879114ca30e418486d91dd90fae184882487d3024c1f1808f00060114292851d105a22ec2628791185e312c1f4847108ba11d428286d508762b7c70995032902570a1f4c82d0a4a024c1f188bb098a26cc61783eb07d2023c1cd849b0006011428e8c8b150e3924283844709ca38a43b383c50b92485c65b48bb905a024c1f183e9011e000c02285250a3a147c4d68c430d5e30ac45d8c8b09ca2a267248a8788c211947068d6d1a4913961cd84e49177149428f809307c620b46218c2b0d5e26b41f4839b0006011428e847108ba11d421d8c851c0a13962728445191920b6416869309a120b6349809307c60fa4047839b0936000c02287210a4a14740bc88790f22039c6188bf114c60c244428eed00de0f1436c8c8b1c5206ec2d287a881cf147400186930f2221e402285250cb6039c5fe8309110a20941e287d08f234d6c3ae86bf031a5814a4f40e78a4a147453788bb26b61d7435f8847031a1d04aa4949e8127023c24d80450a420474049879110f21e540738a870cb64e3454440e790f2000c292852101ce30f441696152bde10ca416c5210a4a30f400183af28fa1702073c39b0006149429080e7105a2214181830917ea2c945d183e50d223732416c0e7008a0e6c00185250a4201bc1e287d1104a0c0c1848bf5164a2e8c1f286912a752096390817903021c5ca6147d188ea11942838e288f2b126c2908cbb18b2) (q (ReplayFast.packedGroup 6 0x27342908c670ca61c7428e817f02f21c5c33986710cd64aac63994e3181a15e42e5926317d2102c44688970fda200c18e885505420c1417d8b41178258a417881f309c9102e37086df09e2179c1f1840507c2102a2e5c72f272115e6291851f068e31ca221c5230a3e194c38e817f02f21c5c338844318e51236a6f848c89d30d2404744e18b4a52a2246c0730a42148c63583af2aa1110e1a5808e80e702c403943f18c1e57b46ec43db84f232ac34d40838e5e12340db407380e6020c2688073075f1ab400141338ac215cc33b4083a9be020a047c50527ca18b2041c0730106023c3e084230c1e04cc00184c517ad04ce30980030a42147c4eb8589237d039e30b83af084d023e03980e70106023c0018589271a19da073c07301061344047c39b0006148428f84c513ae023c21383af07ca19cc2bb408f93ae0e6c33994e28107000c33580030a3a020caf6860f17ad020e32186450c6a148429181fb190e320406b8443105e320c3ee939a80e7000c29085230a3e01cc04787370c26186c07386350c8a190c09984950836062491a8a85097238d47218dc901ae110c415881701060f6c6c2945319c9039e39b95d900060fc42c494e2811f01cc001851d0f82109c04783af07e216241cd80e687e3148428f955113ad01ce039921a811f57b4321863f03361252039c11d0006023c32187372bb2184c30b80730aed04762c48002811f1cdc1f8813280e71cc4039819107c63a8c21140738026186c30786130e7e1cc439b80030a3e125c24a841b244a537c9c889e3127223d403993f909c20504202897b0bfe0cfc14886ff1b2d01ce28f94df272223d40e781cd030e4d2c19a88c713d625ec25c8072800704740018509011e000c222c1bb0a8504ee2b28569075e0ee2022c13b0051000e0478003008a0fae29f83a307d60f0c1e78ca687d738941e28cb2808b169402241938d12043a022c51f0a4a064c2918c35011e000c02283b7001a0fac08786851886147c2928c2b244a12dc72184611c110fae1db800d2a42023c0018435244a0fac2bc83cb1c110ee6a718421084e0fb40cc960d0aed064e0c9811d077211141ce808f000613a429f922507c6004ca7184208a7f14fc70483bd1c4914fe1e183c91bfd13a608e83e30772064c246808f0006107c273c7290c1e1ac4af743b9823a023c1f18ef907721694a548492877304741f18ef900061694a4983b8832704741f1819289270fac70483cb19650fae1e783c91945064e291851f07d6047404780450a7e124c27781930f821cdc3948c4f0cb61ac46384493823a148c28f83eb13962734001873126b2139220ec1910332536427743eb823a023c09983eb0e6e0fc6398841b28ee12521f5c11d07d6066490d43eb811e04cc08e84950e5e486c0dbc193083a13ba099c4930922066439b8426823b0114001808f023a04cc0db43b18e521ac20dbc5210a3e315454284b91c8611842328e09291a347a099c08f0a42148c09981b718d6077e0dd837e836f148c29084e7026631b4022865b189904ce273811d011e000c02281df07d60e641ec85cb075e0ec42e094790ece183c0c481b70a821f0424a83e507ce0fc439788470266004c65243d986fe1a14b1041df89d2023c08e8495031248d43b3837f0922139c001804507b2077a274c08f0a4a14843938737246a062c27487c1185113a6047811d0e4e48d40c4849307321a34342868909ce000c27480448af74f241c044e98a42077c4dd80e689cf023c245c75d0a2615021f5c5470a4a14842458189031606dc24b95810e6e109c6148bf5187a299c56c80ef09760faa245c37f246a1c9c394875d092e547c0ef411d823a0ec404780030a3a5544a3d81bb0e5a1d8ca248f8d08a10f661d785c08763023c022818b06fe48d43ae80b103bf149429085cb1851047629285210a3e30ec05885250a42147c61d83d90f82148c633811d091a0ebc1d889d7073a023c00180450a3a0f941f385770c961124014848b09ce31dc3b085bf0e8258a45a2837103f62f0c0ef8b8689cf148428f8c550a3a196c25b8c7919121d6cb03448b8b8a028c28f852113ae485c06243d98a42147c2928c3b011e000c307861b18ea2e1c62a95ef2872304c5428297097236ba08ec51f0a42275c2928c3b0a46319c1ce808f0006047421387370c1e2a1462a84b91c4a5424b1c83c50d4601ec659411d8a3e14844eb85251876148c633808f00060664b0684970e6e1a2421080e787ca15da047c5250a42148c28f808f01ce0f646338c3b09d2023c07385250a42147c1ec8c3b023a107e05887c0826704cc70284771a3104ce23086c2823b147c1ec80e70a42023c2918c670a4a30ec212848b0912275c4ec811d00060114398873f0c1e538c20f86510bde4fe492d84e715e604cc2bd93da89cf039c1ec811d008a051427345ef8366139e0fa85210a3e2bcc63c851b0a0a2a22212c42108461cdc0cc849887b31094073808f0006148c28f84e70bde0e74363879118e627ac1ec4791884a023c3c8850f09bd1e46073956f0bdd1b1e291851f0f8210840c98483269631ca2f7c4e7084a039c04780030a3e14fc22383990bde1f04283819313d61afc27745ef811e1cc4277842501ce139c29f84470c1e0ec421d80030a3e143c4f585ee8d871194683453f8876148c28f850f18e5) (ReplayFast.packedGroup 6 0x16f42bb4507a2aa068a275c4072ae2103a274c5690ac2170225dc5eb1a15124e8a3915f08c63e52246c5630ab6170a0c0c181231d111e2b1855b0b81111634382f288873c3c85a902d04923d620f2c1e51c22366412e82451986334a21dc56b192907966cc843b293a385a0f1c1e50f5a001c3dc81e28877110c6508d991bce527421d8d7d03f60dbc1b88243047e08ac69d8dc3059634146e9811505c22892221cd99293a35f4a7f823f1a7510ee0fd826d1af910762d282230b1a17142e383f78ec218ca1f8c6ad26610fae026928a83e738f40f98d57075e38ac1e294ff19710fa635684c6875f14ac29683ae83e707cc6c4823f1b6d07ce39e81a10a5614b40f98db704aa33aca0f828908020eec7078e3d077a38aa172c4612a264c245c941f39cc6095c6db40f78e960a742f5871b01ed06068e78461238905fe28181ab280505e627c8890827f062493a411d8e261c4421b847f09b2023e41f883480e706ac99a40038a461c5c0c0817902fe1484292871d0e42000c3298073023a04fc0f98c33197613145338c3d07d22b64172830917ea21e404792a10e0230fa1f4c52503e601cc290811d07d258b45fa43e9823a04fc291852100e614940f98c33098a145c61f8c3d14ce05e41fb41f3823a142443c813f00e6000c32987210a4a05e40c0871707d213140f98a5317f62fc41f58ac705ca03bc1818b9f24a6569416182c9179a0cfc68143eb823a142409f83e9098a0fac00141f3823a04fc1f484c50a12000c0f983eb8a2e10ec6ec41f3823a04fc1f484c50a1221e403980030ca61c8438e852502fe05e40c0871707d60fc46178adf03e629b21f8c11d0a1201cc292817907e22b8450083f786120fdc44388032b6d0fc608e813f098a21e424d807300061c8429283f114c630c41848d2687e3194c390871d0a4a05fc0bc81810e2e07cc53783490886141451e8df90586494a0f9c4e903e50fae9c6811c87d304fc00186ad09990ebe2d283b283e730c46258bfd06120b9209fc11d000607cc1f48509075e16542a18541030e1d8c6b8813e87d3000c08e80730e3a1494290817f02f21c5c1f48c290a8e2fd432985130a2a30fc56c84e914cd0fa6222811c875f1d742858540827f13ac3928540808b04fc022411d823a0ebc0f943db8d5a134208ec07307b60474912800d257d0f6e08e83eb075f0ebc26842e581de12ecad6404f809e03f20f9c073092654e429f41bd859a0b1c1984083a7d61b82039c11d00e606f4041872d0e521c94001851d27de1bd49218676837b01cc0de851f0a4207cc172852318ce000c54283090606304c5e1925305860ee60dc838685cb0ee40f980730a42147c1f482e518f21d7c3ad8c1307b631d2172c3e903e60fdc443880310f61f7c1dc80730e4a14840bc81810a3e0fc460982e523950fc603985210a3e1da42f58c7487d307cc1fb83b900e6000c329871d0a42060438b851f07e20fa463a43f18eb61da463c83f118250fde00186530e421c5c34d43f18e4a21ec43e87df10e61b7c172c33706920cf45798beb240257fc15082e517850fa6290851f0a46319c0f986930006187c05880e70b1217021edc0030ca61c840bc87170c420f6a1dcc073037b1d740f98693010606f400141f383e601cc39687290e4a000c290851d0a3e490c63b41f3810601cc00187630eba06f608e8676836f06dc18482fd148506de52c83031745020e03980830ece1d8c09dc55d1f19020e04180030c8615cc2b8855d00e61cb439487270a42148c28f8c67027612540c881890332042c54287c107ce06dc290851d0a3e315425c8e4319660e8c8c38e0908c6347a0dbc06f09260fd45d4413b80e6000c35584d08107000c32180730e521c941f18421036e1f02039c00300e606f40f980830aba1904321863f027610941fb841d036e12543e0860f0b4104ee0de80730a42147c1f18c54810707cc0de80730a3e0fa409d8083137e0474a7183e30a0d020e08e81f307d204ec0de80730a3a147c4df808282770e741cd8399088d020ea71813b077213942bb83ed0f82067c041874087d306f4290807307d107ce0de85230a3e01cc62741bd837a554403994df2a6613143ca41bd80e6148429194df189901ce0f9807307e21a4cb2f81bd0a260fc20dec523037a01cc1f8852129be31b20dec3f129be06f2221c2fd2c6106f600181f30d26047433b94d107e201cc32987210e3a148428e87170a464b042218505037a48d424d85792bda183c634848d2a66302a2bcc7210a42148c1b5836f03f632046058bbf05c258c2047d5bb011d12361a492b1112621fc34c41bd8a42148c0de8c0b2cca29f2221c5210a46537c57743f183e61a4c03980030a42148c28f8c67088612341f88af1087619dc2ca858f07c6101221dc6410c8653f21f8c5230a3e31cc28e850519160fc4291851f0a42319c38e817f02f231bc639865307c64d0c21d8be90c860d0c33b85790b2a4972246c0030b12123218ec141090a113c18e4579a7d64ac2246c1f30d26000c22180730a46147c639852118ce194c38e817f02f21c5c33b864307c614442428af117d20d0c0478a7e8887148428f852300e6319c001850f0a42147c2918c670d7e0f8cab986430875102e0a0831d8d960cc20f9c48d0a3e01cc2918a7f00e6123463880030a46147c2218af11396)))) (q (q (ReplayFast.packedGroup 6 0x8ec1434bb587360e7466e4bad975a13f428189d8975b23dc27a88f297472e8c282850313812e8e47684ff11ed2e1e34295d897070e641ce867d0cf625345cd899096e314444ca898f0cb6576a486c5bf12192d162788535168312c44c74aef8f364f3c45c4adf8c5a22e2286c50d150d2b5e34284c52bb114f61cd839d0d7e14f2558c511150d2a0e30d8a82951325ac35a848513292a0e1cc839b017610a20dac397073a45248b0846122d505aea3e8a85151206d45588ac102d62b5c2b8801d0abe0e5c00a8399073a13248f791ad1506118403e91f70b7e19da0b5cac115620e641ce8b9b15de1a14aec849903220624903816b0d5a2b7a592c3990736183c2144adf803a0e5c1cc839d164a2b7c8e883c10b7e4b0c7714b25872e0e748b98b251dc616fc2ba914920ee43ec1079450964b00742df95c895bf0e641ce846115bd2bbe56b8ab115cb15c42af8397073a19dc26891ef235a11848fb4adfa38e0ef48ef4ad7896212e44644ac18bf60e5cb1b43db87b61c32558ca87072e0e6c55889d909f258644f64ab1950e0e5c1cd84ff09e627842fd80a508192a26a3e8a8915092a463078420951323dc1cb839b151213fcb0c8900951323dc1cc8027002a03f495288e908560e5c8d0839d1f7e118c8ef4a87826e4ffa542ca6911d929f61cc839b0c02180c21489a694df4e7caa742c999fa1b04164870894db0e641ce81010206299a387c0bb0e1d29a60528a6885cb16041724a69872e0e6c2034a6792a62e6c4dc4a658d0e0bc42d3961694ab565480e4a25aaaa0b7220ec41d14aa2894b08921d2b4a4fda52ec0612b91296619e84b294ab4f7c9fd8d4a9497569411d4a43a7f653cc14446ed8dee1bb43a04a3d85521112512c41d00c24feca7985ce936718cc2d292f08b5b16b417a42f785520bda2d6c5ad0d2252a2404d19f23ce11dc7de441d901201842e485a52a724bc44d9841d2b9202c4a2293d31e3528062d68685295127ae2f083270479202677e80610732202496189eb0ec226cc31986ad2a7202c404985d72b92006c2a5961d018e063432482d893d70184a9c80b12ab606e4b2948099012272ea1c955a901301841cc8761136618cc2d29539295202c404985d7101126ce307927890131d84ae4801b155e031cb0e8809031a192c3ca49ad8ba617543a048899112556a45dc4c102020c0ca2648898182173a13ec27d277e4e62443d2b50aee17641434885a78206cc0d180c7013a488243ec5d30bb24ce243cc299053a2d2242ac85515820d245f7485586762fb241fca5d181e306a41ac0e9249920be3b193f4905b12d4637482b82162022412c64308a119be334866f0aed205e8b888171f3611ac7d0481788da11bc8bb48098d0a12523efc28924720494b0046d38bb21b4a3b7d06704da427a0c1c18314a91b4e9cc8237011a0a22368c40302d5173e0578288812702c4049459d835613dc29c459b8bb25322257c4311ee2213c40884ae8afb1d8c2629550895f10c41e8444b866e112c129951c889722247ff825f1e85104634895a287bb1b2419a43918b7256fa1c7c04106c3017c0e1c22100f9066e0f58288825b0404a668c9680ab13f49c4400b8016079402a8ce3198e360c3ef84011cad01560968d83293a395c12e8dac8017002c72b949d1b060154096c2431b5901560058e57293a360c02a959b1be901561cf822b1b8e01540058e57293a360c0fd819b033e06340ca82cd0596396c68e8ddb08ee112a02ac39f00aa04b40e181e1859e014a0e1c00b1cae52746c182491a9d04b66a78df504be353c6fa800b1cae0dc40968ce280ab353c72d80551a9e00f42c2800b1cae338c0e18df5045a394c23384712945070e0058e5706e204b6a0f82471b0501560058e57293a09246c1400b80aa360c0058e5b025a353c12782cd1be904b602a824b1b05015602a8df5198e099467140558016396c6638ce304c60b346a7400b8016353c02a8d83198e098c67140558016092c6a7400b801611847208d6f1b8e11dc68e84711ca6194c2f381fb03361cd40cf872d031a065416587071bea01546718cc702c6360c18b8ddb05c22ac202ac00b08ee347416582651be9002e2be838f06da0dc43ef8d83296e38cc2e78cc719c600dc9568081100e203c40588150f1a218c1ef83dd0822002c68e88270b9e07ec0e18c8906c201546e38d6f1c8218e406a843f1726135c1c885570cc603cc33d84af0da6166ca5a40558196070c31d80d30aae1dbc0f094a4801707ec0e18c8906c2098c6a782c51b8e18ec2ab859f0b3a166c71195391962015400580d7025a198c33287450da21b549cb885c8fbf09146d647d19eb60ef47ab47958a564ee23c8c5650aba171a3b5c0af26891da605794648ebf02bca63873d8ece51f420186328e4318e406a94988e3b0c8c15e471b81324ec2380cbcb15211b1e0208d728d870d9c08087a68d5707ec648820d1a651a7e0c883308d371d2c09584fd1a911a263b292988c831b14af2463fa9024a9a0c1c183287e29ea310c5e70e0d060ea218a7703060a4493e8a2c8307510c53b85eb0bde280c1a58747037249f4a998a2d0ed60e1c3028a75069a140c0c18a4c8bdf0d5c8fe45cb846a023434f4579840e082475545479d22415a2a1c4bf0a75150674b8f1e824304840d693d48a7f035cb15451d8b6e) (ReplayFast.packedGroup 6 0x41721c7c99911150c3e0e1820307320e6c97f8a830a1e0a641829109220622f4209910c83c716148e941c383861f644ca890d073a3fec88a858523a61eb4065853f05be0b842ba905c83872654011856d073a0e3c0e1850f061e08e43f280cb0a7e40fc11f90c083871f641c7828f03c61524486801d002a070a0f1c99507320e740f1903f131e40ca0f1c585007a078c8e94549932a0e747ea907d0b0a14fc2a491d2871f00742b382df05c21f74287829d071e24640ff92f88fbb2654011856d240a08e47ea823f20a50e3e17087d9071e2654486839d05f60dd4110907f1faa41f483780f1059e3dd23ecc90d072e1f6416f82e120ea15d611085748fb30e5c3ee839d234e0e648c7890d0a7e1f6491487a720ea08844a647dd872e26544899028871f0e5c438838f123615d497f82df0a1e0a6449487dd21f124a61ce91148fbb160431d87dc92370e3c31d8995072e0e74a00858112360b84103903f0fbb14fc3ee88772959246e4ca8fd5042241721c7c8710c76194c1508995073a246c16c899d125216041c78fd520fa26868e9846129210e3e1c7890c925324341cb8928933b0a840ee82e1120e266634382f090e324341cb8399073a080c438918f234e088483a82e1131f263c29f4871840618ec4ca890d0b022664230866310e221dc06587b70a7e0b848e982211fa926661018995121a0e641ce91c5207e00f411081d520fa1eb417087b90f4d2656a7f890c9323143c498498f8fb248a43d3498b826a0cb24b5c55f0ace171a4a6c90d002a4462494c38f20e9244e10890f8921b0e5c1cc8d2891cb244c1d3890e8d3f0aa417882ef0e5e1a7a38dc71b021122e63028603136a2a0c4a148998e5e1c9435848438eb255023d3c59f2a5119e61cb839d1f5246c47e4846323e1167639787068a6b2e6c4e9435592ce2e6c4ea416b84a24e9a084c16b13320e641cd8ef9131610ac2878929015218245a0851f021226941b4839d0a7a0d542ce899511ca13dc0d585351096206c3bb8419074e2fac4c8459d8a7a008c1cb851909b3029427543558212269429e8995024e04ac09788e512d614641aa816c82e7210c388859c82d704249c689a4821305ac08485e7265905ae3d380a511c904264c7889913321e9c47288b9150e265427a8109175a1d2428f8a890a1e24a41b4816b10ba216442987f7111a14e429986dd02e6116426c416b913226643d388e511722a1c4ca84f5021229bc4ce8749151219e456f8533109a21cc371833702d522e65d68a6f133a22644cc87490a3e1e9c4728a890a1e24a41b48399073a14444ca898f168a2dc44d08b83109e212c3c9883d10b229944c88b9b129a22e4595890c94cb143c33f8179129a25ac15485bf14c92e0e2788a89113226643a48b450dba263c0848397073a14cc235845923392d164c784f102122eb444c89990e92147c544850f12520da444a888d10a62164299867915bf126c24e95d913210426537899d11322664548810894df187c1cd889913320e6477c850f125218145a0934691331e9c47286cf103f145453747a79512143c4948369103e26845c18745175a2f0c4cc87a715be22643f793a895bf1484292899529be262a3d3cbb515120e741cd896b090a2654095881f13421d145c1850f12520da45d685210e462b7c3d38bf3168a26425f9c399073a2fae5cd894d020222e2544c39b073a1adc5444bc3975a207c4d087451706143c494836907360e7428f81ab0a062d0429b884b10a62174a438a88975b143c494839907361804304842113152d1608188b895bf143c4948399073602a477c898a903f207c4cc850303561d241cd839d131e2d14242896b02520d0c5d68991093a14dc426879b15bd2eb61ce839b090a25ac09483990d0a4dc424c88b9033203bc21492ed13152d164c7881f1332140c0d581450d9e009c1cb801507320e744ca851b168a26445cd8685129a576445c80fd0202126c0778fb51f5a0ef41e0930c968b140c0d58749093a4c7c9e68536903f143c494839907362d144ce8ad71322263c2828bad132a4c7c420881f1df257ac4c54bad828a263c56b8991004e00541cc94df0a12262c45c80fd01de0e9c7da4b4591722a444c58145004e00541cc839d28fa51ec28484c5131e03f44ca899101de0e9cb1f4a9187320e6c548450f8a1e1dac93e89a517862eb45a2899d1506262c2af856d07320e6c1af85ff0bd62faa5e1cbad0a1e1dac93e89a5168a26743a388e50abe15b41cb839b073a12144ca84fd0bfe17ac204809927122ed60d388b8975b1dac287927d134a0d2c4724b458a1e1dac93e89a511ca0d2c3b5850f24fa23943af899903564c6c11389a5072e0e6c1ce8b45275a31ec426896b0f3612144ca944f2982179caea4b45a4fa1d7c4cc8a8302111d7e308875e95df2eb45e189008a1f50fc3b588e5271a26642878a83131606ac2f3842b168217ec4ce86032a55143e9c6850e8a17142c5da450f931e4cb404c8999072e0e6c202876b11ca143c4ca812b0a0206ac541898b08562d14577884c97df07d499c4bed872e0e6c052851908192fae8bc917d082646025f3c8c5090a22d25f0c95b173627325efc5eb28fd2f765ee89e90ea627ba5eec74d0e9e27925e1cbc313d92f6e46e8b9b11dd2f360c3872507112f0e27b89e0977f008c2b687310d82)) (q (ReplayFast.packedGroup 6 0x1e5c4f8947d0a122784361875f128d1b0e292812906ca0e641ce860901521c8c42e87f7112227545cd896711aa069c36147978a4a05ac1b2807302fe271c29e894d061e0e641ce86030e4621743cb87f7134a14244f0889113aa2e6c4b388d5060625ac9bf471b92d6235229ec4f10a0226944f6417f828a01cc0bf84f1134a2e8a0bfc17f117e05fc25b816b0e8a1adc18a8365004615b411d853d12622a0c28789a713a614943fc8859015e29f498d89c28a7b29b40d3812927521fcca59853594ca269a0bfc34302d61d1435b81450ae2157c0398677062a0c3c0138397002a0e7432d86e102fe22343f680fd230a0d7c1b9850f07164ea449d40738a7a01ca289d5f5112112de0b58399073a14d21edc39907361804301842111d101ce9c6816b29f20f6c4ec874f061e0e5c1cd85fb08122fb4202809911e613c4094833f00e50f6ea7c816b07b62b7c2fd86b90a421d6c18a8365072e0e6c202840909e2146404c8c270ea212dc3cc935f10b10f6e54885fb07b6144c187816b11da230c426879b10961fb427b89a7025e1ae418a842b0e360cec9d888fd26651c6e011856d0a1e08f426887d88a2717ec5f643db8bf60c54011856d09e6144c28c823b0e360d741ed471b861e26548629047049647d2289c4f302d6228c3a78a910d7214841b2830f07320e74289892911d223bc5cd88dd0e36143c46d89438c122164425842b0a651c6e3a7871a91fb090c18f451389e60c3c0b588c3109a1e6c2fd8397073641ac28948d1884a2f9a45cc4372b3d1c6e17e92fd1a46213a29ac67b0cfa299a289c71b081113663018609127d05ae26c894311a2260c428886910961f3c29a89df02d627bc45c851317ba27a41878a65136a27143148d8d0bce17ac127825113ea518c5f688fc938b13644a1816b052227ba26cc513130605ac5ee89ef1172234442888690a1e136414e862889b305ac4f7898310ae200c28785eb13ea136499f88fc89b3146426c48d182d627bc28988d113d1260e28989e9138a14d44ef84f302d62f744f7830f0a6623462178a651369136629a8023072e299426c45358a6a2ac447e45358a2627a429e89f5073a0e6c242898302d627bc5ee830f03560d0c2f591ec82d7144c4f489c5061e0e6c1ce8535090a14f44c189f50e92234428888fd03564b841a18129109647b494087ed02d5234628989e90a6a14f44fa89c509fe2b0229ac9df11a2144c4f48535138a13cc560c30f15c9234656085358a2627a44e289df09e62a444da851f07320e74609851911fa06ac0958c2f1096215c619850f12860da405488d10a6a1dda619c51313d22714279812b185e21343cd85fb0a2627a41cb839b081202641a294ba985f144c4f4830f185d30c62098bf4985f4bf4613d06b0211304e28989df0a3627d428989e9138a13cc18783970736029420485e71682303e3a4834725fa4b34a094c0b872e0e748ce847723c11ede7e184611f4d144e2b8855f0f6e51f428986770f6e4e7c47e8a91136a27140138397002a0e6c46880fd01de2a245fa8bf71f4e104c7d24bf788c20ef47e14bf5872e0e647db84611f452a261cc839b073a3ee47dd84131f611ede5fa85130f6e27d41a58bf50a2627d428489df15121edc4f7855f0ada0e5c1cd85ff0bd6102404c8055034e23425fad38d2a9d2fce0fa85ce97d7529ca624be7885610c44d84be187320e6c21048c38e9e230a4a6c399073a19ec4a64bdbab322eb25e6d0811fe2092c8714b7196e210c44f84bc387360e7442c94870d6a244a5dac5710abe15b42b38399073a19ec33e88c1173622ca5d6d0811fe209247994b83815e066a5b8c42b152226da5a2c60928110a561cc8a83254a0a5242dcadf12320c3c438885a968356840844adf87320e7433d867d17c12a263a3874513dd148e2918521139129be9cf89f094cb0e641cd8ef893a70c24a0549a5a8fa553a4cec39b073a2f9a4c7c7670c65258e1cc839d12a22e6c4d445358d86040c29a896292d70e641ce810302020d5234ec74f061e0e641ce869d2896253633e835492670e641ce8921173624ca494c399073a19ec33e8bda92370cb45e6832e8fbb182469a47d9861e265415345758eae1d2c4f644b791ee4ec44be430f8fba126c2b8855f0ada159c1878b870fb226e2187c575096e0c3c4e9491986c60da4287893a92272764242897c911713bc4ec48718c0618144d78a8312751f76256849f117d0c3e18787dd117d0c3e24d8b87061e1f7625c849b170e12dc46847d9897223023dbc51511f91dbe9e389ce8c7b1454454459f8c0a26c20b9c8530fee05ca2bac9c5098622fa2a4c975090a2722249c6b50e961b821d4d42128dd0c3e26189c4854f431c6a28ffa83cf088446b41c383863cbc12a908a838708fc1248f4081af035c0e18995072e0e74806914722be459c2c2863d08c2198c43b87b703c6080c4a640d78386035c0f382cf2271079e4ca900d04a6437a06bc1c3073a457c31e80d7132a40341cb91470b0a0e648a9890d00460e34249830f170e26e42a491d312221eb41d482210f720a9c83390df0ede079a2a4d0df05320a344c8430f83860e748af863d01ae26548068397228e16141cc9153121a008c1c6896b040608848e9906721be1eb42cf823f054e427a0e1c99503860c3c2a4821104163f522a4cffb040e) (q (ReplayFast.packedGroup 6 0x15c42af8677072e0e748d5848109be0e6c1cc91930a6610dc0b585150b3f167c54889b712c626bc0bc88bc8b3f29945f389ae89bf1204543859f026a0d440b6448186ca15c42af867702d60e5c1cc839b073a120426f859f0cf2196c480947509f646a48c884370826275421289b68cf30e5c1ce91b323561354479850528e9167e2b8855f0cee01cc0b58397130e25e432d84f92365137e2b8855f0cee01cc0b5839707320e6c1ce848509be261c4b7865b232512061b285710abe19dc0b5839707320e7424091ab231a196c29ec4130a3f29944db44818ae2157c33b8073072e0e641cd839d0902464c28f851b090a29944b7451f872e15c42af867709020e6c1cc919302d61424289851f086e14ce53289aa8a3f0e5c1cd8399232629944d4451387320e6c1ce847b084a258c4db88e9161222f2240c3650ae2157c33b807302d6009c00a839907360e7432d8465130e12144f0843713aa10944db80fd18610d962b8855f0cee01cc0b58027072e00541cd839d0902465c8cd865b08ba11944c383651f4a12144f0843713aa03f426cc399073a2e6c4b3830f0a2a27b446a8319035e25ac181930e82f319f40bc448187320e6c1ce848108c20ef48dc44818ae2157c33b839907360ef48dd4365872e0e6c1ce919923b211848ee431f8e9e14ca183c39707360e748ca846123a905fe1cc839d12ea2e6c4a4411d8e5e1c22047c1f50c6501ce08e808f00e6207a08ec027002a03f408e88ed0ae2157c039867702d60e5c1ce88a902fe2374181854082ff04742b8855f00e619dc476830f0cf205d61cc839d17361332047c08f023a05ac0bf88f711da0c7c2878023062a15b411e865b0ae2157c0398677004e0e5c00a839d02ea430c85b846301fa3df20bac11d02d605fc47b88ed063e143c11488da811f05fc0478a87060e27044ec84f902e90c1e047811d150a2a1c0b5817f0ae2157c0398677062a009c011856d072e0e6c1ce865b09fe0c7c52483070a1e0af411e913121920c5c8c48161080d05e61818cfe811f13c40b5817f0e8a1adc1b2830f0a220c1c04784b71382254c28f817914ca143c4d389431261023e2788511011e05ac0bf86b70cb605d418f810909022ed48fc83370771120627884810a3e196c3a286b706ca216444683410dc1120618f850f07320e6c1ce8481084a12ce26c859f1259120618f944302110c7e35b81b114b105e619e82fd2a6905d60bf816b0cb61adc2b8855f00e619dc1cc8adf13b214840978175269e05e44f28a91135e0c7c20b841523850c7e3a286b706ca216444695bd168105e632d874510b505d656f865b0e8a1adc1b2883d0fee223442e95bd0dc221c40848337278e2792047c30702fe05ac1878175063e273456f89d912b622e40478178863f05fc0b5830702ea196c2b8855f0ada159c2898b8f118105d6291816b02fe1d1435b8365061e12dc4e089bd1372254c532812f134e05d4400885d0c1224c4287833d0a790c1e0b5817f0e8a1adc1b2830f07320e745cd8523096612dc4e089bd137204bc53289a702ea1fcc400885d0c1224c4287833d100a0c1c18f8911044e4f820bac85310761fdc29b8533269e05d4209848089670e641ce8b9b0a4605ac0bf87450d6e15c42af80730cee0d941cd865b0966273456f89d902f210dc3fb91db2392217420b8871135e2a444f244b382fe05ac32d8399073a2e6c16f87450d6e144c4e4812f068212cc37081b1111a143c3f693951265144e0b588a302fe05ac32d8b8f118905fe08e807302d60e641ce89c7120205fc5cd89d5103e27b44518ab113c105fe039811d120205fc18dc81f13d905fe2898073023a24040bf816b129a271c1b2851f0e9e1b0c4f084f30632212c42c8717136e2a0c18d47178c12251c19c850e8a2701cc08e89011562144a361c073023a2ac4480451380e6259c08e890102d61b0c4f689e10a261d3453745138e2e251c289812f0a4205fc4a683650e461fd49ca4717929a2a0c28789b705fa1c5c3fc8381035a235238bc52102fe0d9442c860314dd1b0e03989e10a42259c08e890102fe05ac4a689c706ca1d3c27983191096215c42c831b1006143c29ec2fd10090c6e289894686331d3c1878b710a6505fe1cd839d0d661ae466c89e0823b15c42af80730cee0c540b5830f004e008c2b6812902fe271c29e811d13da1d3c0d585371096215c40186c30e2e143c11e871b057a0c6497788d486330e5c1ce831b0632424c84b846121291c6e0bf80730e2e04240b5811d13da06ac187874f138e14f429b884b10ae200c36186b307360e7435c89e109de061c38d8337070d1c6e0bf807302d6271c29e811d13da06ac187874f0a6e21343cd8399073a2e6c09485710abe19dc0a780ed098e19e238bc07302fe04744f689c71f8a2352361c7ed0e9e147c4a6812906ca216428989470a1e0cec40282fd063e0c1c4b3822727c22472289c6090c0a26dc54889f0823b05ac1b2807302fe271c29e8129061e0e641ce86c30a261c5c3a6875113e2143c548947d128e26dc28480a913c204744ea8b9b12ce2354181896b034e03bc9f3411d861e1c6c08e46c387360e7435986b92b962782289c16b06ca01cc0bf89c70a7a25341cc839b073a1b0c4db8a831522537c4a389f1084a148c4f086050a262752361c16b00e605fc4e3853d129a) (ReplayFast.packedGroup 6 0x134411c87d8823f20a40394105a71a01ce0398105120205ec18c811f0ae2157c33b8027072e005446a80fd01de1edc5444105820a0c6c039c31900e605d40b5850503020c7c0ba816b0632141440f88f282d705d418c816b0cb6071a18fc16b0ae2157c33b811f0632196c27c91eb02d615c42af8677023e0c6432d8175004e0e5c00a839d0a2a46948f0846301fa3f0a0bac175063205ac32d8745020a05ec292811f0ae2157c33b807307320e6c1ce897d12322b7c24289d92bb6470c4468bc3082e475a0bac105063201cc1cd839d02ea13e4489817509e251f4a7c418187360e74242850d11c105d618c816b0cb605d40c081c78632047c2b8855f0cee071c0138397002a0e748f591a523c2145423180fd17ed0c1e1cd839d0a91071e1cc91c283030c640b5865b0e8a04140bd852500e60c3c1cd839d12fa246456f848513b21ad43708893111a21fc5e195e30c1224ec2878309119105d618c816b0cb61d14082817b0a4a047c2b8855f0cee0c3c1cc839b069e05d40c0891915be256c46483032bc621ec8eb91c3082e2f0a0c0c5710abe19dc18c816b0cb60d3c19b8181254204220c0c17506920dcc0b5936b0632196c3a2811f0ae2157c33b830f072e0e748f591a523c218f423181ad2c4a145446e4179a5fe2424154838e820b15c42af86770a5e05ac3a7810503020c6427f830f023e0c7c426887302f2071c1cc839d17361c6437086dd09960d3a0e3c30f02d6047c18c818109fe0c7c427887f020a1d3c34c417982d60c640c08073038e25240bc88b4838f0c3c0b5811f0632060427f831f109e21fc429874f02f6149403981c706ce19f40bc95e305fa143c183885d0d6a2672183c609115d071e1ce839b090a255c2b8855f0cee04140b5874f03020c64187811f09fe0c7c42688732bb61ad4370834f0a5e13420c0c10502d60c3c08f8319073a0e6c0398987090a2784279831f109e21fc34e852f07320d544b38b9b030104160b5874f0a5e05ec2928319023e01cc187839707320e6c1ce865b0cba195c4c3894d090a2784279831f109e214c41b830707ae04144b38367117227540e3846109ae462c20b885c838f0e741cd8073130e121418c811f0ae2157c33b816b23be302c26c851a820b0e741cd8987090a2784187838d07322e6c15489d5086e46f423f912d075604140e3418182f60c642b8855f0cee0c3c1cb8399073a275426383a703010d5618188d482f70c640b5817b0cb6147a0bdc17b152253e21a7c30f132a0984825417b869e0c6408f807302d60c3c1cd839d136e25bc4d7848509fe0c7c4d5884f109620dc43f883d06aa258c33d843708fe05ec96e43558e8a0c3c33e8698869f0e641cd839d06aa10941a743558632047c2b8855f0cee01cc0b5856707360e744db896f0cb612148f089ab086e17044d4939f0a250d3e18c811f00e605ac013801507360e741a7865b130e275446a8485103e278407e87ab12010d3e18c811f0ae2157c33b8027072e00541ce91a523c2118c22d87b723d6145407e43198a6a047c1ce839b00e625cc18c855f0ace0e641a791b7074e26e42e08b9b0ece55945ca9158869f047c0b589c70e8a0e741cd807312e612144de86b506320e641aa91bd09aa470428a88ed069e180c3048414869f0d3c1ce839b00e625cc24289bd0d6a14840b58745096e217442c88210ff21f5c498850f13a622fa1aac34f073a0e6c0398973090a26f429084b702d60c3c1cc8417074e21644dc887b17361a844a98303117d0c664e0831911da0c3c0b5811f138e0e741cd807312e612144de84f5063e14843a2884b0d6a12dc1a788590c121dac4984319873a0e6c0398973090a26f4290816b138e1d14187811f138213d418f884b0d6a12dc1a78859109a1e6c41e85710abe19dc0a292a30a360c621a7c36306d2264218cc39d073601cc4b98485137a0f5c27a88a502d60e341cb83990c0e105c304919123a224c432c86550a1e155c47d880724a1047e039816b061e0e5c1cd839d023e25cc4e384850e8a26f418c89c114ca269c1a788ed0a36101c04c834b28c50d3e1ce839b090a26f427a830f072e10bc4e180a50812179c6078109069e4f1a18cc11f138e0e641cd839d06aa2e6c2128953134e22fc0808319103e23b218cc39d073601cc4b98485137a1ad40b58745096e000c09581a7063210b420ac9310ebe270a1aac11f07320e6c1aa83659df2269a1aac42d13861334a3d431986d21f7208fc5710abe19dc240811f06320d541de8463004e00541cc80fd1f6d0d562408399063215c42af867706c90c6608f8481004e00541cc839d08c211dc1de80fd1f61047e534848102d613c428a83190cb6118423b89ed11aa25341878399073a06bc4b5889f109e1e4c41b811f08fe0c0c1aa4365873a0d9218cc481073215c42af8677073a0c641b2c3bd23910c66288851509020d942b8855f0cee05ac23183190a6610dc2cf43198a2a13c41cb83990736104c7178fb702c60594204917b0bce0c644f089d9085e27749e3834702110c6620a800309ae10dc26f894d13da1d3c95b831889bf000c1878399073a1d14aed8895111a214c42c867d15be10bc97e8109278e1dbc5cd895e8903120426f851109be12041b2816b072e0e641ce86790cb62784361853d23191b0e32d84f108ca10dc26c89d48cf3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23541a38181119a10b430185eb29ae21bc43681772ba1008e01180a7030223320b5c5e70c4d008e9c68307271a008c05388c8804701cc3ac814302120c3c011856d036249bc18f8337068a05ac0578bbf02f608ec33887070bce553495d83da82f700d499c416b861e050c3aa94c510ae200c0d8810924de0cdc0398759004615b411c816b277a1b041b386050ce21884aa6416b814e22d20a1c34f00e50426039834f014e050c08488ab052622ba084c143014e04243af88ab053e2332084c37302860a541bd8379014e0c3c2b8855f0ada159c1cc839d115622f4464821705f210ac40988b3074e04220a1c073014e0a742df88cc82132e6c46040a7814e157c2b385c5014e050c039816b0ec61d7ca9992ff02120c6c15140a780e605ac053943902120bec0bd817f0302257a0bfc0230ada079c11e8181130224fc0398a6513622b5c4e783a7287204241cc828f0452421a0bdc14302d606ec93d861f00e650e408482fb02d6299456b87630a4e0c3c556817f0e321accb14895512a205ec08188392a9505fe03994390212050c5328397073205fc49682970ee105fe0b580a700e650e408481ad05f610b4532861f09661d5414e8189015208bc0bf932b1046206c3ea880310ca363499e824f0c51062614e8a650c3e12cc492833910de17ac9c6894682d70c3c053807302d606241aa81af086250e408482fb12920c7e14e831e83130c3c0a1890d07320e740c44367a67e236a0b5c30f028624341cc839d02d606265cd84c882d701cc0b5810905f60624151435580e6256c17d834fa872042218dcb9902e90c1e1cc839b085a10c477c89ae8287005400e807d00e650e408481ad05f6029c18780230ada0e5c1cc823b02860c1c11082232a5a0c6c4f28981127e0ce4114828f24de421c1de9084863754b40399439021206b4187829d0636249449d8339086249ba18dc073287204241cd839d0c0a0c6c4be895b045e05d435986b90322222a18dc30f06350c7e19c926e86370a740d684312afe47ec937430780e6005400e85bf00f9050e00a801d00fa01cc05385bf271a157c2b685ff037601cc56b87630a4e008c11d8015003a01f42b88027072e15149968099017a4b0428480fd02861b3418380530346044c9f08f792c510c1e00e854a85470bec182890684ef15e42a341e780e6008c0f5817503324e2a0e3c639134105f63f387ae82f30e5c1cc8770823f1cc438440a7873a0e6c242811f05f605e44ab8521060a241c05381ad06c60db40398027003a29944a8817d015e06044af81c712b6149c56b81bb022625540d181032656049c9f941c7823e0bec0bc839d073612144ab8a6512a20c1448380a702fa06044af81ad04ed05f64838073124205f40c4c5bf12bd05f65328951035a01cc187817d12b62b5c4aa8103074e4cac40e8837063611f20bec2970eaa182421793231ee2212c42b87cf10063634127933c82f301cc34380a7023e0c140d682fb06c60e741cd8485073228f41548b9101fe06440cc899902f207ac0c481e70aea071c214817d0545071e0398a3d03220aa4011856d038d0a8e18789ab135e48dc47441e794ca269c03986870ec628f407f8b91073a0e6c24283991736148c1b18a651356258c4db92c111d24c7c095924483130aa40398687172228f408f81ad060a029c0bc899905460e641ce8b9b060e01cc3b1819903124b040f380c8860f03fc1ce839b090a148c0d68363060e04ac3d18837069e13f418f434f861e27544e384372c450c7e0d6836301fe04ac3bb879903320d240a88099298d0c1e0138015028a03f41ce839b090a0c54039830f07320c1c4de80ef074e3ecc7d886ad17e90a8e03982a9133207ac3438b9107320e745cd81ad0736121418a830f0aea0a8c49b89d9168a0c1a151c0730d0e2e44154899903d628f40c880ff073a0e6c24283991736148c0d6831f127627b40be88f7051e0a8a0bec0230ada05f218fc0730d0e2e442ba8a3d01fe06b41b1839d073612141879237063214dc2788a6915dd0c6603982a9133207ac51e819110ae200c011856d04720cb419b8351266e0a3c46d417980e60aa451e80ff0d0e2e441ce836306e60e6c2428315061e05e448a891d0e961ad418c8917246e13d446b835126020b541a3865328050c662af85670ebe17120bec35102f90a8e1b1812b054505f611c832c814f05f408f82fb035a0c1405389070302257c5418951073a0e6c242895700e610b418c895b15ae25541d3807315ae25541cc839d237a0c6e21b8952863305f408f82fb035a0c1405389070302257c541895104ef10b43aa854310ae200c3b5933f11b906062df807282fb047c17d81ad060a029c0398015147a0aa44cc81eb1ac22e62053c07302f61a1c5c8817b030205f403980a70b7e2412053c0a7164a01cc05485bf121d071e398936082fb05ec1ce839b090a0e6453284b302fa24b449b8933127e24c421683a7086e46f20bec74b00e605f41ce839b090a02a44d58963136228f41548297032226644d381dd09f210dc96e8841108a1f4c40182770706089c19b832c830301cc0118947015228f415489b7032226645f087310ef20cd20bdc921015229944a841758d0e0bd20b5d43900e5047e084834d0d1201ca082c1552b0d01ce03981050bf653e2082d4f9020a008c2b6811f0c22) (ReplayFast.packedGroup 6 0x1fec12882630f3e21cc7f3814f08ca04fa041c4fd02561ad43a581c9039a179c1fe80551a162adc12182551fce118c7f040278266249c46c81b5128a1d2c0a6835f00e624d409584fd0d6a054404185e7004e2adc607889710060e0408c88ac810700d40e481cd1f1d00d60a8814d0266029401a8083037f01cc1af4035814a236418d81b50266249c9c68939037e1e6c3fd9337267e0a6449e89030eb600d431941bf814a4e3449c88d9013206d40f341518266249c0d688ac8107251449a86b50a4204cc493874b013205340da8363039e07240df81cd05e217a42f685eb127a029446c835f025613f434d831502a2020c14c824504ae1e743cc879b12063f6c7f5887f107a1fec2df83f925ba0e044a08093072a1a5c34a892b0c0e50d2178c133124e1d2c04c81b500aa0bc218dc099029a06d409989270bce0c6c4a2874b014a23641af81a900e6015449a431b829a0c6c1ae88d8863704cc49385fb127a053437c8403013206d499f880126521e7c49c81e7a98224d40398923265e14044974129836a04cc493874b0d3624d4039892304f604a42818938829b06d40e481cd0546079c847831b047e053218dc1c9039a0c66b259020854707240e682a306020c3e78682431fbd0c0611f82551e4d0a8e0e481cd2849079e0da8133124e15842b782a3127a17fc14e86cf080643bc05281e711b106d6099892706720d1c49181b512890a8e15182f1814a2362151c1c9039a100c2fd947d128a24e428190ef203e08fc856414185de247a09fc4fd092504ce456943912820bc41ac8357128a23640d38133109a4a541c58938826750e44a082f106b225143a2814112461adc1ab88d9027e247c456830302660a8c0e487ef10e64e9c36f824b048a3fc2178c13f123e22b4a1c8941060604cc0e781c90ac215bc0e682d3278e401484c8301049617fc89e413f839e072c17882ef0e4e04fa183c7470bd61b7a099c3370282248c0e781c905aa0b4c180894506862364955813286030d6c5ba42a3854623649558941125e196c1ad89448547051432981cf03920a565ba82d885271d1c5ef4141839e07341a6891a80e7050403941e7928a24bc28081c7a71a24e20dac1cf039a0d4c974412983520cec1c187f90fda04a49c689450d6e4e9c0da8d4904a24e720dad38d128a14144974087802a02c41b781110d220bcc9fc920b010e031a0c4c6e70e221b920c0c5a704424b420bfc48327bd05e601d85810601050e198832d02131784a2940ff8986573a06bcd2901fe035c1e483bf1dd1041e00a86c50d92587207fc0d71db60f0c76e40d7878e0f3c1e6918a814f13ec282850118f101ce0e781cd0d960cd2013c5030dc5008e08a81191d6900760f68d66802b007400a802702f20e5c01190d7073a437410180730d261ab411190e51dc2071c7f84015802a029c0394027802a01cc01380a7853a0d3a013c30f0046437a00ac073003a16fc4e1839700e60074011839d014e451406b86ad229a16fc2a08e9708ba01cc0138015119a03f408489e515ae143499040a780e6007406b86ad0046009c1cb8015073a03fc0838541240606d405382232995029e011839707323b3423080a6821314bc084895f01ae008c187839907360e7408081af2b4e2344264410780e600742df89c281ff01cc00e85bf138601cc00e85bf01ae1a9c3568023061e0e5c1cc839b073a3a5c901810715ae12644f288cd01fe23447b64107873a0e6c08480270ae20af424282a112be008c18789cf264219fc08387e281af0074084802300e60c3c2b8802707360e745c380d7057a12148af85bf2641035e0398693061e035c0119128803b050c00e801500fa008c1cb83991d7e060476041778c1227da0a1c14300460e5c1e083c52285048e3ab8bea8213048c084855f02ed0426091801d002a01f40bf80c507320e5c01195e900e605d497f931b0c22077422292a50ec21a1c1ce8b9b06de157c943810903121d046b483c119390626195859b0c6505fe00a801d00fa2e620a1c023072e0e648a083cb229d048e03985bf02860e641ce8b9b119a048c1cc839b02fe27940c48ef91361062621581430eae008c18794c52aae0ce41a28319130105fe1cc839d1736273c0118027072e005453289c31362029c1d393211d82450428683cb08c60622091c9cf020606b4011830f07320e6c1ce806f02461e3c419817f13ca29944d883a72a9645443899321270e1214286850b10a905fe0118399073605fc9c7418981fa3e420c0c3bd1d8505eeb018eca8213008c1cb839922823afc803821311c9029e011839707320e748a8914507823b12011c109014e01cc2b8855f0ada159c1cc8023260205ec0c088ab11922b5c54888c1117a0e9c0c482151fed06262b68567014e157c2b880730302232456b88c102f62a4445e83a7002a008c00e807d117e0e5c1cc839d1dd63b6c21b845b118a1424777418182f606040c4814302120c3c1cb839b25b213c4b0c418982860cdc19c80a7116a0604360817b00e61d8433896088303029c46a814303620424187839907360d1c93792d9085613fc1b2417b8abe008c0bbc5670b89008e0a180a7004605dc0c0817b068e23240a18109061e0e641cd81b124de05fe77c8be682f7029c46a417780e62b5c01181430212029c2b8855f0ada159c53288bd1182)) (q (ReplayFast.packedGroup 6 0xa21b1c0150aed0d6e1ad823f1e590d6e7f282431e290d3e1a78f1c86ab095412b8f58869f095412b8f64865706b41be431f92b2253c217895c863722045ed41b5835606d200ec079003905ce27b8172860f08142bc42e38b1216820b5c57302d505de252817685731d5ca6242a3a8b61aaa0cdc61103350a4e072871c84f71afcadc4275898a0f62117c90b004d079e04494148007000c6d3409b8066026a0dac74923d9069e1b98a0a8313069c316416b8d160ae20a9c7492cd1054625f957e829f180cac8408384ee3f347f8820f1d05004e04180a50106004c097c5192a2205b2094cf23048e3c22093c8b1060e2582041c083271a004a041c1270106073c0e6801325d2009c114897b039e073400992e9004e08a446f8129068a50fc4b44129839a072484781cf00264ba42fd897f086243aa093c083048208fc0f34083839e073400992e9010604a409389688107004c94e81cd0392020c19f8fdf0026009c097828f0522095c4cd85fb215d04be0e68083067e420a094d29d0025020e0098083067250fc4714083804e020c47c8291039a420a041c1cf039a004c9748027278e020c4714127839e073400992e9004e020e14781292105004e0a7812f09e2049c04180130772009c0a8947d02a608a44b488df12fe0a3c0d486050bd654fa0a9c5610ade17fc0a781270106004c1dc81c9039a3f7c85782570bd625fc47c899b274e50849d74151829e04bc09380130772009c0a9816b045205420b5c8df0a0625ea0a9c8e30a06265a0a8c083004e07341479082829f020c0a7412f824e0ee401381c9039a05444b4828f0656009c1dc812702a225a4147812f0106004c87785150a2225ec4bb81b11a1505460418027039a08a4856815102d642ba0a8c1cd0392020c01382291fbe095c195412f824e020c1dc8027039a04bc47188df051e4eea097c12f024e020c00983b9004e07240e6815112d208a49d48fdf215a1fc43f687d3111a0a4c4cd93131312363412b8301080642ba0a8c12f024e020c00980270392073414793af10021fe43cf87cf0fda4ea40a8818904a24b7c1258153203e14241ff897b12e2404c23692d88313009c1478013275e1fe43e787fb0fda4ea40a8887310021e7c0da80830026072480f8249031106d6013828f03920734847808302d7100c1514151825e049c04180270ac215bc0e690ad1b1a25b40a890af262617fa0a8c127002607240e685eb25be25fc1fc8092825f049c04180130772009c0e481cd025e06d41dc80130106049c0978027039a05ac4b4822902a242b418d840304e904be01388e311e2237c14786b504524d94097822f0fe61fc447c87f70fa6136c6c683d50126239a0dac99312ee1d2c1478229243209ec1318fde82d704ac0418013004e07240e6874b051e06a46a48f771a15049e0e781cd065e1c94196813500e6004c09384f126520b8c28181b4824f073c0e6832d026a0c6c04c802702d60a3c009874b024e0cbc35980830392352418f832b8bce423a18fd39d035a229a171c8f109ea23d20dac4fd13ad05ae0e680830392072c18d81b502d609d604181c9039a09d47ef90af04ae423a13ac02703920734136908e836b073c0e6832d026a02641dc88e3002601cc4c984fd036a252c0c38127065e1c943598083004e0da40e584030a8a44ac8569071132e0b8c13a87490f410c6e151808380260ee40e781cd068e0d2c041898b11c5004e1dc81cf039a268c0098339068a26144c588fe8027073c0e68027063608a44c2832d026a00940e4801329c10c6e1dc89a3039e072c0e69051212242641708965038e27cc18488d2860f0bec17e88ce83cf009c0e481cb039a3fcc7ef826d1fa106260e781c902a6079c0c442f1a7e2265c0d788b683cf03b4a1e41c7839e072c4cc41b5839e072c0e6832f065a1cbcac2416ba0a23f44125907282a3009c0e581cd04520d04828414f814a0a8a0a6c5610ad217120a0c1cf039610442b985610ade15a44cc84a6827f04fc4eb88f509f626fa09fc13f11e213cc475413f89ee14044dd413393b6278a094c339068a237a041c9a3068225a201ac1c90ac2072c2b482250b89009eae081c90ac207340098035004e04fc04185fb02520f2491284428253009c04185fb006a07240e68f60810724f4041813f0936009c218848b1271020e09989270252236449e8083006a4cfc3ff8869039207340b58f8e827f009c0e3812911b2020c0a881b50266249c96c926f09ee10c42158935127a4c4c4954129804e0d740a64083804e00d409989270392073414e8f1b0bf624f2013c035036a04cc49381cf0396009c041829d127a4d24557939f125622b449c93b305f60502041c945036a04cc4938083127224bca1788ac81072514041893500e6248c35b8133004e1444493874b036a05441c187fb10e61fe401a8363039215842b781cd273e537c49e85ff125617ac1838ce90a4a180c7cc95531281020e4a2808309f224ba041c9450266249c3a581b502a20e0c3fd887310021fdc013814d1a16124c2f5893d273e24e496c808306a2248a041c945025e4b7422c892e804f25140a8814d036a04cc49388d906be01cc49a84fd004e24e40418767127a0a7425d40838266249c0da8935025613f401a81510ae600940e481cd265224bc22880831e364ebc0948d0b1002) (q (ReplayFast.packedGroup 6 0x167c218842d08662cc22cfcb49085610cc59944fd82561d1c1a584fd28264d3496e4287846204f49d5828680cf161c9da406380ce018c0d1443f8c7210fa2bdc0b1010e594a2bcc60f0f8248c4ada45778b4e0604318839906c61a2c239457589821d3c83d923f11750e3604881a2822f161c1c6946c80ff01fc2ba811b022e3daa2bace85023239da03fc07f1d1913567c68676809f013c26a44cb809e132a13ec04f04f915ce02789ac8ae3013c37644bb809e12ea283c04f0a0d15b602792328ad3013c2e54567809e57da2b0c04f293d157e0278aa68aaf013cb034549809e57b22a3c04f23fd150e02796288a7b013ca73453b809e541a29ac04f19f114b60278cd08a57013c3244529809e5122293c04f276d016e027805a89ff013c44744fb809e16ba0fcc04f03f10e06027838089f3013c92144f3809e493a263c04f24cd036602780d888e7013c3a041a3809e068a22ac1a9067615ec97a444d94b6127452b44418882113459c84a91669113625a8fee8883286450d849d143901a60278069076d029e67e8676809f110402780a70a4e14ac2969539077a0f242648e26888337bc71d804f077e11021d7c05f04424d72027c04f2912029a027c04f19ae029c6ce94ff04aa34fa027c04f014e3854a7f8d9d04ae34fa0b6c5650aba1712053c16d0936149c29584c9014d05b60b680a7875e029a0b6c44d075e05b4654444d878e0f3c220c3af1c3d10e6349925487d319041b141f38be618ca027c04f080607ca1c4c815104e11020d0d251100e032c069863b2a2e16049288ccf10160c0ca5e419d85c214fa053c0a71c4d065e2d385c482db0f1c0b6418f8bb21bfc2ff40a7814e32d40b6c3c31959029e1e383c51c75013e21c804f014e149c2958671098d030e3dd81e2809f14a4293804f02da1cac0c7927524e20e240d0819d0a4e14ac0c7819707d2030c25083091bb50fa6027816d0a4e14a42264389887219c405342c9801a123a061c04f02da372a027c4390a4e14ac027845f08aa030c1f48595291a3482061ce0b009f1ccc053872b09e2013c38584391aba030c7038473059e346a061c4391aba1654061948d1a35030e21c8d5d1bde3912027c4391aba06840c7858f009e0b2470384010746030a164c0a708721bfc6ae804f1be605b4278872b031e065c2398d1b07120b242938529157e13cc2808acb06722af2027c0a70bea10e437f8733032e117c22d804f0022007c2a182d101ba0cc411d93a11bd634fc1238d7e809f117c22d84f902da14ec27d83af009e345468984131a1d13ee22f845b014e17ec21c86ff02da14ec278872b0a4e063c0cb85291bd634241c48e0305922afc2178af489f3029c21c86ff1c8e0fec1f98d7f1bd6093466b44398e561ccc27880a708721c12053c16d014e151c72f40a78a4e14a405384fb09e613e457d44fb8a52149c0538af709fe2bca21cc16d0a4e14a429a84390a7a14ec27d8549014e14042fd8c748a93149c294842b15e513ee27984f909f62bec2fd8af88a7714ec27d85270a5214b456c8501187514f629a84390a4e14a4296853d09f614042168c3a8a7b14d421c816d085a14ee29385290a5a2b6c2798ad8887314ec71c8d551c7e11d421c453b88ba38fa29ac5e702da13c4399872b0a4e14a429685471cbe1c242fd83370a762b9c56a8ae9085e180c29a835924e114ee0b685471cbe17ec2f385290a9213dc0d5853d18ae1d4c294852b189a155c43688530a7612a453945578a5214b461486030ea6188a2a4c5e702da151c72f87330e5613c438485270bf6317429685271856180c19b835918060a740d4953e8a8f05b429385290a8e345c57345478a4e14a428184fd18a9150e22e845b1a5a4e8468445418b024c2c7b144399a5a11742388d1b087234220b6c4f1032e063c965816d0e56149c295873902c20b2c1678def0d6212846738d5304aa36c20b6c4f1032e05b229ec5290a5a3994614453583621432299c1ad283514be39b87290c2e184c28e86b08a4b34444fe833d13fd148e2f985f906c5148629481f50ce21d6435f87050e8217d42fe847c8a3f2d3c5aa8b5316a22a7c14e92fa8a3b19cc33583628a37510c4404515822a1c8221fc0d508c610fa289c58108e21b543b988488a231afc8124229845235dc9d445058a2204dc282450f8b0e17fa034c06929e1143614e886e8a1702542f182388a0b06cc96540f3817200a2003d2312c210006000800701e5139677d91af0796479226fd0791d320f2c83a406d8ad2169c2d2806d0051136e55989ff159a4b8c56844d980260db420b8365017e02f415782d306621ccc06c44d799da198a26ac5a70396162435492432bda17841b144cb8b52558a00ac015110d12ee00a8884896f00543374391802a0e42259c0150d8d129e00a851c894b00542724493802a211a022c0150089122e00a9302890b00549e14481802a4f0223fc01526e511f600a95be88b300549c24059802a0162221c015217110de00a8de0884b0054a5f4417802a496220ac0152789104600a8c5287b7005490543d9802a538a1ebc01524110eae00a9470873b0054a33439b802a4ad21ccc01528610e5e00a9304872b0054972438f802a28821c6c01510d50e0600a929086fb0054942437b802a49fa1bcc01524410d9e00a922286cb005490b4029802a) (ReplayFast.packedGroup 6 0x42940159319131a0f2c1de8ea12a72429a187d6010b5612dcb24427b802609ea172c24104b63fb215bc30f04820964783423d8c5a08f203bc62f283a1764369809100ed021e0dc80c680570b942098225010e0e7c15b802b06f9104e04384bb073f0314172c0870a1600ac15b901707721c5c17295f928a6107c2b190192a42104c80a42e5810e0adca8e941d0bb2003c00b8091046e01f41cc82e4872f58bc1eb42e5810e0adca8e85870a1600ac94982e52912404a172c6cf20323c34a8e839f077a0f24203901514aa1bf42d294ab20460b9480d42b7810e00ac12b839708c6507c76b84bb056e089225dd4530ab602243244463818a0e5e12b83b9010e142c0158717072e507cafc945322fa107c2b191812a4245e4209c4130e4608f21cbc25504ae021c0158f55283a17640078017012208dc03e8397073318bc03b439784ae00ac12a8f55010e507404685870a164a4c12a8f53072e3d44a4483bd1e9d0e5ea9c81f50f810df6743901907960f14809837d20290ade15b918107960f148ba917906fb012c0358198856f169c009941d0bb2161c00b8091046e0d8c15b86c506610ad601f805f033108f65808b1e8333514c0448563056a08d2043c02b072e3f7c122824320423c3420090132a6e0e5c0158fdf04863c3412290210802404c80c8087077a0a3480a408780560e5c7ef83af1fa209b41218f0d203208f403c80bd017e00fc1dc8245204210048098d390332004c1de83c9202a4074a9c85a509c25034abc93f9010e570c2be837d07b6147c1709002872f00ac11f8257060242bc20090a5215200ac11f830104ae42bc20090a5131a0e5c1de828d214d0e5e20090a50b0e35ec1de83c9214e42aca9c85a509c2570c34286af0d5a15cc1fd85ff2c92107a186cea107721c4c855423d805608f47ef82450486408478690190802404c1e583bd1d0e107480a427b87320cca11ec02b047e095c18090af131a100485283cb077a3a8420e90a680570664009825304820dd412d825900563fb478383b9047a09ec2008fe10b6e34c47f283cb077a0f247408fe31fd202fc05e803f00f254e468084e1281a1ab4abc93f90afa12147908403008a49c47f5427b847a0904129802b1a620964783825b1fda004c060827b0c621b0c295854905a90a362d4953884f7161c20085c11fc216947f183bd1fc908f612c824104a600ac783825b1fda3f942008fe107960ef4740841d1fc500ae0cc8375002600aca0e949d0bb2023411b83b9047a0a3418685bf04f50c3636085f708fa13ca146c23d077200ac2ec8237283a02440468199018201dc0608375002609ec3ad85350a4e168c1cb427b96160d2c9a28aa1051a1c6a11ec3b90056176411b949d0026556c11e827b0d821d642de847d03ea11ca13dd55b0b7a17fa11ec3b90056507ca0e95430bb208dc048949d0a1609640cc837504a6043418185870bfe4aec360827b271a130c52a95c30ac2133c2d386f70cea3c640db8ba509ee2aca086cb6b0522308203bc0130b6a161c318852706c500ae285825b03320dd4129844b1ab208f4afc94530112156c2f0802b09760ee4086955b15fe024c3b0947b163e11cc2a18b050d0a2c340bb8b228057112c044823528a617842b195f90332094c12d823d0a160dd438e83b90e460894747872b001a00ac023804b04023dbc81682df022a0c343f5878b0efe01dc02b8001079a40d4231904902fe410a395c25b04a640dc2258375056a02b40f8806b085240d481d841317f62e7c1818a52856b004c014820102720ad40a14723811208d4009803f00f2105c0a182af00511c762df825b04a635642258199077215b482484d91d1e1c4e08d954289770664129825b047a15b4086423d8416085c7eb83af1d1d04360cc837507720434aad95190eb608f20ccc71304a6090412d82591fba4044a0f8f0a821b0ee4440819900260ee4086868f0e4e556cb0985c6833306cc2d39310821b0dbc17a8199021a2e64557803f09751c6e54b828f15291c662c6961a8e2f1c4c108820b042e3f441d78e868e27401411f825704aa426489e941f1e8d1c46a21835e8e1710ac3829463036e30f2382c1a7158d1c068f2903904ae4432376d0011e8a449a373c36d06a60c9c3b6853a8dcb55f4af391108dc70d9c24c46e18dde14ea36fcff91e7a097c87546dd83ea0e02363c127133e22dc181894a8d8716d429146b9a872510c2e4469988621a621c4c11907111ade04883da8d67069c26d46ab9796291c3804297852e54fa34ecbfb05f62eca34dc17505ea168c2e0469988562ec234ad42d220919fe7fe908d0496448a33ec5832a2919ee04f83648cf3596c7b7825d1dfd19be16c81cf07b60d9432ec0e10345196e2ec95aa8cb33e2c7b482631e01195e04f80288cab1cec39686b0821f1a1408746498472188cb05463d89420a9a316c299051a2d82314c1f506bd07ce30581f28c47507411c889d0ac60fdc2e24621a07a2e2a1add37b01320d6c7fc82492111187e1a486178c2e31242188c448c2f10b42158c7c8c1310b456d46078bbe0fba1c4c2e1114108f62e3960b0a760db411e410786da041c239403381aa052401983890f0a03d209ec13d0bf304e401445ed969612f456145e98c1e58e22e5c7a90ee116be91e85a987f6024a15cc4310571168619c95448b3f)))) (q (q (ReplayFast.packedGroup 6 0x4f1c03694ff0112142ca2982350126178434f8b9902aa18cc0a1871d037a1d9c1628d6707660dd439c94a1056d0de61818a5a856f11ec1bc8ecf1db239ec15b92510906201c7698827087d0de62d58b8d20da460c7ce916f24a21df49c1437589a21d42172c01d0b7e03042da800700da087ca7f824104b60de4b278d8b06ea13649e38b9902aa18cc3d487130e4e1d6c0d982f505c90de612d801d000e087c97c85bf01824f1c03694ff198e02242859453046a024c2f0869f1732055431981430e3a06f43b3875b058a14f425d83ff06f23b2c77983750e0912ee12d84bb06ea1c147e084db029647a225dd15d1f2e45b48b4814b0db20f06570842b15f50de612d832d06ea0de47e084db022a0d2c53043798d3a0f2c6b58faf069604544ff432da2960f2c8ae425d87820972187c01306f60de200ec01d06590a1e5d38291169d007600e806d000e53fc14385630b4a514c26c830f09761c6a26cc00729fe090412d90bb1d4e12ee1e293ca861f1cac8534287850e007403683e92bf20c3a1f4c00729fe1c6c9e583cb0e2d0c3e00394ff1aca055414381d90b820ee400e945302861784162856d0ea2550c26c811b07d10ade15b8ed107923b5215bc3cd079645fa143c3b9003a001ca7f8155050e1cc4afc8333014a0c3a143c00703b21704a50825b048201b400394ff050e42d475383cb217d0a1e00394ff1aca05545cc825b0772007403694530e3a178429e856d06f2077c2729543097e2aa41a2834b183d0076003821f29fe076400993fb0b9e54b439b87290e62030430c861507361474358801d2992031212ed17904ba3d420c8d17504ba3d3a00ec0af050e0adc15881910ca2007424183b280db01b4196d55f000d0c360fa960080db001ca7f806d1aca16d4318862f0b7e1004009809f0d86100c05285af0a561524a3e82d7061a0cb41db80d6861b0064aee41d79d7a0f2c899406d800e53fc6b281d9043e2e6434d8155077212ec1fd941f00da10042f38013080602940eb80d72a86169431695c30e9e0e5c1d98413021e17542fa843509da1d44186826d09fa0a74a9744fd96d22a845b284fd16d91d4689b8ebd079e44e23a7c52f083d075e0ec81d70b6e1abc35387478ae617fc0fa841283af570c963948080db001ca7f806d043e12eca0f81550b6a09ec2df83b9048210040eb8013013e1b0c05285fb02d61d141ba82e48e8b3a7c84e83cb21350cb621287bd099d067e0d980c9033e1ea2036c007043e12eca0f83b929fe075c5cc8155065a005c00c80ad00da032438981b3061d0cb600394ff02aa087c25d941f0772001c04f80a506591d060c884170ad11cee567833f17a91ce614794dd16ae0bec51a4733851e2aaa382c69d1ad60d2c5bc87048d3b307452f842b0d391c76044871c8e5709148bc4717a9421c5a086c10d2a850b965618d6b05ca0d2c559432d884a0c3c157832c83b7004c0578289024a0e6c0ed800f00864e2c67786408e3b514c2f0842528d608d238dced7048a3a8238bd0a5048a45d2389c3330d92094a316ce9520c6046c83745d39dae097473941438112050c11a432d865a0c3e187829d29710a1e14385d30849104e20985fe8ba704e415b4527823604547e344d99cf6046476a43e9822a3e7a176c1dd03f614ac176857306c50c6634881110abe0e72086c6ab053a0432187c30f05220c62187c30f159d0c665ac833f15410436086829106310de633883618eb21c1a18cc303169d0c3e1a5833f18464af45ea42e5860627ec19f8a38856f08cc129c01303b20fa202fc09f082100ae0ff848106f2068a003c02b04a6001c15b805f05ca022405792f92b3a0a2409286190e2e1712129c2b7000e00fc1b040078056001c15b8013015e0554ace82890e620494af2839a800f017c01582b704a60c3c12d8e8720320f2c1e29013000e4052187ce8f20760f2c816929707c1017e15b802b09760adc015831900be4c6c05f827c80bf0c6415b802b061e540402f93390b361364ae44319856e00ac2c385a7063218c428f43198b4e161c15b840104a600ac1b8830f022e17042b68e8885cb094c17283188a3f004c057851f0029122e2458347068a2bb228fc61126360554293859a897702bc25d448b98120d2c564430f8026049406085d3061d09f63089501007e122c1b8801304fa0de40c042b784a60adca8e802b06e2004c062851f0c2219a497c451f84a654742c3802b015e0adc2ec80130a3d0b6e2a4852b05b50c062c385d90c59094e0158253047e095c12a83011eaa42bc04480af0e264be4144950b024a58e411287178e62004c01f80bf00f2105c02c83308e27095c129830104aa3d54015871322ea52248c08ed707ea0f14918961122f11c4e3898221230210741de91788e273b5c1e59180800f0fd400345358226068a180c02b060214d438992f90c62161c2cd86110bb20dc400985a70aee0d8c0aa85268e2700ac29a92f9005614d4180825304aa3d4c3088371002619a473983cb078a3d3c7a883f3000d19a62c385d9044215dca22823a8c5b118c2ff44bb802612ea2d5c4d1102d16a602f95c88a6b00ac05783010bb2004c2c3851f8bfe118c0fa828888c70dc413f85a708c512ee3ef82890bfa03041cd86692c91118e2e0841388fa0e021cfd48904490df637985488603094c11f83010802) (ReplayFast.packedGroup 6 0xd9cac0868507020d7c51e822504e2095c99c428f80aa001c166821f113251cc32a86b1057e0b2c421872906be173caa1876d097e05543d48c15066a062c218842b27a61dcc5fc42558146027c02a85f706ce06dc2e0858b0b1a10d20dbc5a52c1905de1b68473098e177a06bc5d509e6124c348820104664c6a02ac2550b7e030439e85bf09a209540528b9702ee02642df80c10b7616d400381b70bce18c42fd840307f61c449a0836d00aa148c2ea85490a5613cc3ca868b01ae01e405f80bd082e141c16c4055800e0cdc013828f132e268c4c988e30e92015223cc0a30baa18b206bc0a50bf61c441b686310b5e10042da815501ae526c51785230a5609ba075c52701d5095ea5793df00d608cc24a802908920d8a0dbc5bf018218cc3938255013e028c0bb8479044201e405f80bd0b9e12f412b9489036d095e365950f039a1d420dbc5bf02ee095404f847900f202fc05e80c10442173c25e8007014a18cc3ad872d0e4e1d0ca118b9701461c0415381cd0a160c942088365080a068c07184f109de197412b81b722c912f6a9c84e10af64f4c3a884bd218d11e60038255014a16fc06086330eb61c443938177173210d41fa809308f2125c250870127b2095c8e683c51df511e62da8a2f04e20eca21ace8904ae106627284191dca0f247794419879a0f3c8d14271844a5694a57426f814a507c36185fb0e22064e362833482ef09542df80c10326263ca5087ab000e16fc0608255032618cc39394ff1732087c2e782bf28460554052875b0e220cd428580930b6a072402482cb013e0bbc3a181770766125421a83a5059a1014278826f097a09c475f83c91d8509c61e683cf228509be26f826f228e456c1e58ec684df2e5c3d0873904de09c41bc84fd0a6e213c425883110361a8c23c880908322fc223ccb8d0d3a0f2c23c46a38f1e3bc20bbc09901ae1a8ca8783ff26824e4c00383370e720de40bb870b1829064e0c987ab080651f20c9d4ff1aca100431881c90b6a035c1fd809307661b0c2ab81928f5716fc268425584aa03123d1c3cd05091e8639c8b4f14520c0c5b5425584aa53fc2df80c10442173c3cecf1b0f37142c3cbd48908111b2e34784bc84ab16fc06082210b9e01e4a7f8007155e0954a3e81bb24960ff402692bf0485095655794e50bce16fc06082210b9e53fc2dd800704aa54e427085ad01264cec28581b317b612f439c83790286122427986ef0e2213f436587490f2d0956a7294ff000e522412181cd0e56176427984930942133c3cc87d104aa197681483bd2065090e121865d077a0d6a026d41d009a527405581a2897b1ce41bc84bd097e297a3ccd58f20711e5e5cb8739036e13f41bc850329ed1e3e29b842b109e294c5fd8b9f0f2622ea0dbc007066e1ce427e83790a6e21344399413036e305a3b3c76709a105de51d8a57145205dc52947858ae617fa2fbc027052217da3bfd5432ada10fc0778ace8efb507c38184da8eef10ac8978773851e2dca3b7c4bf0edb557414e829116cd121604e848482a728245278a331516054c549472b8bc21caa3a9d09f048a4592326c09f06cd17de013828f1335090e121823f04aa3caa299c007066e17dc6318bb90a66301226dc0bd017e01ec03c9481014a027c1af802906da105c06c82af09b6164c32647518ea2428c11f90108ea3095cab3474f8b1e4a4a399c1390346038419a462d813e0294014835f027218b20c8c0170321197632e823f04aa3ca2395c327046d1c761f387c08d9b1d942a145058a0a1b320a7c5eb029d18f6267863c8e371c6c3998ace8e370a741488aa08de328ac12b956a88f71bc423d45f7853a0a445b141f98eb617dc37781f88bef1844135802706e217c43ad85f70dde0c3c23947178eca49dca3085428e271d642a147058c2209ac01383710ec211f423946fb90f22c9a35bc2fb16311a3e24d8c1089f713ec0ff465dab2e3f82121cf1104863f8a326c33505b2163c2ea462d855e0cd22eac5d50bbf1b141b145d3869a001a2d5c7950d1a0d8a29ec4d1151a4832293c2cf2a791136226818317fe12a460144fd9ad63092226c44d096a128c6064379974a0de460e44dd8942133c90644dba6ee0cd426cc6c906c5132e2938e7d02323bea25dc4dd1c3911ee37d8472864b0c940ad835e887f301453b82fb17710ede26583b687d30d4c1bac59b01890d5619a835328d90c3e347868b06c50b967bd8f66856f177c239425d815e0dc406c82b704ba0b64338835e856f1adc32e428586aa560a12ec26b004e0c84119825b8a3a0b6212cc46129a9076e3698284838717641b140b38b9e1cc439b807900f602bc135802706e202cc05f836500b214a43284191803e044a0a1c1c31e2e090c7f4406da01608fc84e404d864a02449cc401d8dde1be42394007800e0074036804d0b1a4a2c943800f0c923cc2026c06d000e007477a83710b1a53fc9459287001a3cc40a18611009a4fec95f81db032209742e941db800e00742c6928700da0dc479881430c220134945800d27f64afca7f8ef504b609647ac94fb1ce90136945804d0b1a004c97392f70b4e013c3b086870a860c3c16b81070bc2129432686cc82870074003858d250e17142d381da80db007400389d1259e031200ec00729fe031403682e507d20b9400e8007043e4be42df80c10b6a)) (q (ReplayFast.packedGroup 6 0x13a4003836b0166111c1c580ad24fa0b2c0a98225000e0b041658161008e514c31e925301b5054e05e80d906c9036e06d805482871da40b840ad802a50e40a180ad000e0dac059844724fa0d3411b82ac8287510c00a41178b021614913904e821b0cd436284d8815b005493e8015071606e4a20943906d6001c05694ff00f202f422380b328a618f42748485002a50e40dc9441015a111ca2994ff000e0dac05982e5022e0e2c3a895330e8650fc04c810d0232134486340ad815a0894b1980152a661c9c0dc836b02aa028c04f841100a9045e2e98014821b054c08b8291146228dc51381ab0a0617ac9b640ad815a00541c5943909a102b600a80492c6654cc39381b928720dac0aa8b9901924fe42af80ad0219045e0a9829113f104361c592bf2a1e55ea02ac5a70a8d005602a810d0b0e045c1108015061a173a00ac055021a005408b823f0b6e050c35786a70b0e17dca728746828753fc11f85870bee001ca7281df098a050c3cc85d9031e091423e84e7082508fe00394e50165045e00a80c48167161cae194810df21bbc2b04015821a161c02a85f7000e045c1b880af10fa17fc37c86ff0dde14ec00a823f044202ca11fc10d000e161c02a811710fa17fc37c83710dde14ec2fb828508fa1d1a08bc10d0b0e01542fb8007283e550c147811700de02fc26d877d0df21bbc2a2823f050e1a9c2db941f09b61bbc37f80bd017e100403c80990b0e029404f85f506ca129c1e7832d082608ac3284287800e1bfc37c85870bee1ac42fa847c847f1db400383370182549c2e085610aea16941b7828708660914aa34117851e043402a85f7050a08fc11281dd022e07ec2b683d7072e02c41fd80a3013e108c0b594ae847f0a14147810d00aa1004a0f840319d23a24262823f1d4a42cc1e590bc850b01540868285000d095e112806b077652bc12b8028851f015408685870bee53fc14785b7055e1a9c3578d650e8d0abe086828f0b6e161c02a8007061a0afca7f82cd283e17dc32a8413014a17d40aa835506bd0a3e02a810d000e53fc142c5870b82520437c86ef1aca1582078c11501e10976179816585520d7a086c0550bee059408682850b7a0974110828f015e173ca6387370e520e6c26495c4851f53fc3ce4285821a059402a80c1088e0974a7f82211e36173cada94c709b90976062810d80aa17dc00380a5013e0434a7f8221017e0d9414282bb0b6e0a3c12e952c851f0434a7f822100aa17dc14282bb013e0d940b284e1017a02fc0528007051e0f3c15783a506da57c21e7c6292bf249921d2c5f7000e0abc2198cc7048a40f2147c37f098a431c38093d304890a1604f8365017a02fc1b78443281e0f6c0d1410d813e0294051816500aa17dc003810d074a0a141b8828f0b7a0abc1128629073609fc0f6937700510a3e94784ce850b0e9408680a500aa17dc0039543050a08940ee81fb055e57e43788751022a0b94160828e87631bc43a8811505c90e96086816500aa17dc00382bf050a0e9494784c8874b0294147cd6502aa0abc39895fb0c510a160868165099906de13f8224821b028c08681b70b7a489421a41b7821a001c166821f036e173c13ac737076106de02a9543000e043416585f703be131460a82450a5e06dc21942458eda10c43bb41b7821a16f42db809f014a059402a85f707660a3c20f83e508f90436086809f00aa06dc02a80c10b9e07bc2e0858b086906de22382390de20a9c1e7903c821b03040b280550b1a087c2e7809f014617dc22385c10472168c22c810d09561d4a0b2c0550bee001c12281b3014a06dc13a94ff04420e9420a94890cea1a4c2de86850d5a0a141a7858102ca0dc405785cf0736068c3988635090e1944160867908ee135a0b2cf1b000e142c206835102ca08d411b843b05b109d6a158244836f0914052934900aa17dc0db94ff04420e94a9c920d0b7a1a144178491098a173c1cd87292bbd06de12280a5269206cc5d48cef250609d40db80692b01091602a85f7000e091425784c7097a53fc78d85bd074616dca728409055e025496b923b075a0d92263c4af048a015425e94ff0442483455781df2b0254e49fd84c58ede550a25ec245018912be12280c5074b030402a94ff044219d42e7810d28bd09d602a8ba9036e17042c6858b241a1e8c736424580aa17dc00383370132028c04f8367048a01bca7f822100f202fc05e83650cea0aec2de8685244a0cb441582750932126c5cb83a52a72290c9e995430e361db43a884af0efe55b421f8ba70a0204049ab432d8966014c29442bb80aa030422385cf28a604343a842558d221042122c255048a028c2de92250d5a131404f80550bee001c6b28155055e1cc4314832d044a1de437883350ea2558417281152a860e6c0f682bb00510cb6398809f043e0afc0fa83352bf24fec1cd8b8927ad0abe2de86a70b6e0e042b6835f04e31b1436484a6848b095424d80550bee028c04f8367000e091413881bb271a4a3c064815506be550c38d80ad01620eac15792bf088e514c19a872f0932104406f853301de0b92138c4d104a9091606080550b1a087c33a85c10b9e04342b1945329421d14122832d1d95095e41a925284ab027c02a85f701460d9c0db82550d0a560414785bd000e35940aa82570c521ca411286b12c221de495783d884af) (q (ReplayFast.packedGroup 6 0x9847fd415380ee03120a0c27d056901de0a0807704424be4a0f802b0402054c122c0071aea091c69941538c5e18c405f8013013e1b0c0a982da8487001c7f8824721010806200800721d6439c1009539047f0ef48744201851a4a920a0c22125f201dc01580070e46423a03bc02b00aa01dc0354129800e1b7a03bc22125f201da035c00700d604a412f824d1fb104a6003812881af527406b406b800e509202ac00708963fcc79a826321e100ae2df802b00d607240a0805526360afc0aa80a504de508c04783350e2107e6a4d87708143001cad9406b828200ac02a931b2c6608940ee81fb02aa01ac318862f04de14ac361406b805602940a08155044a58cc2da85bb00aa001ca1180a100d6023c388833505620e541b185e507ea1dc2050c141044a16d402a931b04022e640ee81fb2c6616ec0159423014218f44c787370c1610da050c5b50b761a4492981f901420aa438840a18366028418c41f98eb613fc91e83b72c790506a7f802b017a07e4318958b03f218c401584012886015498d83af0b6a16ec03c8007014a17ec2d787112a7211e411786c70cea05042679214847b484487c422fa1ae436c1de90d883f3510c02a931b075e00ac05e80bf00f601e40a181f928fa263c0b38737079e027c1b295fd0d8d07e60a19423288618f433a86c7011e18b20a1c007179900ae06294ff0055049e89090d1197e068206bc0071aea509c665402b80f6035c02a931b000e16ec2da8631075e53945579443175a00ac093947b298e51f438185f325821c4426681430cea1b1a015d4430b6a2abca72862f0c6216ec9528093267613842d685d703661b1c0158362824f001c5d6835b0c5e18c42dd953903f217cc11784cf0ace1b0c093837908562622117c1f30942125c24989e7024e130c45b41f98cea1a3c26781f3800e55da06bc0d7018903ae0038e6e81af0154a7f8f8e80ab03ac02a941f25f2088420081ed03de166ca4e81cd000e16ec06b93df0ee1066e2968cbe831f0bcc0c787270e6e487a075c0550bb252740e68203000e16ec2da86310c5e0d8c06285490aae0884a7f85cf0e5656d43ca94c70942133ca448ffb22424454770825921f1015602a92f9015e066c97b85bb03e608840f3808903da07bc0e6925f02aa54945cc87270eb61c44119832106c6028c07541f3818a015411092f880ab510c02a41698afe3c1202ac05502d2142c3cb8055018a05a6165850b039a331cafc808928a6011c4c781f309a205a40d5c0bf02a505a60498257035501562858055291205a42dd8409039a331ca299497017e1d042b58321014e0b6202ac169044a07e406295f900a907e628580932c2206ac06295f90c6506aea3d80070e4e2e6424b84a10e023ad41e2910282d305a4047c75b011d05a6a7f80c5057e087ca7f81d10a16024c3958227066e001c04c95f9292e0c94133898f06a21f343e387cb172e18cc5cc88530f9e1ffc3a182ef070613445cb81ab02d213c42768a052566008c25f8f868357296c1bc92b282d314e429b8169097e3634529418f861e0bca092c53b25e100ae0158794818314249b7409d8812103c2848e1c80ab1d9c319402b8b7616d4397847f02ee0d7a00ac0550449001e0038015018200ac2c3809d2872556c1b8887d0bfe1be4377853b0b8902762c3863f1f961be4444836b00c500ae0d58015031e07e405780c1024a0a242d392d128720dc401594ff1e3610740039445282a150c2b68763013a48320fcc1ab018200544e541ab818200542e440c18056005400380c106e202bcae092f90c2206ac2c3887d262e0314063857703f206cc1af41ab8182377406092f90b4e1d7c01580150b8e163429e418f80560312060c02b0182031400a841d2912161cb0d94450c92090a060c0c10ec216e40158015018a18ccb0d9445113a3c6a060c0c1005600540628aaf0c6653fc1d7872705ea146ca2f406380c618fa0a1c36326ee0eaa04ed407013a0a6414d883e813b1bec04e829d1685027650a84a9164501b62c3878480c71b84953402b8056005435c402b80da02bc1b88015045e001c0c78143036602740ad80a100560a2497c81248057169c031802a831f02bc2c3887d0f620a2499c92e703ce1c14180414380da00540038143002a02bc0928289000e4ce40f39289014635840c74125824a58e20c7c5c906e20a242b685a71f5610d20b8d25f17321c9c3ad825c82874be42d3931b2512028c6b0925f1bba2e64393875b25ce0d7c2c4832105b20bcc24781fe81b716cc083838106bd02b6a29855b0c9101b600a955b013e02940518719045e001c05686310c5e507c20185fb0be616bca3e835f047a2c140368391020d02b606d80152ab6027c05280a3000e02b42dc87610c4618cc31487a501f9036e00a955b014a08bc00380db0ec207cc1c881430c5e17ec083835e82870054aad80db0ec2027c2dc86490b66283c0528719000e18cc3a883b105ca1cfc31480bf2b92046402d90c706460fc416c40db802a556c04f80a30e3202b4318941f080616bca3e823d160a01b62c380152ab608bc97892e70856168c22c851b00d902b606080152ab6029438c8007131e18cc3ad835f2c16514c3a8863d2b4a220200ac01503725104a1c80c101b6050c056836b000e111c059800705960d3490940db813e0054a1c81b92882) (ReplayFast.packedGroup 6 0x9ee35b8a2284ef0554199425985620cba121ca0709722b9a11fc367092908f603d836506ce14a424c4205a57e54e49bc41b58b5611ca0c7c343036905060838ff11d0a08347e7413d9e063a0a083c277060e084c1088e9281f7364c1028d3681b7036c13e823c81f30bd42218aae812703e407d802880d7120409e404d80824d9c07e402b80561c6404985fb00d6024c003810708021dc4049806b009a041c0c7941f028235940aa93c70b4a1ea413d81b300ed063e318858725f2169c28f4141809a001c0838ead00d6024c200818f21cd041e049862f0c62161c035804d278e004c015814126360ebc11f85f3014a01dc08392f10b46572402e82f71102090a11fc06b01261004026800721ce43ac11f8093051a01aa0a0c06b017e0134049941f02824be2035c0c50126013403585d901ae004c01585870c6218bc33492f90da6041c12c403388be00ca142cb2d05fe2eaa137c74925b50406080832a83f3287459382fb162507ce59082fb162104de194835f026e4aa20bbc05b0a690496282835e80d3110c5d4404d8126001c2c386310c5e013403480c5080202942fd85f30b5e04940fc810680d30134049862f0c62161c015806904de02942f981250036041e23e8106824b54cc1af40dba20243d41df910c80d3024c3189533012617cca728aaf2a2201342d9862f0c62161c0159445003611f4291817701b64e640d99349273e0d6c03494890ace0a1426481f2809b510c02680a504de013404981250802024c31786310056001c4d98770824b0d7c0498631005600fc05f836d00fa4bc402d83290a750136049804d0c6254ca026c26f155e0314015804d26360ebc092872f05ea0c6a092c093005618c4a72812483e70f240f94285800e3cdc7fa8249210909f61e483c321e50136557827d012606cc3b5804c84fb024c2c385d9039a00ac06294e50c5e0d7c2bb92f904b109be2fd809284bb004c25b8706849f00bc9304235850a3a9a09ec13d06bd05c6792824f1e8d02862ac85650ced024e015800704ba4a240b885b91bba024c13782350c1e57e4a7992791ffe18840068153244a0f2c050426f812605c46ee802b04ba4a2400382352bf23fdc31083c5077a3a0ca448236815b00b428a409384ba001c056827d04de024c1fa823524763ae41e590fc850b091c76b423587ee05c2049c1711bba09f40498235257e0034a9c826f015a16e4015825d2512001c75c83cb244a08da11ad2bf002e1d8444e823484fb02b4137827d000e44141e28eb884fb001ca449105077a43f2137c0ad000e4442056c1711bba0974015826f04fa1d8491e80ac84fb05c46ee828504ba022c13e428584de05c46ee825d0056024c14280ada57e005c0069539049616e400380ad1d3a48941e59084850b05c495f80171bba097413ec02b251202b4310426f849609bc0b887610056097494480070c663774afc86951d3a0f14310426f82e21d84015825d2512001ca4486331bba57e434a8621077a08da0b8c02b04ba4a240b8826f000e18840a983c507961a54979823684df05c4015825d25121884a448237000e0ef452e8694846f001c43041718056582c12e9289000e514ca1d92f925ce162c2d487712a4a48740b88007046e09bc1e590e71fea098487e426f800e3a0c75c82611d5908de0038ff921d609848884235839a16cc11a83b30d0a041a03bc23700ee2ae41a08ad284cf39c474282631d95097601580c529fe3e3c12e85b91bba5114324425d84ba0314a7f8f8f0056582c12c875f09ba5114525425d818a53fc7c7818125f21e6a12cc0c52c165562128d0d51fe2098487141bd800e332c6dc82631a65066e1b6832109f20b620ccc19904ca09348514199a27a094484c416b9e66438c13290d482a7001c551412d899e43b2088c1110d220bda047c0071aea36e41258d32805716fc015407786720d1c562402b84ba023c201947d07f6024c2f985fb013e02940a9815500ee012401593c70392066400386c3073205ac11b819b04b102a62928a0c811f054c0aa807704ba001c001802b278e0664a11821f25f2023c052812d07ea0ffc049947d09da06f4198869f05422e5c05441bd800e525c0cd95b12221066e55f82370856099a096c25d014a00ac0cc8077278e054c0aa9423011e087c97c85b51aca001c2e581bb04de0ccc19881bd2bf20b1409640a98152066a137c5b502a63594003802b03324f1c12e808f0b9606ec05285ed0ee9099e1e08347158d097603b82230189066e12c83c1068e2e12096c19b091502a61a2834b183229845b68bab184a2ff40958369015204b212cc6b321b508de1a2834b067e2f6211ac237046a158cb3142579aea093c6dc41998056001c0a98ead018a05540cc90e708020ffc1fa9423011e0294a3e90ef09da435450281151ada3e020ccc1530056001c756818f879643aa0a9d4ff00ef054c03b802b002608942dd85b503321004318862f0a3e2e6412b82ed0be6063a12bc007295e1dc20f8d0eb04b23ab20ccc0770b6a16ec11281530056001c847825703e207ac0cc850b0096024cb08877084af001c12b908f04ba0fd4049961104ce3a0c7fb83c51ff1099e00382611d7244441e2910484bb055400387712c2252bc04993f70c824b5a12bd0eb1d5a095c12cc3cb21cd095e1fa80932c220f148744201a23e))))) (q (q (q (ReplayFast.packedGroup 6 0x161c0b8838f0416018c0ff82a2807f056c0778209007e0e3c105816b0336036c77a928b25120b1c00780110262074c2e481990cd619c435286530026147411d94e90b4a102c228958d05360c8c07b818281b7066c0ad80da83ff162435286a90ce21e120cdc15b002605ac2c4816482d7056c077800705ba4a240cd816a83a73d2489982652295066e0ad80ef05ba16340b8c01302cb17241c880870a1d056e003815b1dea3aac1e690d682b703bc104838f0416001c0ff817103ce0224121869302823aac7bf8ff10ef200b40e9804f03360b648729497241e0aec86e8d630e261c5c175815b02c9090e24694c9069a289437385890b8505c60b881428303060412195f283ff05c4a2e41998bba178427c4171871e082c03181ff059a0a8a098c19902e23d32077c5c907d603bc06d83eb0d26001c16782c10262435c19990e51fe20c64865413185fe0fac01f838f0b160ffc0cb813085ff0faca2e80ef85fe03bc00985870bea021a17fc38f04160b3c151c2750525082625f803e83ff08240ff42438eca0592104c24301dd04c609885310412403a121c58710861a0c2e2403f807e172211ac0d92bb907fe198838e83e73ae410a8ffe80ff217c07e8019055e07fa01fc03f00fe2a3c54585eb071e07cc20c8ef50b16065c74d41f3807e03be1c8850e80ff00fc1c7820b072253b428781f30bd608d4265830502360bfc03f824301dd08d601f94ed0722143c11a838e84870b44151423583e617ac1d741f389723172077c685113209d4358839d0eca306c5d285eb24a60aa426582c117a60d0476b407f85fe046c182807f089a132c955885f01de0b441678e8f1d3608d43bc804e81df226413a844d0eca150c192407f864617ac63084a318e500fe4218685007e29fc24f8a74807f210c34386850d061cbc3388007064617142c3858d199256a41ae835306b213c45cb824303e611343aa9569007e200407680ef0f3e51a403f8b5d17c50c965db84a3178100fe01f832508aa2f8a01fc4a3007e11545f443af80ea3b2a1d2c6670a9a19821cecc1f0d9a2f221ccc0072ba50e3e1c784bf096228621c7ca1d09722ce21bcc7ff065721a4195433186624a9a1a1ceb5042a3fea07bc00724da1fec439834701ee14c4a2a42099d92082483443318b4e0502151c2a30b121aa435296390b8a11cc2d383791d350cae00385eb0c4d054630281508637162c9da42938722161c2ff85c50b460072128c0af2b6908c60038a23143e287450b8a150bd606c4301953e82af17aca7640db800e0942030c32f066208c42fc405d881e1024271860680b715ac18d404d809a0cac6048343179d0136195834906762f9201fcaf10946281a00dc007007e006cae480611b4a367c1de948903c900fe01f801b017e572402d8157009900fea448307003602fcae4805b00ba00ac01f8d6101b605b494486ad02ea0a4a06dc01b2b92001c06d415f802605845ba4063891a161c03186f90bfd056e0af815b0345039611580e181c203921c1d4b90e750de62c785730dd217fa191c38320110ade2ed82b6850b4b4c535842b151509ee1ec84328303150c27d408788fa210a03ec7590e1101060fa85708037006c020404384f60a12020c007291251141838087064600ac020804300fa018435783910d4e3f4c0c0430199f6364417cc47703410606a72840f081210cc23984e307dd010618380870d4e00ac1c886af0d5a511419194e5008206047c78055055a1b9411c8379077a186c93c8f39220a098c7fb4041955e5114015838f060205d40fa800d008244740d98164855f1a1c1574037807a00da043d489010d07ce17c81f282f3415482c8f7302f241821c8c5630ab61712043c087005658e42e4867304e9021e1c8801b86d60c8c00d936707722abc93e81b9010e0d342b480431f1d0e460159445155e0e44aad838f0302173a1c8c391072f152c06dc06101b50e46191802b155e51141c781810b9e036ca9c80b127a63e3a1c7c5c902ea28f41d781f7267248b42e242f9889a1104522830505f21274520416585ba059416c438387062a045454383894620b21bcc4730b9e27aa1b4cf8508ea444a043c3ab010d0d9e398865107b10d5620484bb081d0306060840e869f285c58782fb163d0cfe2818a02867b284c19e8a2283e707cc1438ba105fe060a19acadd0c122be2199d32521c90cae55d8aed067a2b22192cae715c612a45014323860e00ac2c393b52912006ca2296390b8a53942198683290215c429084ea863715742ff43198c761502186c3d9084d0a261cd8288806f00dc784430780561722180cd6123e50bde85e82491ebd097e0038ffb1e82097c87642f5869e1bb2177c0070cfd0bb60038694815b119405642e5800e16820bcc47702f10b6e3aa9458858b001c8474269800e4bea12cd5c1071d083600382688417082c10642078d8a096207dc20701f50aee232872081ef0d1c07b40ff8eaa03fa15ac7bf0cbd0abeafe839c8403001c10090ec855b3fd487e82631e6d0a7600386588537115c2368f9285270b6414982dc84273b0c109900a85332cf4590830914310a46afe8458851f2f1c1bc428d85f62eda072c0e50345082e0fd820f04163262106c1fb1b26083464d41f383e62862103c1fb040e082c6994287860a0be451f40fb81f607ea142c28514c1) (ReplayFast.packedGroup 6 0x1ac2f3809707c6027405a802b014e02ac14c82fb053502d60138997116e054414e40ab80260cdc05382a3026654d204ec09d014e0a8c25f8298814f004c19b80270c0a0a5a04ec997097e22da04bc01b00f601e400b8029002615bc01584070e06143a045c1cd0116025c04e80a7118e10c414c40a785f603da04ec99708620a7204bc95908620a6a00bc0b1018e06cca88801b010616f403c822300f600841f38097016a102429786ad002e3c4a041c083013e006c035822309a22a34053408380d6134404e801b0446020c053d20d001600ac059825e81070274005802b09d2006c03d80790052111c1108223017a02fc0d580e1010608e415380b305a502760358a8c810700ac2e78bd705b101ae035924b298e5394a4480ab013a077c3b186a7014e020c06040a780561d8ca7281df0d4e4e34036409d80d600ac2239489298e02ac925802b271a143c060406b813e006c111802b00d60d940e784e903be1ab40af82d880d702f404e801b071606ec03c822300f60094084938d05ae0b14047806b02ce0d7c06c80e103260f7416c84a70b12029a16bd38d0376006c05e809d0716088c2a287250e5a1ccc06c80e105a602941af423d8b121352084c02b271a143c2018ce9088d02760dd801b044207340d3809d017a007c03c802b02120dc42e78a4301c214a439b87290e62177411e955105c6194425384cc8213027400d81cd034e007c0159453113a331c08484470ada077a04ec01b039a069c04e81bb253e007ca0e409da496522404e41a780f60eac1b28089298d005e1918325293a0c8c0e682d7003a0cb42ec81cd283a56d400b81a708510cb605b870e864b186c1a995c6864717642bc929282df14640b743198a321c32189c431157d0c3e05893fb061702249e942d78df21bbc16b43038e521cc438341c98eba1c1a0d0c1c9042a0682180cd93060236f217bc2f71805045e08b91b485ff140c55a424ba142403c125916885ef2fc42178c0485eb52c46f142eb885a2eba109d0f504264432122c2451b290b5e2fa81b4849311c422d911a842711b47c240339e7a441c7c28033221d03de7a5900d0492427a03fc07f01ee084a164d11708c24492156c73109d902a65229030809b02a402684b516950a26ae08288837b1d2c1cc40d781ae06f2121c5dd0485070e0e681c2854700ac4f1429d8056266a14dc02b12b90a6601588ca852700ac3a34291804a0cb2145cd650b9509760e5846282831d6412e410185f60402030c2b100c104f609e814085030ce455d411f823e5802130c5d70a1d059686d816521e9091e901914c84870a04ada4231a60e0e920e4c1c91dc508be1878436842f0da488740b9a462183405c40338066442a108d1130db2443a0cdc3c722010116022819a841f217c725823e816b00a405a871c834f1c9c0d393d0841302eca5740f388e2030a05dd31901e502de5e880b701760ed2079c0f32c22156492b42018dd21bcc2b041fd88ee43d20aed0f721fe117487d415982b20b2205cc423084202e40fe40f3a632584412c9485050502d605a80f2823f1ca408f411d8e4e04720acc15d02b2068a0e9c37b0e1106860e981a1204e40ba0e9d04d208240aa0e4cef71dbe117477341a78e5e1cdc0da41a188e2116c822419b894a13ba0cbc197183e0d2c5664197868e0d1457d418186f61c1a046c08d071905f65dd82fb180d05e6003822e82e30d1ca17416b8db645b436c916882cb3e1486781a12225056e003814fa1ae3aac1e590da8283069c55989ff06062b4209ec34b068a13f2098c2d701c21092083c299288e060c1858c0681ef084410b8e8a815314940548a6106762942077d0d7079a437a006c00d03be0c1a043c31302fa0752041c2b7081101fe7fc8eb3042a436a025c0c50146195a021c0830282041c73f400d800e003407b802b0016010c0ff82750096422c2c3807f0392059203fc00700163fec123829321d9012e2c381cd02c9010e003800d21be03dc015911f00fe3bd42c583431ff60804153920d04c20734044804b07220fd431185c5299211f404392310b4e0d341488043046101fe003800d21be01fc90683eb01dd01fe006800701ee00ac9448201054e073433683910b4a5324a29851d06a2289413a804700fe173a021cb1503f2010c0a7834e824f14ec1b140638c36018a07bc007001a015475a92f32206001c1e2910c81df001c7c38f4121f2447c13290ed059a0afc093408b85ee40e2031c0bb0515015600382b4807f022c30340379ffa085475b400d80560032011d48d081100362e4838f007e0034003928901de169c2e2858b056900360318007001a015477a858d00460f341df85c50b4a3ac2011c00721fa439c1328f36801b00fc1c78007001a3bd416582cd057e32fc0118179041e3abc75d8e7903423aa2011c58d032d003600681cd007e0e3c105800701de169c01181990a39008e003838f007e03bc006869300c6082c44c827505ea03ac1568ee1006e11ac1d0880f10161e3443183a529161b3c1c880f705820c8414e823b0046001400b8145030103de00382ad079a3aa2077c107027903ae2c5819681b750540079224801b018c01f838f01de03dc165928b059a0afc006827501b603aa07bc0631f1d03be0318ef51f1d03ae00380eb041e05e206dd2f726ba1a1c9fe953080c7)) (q (ReplayFast.packedGroup 6 0x107a02ac49b03bd010600b805501221764020800d04a203240c3808925262fcc0f781c30c820dd2044c05507d24a4a02ac0410b22015202dcc47225e0c24142404180b606ec02080af06e20734ac594c7251e01140d387630b36028c09c81a302ba1332039c489016d016e0b585fd008205ac0af805b039a0dc4057859b011202fc085840300e605b40b34073839a1764046859b0d8201041b8807304fe007403e84d082171764112858704b902fe00d80bf082e0d940d1810b09910106020816b8bb2143a0afc0170189010696393a3008201cc360835300f90246a0f80c4808301042ec82390122561c9d1408d892611f426740418bb2527411c8041011a06ec2644041a93a010437b85d9039a1cdc346815e80e71d3c37986e90bb20734a4e853b096e01ca0b3c0af0511058e1ec841e82c31aac218828e82bf17f41bd81b482bb19345574151a7f616c4a14414b85b228946b1413f8406006a099c56d0019049e00390d6818743d40618ff8824b43ec0618ffc821f1ad427a826e81fb16fc35785b703a60372079c0f3048e45aa079c0f322c211848a440f3a40611748a24095977a0bec604408f84ae3652023c0f30806025404c8d6d008e153c165808f021e1cd40e480fd06da0dac03b40fd813235b4023854f0596001c6ca4095831a023c39681630a89011e02381d10249011e0e880fb013235b411581e508ce1ed440687ad0196058408780470b3207ec72580fd05ea03340938095033a393a093c03d03f6118405a8dc4822736f42308da8811f044c16580f3045a331c047411381e64d8c0b1810f0e6a1cb40ca83f90806044a092cd6d0132049a089c70714e103ce04c8d6d03ca043c08981250a9e001c6de80f31b65049e087822b05a904960928cc7013235b4115810f03f61cd41b6872d06e20b2c38481271b26378c6e88d791b821b64136831716bd049e66381fb06da0dbc0038dbd1b2235d46ca82e1062e1b645ce4125998e361c6d982cb048237da089c2030036082a087c2d1198e0b3c084c0070489040e0b5913f22761b5489e410180761e22039c58f00e6080206ec587290203742e040f797ae1624321839480db1cfc39487370c5e01b2078c0af0089039605b942881c31084121842281bb1abc353806c811b064404640d98c72337a02cc075035a1d5410c8058818f169c02140c1842a03c204ec58929a5025e234814b000900be2c1802f042a075204ac00721a501ee2c486ad00f63762045c0130eb216dc2de818081071c9c2ce407b8dea1bac2a4812680f3057412482c880e71d6c2c486e90be218bc1be812680d71c34a0a95a880c312fc15c405b8b265704967804900b62fbc2cd85d90d820d4c5f981ed03de01841b1405b8056164c967805b2526087c12c405d8e261aec35e84a680b30a7c1828278809b040c2568f5c808b006c064402186d60dbc440401f87524eba00bd489003e005ca9c8178803f006c111822100d6020c00b801f155e05d4a1c802106b600a60158285225e0bec34c802b050a0bec01440218042006c041801f29ca16f42db802b039a070c34086dd00b500a61758bc48043006c111822100d6020c00b801f004216f42db807900f63e3c20481cd012a178c96b83550052017423e82b30ca10086a7285b70d4a1aa4010851d056e15cc20440218d5a2abc0ba94e5287200ac01095c105e2478c27c805d0116179c04e401f8106007c35680a5017e02f4a1c806b0ce20114167823506da0794005804d079237b2022c083003e19ac33880a5017e02f404c801b2872088c02980450a52114433d81bf0025011600d82230132014c05e80830b7a007c35486a5014a02fc2db806b00f201ec02c802501c2147416982b70ae601146fd840480b3006c04185b7002e007c356810f00b2006c111809900a602f404185bd0442007c33582890ce202fc00b943900f201ec015899905a6044c0bb855f005215bc8f184f90652049202cc01b039e19ea00fc0a5002e54e400d808300d6088c00f809f00e5007e00f80bd017e08d40038da4803f006ca1c807900f601bc0158285225e027c157801f066e01cc04b81ab0966195402c84c8812f0c7c003827d020101ce05f80bd0132014c33740598d0a1b8a00fc01305ba0b5406e8364802f006c04185bd00f2088c03d80b1002e026405f80590d5a1a94039801f004a0a4411f84e1004a02c4335830c80e7005c00d867b0106016400b801b287201ac111802b039a004c04b8671014a07fc1af80731bf604fc17740978132078202cc01b010616dc00b8059012e088c03d93492b11025e05f8099039e08ac1b280852af209d202cc017017e026405880e50036088c0588079002e02fc00f80990522020c03d85bd004a01642198a01083e020c00d8079016202fc00f80250446026414880970e6a194405340978036007c01281ab05b1016639b805906cd005e00d80830b7a01aca728017012e030413a802507b21cdc264844905660d9a060c01b0106539405880c70366005c04b80250b7a50e42db82230866138450083810156112441586af0ada14ac362835f05a902d617085508157107c053c3e5094d025e01286ad0d4a1aa404b841f0a920adc2534097804a14ba00bc01b00f2088c03d8017005207347c7801b00f601e400b80290162031c0d981a50106088455781752872) (q (ReplayFast.packedGroup 6 0x294046801d02dd006e02a80510082006c1439447060a29d4218804914f60de40de40498d0e210c5c8849b05ca2932020c1b1035a29d200dc05100aa009c003956910021ffc434801b14ea28b402484310c36226c31384f10bce022420f808d14e60f540b98a028037015401380072ad21ffc434880110a61ff443f87c30f26014403a805900c20b6c026821b03ba2dec6158c4f03a2018c0578041012a318400d8092812b018c0739231162e178c08886c106a603fc0a08c5e812717ac74d405180560154013800702ce28b45be81ad060a006cab493690ffe2dbc43482da80930b6c531402780aa009c0728049000e005c028802b1d56024c0f785890b82013c35680bb21be0f1c86c40939d5600ac2e780d705c652840774051802e05ac1b980510cd619cc33880f501c101260af802700aa039400b800701261dac087804903d6026498c923127ee02541fa832103e10266b08809921b63aac1e290d881330dcc0148eb3033602fa04ac15501320dcc015931927ee089c09a8109087e4cdc67e88010ff6025442987c925fa055c1064135a4620fd40a74049a4f60dcc05793fb0b9e001cace950501ae0e1439b87310512012415886511c9655d40b2802928ad043e00b928e817f0424003954481270dcc19b80930b9e043c30c8615091602fc09a825301ad02fe1b9848b036602bcace929e81270cdc05781dd03de07ac0f68159036657840d98093017d05661a2837309160564360833700562ba45018ab50eaa06b400382fb04f22fbc3fe804104661f840a082e715d505661a28280821f02bc2e7828300820c0a06bc0af0b9e035c141409586e6043c17d82ff0129043e19f8a7a82130a3453a40ff94ea03fc5db40e581ca2dec9c6802b16fa005c0728b7b26d22dbc3018055145a06b45c0842d0bd60d1c28640e581ca2e0402a8a2d00562df4030843106562142072ca2d00aa009c072830905f62dfc5a885b70b7a1a1c09d40e580aa00ac5be8755145a06b4003827900e72004429806080ab05c40ac943916c60154039802b180a001c9c68c090bd603945f881090afa2ffa084c02b180a10b408440e58afa0392084c3a7005630140c1862710ce204441b83d126fa01d45d0816b164101ce0b88159030650e45b180550056301460181af000e01cc5f882f70c063602039c0071806015408787590c3601540158c05086610c488693f700e61b04084410f9806186c9a4802b180a30242f58183035e122c0878089180101560c18055097e300a0b8c18302e200ac93e8b7d037217bc1c5943f070e2a945bd8b81069a13042f5818f16b505c6349818300562d8c602874d060e05ac5d0961f07a6220c0ee886927f6173c5f88601085a001c315416b815e07ac79d85cf05060a2400b858d036d059e0dd80f082b3301c93e8b7e82a3089400641499d66444c7c28ff92216160c056400b8016564a06ec00b01b903f600580fc80f7002c03d4015801600520a2c00b02b102fe00580be8277002c36e401d80160072099c00b08f502ce00580b28253002c149411b801615ca089c00b0ad9042600584728203002c3ad86bf0a7503d60058101039a03d4015823c8203003435680fa809f002c13f804e81f71e446ec40f5833219ac25340e187364ce206cc00b02650116058804481af005c0db40d5a5ae054428540bd8016161c35486a50b6e15cc25b8784813743ac87483bd21cd0206a14850b01c100ce79e8f85221e05242c181d10136203ca8990f504c644442c883f3220e00cc04080bd019a034c867864f02520d6c0e183210cb60af430c81f703b502f601c80f50f021e1a038d4a11ff23e14329859108024ae41fe83a31e7a0fcc0078011221e085c759910700660524040809b103201c42aa863507be134c228407190ee0e4c2c1865300720704332866304221a4c87580bd0b9a1744844823b062a0c8486780d319e649240388d2e817b002c40c83df09a61144325864709e604ea04dc78d0f06026a047c63908ca03546664053843e4a22028c05129d628fc17e818280a305f453c40478162062c102804700a2165c1f04051800e02f43b84047808e09442ad8563000e02f40c583e10515011e05e81530c4202c40c58205078a0bb2010c3cb046d002e0038d930016014c010400b808e52840058dbd008e35b467d869303f634cc07d85830cfa1eb43d980cb10c603646d48d6f087a3642005c04703f60db41b7836b00a21ab4005805301f6023ca448c990236284450a867105c20cf46c882c31b29023e029804703f607741cf4053a942011a028c047004201449d04021808e07ec0ee839f0041011e003804700a60db41b88d951aea4e8c6638db904ca332a023c053011e011c06b80071b2a33ec6c994ff1932045467b834506ee04040fd82731b7236541b6818d032a093438a8ccb0da227f2080c36d06e20ce451340d7844e014c084404780a6001c0238d95049a332a047c053000e089c2f3808e80a7001c0b38cfb00a6026406b81e506da0dac6b782c31b52044c6de80d50b024944405886302022e4c0a286cf06bd035e06b816b03c9014e0f2822b00a605ae166830082cf011ca72415d8056287a09cc0071d5904c65998b07153a2d3458e80070451042e0038170808300ac02040bf82620b72048cb75041d023605293db08664a6c207408987c6) (ReplayFast.packedGroup 6 0x6ec3b1815d0a8a4b04003935b0a122a745a68b4702560042018c047169900be08e8095010500b69c180d305c20182012c031007a3a0a00fc1b901e100761f180b8803302cc3d880dd0d4e0072008d3af06924f240c4400f80820312004c00f012608ea002c6710115000e003800180220004a448eb2800300ac001911300221654037800522ae00647c2800121b601bc02780032226004432285952c66001411285a706c63fe435286a902360f84012400580323e1400090db00de0014027400180225224000800c800b0274001c00100e20ad409f80191f0a00b47fc80390002443486d81190b061a5c15d910b0ca60b64150846f1b4619f404392470f5a1ed43d9800901a2033c3e2878b10c61fa400283a50cc60c4400f81a9275e155431b82df0ffa20040a587e1000642241748273038900b6000802d056a00647c2802d0002436c01790eb057e013c006402f80323e14000910d21b6046434b808d221e0ff402c9110805b02a400c8f85005a3acc017803b291243d2017c001221a00647c290db02321a5c1c490cf057e43ac046910f005a3acc237802f000a051c79e83ff072d00be000910d00323e1486d81190d2e0234887802d1d6611bc3c58875074a1b5c88883fd072d00b600c8f850002443486d81190d2e11bc037802d0712433c15f90eb011a443c0178875074a1b5c88883fd056900be00c8f8500de000488690db02321e2c0028147017a0ad2012d5af222100666b680118002005c15a40018002005c0088d6d0ee10006017801100024b242b2940d292a01940a24011803252840178f850022005c86d804f004a113a00cc017005e3e1400890db009e113c2418771002e004411285a71ff200bc0008f8521b6013c227848322023acc1fe805502d2015a000c001294200ca000c03300323e14008802b043e416c86d8049000100ce00b8033222600ac03d4033806a443c00c8f8508ea3fe4aba80328033005c015801900e6444c03dc6ad0b12455a039c0191ada00d687a910f08e202ea012c4830ee1006600b8011005600d47598d6d21ea00c4017910f0b1a0b4488987710b4a4b2403986350a26444416580fc802300bc008801922260094038cd6d2aea528403886e4804b00bc06080170ee10066356805501f6209408085c8802300bc0568487011e030400880cd004a006406f80e9075a3e1403f8093262a43d4a868477222603dc03d40ad805e113c06180cd0032038c06f84cd00ff005c7598f85005a433c3568445222602b486d95f31ff201fc05a905a818700bc962802b02d903062d28483292a0ecc00c92c50aba192c3c885e9022502b67c2808f222652840fe408f815a3e146b6808f017502b600b8eb3015a045486d40ad802e02b403f8a18817f162c3b840bd87fe3cf2056d4a1011f005c3b8858d00564ed2017d10b0142444c0568ff90b0602f47c2802f0f5a1ecc4138863011d00be0568ff90142444c00b8eb3005e436a05ed10b0142444c6b690f508c202b405dc01700fe030a056c0a12226005ca50910b21ea118475986390ee216342c080310b4a10e403940a18d5a015496380a08153087482d409d858e444a024c58d002e1dc404e858d0b4a01540548049245502a624184532bae358c1d982bf07da0c7204ec2b50ee21a6c04cc5a5281901661ff82651e79012687a910b002e3acc889858100b203b40248ff90ee216342d2807280b31a4c05690da809f000482d90cf01a603b41018eb3022a01647fc802b0b4e013c87a8585248e084c23b809d2225013e000905b00b2169c0158ff91d6603b42c5804f22ae015434991130292160c0bf80572201013e02c858b0002416c2d3802b1ff23acc08a81cb219e034c101910d01320b7c054924708de444c1e39101009e455a054c00120b6072c02c85a70b1600ac7fc857f0b06444488980bd0b8102660158ff9022a00b406982030aa2444c05481d52c1e153488882a501321f6c887878b08d2375a054c58b0056080c3d987e9299e0c4202cc001043e416a000d0cf01a6080c0ee82e100023acca8282250056045402c87e506221a4ca508d408003433c10182231ff2522417080d301da43d40f187ad0f6a1ee4065878b0f4e14fc15291012216154c68081e9221a084c08c800081331bf405e8dfc80f33e2496a8078812f0c4c1c140958806057a049c5630ab601ca02bc11500ae080c127404fa95e013c104408d88de025c36c823080e700ac2e04063aaea057a030c77b00b31ee40658c9f282d0156015809c80a31284096404d815207e2024d0db1d663e1487a80c12215000e0018184808f02941ae812e804f02940af4003800e000a00dc02700aa006c0238049167e01341a2833915324aec58d404d80562cec50c8b39035a001c039933c80932ce450c81ad00562cec03981bc808f0154013801b143206b40158b3b1606001c02488010fee4e3459f804d15324b043b18046809b17ac1a3804d165e48c41ea935129be2cda026c603085a4dd2024c1bd267e2cfc28b8a98808f28640d6802b16761d541b98b3d020e130cab487fd0ffe21fc43486a1271a1c7c31285eb167d010602380c8803700ac02a8027000e0144020801b14ee2df462e83050eae49b425f80750ffa048c9a981210f2610ac27880ed165601346168bb918a2186c044869118ae13d427b8c6515d2)))) (q (q (ReplayFast.packedGroup 5 0xd7c193814280370094004802b0722005c006849b00b2000c142912f0c3a09ac0579523066a589c00d4009803200ac2e480590006009430b81f5002e003435780a10022144401686a7001e036409986c10496002401f4025802e00ac0a680650b16056a00cc02b029a005c00380590006006401280310c2e02fc03240318062009401585c90d120534008805900060d1c8978065010216340a14031804a005c0018139078a44d2012c02b276a16342d28049002e003405080c501463c4a00cc02b0b921a2400b800d0022028402c800306c21b0400c831b004a0c6404b40258006005c0eb4019802e00340508011005617241b086c10606016400184330b3e0c64142802500ea04e2008c00f002e0034050800700b200ac00c80dd0b0e019c04a811f253a0184870400f802e00340508059005613c400883370062003c06e858700ce047c94e80608063005c062802b0b92004419b84f1002e0034050802b014a009401880dd0d8201f2018c0a500220cdc34484f1002e0034050805900061c340818197086200ca012c3370d120164001802b012d004600b800d000e00ac0af800f0032019c200809a801f057c94484f1002e00340508059000600ac012801102aa003c0d980350b9255d404f8053006201ac010403580b201ba012c15f005617243499289002e00340508007001e010c0d980eb022e00d403980250742202c431807b00e2439203dc07b074901ce03990d6806b4a242788017001a028400390b11cd200d203dd4830daa07ca039cff5042a3aba038d001042a3aea037c00300563cfa030c00300560184219828480cb00ac0b693b504f50186001802b0b3e10cc182912e80b301640dd8017001d0176050815080b306ec0158587271a17fc06e837f0125015e00b8042807f101401f840e80a70f8c1568088809b00ac0088003002e10b4218834f20be0132016c2cd05960afc00b80c52512014caba8203009e001c00b802d1f06015473c402d802e015c7579059005a433202bc057002e015417c8ea880af005c75d90ff00ab0f2c001404f824e000c00b800707963aaa024c017033d011e1f28162808b005c010c02102a5010601581608003001c01586ab00020a3a01ec33700ee2ddc09e40098b16036c9128113001100ee30d8b828073071c02e4035834203ca00ac15524f60052019c02b15fa0d14611400188620002018c4311535007e897861f066900460088b2907720044594834d00222ca400f8031006606e4022813080670044594835700220ee45944031802250fc5944011967600c45a48011060d00c60ae84b5006209a454e40318062042c0ae40119676) (ReplayFast.packedGroup 4 0x4c0018017003607642c580c50616011200dc009002e01a48b18047045d0066015826100da107a007c00d001e00460048017018a006434394ef0146004200cc017018a002400980590146027c003825500a1004604f82ae801f0ee400580590052000a006c3b900b2000c015801f00120ee403b800b001a003c01e8737083e04f401d82a90a160cba007c0090772004c00b872f0e62031404280a3082204f2006c009077201dc0098271001216f41dc80770022002c006800f083e005c06a82768023005c2b586410562061c93d94f4801f004c00487310836184c30d85bd29ea0ac40b1400d80120ee403b8013001a10cc04087370e62081c01e85bd04f5003602c83b9000600ac00f400b80c6013a004c719002e00ac02c80030012162c18d90650b8a031c2cf4009801200ac2e480590006002c142806f060a50e4897400b801a002c05c8009001e001c00b80c507f200da006c00b017200ac0b6800f002e00340508007003a03141fc80790249002e0048017001a00ac2e486a7029a004402b80f90016000c00b830f0041002e00b928d03720132004c02b0b9250e400c802d00561724008801700b2000c00d80d900120a14037807502f6079c1334009802e00ac2e4801b01b200243678019005a00340a6801100ca10cc09b80990016)) (q (ReplayFast.packedGroup 3 0x1402c800b00524f6c0008007001a4c64a14861b016e03140f3811301460242006c001001250e4001800500b2002c01480070582005c9ed80b10b7a16dc09d801906be00340aa810c801b142c1858022800f005c9ed80092872000401685bd0b6e04ec1af80070ad60ac412d40078012029c0b14005804e005c0e3806900020024a1c8a3d06be18a401c4001804e001400083b900b2000c00b802b000e041404b400780220016000800b00120ee400980590006010433880050eb216f42db802f02510006000800d002e04e400480070b7a031402a83e121cd000600783b900160164000400f801e0064004803b0162) (q (ReplayFast.packedGroup 2 0xfd41fd8044801f001c002800b00b2000c015805a801b002400b94ef00d20bcc155804a800f00040168009002e06e4a9980c52c66005439380a300bd00160029439000200b400580590006005c01493db000e072c0e7805d0529001e00494390006001402c800b0052001c39b86810155001e00b94390006) (ReplayFast.packedGroup 1 0x12005cb19800b0006001c0028059008200040168009000605ac006873702be003c058830b083e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34365 : (runProg 6 (evenMask 217) (s34365,get4 s34365 0) p34365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h36 h72 h76 h86 h88 h90 h92 h100 h102 h104 h106 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34365 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z7214 u88 88),(R u1 Z3 1)⟩,⟨Z969,(R Z4913 u76 76),Z969,Z969⟩,⟨(R u102 Z1969 102),(R Z5733 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2806,Z6539,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R (R Z7399 u88 88) u92 92),(R u1 Z201 1)⟩,⟨Z1171,(R Z5044 u76 76),Z1171,Z1171⟩,⟨Z2214,Z5903,Z2214,Z2214⟩,⟨(R u127 Z3045 127),Z6749,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4188,(R (R Z7532 u88 88) u104 104),(R u15 Z518 15)⟩,⟨Z1403,Z5214,Z1403,Z1403⟩,⟨Z2361,Z6126,Z2361,Z2361⟩,⟨Z3222,(R Z6887 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z737 15),Z4504,(R Z7716 u104 104),(R u15 Z737 15)⟩,⟨Z1629,(R Z5493 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z6326,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R Z7084 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,Z7246,(R u65 Z29 65)⟩,⟨(R u116 Z1006 116),(R Z4935 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z2024 u104 104),Z5750,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2875,Z6579,Z2875,Z2875⟩⟩,⟨⟨(R u72 Z284 72),Z3885,(R Z7430 u92 92),(R u72 Z284 72)⟩,⟨Z1235,Z5091,Z1235,Z1235⟩,⟨Z2245,Z5990,Z2245,Z2245⟩,⟨(R Z3096 u52 52),Z6782,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z589,Z4320,(R Z7560 u88 88),Z589⟩,⟨Z1478,(R Z5261 u106 106),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6152,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),Z6930,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4548,(R Z7750 u104 104),(R u79 Z755 79)⟩,⟨(R Z1737 u38 38),(R Z5601 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6371 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3458,Z7127,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,Z7279,(R u65 Z63 65)⟩,⟨(R u22 Z1078 22),(R Z4985 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2108,Z5832,Z2108,Z2108⟩,⟨(R u113 Z2943 113),Z6654,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4098 u76 76),Z7474,(R (R u72 Z400 72) u88 88)⟩,⟨(R u90 Z1320 90),Z5135,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2261,Z6031,Z2261,Z2261⟩,⟨(R u127 Z3154 127),(R Z6820 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4362,(R Z7643 u92 92),(R u79 Z660 79)⟩,⟨(R u22 Z1509 22),Z5299,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2501 u104 104),Z6198,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3263 127),(R Z6954 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4660 u106 106),(R Z7778 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1822 36),Z5639,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z6402 u92 92),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3506,(R Z7156 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R Z7319 u88 88),(R u65 Z118 65)⟩,⟨(R u22 Z1094 22),(R Z5011 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2144,(R Z5849 u106 106),Z2144,Z2144⟩,⟨(R Z2988 u26 26),Z6695,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4144,(R (R Z7508 u88 88) u92 92),(R u65 Z446 65)⟩,⟨Z1343,Z5171,Z1343,Z1343⟩,⟨Z2328,Z6079,Z2328,Z2328⟩,⟨Z3200,Z6843,Z3200,Z3200⟩⟩,⟨⟨Z714,Z4462,(R Z7674 u92 92),Z714⟩,⟨Z1553,Z5456,Z1553,Z1553⟩,⟨(R u113 Z2529 113),Z6234,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),(R Z7020 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z937,Z4708,(R Z7822 u104 104),Z937⟩,⟨Z1897,(R Z5688 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2744 113),(R Z6486 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,Z7192,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R Z7229 u92 92),(R u1 Z12 1)⟩,⟨Z973,(R Z4918 u76 76),Z973,Z973⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5737 u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2826 63),Z6551,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R (R Z7404 u88 88) u104 104),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),(R Z5050 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2223,Z5935,Z2223,Z2223⟩,⟨(R u127 Z3056 127),Z6754,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4208,(R Z7541 u88 88),(R u79 Z550 79)⟩,⟨Z1413,Z5220,Z1413,Z1413⟩,⟨(R u102 Z2376 102),Z6132,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3226,(R Z6903 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z743 79),Z4522,Z7729,(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),Z5502,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6336,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3417,(R Z7091 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,Z7252,(R u65 Z34 65)⟩,⟨(R u22 Z1025 22),(R Z4955 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2029,(R Z5818 u106 106),Z2029,Z2029⟩,⟨Z2883,Z6587,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z320 15),(R Z4052 u76 76),(R Z7437 u104 104),(R u15 Z320 15)⟩,⟨(R u90 Z1262 90),Z5098,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2249,Z5996,Z2249,Z2249⟩,⟨(R u116 Z3108 116),(R Z6793 u88 88),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4328,(R Z7573 u92 92),(R u15 Z621 15)⟩,⟨Z1483,Z5265,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6166,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z6936,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4628,Z7755,(R u15 Z761 15)⟩,⟨(R u36 Z1773 36),Z5606,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2632 113),(R Z6378 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,Z7131,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,Z7285,(R u65 Z67 65)⟩,⟨(R u22 Z1082 22),(R Z4989 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2125,Z5836,Z2125,Z2125⟩,⟨(R u113 Z2953 113),Z6659,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),(R Z4108 u76 76),Z7485,(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u90 Z1324 90),(R Z5141 u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z6042,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3165 127),(R Z6825 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,Z4424,(R Z7648 u92 92),Z689⟩,⟨Z1516,Z5307,Z1516,Z1516⟩,⟨(R u49 Z2509 49),(R Z6206 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R Z6972 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4676,Z7786,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1829 36),Z5649,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6431,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3528,Z7166,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R Z7339 u92 92),(R u65 Z129 65)⟩,⟨(R u22 Z1100 22),(R Z5032 u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2149,Z5854,Z2149,Z2149⟩,⟨Z2992,Z6710,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),Z4160,(R Z7513 u88 88),(R u65 Z452 65)⟩,⟨Z1367,(R Z5175 u106 106),Z1367,Z1367⟩,⟨Z2343,Z6086,Z2343,Z2343⟩,⟨Z3208,(R Z6849 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z719,Z4470,(R Z7683 u92 92),Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5461,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6248 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),(R Z7039 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z941,Z4716,(R Z7828 u104 104),Z941⟩,⟨(R u102 Z1905 102),Z5694,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u22 Z2762 22),Z6495,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3585,Z7197,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R Z7236 u92 92),(R u65 Z21 65)⟩,⟨Z981,(R Z4924 u76 76),Z981,Z981⟩,⟨Z1977,Z5742,Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6562,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,Z7412,(R u65 Z237 65)⟩,⟨(R u22 Z1186 22),(R Z5054 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2236,Z5962,Z2236,Z2236⟩,⟨(R u127 Z3063 127),(R Z6765 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4228 u106 106),(R (R Z7550 u88 88) u104 104),(R u79 Z557 79)⟩,⟨(R Z1418 u26 26),(R Z5240 u106 106),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u102 Z2383 102),Z6138,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3232 63),Z6908,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4532,Z7737,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5506,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6350 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3433,(R (R Z7111 u92 92) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R Z7258 u104 104),(R u1 Z39 1)⟩,⟨Z1063,(R Z4962 u76 76),Z1063,Z1063⟩,⟨(R u36 Z2047 36),(R Z5822 u106 106),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u116 Z2896 116),Z6599,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4070 u76 76),(R Z7446 u104 104),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u90 Z1268 90),Z5115,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u36 Z2253 36),Z6010,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z3120 u92 92),(R Z6797 u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4344 u106 106),Z7629,(R u79 Z645 79)⟩,⟨Z1496,Z5288,Z1496,Z1496⟩,⟨Z2465,Z6174,Z2465,Z2465⟩,⟨(R u127 Z3254 127),Z6944,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4640,Z7762,(R u15 Z768 15)⟩,⟨Z1809,Z5629,Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R Z6384 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,Z7139,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,Z7296,(R u65 Z71 65)⟩,⟨(R u22 Z1086 22),(R Z5001 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2134 u106 106),(R Z5840 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2961,Z6671,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z411 1),(R Z4116 u76 76),(R Z7496 u88 88),(R u1 Z411 1)⟩,⟨(R u90 Z1334 90),Z5146,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z6058,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3182,(R Z6832 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z695,Z4440,(R Z7654 u92 92),Z695⟩,⟨(R u90 Z1532 90),(R Z5436 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2514 49),Z6215,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),Z6983,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z864,Z4686,Z7793,Z864⟩,⟨(R (R u36 Z1843 36) u52 52),Z5657,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u49 Z2719 49),(R Z6450 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,Z7177,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z149,Z3842,Z7349,Z149⟩,⟨Z1136,(R (R Z5036 u76 76) u106 106),Z1136,Z1136⟩,⟨Z2153,Z5858,Z2153,Z2153⟩,⟨(R u90 Z3004 90),(R Z6719 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z482 u26 26),Z4170,(R Z7520 u88 88),(R Z482 u26 26)⟩,⟨(R Z1389 u92 92),Z5179,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2348,Z6099,Z2348,Z2348⟩,⟨Z3213,(R Z6864 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z723,(R Z4486 u106 106),Z7692,Z723⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5484,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6290,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,Z7052,Z3319,Z3319⟩⟩,⟨⟨Z951,Z4728,Z7836,Z951⟩,⟨(R u102 Z1955 102),(R Z5725 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2781,Z6511,Z2781,Z2781⟩,⟨Z3594,(R (R Z7203 u88 88) u92 92),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R Z7241 u104 104),(R u65 Z25 65)⟩,⟨(R Z995 u52 52),(R (R Z4930 u76 76) u106 106),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2002,Z5746,Z2002,Z2002⟩,⟨(R u127 Z2850 127),Z6567,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z3880,(R Z7423 u92 92),Z247⟩,⟨(R u22 Z1193 22),(R Z5066 u106 106),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2241,(R Z5974 u88 88),Z2241,Z2241⟩,⟨(R Z3092 u52 52),Z6774,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z581,Z4244,(R Z7555 u88 88),Z581⟩,⟨Z1454,Z5246,Z1454,Z1454⟩,⟨(R u102 Z2394 102),Z6147,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3237 63),Z6913,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4540,Z7744,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5591 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z6362 u88 88),Z2594,Z2594⟩,⟨Z3451,(R Z7117 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R Z7273 u104 104),(R u1 Z43 1)⟩,⟨(R Z1072 u86 86),(R Z4979 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2096,Z5827,Z2096,Z2096⟩,⟨(R u49 Z2920 49),(R Z6632 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4080 u76 76),(R Z7454 u104 104),(R u79 Z344 79)⟩,⟨Z1277,Z5127,Z1277,Z1277⟩,⟨(R u36 Z2257 36),Z6016,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3140 63),(R Z6804 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4354,(R Z7638 u92 92),(R u79 Z656 79)⟩,⟨(R u22 Z1502 22),(R Z5294 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2478,Z6190,Z2478,Z2478⟩,⟨(R u127 Z3258 127),(R Z6950 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R Z4652 u106 106),Z7770,(R u79 (R u72 Z792 72) 79)⟩,⟨(R Z1815 u100 100),(R Z5635 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2684 116),(R Z6394 u88 88),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3498,Z7146,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R Z7310 u88 88),(R u1 Z104 1)⟩,⟨(R u22 Z1090 22),(R Z5007 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2139,(R Z5845 u106 106),Z2139,Z2139⟩,⟨Z2976,Z6683,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),Z4130,(R (R Z7503 u88 88) u92 92),(R u65 Z434 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5167,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2318,Z6066,Z2318,Z2318⟩,⟨Z3196,Z6838,Z3196,Z3196⟩⟩,⟨⟨Z704,Z4454,(R (R Z7660 u92 92) u104 104),Z704⟩,⟨(R u90 Z1539 90),Z5443,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2525 113),Z6226,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),Z6999,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u90 Z905 90),Z4696,Z7804,(R u90 Z905 90)⟩,⟨(R Z1892 u38 38),Z5662,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6470 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3555,(R Z7188 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3854,(R Z7378 u104 104),(R u72 Z173 72)⟩,⟨Z1153,(R (R Z5040 u76 76) u106 106),Z1153,Z1153⟩,⟨Z2157,Z5865,Z2157,Z2157⟩,⟨Z3018,(R Z6734 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z491 90),Z4178,(R Z7526 u88 88),(R u90 Z491 90)⟩,⟨Z1399,Z5187,Z1399,Z1399⟩,⟨Z2354,Z6110,Z2354,Z2354⟩,⟨Z3218,Z6874,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z730 15),Z4496,Z7703,(R u15 Z730 15)⟩,⟨Z1623,(R Z5489 u106 106),Z1623,Z1623⟩,⟨Z2541,(R Z6302 u92 92),Z2541,Z2541⟩,⟨Z3328,Z7077,Z3328,Z3328⟩⟩,⟨⟨Z964,(R Z4906 u76 76),Z964,Z964⟩,⟨(R u102 Z1959 102),Z5729,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2791 102),Z6519,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3614,(R (R Z7208 u88 88) u104 104),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,Z7216,(R u1 Z4 1)⟩,⟨Z970,(R (R Z4914 u76 76) u106 106),Z970,Z970⟩,⟨(R u102 Z1970 102),(R Z5734 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2814 63),(R Z6544 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3862,(R Z7400 u88 88),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),(R Z5045 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2217,(R Z5907 u92 92),Z2217,Z2217⟩,⟨(R u127 Z3049 127),(R Z6750 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4194,(R Z7534 u88 88),(R u15 Z519 15)⟩,⟨Z1404,(R Z5215 u106 106),Z1404,Z1404⟩,⟨Z2364,Z6127,Z2364,Z2364⟩,⟨Z3223,Z6899,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z738 15),Z4508,(R Z7717 u104 104),(R u15 Z738 15)⟩,⟨Z1630,Z5494,Z1630,Z1630⟩,⟨(R u49 Z2550 49),Z6330,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,(R Z7085 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,Z7247,(R u65 Z30 65)⟩,⟨(R u116 Z1012 116),(R Z4936 u76 76),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2025 u104 104),Z5751,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2880 u52 52),Z6582,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z3886,(R Z7432 u92 92),(R u102 (R u72 Z286 72) 102)⟩,⟨(R Z1256 u26 26),Z5094,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2246,Z5991,Z2246,Z2246⟩,⟨(R Z3097 u52 52),(R Z6786 u104 104),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z590,Z4322,(R Z7562 u88 88),Z590⟩,⟨Z1479,Z5262,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6154,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6932 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4550,(R Z7752 u104 104),(R u79 Z757 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5603,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6373 u88 88) u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3460,Z7128,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,Z7281,(R u65 Z64 65)⟩,⟨(R u22 Z1079 22),(R Z4986 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2109,Z5833,Z2109,Z2109⟩,⟨(R u113 Z2946 113),Z6655,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R Z4100 u76 76),Z7478,(R (R u72 Z401 72) u104 104)⟩,⟨(R u90 Z1321 90),Z5136,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u36 Z2262 36),Z6034,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3162 127),(R (R Z6822 u92 92) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,Z4364,(R (R Z7645 u92 92) u104 104),Z669⟩,⟨Z1510,Z5300,Z1510,Z1510⟩,⟨(R Z2502 u104 104),Z6199,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3264,(R Z6957 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4664 u106 106),(R Z7781 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1823 36),Z5643,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u116 Z2695 116),Z6410,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3510,(R Z7157 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R Z7332 u92 92),(R u65 Z126 65)⟩,⟨(R u22 Z1095 22),(R (R Z5029 u76 76) u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2145,(R Z5850 u106 106),Z2145,Z2145⟩,⟨(R Z2989 u26 26),Z6696,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4146,(R (R Z7510 u88 88) u92 92),(R u65 Z447 65)⟩,⟨Z1356,(R Z5172 u106 106),Z1356,Z1356⟩,⟨Z2329,Z6082,Z2329,Z2329⟩,⟨Z3201,Z6844,Z3201,Z3201⟩⟩,⟨⟨Z715,Z4464,(R Z7677 u92 92),Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5457 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6238 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),Z7029,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z938,Z4710,(R Z7823 u104 104),Z938⟩,⟨(R u102 Z1899 102),(R Z5689 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2745 113),(R Z6490 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,Z7193,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R Z7231 u92 92) u104 104),(R u1 Z18 1)⟩,⟨Z975,(R Z4919 u76 76),Z975,Z975⟩,⟨(R (R u102 Z1974 102) u104 104),Z5738,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2834 127),Z6552,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R Z7406 u88 88),(R u65 Z227 65)⟩,⟨Z1181,(R Z5051 u76 76),Z1181,Z1181⟩,⟨Z2224,Z5939,Z2224,Z2224⟩,⟨(R u127 Z3057 127),(R Z6757 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4210,(R (R Z7546 u88 88) u104 104),(R u79 Z551 79)⟩,⟨Z1414,Z5221,Z1414,Z1414⟩,⟨Z2377,Z6134,Z2377,Z2377⟩,⟨Z3227,(R Z6905 u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z744 79),Z4524,(R Z7734 u104 104),(R u79 Z744 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5503,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6342,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3418,(R Z7093 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3701,Z7253,Z35⟩,⟨(R u22 Z1026 22),(R Z4958 u76 76),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u36 Z2035 36),(R Z5819 u106 106),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2884 u52 52),Z6588,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4056 u76 76),Z7439,(R u79 (R u72 Z328 72) 79)⟩,⟨(R u90 Z1264 90),Z5099,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u36 Z2250 36),(R Z6002 u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3109,(R (R Z6794 u88 88) u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z622 15),Z4338,Z7584,(R u15 Z622 15)⟩,⟨Z1491,Z5266,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6167,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z6937,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4632,Z7758,(R u15 Z762 15)⟩,⟨Z1782,Z5607,Z1782,Z1782⟩,⟨(R u113 Z2633 113),(R Z6379 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,Z7132,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,Z7286,(R u65 Z68 65)⟩,⟨(R u22 Z1083 22),(R Z4991 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2130 u106 106),Z5837,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),Z6666,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),(R Z4110 u76 76),(R (R Z7489 u88 88) u92 92),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R u90 Z1331 90),Z5143,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6046 u88 88),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3166 127),(R Z6827 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,Z4426,(R Z7650 u92 92),Z690⟩,⟨(R u22 Z1520 22),Z5309,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2510 49),Z6210,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),(R Z6977 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4678,Z7787,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1831 36),Z5650,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6434,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,⟨Z3531,Z7169,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R Z7341 u92 92),(R u65 Z130 65)⟩,⟨Z1129,(R Z5033 u76 76),Z1129,Z1129⟩,⟨Z2150,Z5855,Z2150,Z2150⟩,⟨(R u90 Z2995 90),Z6711,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z455,(R Z4162 u106 106),(R (R Z7515 u88 88) u104 104),Z455⟩,⟨Z1381,(R Z5176 u106 106),Z1381,Z1381⟩,⟨Z2344,Z6088,Z2344,Z2344⟩,⟨Z3209,Z6850,Z3209,Z3209⟩⟩,⟨⟨Z720,Z4472,(R Z7684 u92 92),Z720⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5462,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6250,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R Z7041 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z948,Z4718,(R Z7829 u104 104),Z948⟩,⟨(R u102 Z1906 102),Z5698,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u22 Z2768 22),Z6496,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3586,Z7198,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,Z7238,(R u65 Z22 65)⟩,⟨Z982,(R Z4925 u76 76),Z982,Z982⟩,⟨Z1978,Z5743,Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z6563,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3876,Z7413,(R u65 Z238 65)⟩,⟨Z1187,(R Z5055 u76 76),Z1187,Z1187⟩,⟨Z2237,Z5963,Z2237,Z2237⟩,⟨Z3071,(R Z6767 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R Z562 u76 76),Z4232,(R (R Z7551 u88 88) u104 104),(R Z562 u76 76)⟩,⟨(R Z1420 u26 26),Z5243,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u102 Z2388 102),Z6140,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3233 63),Z6909,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4534,Z7740,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5507,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2574 113),(R (R Z6354 u88 88) u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3434,(R Z7112 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7260,(R u1 Z40 1)⟩,⟨Z1064,(R Z4963 u76 76),Z1064,Z1064⟩,⟨(R (R Z2054 u8 8) u38 38),Z5823,(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6610,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4072 u76 76),Z7448,(R u79 Z340 79)⟩,⟨(R u90 Z1271 90),Z5116,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2254,Z6011,Z2254,Z2254⟩,⟨Z3124,(R (R Z6799 u88 88) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),Z4348,(R Z7633 u92 92),(R u79 Z646 79)⟩,⟨Z1497,Z5289,Z1497,Z1497⟩,⟨Z2475,(R Z6178 u88 88),Z2475,Z2475⟩,⟨(R u127 Z3255 127),(R (R Z6947 u88 88) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z4642,Z7765,(R u79 (R u72 Z786 72) 79)⟩,⟨(R Z1812 u100 100),Z5630,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 Z2678 116),(R Z6386 u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3493,Z7140,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z7302,Z88⟩,⟨(R u22 Z1087 22),(R Z5004 u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2135,(R Z5841 u106 106),Z2135,Z2135⟩,⟨Z2965,Z6674,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),(R Z4118 u76 76),(R Z7500 u88 88),(R u1 Z414 1)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5147,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2295,Z6062,Z2295,Z2295⟩,⟨Z3188,Z6833,Z3188,Z3188⟩⟩,⟨⟨Z696,(R Z4444 u106 106),(R Z7655 u92 92),Z696⟩,⟨(R u90 Z1533 90),Z5439,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2515 49),Z6216,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z6985 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u22 Z877 22),Z4688,Z7796,(R u22 Z877 22)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5659,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u113 Z2727 113),(R Z6454 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3540,(R Z7181 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3847,Z7351,(R u36 Z156 36)⟩,⟨Z1141,(R (R Z5037 u76 76) u106 106),Z1141,Z1141⟩,⟨Z2154,Z5859,Z2154,Z2154⟩,⟨(R u90 Z3006 90),Z6720,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z483 u26 26),Z4172,(R Z7522 u88 88),(R Z483 u26 26)⟩,⟨(R Z1390 u92 92),Z5183,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2349,Z6102,Z2349,Z2349⟩,⟨Z3214,(R Z6867 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z726 15),(R Z4488 u106 106),Z7693,(R u15 Z726 15)⟩,⟨Z1606,Z5485,Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z6291,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,(R Z7054 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z952,Z4730,Z7839,Z952⟩,⟨(R u102 Z1956 102),Z5726,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2782 102),Z6512,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3595,(R Z7204 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,Z7242,(R u65 Z26 65)⟩,⟨(R Z996 u52 52),(R Z4931 u76 76),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z2015,Z5747,Z2015,Z2015⟩,⟨(R u127 Z2852 127),Z6571,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3881,(R Z7424 u92 92),(R (R Z269 u8 8) u38 38)⟩,⟨(R u22 Z1195 22),Z5069,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2242,(R Z5982 u92 92),Z2242,Z2242⟩,⟨(R Z3093 u52 52),Z6777,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z585,Z4248,(R Z7556 u88 88),Z585⟩,⟨Z1456,(R Z5251 u106 106),Z1456,Z1456⟩,⟨(R Z2397 u106 106),Z6148,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3238 63),Z6915,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4542,Z7747,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5596,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),(R Z6363 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3452,Z7118,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R Z7276 u104 104),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R Z4980 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2104,Z5828,Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R Z6636 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4090 u76 76),Z7459,(R u79 Z346 79)⟩,⟨Z1280,(R Z5131 u106 106),Z1280,Z1280⟩,⟨Z2258,Z6023,Z2258,Z2258⟩,⟨(R u127 Z3151 127),(R Z6805 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4356,(R Z7639 u92 92),(R u79 Z657 79)⟩,⟨Z1503,(R Z5295 u106 106),Z1503,Z1503⟩,⟨Z2479,Z6194,Z2479,Z2479⟩,⟨(R u127 Z3259 127),(R Z6951 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z4654 u106 106),Z7775,(R u79 (R u72 Z793 72) 79)⟩,⟨Z1817,(R Z5636 u106 106),Z1817,Z1817⟩,⟨(R u116 Z2686 116),(R Z6395 u88 88),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3500,(R Z7152 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R (R Z7313 u88 88) u104 104),(R u65 Z115 65)⟩,⟨(R u22 Z1091 22),(R Z5008 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2141,(R Z5846 u106 106),Z2141,Z2141⟩,⟨Z2977,Z6686,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z437 65),Z4132,(R (R (R Z7505 u88 88) u92 92) u104 104),(R u65 Z437 65)⟩,⟨(R u90 Z1339 90),Z5168,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2319,Z6067,Z2319,Z2319⟩,⟨Z3197,Z6839,Z3197,Z3197⟩⟩,⟨⟨Z705,Z4456,(R (R Z7668 u92 92) u104 104),Z705⟩,⟨Z1542,(R Z5447 u106 106),Z1542,Z1542⟩,⟨(R u113 Z2526 113),Z6227,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),Z7004,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z913 u86 86),Z4698,Z7807,(R Z913 u86 86)⟩,⟨(R Z1893 u38 38),(R Z5680 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2738 113),(R Z6474 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,Z7189,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3858,(R Z7381 u104 104),(R u72 Z179 72)⟩,⟨Z1155,(R (R Z5041 u76 76) u106 106),Z1155,Z1155⟩,⟨Z2189,Z5869,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6737,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4180,(R Z7527 u88 88),(R u90 Z502 90)⟩,⟨Z1400,Z5189,Z1400,Z1400⟩,⟨Z2355,(R Z6114 u88 88),Z2355,Z2355⟩,⟨Z3219,Z6876,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z731 15),Z4498,Z7704,(R u15 Z731 15)⟩,⟨Z1624,(R Z5490 u106 106),Z1624,Z1624⟩,⟨(R u49 Z2546 49),Z6306,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,Z7080,Z3351,Z3351⟩⟩,⟨⟨Z965,(R Z4908 u76 76),Z965,Z965⟩,⟨(R u102 Z1960 102),Z5730,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2793 102),Z6526,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3615,(R Z7210 u88 88),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7227 u92 92),(R u1 Z5 1)⟩,⟨Z971,(R Z4916 u76 76),Z971,Z971⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5735 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2815 63),Z6547,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3863,(R Z7401 u88 88),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),(R Z5047 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2218,Z5915,Z2218,Z2218⟩,⟨(R u127 Z3050 127),(R Z6752 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4196,(R Z7537 u88 88),(R u15 Z525 15)⟩,⟨Z1411,Z5218,Z1411,Z1411⟩,⟨Z2367,Z6130,Z2367,Z2367⟩,⟨Z3224,Z6901,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z741 15),Z4510,Z7722,(R u15 Z741 15)⟩,⟨Z1631,Z5495,Z1631,Z1631⟩,⟨(R u49 Z2551 49),Z6331,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,(R (R Z7088 u88 88) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R Z7250 u104 104),(R u65 Z31 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4953 u76 76),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2027 u104 104),Z5752,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u52 52),Z6583,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R Z3946 u106 106),Z7434,(R u102 (R u72 Z288 72) 102)⟩,⟨(R Z1259 u26 26),(R Z5095 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u36 Z2247 36),Z5994,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u116 Z3099 116),Z6788,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z591,Z4324,(R Z7563 u88 88),Z591⟩,⟨Z1481,Z5263,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6155,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6934 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z758,Z4552,(R Z7753 u104 104),Z758⟩,⟨Z1765,Z5604,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6374 u88 88) u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3462,Z7129,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,Z7282,(R u65 Z65 65)⟩,⟨(R u22 Z1080 22),(R Z4987 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2121,Z5834,Z2121,Z2121⟩,⟨(R u113 Z2947 113),Z6656,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4104 u76 76),Z7479,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u90 Z1322 90),Z5137,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2274,Z6035,Z2274,Z2274⟩,⟨(R u127 Z3163 127),(R Z6823 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,Z4366,(R Z7646 u92 92),Z671⟩,⟨(R u22 Z1514 22),Z5303,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2504 u104 104),Z6202,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3265 63),(R Z6958 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4668 u106 106),Z7782,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1825 36),Z5647,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6426,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3517,Z7158,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R (R Z7336 u92 92) u104 104),(R u65 Z127 65)⟩,⟨(R u22 Z1096 22),(R Z5030 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2146,(R Z5851 u106 106),Z2146,Z2146⟩,⟨(R Z2990 u26 26),Z6698,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4148,(R (R Z7511 u88 88) u92 92),(R u65 Z449 65)⟩,⟨Z1364,(R Z5173 u106 106),Z1364,Z1364⟩,⟨Z2338,Z6083,Z2338,Z2338⟩,⟨Z3202,Z6846,Z3202,Z3202⟩⟩,⟨⟨Z716,Z4466,(R Z7680 u92 92),Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5459,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6242,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),Z7036,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z939,Z4712,(R Z7825 u104 104),Z939⟩,⟨(R u102 Z1900 102),(R Z5692 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2750,(R Z6491 u92 92),Z2750,Z2750⟩,⟨Z3581,(R Z7195 u104 104),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7233 u92 92),(R u65 Z19 65)⟩,⟨Z976,(R Z4920 u76 76),Z976,Z976⟩,⟨(R u102 Z1975 102),Z5739,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2837 127),Z6555,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R Z7407 u88 88),(R u65 Z232 65)⟩,⟨(R u22 Z1183 22),(R Z5052 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2229,Z5951,Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z6759,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4212,(R (R Z7547 u88 88) u104 104),(R u79 Z555 79)⟩,⟨(R Z1415 u26 26),Z5236,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2378,Z6135,Z2378,Z2378⟩,⟨Z3228,Z6906,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z745 79),(R Z4526 u106 106),Z7735,(R u79 Z745 79)⟩,⟨Z1659,Z5504,Z1659,Z1659⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6346,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3420,(R Z7094 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,Z7255,(R u1 Z37 1)⟩,⟨Z1037,(R (R Z4959 u76 76) u106 106),Z1037,Z1037⟩,⟨(R u36 Z2036 36),(R Z5820 u106 106),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2885 u52 52),Z6595,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4062 u76 76),Z7440,(R u79 (R u72 Z331 72) 79)⟩,⟨(R u90 Z1265 90),Z5100,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u36 Z2251 36),(R Z6004 u104 104),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u116 Z3111 116),(R Z6795 u88 88),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u15 Z631 15),Z4340,(R Z7612 u104 104),(R u15 Z631 15)⟩,⟨Z1494,Z5267,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6168,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6939 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4634,Z7759,(R u15 Z764 15)⟩,⟨Z1783,Z5626,Z1783,Z1783⟩,⟨(R u113 Z2634 113),(R Z6382 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,Z7133,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,Z7289,(R u65 Z69 65)⟩,⟨(R u22 Z1084 22),(R (R Z4995 u76 76) u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2131 u106 106),(R Z5838 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2956 113),Z6667,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,(R Z4112 u76 76),(R Z7491 u88 88),Z406⟩,⟨(R u90 Z1332 90),Z5144,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6050,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3175,(R Z6828 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z693,Z4428,(R Z7651 u92 92),Z693⟩,⟨(R u90 Z1527 90),Z5311,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2511 49),Z6211,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R Z6980 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4680,Z7789,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1833 36),Z5655,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2700,Z6446,Z2700,Z2700⟩,⟨Z3533,(R Z7174 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z139,Z3831,(R Z7346 u104 104),Z139⟩,⟨Z1130,(R Z5034 u76 76),Z1130,Z1130⟩,⟨Z2151,Z5856,Z2151,Z2151⟩,⟨(R u90 Z2998 90),Z6714,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z459,(R Z4164 u106 106),(R Z7517 u88 88),Z459⟩,⟨Z1382,(R Z5177 u106 106),Z1382,Z1382⟩,⟨Z2345,Z6094,Z2345,Z2345⟩,⟨Z3211,Z6851,Z3211,Z3211⟩⟩,⟨⟨Z721,Z4482,(R Z7687 u92 92),Z721⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5463,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6254,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3316,Z7048,Z3316,Z3316⟩⟩,⟨⟨Z949,Z4720,(R Z7832 u104 104),Z949⟩,⟨Z1911,Z5704,Z1911,Z1911⟩,⟨(R u22 Z2771 22),(R Z6506 u104 104),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3589,Z7200,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,Z7239,(R u65 Z23 65)⟩,⟨Z984,(R Z4926 u76 76),Z984,Z984⟩,⟨Z1980,Z5744,Z1980,Z1980⟩,⟨(R u127 Z2847 127),Z6564,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,Z7417,(R u65 Z239 65)⟩,⟨Z1189,Z5058,Z1189,Z1189⟩,⟨Z2238,Z5966,Z2238,Z2238⟩,⟨Z3075,Z6768,Z3075,Z3075⟩⟩,⟨⟨Z579,Z4236,(R Z7552 u88 88),Z579⟩,⟨Z1447,Z5244,Z1447,Z1447⟩,⟨(R u102 Z2389 102),(R Z6144 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3234 63),(R Z6910 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4536,(R Z7741 u104 104),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5508,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6358 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,(R Z7113 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,Z7263,(R u1 Z41 1)⟩,⟨(R Z1070 u86 86),(R Z4964 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,Z5824,Z2083,Z2083⟩,⟨Z2912,Z6611,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),(R Z4076 u76 76),Z7451,(R u79 Z341 79)⟩,⟨Z1273,(R Z5120 u106 106),Z1273,Z1273⟩,⟨Z2255,Z6012,Z2255,Z2255⟩,⟨(R u63 Z3127 63),(R Z6801 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4350,(R Z7634 u92 92),(R u79 Z647 79)⟩,⟨Z1499,(R Z5292 u106 106),Z1499,Z1499⟩,⟨Z2476,Z6182,Z2476,Z2476⟩,⟨(R u127 Z3256 127),(R Z6948 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4644,Z7768,(R u79 Z787 79)⟩,⟨(R Z1813 u100 100),(R Z5633 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2680 116),(R Z6387 u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3495,Z7141,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z7307 u88 88),(R u1 Z91 1)⟩,⟨(R u22 Z1088 22),(R (R Z5005 u76 76) u106 106),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2137,(R Z5843 u106 106),Z2137,Z2137⟩,⟨Z2966,Z6675,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z415 1),(R Z4120 u76 76),(R (R Z7501 u88 88) u92 92),(R u1 Z415 1)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z5165 u106 106),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2300,Z6063,Z2300,Z2300⟩,⟨Z3194,Z6834,Z3194,Z3194⟩⟩,⟨⟨Z697,Z4448,(R Z7658 u92 92),Z697⟩,⟨Z1536,Z5440,Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z6218,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),Z6990,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z888 u26 26),Z4692,(R Z7797 u104 104),(R Z888 u26 26)⟩,⟨Z1871,Z5660,Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R Z6455 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3543,Z7183,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3848,Z7357,(R u36 Z161 36)⟩,⟨Z1142,(R (R Z5038 u76 76) u106 106),Z1142,Z1142⟩,⟨Z2155,Z5863,Z2155,Z2155⟩,⟨(R u90 Z3009 90),Z6729,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4174,(R (R Z7524 u88 88) u104 104),(R Z484 u26 26)⟩,⟨(R Z1392 u92 92),Z5184,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2351,Z6103,Z2351,Z2351⟩,⟨Z3215,Z6870,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z727 15),Z4492,Z7695,(R u15 Z727 15)⟩,⟨Z1617,Z5486,Z1617,Z1617⟩,⟨(R u113 Z2539 113),(R Z6294 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3325,Z7063,Z3325,Z3325⟩⟩,⟨⟨Z960,Z4732,Z7844,Z960⟩,⟨(R u102 Z1957 102),Z5727,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2787 102),Z6514,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3596,(R Z7205 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,Z7243,(R u65 Z27 65)⟩,⟨Z999,(R Z4933 u76 76),Z999,Z999⟩,⟨Z2016,Z5748,Z2016,Z2016⟩,⟨Z2855,(R Z6574 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u72 Z275 72),Z3882,(R (R Z7427 u92 92) u104 104),(R u72 Z275 72)⟩,⟨(R u22 Z1197 22),Z5070,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2243,(R Z5984 u92 92),Z2243,Z2243⟩,⟨Z3094,(R Z6779 u88 88),Z3094,Z3094⟩⟩,⟨⟨Z587,Z4252,(R Z7557 u88 88),Z587⟩,⟨Z1470,Z5255,Z1470,Z1470⟩,⟨Z2401,Z6150,Z2401,Z2401⟩,⟨(R u63 Z3239 63),Z6916,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4544,(R Z7748 u104 104),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5597,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),(R Z6364 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3454,(R Z7121 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R Z7277 u104 104),(R u1 Z45 1)⟩,⟨Z1075,(R Z4983 u76 76),Z1075,Z1075⟩,⟨Z2105,Z5830,Z2105,Z2105⟩,⟨(R u49 Z2932 49),(R Z6640 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4092 u76 76),(R Z7469 u104 104),(R u72 Z380 72)⟩,⟨Z1287,Z5133,Z1287,Z1287⟩,⟨(R u36 Z2259 36),Z6027,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3152 127),(R Z6818 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4358,(R Z7641 u92 92),(R u79 Z658 79)⟩,⟨Z1504,(R Z5296 u106 106),Z1504,Z1504⟩,⟨Z2492,Z6195,Z2492,Z2492⟩,⟨(R u127 Z3260 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4656 u106 106),(R Z7776 u104 104),(R u79 Z794 79)⟩,⟨(R u36 Z1819 36),(R Z5637 u106 106),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 Z2688 116),(R Z6398 u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3503,(R Z7153 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R Z7315 u88 88),(R u65 Z116 65)⟩,⟨(R u22 Z1092 22),(R Z5009 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2142,(R Z5847 u106 106),Z2142,Z2142⟩,⟨Z2979,Z6687,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z440 65),Z4140,(R (R Z7506 u88 88) u92 92),(R u65 Z440 65)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5169,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2326,Z6070,Z2326,Z2326⟩,⟨Z3198,(R Z6841 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z710,Z4458,(R (R Z7671 u92 92) u104 104),Z710⟩,⟨(R u90 Z1545 90),Z5451,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2527 113),Z6230,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),Z7007,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z917,Z4700,Z7814,Z917⟩,⟨(R Z1894 u38 38),Z5681,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6476 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3561,(R Z7190 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3859,Z7383,(R (R Z191 u76 76) u100 100)⟩,⟨Z1167,(R Z5042 u76 76),Z1167,Z1167⟩,⟨Z2211,Z5870,Z2211,Z2211⟩,⟨(R u63 Z3025 63),Z6746,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4184,(R Z7529 u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨Z1401,Z5191,Z1401,Z1401⟩,⟨Z2358,Z6118,Z2358,Z2358⟩,⟨Z3220,Z6880,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z732 15),Z4500,Z7710,(R u15 Z732 15)⟩,⟨Z1627,(R Z5491 u106 106),Z1627,Z1627⟩,⟨(R u49 Z2547 49),Z6310,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,Z7081,Z3352,Z3352⟩⟩,⟨⟨Z966,(R Z4909 u76 76),Z966,Z966⟩,⟨(R u102 Z1967 102),Z5731,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2796 102),Z6530,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3616,(R Z7211 u88 88),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z7228 u92 92),(R u1 Z9 1)⟩,⟨Z972,(R Z4917 u76 76),Z972,Z972⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5736 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z2823 63),Z6548,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,(R Z7402 u88 88),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),(R Z5049 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2219,Z5931,Z2219,Z2219⟩,⟨(R u127 Z3051 127),Z6753,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4204,(R (R Z7539 u88 88) u104 104),(R u15 Z531 15)⟩,⟨Z1412,Z5219,Z1412,Z1412⟩,⟨(R Z2369 u38 38),Z6131,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3225,Z6902,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z742 79),Z4512,Z7726,(R u79 Z742 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5499,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6334,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3415,(R Z7090 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,Z7251,(R u65 Z32 65)⟩,⟨Z1023,(R Z4954 u76 76),Z1023,Z1023⟩,⟨(R Z2028 u104 104),(R Z5817 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2882 u52 52),Z6584,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z300,(R Z4050 u76 76),Z7435,Z300⟩,⟨(R Z1260 u26 26),Z5097,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2248,Z5995,Z2248,Z2248⟩,⟨(R u116 Z3105 116),Z6791,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z618,Z4326,(R Z7566 u88 88),Z618⟩,⟨Z1482,Z5264,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6162,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),Z6935,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4624 u106 106),Z7754,(R u15 Z759 15)⟩,⟨(R u36 Z1770 36),Z5605,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6375 u88 88) u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3463,(R Z7130 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,Z7283,(R u65 Z66 65)⟩,⟨(R u22 Z1081 22),(R Z4988 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2122,Z5835,Z2122,Z2122⟩,⟨(R u113 Z2952 113),Z6658,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),(R Z4106 u76 76),Z7481,(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u90 Z1323 90),Z5140,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6038,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3164 127),(R Z6824 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,Z4368,(R Z7647 u92 92),Z688⟩,⟨(R u22 Z1515 22),Z5304,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2505 u104 104),Z6203,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3266 63),(R Z6971 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4672 u106 106),Z7783,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1827 36),Z5648,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6430,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3527,Z7165,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R Z7338 u92 92),(R u65 Z128 65)⟩,⟨(R u22 Z1097 22),(R Z5031 u76 76),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2147,Z5853,Z2147,Z2147⟩,⟨(R Z2991 u26 26),Z6699,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4158,(R Z7512 u88 88),(R u65 Z450 65)⟩,⟨Z1366,(R Z5174 u106 106),Z1366,Z1366⟩,⟨Z2342,Z6084,Z2342,Z2342⟩,⟨Z3203,Z6847,Z3203,Z3203⟩⟩,⟨⟨Z717,Z4468,(R Z7681 u92 92),Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5460,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6246 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),Z7038,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z940,Z4714,(R Z7826 u104 104),Z940⟩,⟨(R u102 Z1901 102),Z5693,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2753,Z6494,Z2753,Z2753⟩,⟨Z3582,Z7196,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7234 u92 92),(R u65 Z20 65)⟩,⟨Z978,(R Z4922 u76 76),Z978,Z978⟩,⟨(R (R u102 Z1976 102) u104 104),Z5740,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2840 127),Z6556,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7409 u88 88),(R u65 Z233 65)⟩,⟨(R u22 Z1184 22),(R Z5053 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2230,Z5959,Z2230,Z2230⟩,⟨(R u127 Z3062 127),Z6762,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4224,(R (R Z7548 u88 88) u104 104),(R u79 Z556 79)⟩,⟨(R Z1416 u26 26),Z5239,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u102 Z2382 102),Z6136,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3229,Z6907,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z746 79),(R Z4528 u106 106),Z7736,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5505,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),Z6347,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3432,(R Z7108 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3706,Z7256,(R u1 Z38 1)⟩,⟨Z1049,(R Z4960 u76 76),Z1049,Z1049⟩,⟨Z2038,(R Z5821 u106 106),Z2038,Z2038⟩,⟨(R u116 Z2886 116),Z6597,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4064 u76 76),Z7442,(R u79 (R u72 Z334 72) 79)⟩,⟨(R u90 Z1267 90),Z5101,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2252,Z6007,Z2252,Z2252⟩,⟨(R u116 Z3114 116),(R Z6796 u88 88),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4342 u106 106),(R Z7616 u104 104),(R u15 Z634 15)⟩,⟨Z1495,(R Z5285 u106 106),Z1495,Z1495⟩,⟨Z2454,Z6170,Z2454,Z2454⟩,⟨(R u127 Z3253 127),Z6941,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4636,Z7761,(R u15 Z765 15)⟩,⟨Z1808,Z5628,Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z6383 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,Z7135,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,Z7292,(R u65 Z70 65)⟩,⟨(R u22 Z1085 22),(R Z4999 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2133 u106 106),(R Z5839 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2958 113),Z6670,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4114 u76 76),(R (R Z7494 u88 88) u104 104),(R u1 Z408 1)⟩,⟨(R u90 Z1333 90),Z5145,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6054 u92 92),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3177,Z6829,Z3177,Z3177⟩⟩,⟨⟨Z694,Z4438,(R (R Z7653 u92 92) u104 104),Z694⟩,⟨Z1529,Z5432,Z1529,Z1529⟩,⟨(R u49 Z2512 49),Z6214,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3270 63),Z6982,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4684,Z7790,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1836 36),(R Z5656 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2706 49),Z6447,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R Z7176 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3832,Z7348,Z141⟩,⟨Z1135,(R Z5035 u76 76),Z1135,Z1135⟩,⟨Z2152,Z5857,Z2152,Z2152⟩,⟨Z3002,(R Z6717 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z472,Z4168,(R Z7518 u88 88),Z472⟩,⟨(R Z1388 u92 92),Z5178,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2347,Z6098,Z2347,Z2347⟩,⟨Z3212,Z6852,Z3212,Z3212⟩⟩,⟨⟨Z722,Z4484,(R Z7690 u104 104),Z722⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5481 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6286,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z7051,Z3317,Z3317⟩⟩,⟨⟨Z950,Z4724,Z7833,Z950⟩,⟨Z1923,Z5706,Z1923,Z1923⟩,⟨(R Z2774 u38 38),Z6510,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3591,Z7201,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,Z7240,(R u65 Z24 65)⟩,⟨Z987,(R Z4929 u76 76),Z987,Z987⟩,⟨Z1989,Z5745,Z1989,Z1989⟩,⟨(R u127 Z2849 127),Z6566,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,Z3879,Z7422,Z244⟩,⟨Z1191,Z5062,Z1191,Z1191⟩,⟨Z2240,Z5970,Z2240,Z2240⟩,⟨Z3087,(R Z6772 u104 104),Z3087,Z3087⟩⟩,⟨⟨Z580,Z4240,(R Z7553 u88 88),Z580⟩,⟨Z1452,Z5245,Z1452,Z1452⟩,⟨Z2390,Z6146,Z2390,Z2390⟩,⟨(R u63 Z3235 63),Z6912,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4538,Z7742,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5587,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),(R Z6359 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3439,(R Z7116 u92 92),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z7270,(R u1 Z42 1)⟩,⟨(R Z1071 u86 86),(R Z4965 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2084,Z5826,Z2084,Z2084⟩,⟨(R u49 Z2914 49),Z6627,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4078 u76 76),Z7452,(R u79 Z343 79)⟩,⟨Z1274,Z5125,Z1274,Z1274⟩,⟨(R u36 Z2256 36),Z6015,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3128 63),(R Z6802 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4352,(R (R Z7636 u92 92) u104 104),(R u79 Z648 79)⟩,⟨Z1500,(R Z5293 u106 106),Z1500,Z1500⟩,⟨Z2477,(R Z6186 u92 92),Z2477,Z2477⟩,⟨(R u127 Z3257 127),(R Z6949 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4648,(R Z7769 u104 104),(R u79 Z788 79)⟩,⟨(R Z1814 u100 100),(R Z5634 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2682 116),(R Z6388 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3496,Z7144,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R (R Z7308 u88 88) u92 92),(R u1 Z92 1)⟩,⟨(R u22 Z1089 22),(R Z5006 u76 76),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2138,(R Z5844 u106 106),Z2138,Z2138⟩,⟨Z2968,Z6682,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z426 1),Z4124,(R (R Z7502 u88 88) u92 92),(R u1 Z426 1)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5166,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2312,Z6064,Z2312,Z2312⟩,⟨Z3195,Z6837,Z3195,Z3195⟩⟩,⟨⟨Z702,Z4452,(R Z7659 u92 92),Z702⟩,⟨(R u90 Z1538 90),Z5441,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2524 49),Z6220,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),Z6996,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u90 Z904 90),Z4694,(R Z7802 u104 104),(R u90 Z904 90)⟩,⟨Z1885,Z5661,Z1885,Z1885⟩,⟨(R u113 Z2732 113),(R Z6460 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,Z7186,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3849,Z7358,(R Z162 u8 8)⟩,⟨Z1151,(R (R Z5039 u76 76) u106 106),Z1151,Z1151⟩,⟨Z2156,Z5864,Z2156,Z2156⟩,⟨(R Z3012 u106 106),Z6731,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z485 u26 26),Z4176,(R Z7525 u88 88),(R Z485 u26 26)⟩,⟨Z1393,Z5186,Z1393,Z1393⟩,⟨Z2352,Z6106,Z2352,Z2352⟩,⟨Z3217,Z6873,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z728 15),Z4494,Z7696,(R u15 Z728 15)⟩,⟨Z1618,Z5487,Z1618,Z1618⟩,⟨(R u113 Z2540 113),Z6298,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,(R Z7075 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z961,(R Z4904 u76 76),Z7845,Z961⟩,⟨(R u102 Z1958 102),Z5728,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2790,Z6518,Z2790,Z2790⟩,⟨Z3613,(R Z7206 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,Z7244,(R u65 Z28 65)⟩,⟨(R u116 Z1000 116),(R Z4934 u76 76),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2022,Z5749,Z2022,Z2022⟩,⟨Z2859,(R Z6576 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z3883,(R Z7429 u92 92),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1200,Z5089,Z1200,Z1200⟩,⟨(R u36 Z2244 36),Z5986,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3095 u52 52),(R Z6781 u92 92),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z588,Z4318,(R Z7559 u88 88),Z588⟩,⟨Z1471,Z5260,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6151,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6918 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4546,(R Z7749 u104 104),(R u79 Z754 79)⟩,⟨Z1712,Z5600,Z1712,Z1712⟩,⟨(R u49 Z2610 49),(R Z6366 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,Z7123,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z7278,(R u65 Z62 65)⟩,⟨(R u22 Z1077 22),(R (R Z4984 u76 76) u106 106),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2107,Z5831,Z2107,Z2107⟩,⟨(R u113 Z2940 113),(R Z6652 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z4096 u76 76) u106 106),(R Z7472 u104 104),(R u72 Z390 72)⟩,⟨(R u90 Z1319 90),Z5134,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u36 Z2260 36),Z6030,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3153 127),(R Z6819 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4360,(R Z7642 u92 92),(R u79 Z659 79)⟩,⟨(R u22 Z1508 22),(R Z5297 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2493,Z6196,Z2493,Z2493⟩,⟨(R u127 Z3261 127),(R Z6953 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z811,(R Z4658 u106 106),(R Z7777 u104 104),Z811⟩,⟨(R u36 Z1820 36),Z5638,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u116 Z2691 116),(R Z6399 u88 88),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3505,(R Z7154 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R Z7318 u88 88),(R u65 Z117 65)⟩,⟨(R u22 Z1093 22),(R Z5010 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2143,(R Z5848 u106 106),Z2143,Z2143⟩,⟨(R Z2987 u26 26),Z6694,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4142,(R (R Z7507 u88 88) u92 92),(R u65 Z441 65)⟩,⟨Z1341,Z5170,Z1341,Z1341⟩,⟨Z2327,Z6078,Z2327,Z2327⟩,⟨Z3199,Z6842,Z3199,Z3199⟩⟩,⟨⟨Z711,Z4460,(R Z7673 u92 92),Z711⟩,⟨(R Z1550 u86 86),Z5453,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2528 113),Z6231,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),(R Z7017 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z922,Z4704,(R Z7819 u104 104),Z922⟩,⟨(R Z1896 u38 38),Z5683,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6479 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,Z7191,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z194,Z3860,Z7391,Z194⟩,⟨Z1168,(R Z5043 u76 76),Z1168,Z1168⟩,⟨Z2212,Z5883,Z2212,Z2212⟩,⟨(R u63 Z3037 63),Z6748,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,Z4186,(R Z7530 u88 88),Z512⟩,⟨Z1402,Z5211,Z1402,Z1402⟩,⟨Z2360,(R Z6122 u92 92),Z2360,Z2360⟩,⟨Z3221,Z6884,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z734 15),Z4502,(R Z7713 u104 104),(R u15 Z734 15)⟩,⟨Z1628,(R Z5492 u106 106),Z1628,Z1628⟩,⟨(R u49 Z2548 49),Z6312,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,(R (R Z7083 u88 88) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z967,(R Z4910 u76 76),Z967,Z967⟩,⟨(R u102 Z1968 102),(R Z5732 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2801 u86 86),Z6535,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3617,(R Z7213 u88 88),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34365 ok34365)
