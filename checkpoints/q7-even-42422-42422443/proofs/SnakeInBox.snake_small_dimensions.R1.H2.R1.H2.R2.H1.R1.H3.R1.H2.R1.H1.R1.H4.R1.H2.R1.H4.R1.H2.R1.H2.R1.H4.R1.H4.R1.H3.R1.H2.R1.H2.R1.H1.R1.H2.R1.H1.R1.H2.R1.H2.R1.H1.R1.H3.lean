import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s30934 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94568939094040) (lf 90117) (lf 90117)) (node (lf 3825606697) (lf 102266258800686) (lf 3825606697) (lf 3825606697)) (node (lf 1513271052884099088) (lf 6936642381429482881036) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 139104933028083) (lf 945863679390810160) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476885643) (lf 1116999922454822970) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672361) (lf 909804096918732812) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 1062926485121794060) (lf 135804250415303) (lf 135804250415303)) (node (lf 68726792364093) (lf 846777891995222072) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1946361877) (lf 6862972500923845558288) (lf 1946361877) (lf 1946361877)) (node (lf 16711622825) (lf 122608834625584) (lf 16711622825) (lf 16711622825)) (node (lf 1876163) (lf 882786896194338836) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 1098986069003206724) (lf 3375385) (lf 3375385))) (node (node (lf 121508719730837) (lf 9150368772665060474908) (lf 121508719730837) (lf 121508719730837)) (node (lf 15369543813) (lf 990900776048754758) (lf 15369543813) (lf 15369543813)) (node (lf 13429788191944845590572) (lf 118758664699946) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260753))) (node (node (node (lf 1597579) (lf 878296495806578716) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 113261912113206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605092909203) (lf 765688907835981836) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 6979977264) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720901) (lf 1135024766928781398) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089971177395601554) (lf 1004400583371014164) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16644776148) (lf 6936741465019331723284) (lf 16644776148) (lf 16644776148)) (node (lf 139104664395965) (lf 101162049732664) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838921751) (lf 119856431841296) (lf 5838921751) (lf 5838921751)) (node (lf 1126003273486450858) (lf 1004413779524010034) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7047258181) (lf 81370840432660) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 1062968272603676742) (lf 3260709) (lf 3260709))) (node (node (lf 778263) (lf 138548935098396) (lf 778263) (lf 778263)) (node (lf 7047094341) (lf 1062960569982378058) (lf 7047094341) (lf 7047094341)) (node (lf 7584210991) (lf 846770195413827626) (lf 7584210991) (lf 7584210991)) (lf 3277149))) (node (node (node (lf 13221666949) (lf 963877533915988008) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 116562057658446) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135043605) (lf 801717704855011340) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466164280) (lf 828760193340211250) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745239183) (lf 756683904919994384) (lf 11745239183) (lf 11745239183)) (node (lf 7852204053) (lf 1004423673115541524) (lf 7852204053) (lf 7852204053)) (node (lf 51133398294557) (lf 1098959680723877908) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 891816085681651772) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 819749693805658136) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 882808887433527356) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 891803990382477350) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 134154915053648) (lf 3424565) (lf 3424565))) (node (node (lf 2214797329) (lf 116559507521576) (lf 2214797329) (lf 2214797329)) (node (lf 15906463941) (lf 134155384815696) (lf 15906463941) (lf 15906463941)) (node (lf 62129454063665) (lf 1062942977796210730) (lf 62129454063665) (lf 62129454063665)) (lf 3408241))) (node (node (node (lf 9664774276) (lf 13087653934) (lf 9664774276) (lf 9664774276)) (node (lf 96218744414351) (lf 138552827412566) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771093) (lf 8707709956493916209164) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389615707) (lf 945853783786258482) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715085) (lf 8855139796094808195088) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418983) (lf 122606955397162) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353181) (lf 7748461254658811691028) (lf 16980353181) (lf 16980353181)) (node (lf 17249050865) (lf 990910677894529084) (lf 17249050865) (lf 17249050865))) (node (node (lf 85835946946058649289785356) (lf 14362001432) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17181409464) (lf 122610043617348) (lf 17181409464) (lf 17181409464)) (node (lf 7181262891) (lf 8707745999584586399782) (lf 7181262891) (lf 7181262891)) (lf 3260741)) (node (node (lf 100617059377319) (lf 113261241024556) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523139655) (lf 134154915053663) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 118759604289584) (lf 16577896691) (lf 16577896691)) (lf 3441021)))) (node (node (node (node (lf 9518817189505810874372) (lf 102265520603160) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 12349415590) (lf 113261375242286) (lf 12349415590) (lf 12349415590)) (node (lf 102157552558725185994768402) (lf 972858892767887372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028053) (lf 1062957271447273520) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1155085) (lf 13826023502) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126824) (lf 945832893937762316) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 118211661586583) (lf 118756651892748) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792886373586534460) (lf 882806687403638840) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 83418980732527781374738436) (lf 9297942718657935556624) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94902964506261946789871642) (lf 122609640030256) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892547) (lf 7453376399873705295892) (lf 1892547) (lf 1892547)) (node (lf 3522841) (lf 1062968272469459012) (lf 3522841) (lf 3522841))) (node (node (lf 8117414157133615939732) (lf 8855274910680699322396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687948871) (lf 1062958370959122502) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726061) (lf 1098971775351783466) (lf 15906726061) (lf 15906726061)) (lf 3227987))) (node (node (node (lf 1089541) (lf 878301993364799516) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 131953610063926) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206032956583854226) (lf 9002776796880513089548) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 1098993765584617520) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537279629) (lf 1117012567442522202) (lf 10537279629) (lf 10537279629)) (node (lf 466995) (lf 1004410478975811604) (lf 466995) (lf 466995)) (node (lf 67626206978123) (lf 8707628896098669903892) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513900345000124) (lf 118759604682808) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429642887) (lf 138548129792016) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 97863514972210) (lf 1548349) (lf 1548349)) (node (lf 893029) (lf 9002956945263654748180) (lf 893029) (lf 893029)) (node (lf 3227943) (lf 118760812445770) (lf 3227943) (lf 3227943))) (node (node (lf 1319055) (lf 7600833269868454576168) (lf 1319055) (lf 1319055)) (node (lf 12175256455500754599946) (lf 115455096930384) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 882798990822244394) (lf 16175194319) (lf 16175194319)) (lf 3162467))) (node (node (node (lf 1171591) (lf 819749701120606252) (lf 1171591) (lf 1171591)) (node (lf 103915460059277) (lf 136353267253326) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530389) (lf 6936804511016068513804) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775554745) (lf 9002839868166017318962) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745222791) (lf 837748699420622864) (lf 11745222791) (lf 11745222791)) (node (lf 958485) (lf 1062972117538930708) (lf 958485) (lf 958485)) (node (lf 1567303803656110108) (lf 7305712375291212873748) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2056439) (lf 909830484191166524) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 11543085080) (lf 14698127515) (lf 14698127515)) (node (lf 12684992669) (lf 103361073111100) (lf 12684992669) (lf 12684992669)) (node (lf 15503777959) (lf 1098969576328527910) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 129749620686928) (lf 3424567) (lf 3424567))) (node (node (lf 1368227) (lf 131952670539816) (lf 1368227) (lf 1368227)) (node (lf 15906463885) (lf 115455701016658) (lf 15906463885) (lf 15906463885)) (node (lf 111225898279995991998988336) (lf 1062942977796407338) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3277173))) (node (node (node (lf 11275468932) (lf 12215148598) (lf 11275468932) (lf 11275468932)) (node (lf 96218677297294) (lf 136355548954736) (lf 96218677297294) (lf 96218677297294)) (node (lf 134704470204565) (lf 8117450174931155845132) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599019) (lf 1062947375842721842) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 7600815242275805528080) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685179542) (lf 93464864358442) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778327) (lf 8707691946493453205524) (lf 778327) (lf 778327)) (node (lf 2105585) (lf 8707854098070271393852) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736230924) (lf 16912449560) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1597507) (lf 1062957271447494724) (lf 1597507) (lf 1597507)) (node (lf 15906726059) (lf 1098969576328790054) (lf 15906726059) (lf 15906726059)) (lf 3424585)) (node (node (lf 127005875314855) (lf 8855401020266358947884) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717255) (lf 1062970465587028060) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 882808885621522480) (lf 16577880243) (lf 16577880243)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 117660831105048) (lf 1335429) (lf 1335429)) (node (lf 10994736881380184383498) (lf 119858445107246) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 120410953392339) (lf 747674510937079820) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863588) (lf 108858631045168) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887652997286160605194) (lf 981901280086278228) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1466419) (lf 990868890211549196) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 9003074034455920082956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067180221) (lf 8707746009480191049784) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 954848892909928580) (lf 102264245534736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648939) (lf 14966128688) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 9002902902068126203924) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 9003074065242245660740) (lf 3522845) (lf 3522845))) (node (node (lf 270363) (lf 116558702215196) (lf 270363) (lf 270363)) (node (lf 1035945575865442498) (lf 111057050402890) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091565) (lf 9002812842170206535722) (lf 139104396091565) (lf 139104396091565)) (lf 3359063))) (node (node (node (lf 172037) (lf 10940022812) (lf 172037) (lf 172037)) (node (lf 59926672416811) (lf 113262180548666) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327672045651) (lf 882782497342357516) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 134154915053616) (lf 16577781943) (lf 16577781943))) (node (node (lf 11611119757) (lf 16644595832) (lf 11611119757) (lf 11611119757)) (node (lf 417813) (lf 1004413777510744084) (lf 417813) (lf 417813)) (node (lf 138003542139083) (lf 846758097833033748) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 1098979471933636664) (lf 1056891) (lf 1056891))) (node (node (lf 1261025489527685140) (lf 10469212184) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 33539064438813) (lf 882806688410271800) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 1098997066267262996) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 9003074068540780544074) (lf 3359023) (lf 3359023))) (node (node (lf 1826971) (lf 95668786282536) (lf 1826971) (lf 1826971)) (node (lf 14698537163) (lf 120952655151184) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 8707755008982864412714) (lf 16040911055) (lf 16040911055)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 981891932693938220) (lf 11208351879) (lf 11208351879)) (node (lf 103365704237196) (lf 9298140914424935563348) (lf 103365704237196) (lf 103365704237196)) (node (lf 134704470319301) (lf 828739304229896204) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641107641) (lf 846774593460338738) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 26939175854093) (lf 1116971880478343184) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 1004403883113906214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766869) (lf 801722104512135188) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 945859281344397372) (lf 2023647) (lf 2023647))) (node (node (lf 14698111115) (lf 1080959575597105176) (lf 14698111115) (lf 14698111115)) (node (lf 1135011022429847708) (lf 1004411581708681284) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7584161833) (lf 8707664934791293583398) (lf 7584161833) (lf 7584161833)) (node (lf 3391803) (lf 1098997070428012626) (lf 3391803) (lf 3391803))) (node (node (lf 368645) (lf 9298239969427482083368) (lf 368645) (lf 368645)) (node (lf 15906611341) (lf 1098993765584724050) (lf 15906611341) (lf 15906611341)) (node (lf 140753663541484) (lf 882803388063301680) (lf 140753663541484) (lf 140753663541484)) (lf 3424633))) (node (node (node (lf 5033271307) (lf 1135007172595253302) (lf 5033271307) (lf 5033271307)) (node (lf 1071952929991475342) (lf 1004393985764278284) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9002984002601856041108) (lf 8707754992490189996044) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315707) (lf 1062968271261499442) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 9297915697060171284496) (lf 14161191059) (lf 14161191059)) (node (lf 8120639543) (lf 122606955855914) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 7453331363877431509012) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 972886384317087812) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186381) (lf 7600815248872875294748) (lf 103914386186381) (lf 103914386186381)) (node (lf 1614019) (lf 909835982755938374) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 9003074048749571244070) (lf 16846250155) (lf 16846250155)) (lf 3244363)) (node (node (lf 8486285992611741450374) (lf 136350985551916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 999912930287337614) (lf 134148204068959) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 945859281344233520) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 136352529055768) (lf 1335431) (lf 1335431)) (node (lf 102815948431499) (lf 9150666020136072118318) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410819158163) (lf 6936741460621285212172) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982748884) (lf 1098989367538040880) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 95117487743115) (lf 1135023667417153620) (lf 95117487743115) (lf 95117487743115)) (node (lf 133602945163411) (lf 1098955282677751820) (lf 133602945163411) (lf 133602945163411)) (node (lf 14564376788) (lf 9002758786880050085908) (lf 14564376788) (lf 14564376788)) (node (lf 141304224653533) (lf 891813888269008952) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 116558702747780) (lf 116557896908816) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393259) (lf 134155384815664) (lf 138001394393259) (lf 138001394393259)) (node (lf 8929278100447367282850) (lf 9002920916466635718676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 1098987168514834502) (lf 3490079) (lf 3490079))) (node (node (lf 221207) (lf 117658213859356) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 122610043666506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484269) (lf 7231970447087142141994) (lf 16980484269) (lf 16980484269)) (lf 3539287))) (node (node (node (lf 1220741) (lf 1135014318951071772) (lf 1220741) (lf 1220741)) (node (lf 59926403964941) (lf 131953878499386) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158293) (lf 990868890009862156) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 129749620686896) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5301739535) (lf 1117024662070427760) (lf 5301739535) (lf 5301739535)) (node (lf 4094107669) (lf 1004418175557320724) (lf 4094107669) (lf 4094107669)) (node (lf 9224371956933029609626) (lf 118757188304916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 972885284268572732) (lf 1007735) (lf 1007735))) (node (node (lf 1261038684137005076) (lf 783718697226534936) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8389107741) (lf 101161445752888) (lf 8389107741) (lf 8389107741)) (node (lf 7047274567) (lf 1062930883168501780) (lf 7047274567) (lf 7047274567)) (node (lf 3244337) (lf 1098993765584617552) (lf 3244337) (lf 3244337))) (node (node (lf 999887088542466190) (lf 102265856147496) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14698504331) (lf 129749620613200) (lf 14698504331) (lf 14698504331)) (node (lf 1974385) (lf 9002920928561263624234) (lf 1974385) (lf 1974385)) (lf 3309933))) (node (node (node (lf 13356032135) (lf 1116987276527599660) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 9298239993616737894484) (lf 1433647) (lf 1433647)) (node (lf 134705007239381) (lf 7305757406889440149516) (lf 134705007239381) (lf 134705007239381)) (node (lf 9445854497302812229816) (lf 972885283597484082) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 44533509398541) (lf 6420169578360718196752) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802102669491) (lf 91265841102886) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766813) (lf 7231952420594004721684) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 1062952873400860732) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537050976269) (lf 12482723864) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685090977) (lf 122608700489796) (lf 12685090977) (lf 12685090977)) (node (lf 7449976939) (lf 846767994779959334) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 1099008065946943596) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 9297942734051098345516) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137682572) (lf 14496366687) (lf 129757137682572) (lf 129757137682572)) (node (lf 17181843692) (lf 1098976173398310960) (lf 17181843692) (lf 17181843692)) (lf 3219847))) (node (node (node (lf 11476770955) (lf 12483584058) (lf 11476770955) (lf 11476770955)) (node (lf 26941189333009) (lf 882782499154460684) (lf 26941189333009) (lf 26941189333009)) (node (lf 12618104422856248573974) (lf 945832893065330700) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 9003074055346641010738) (lf 2072701) (lf 2072701))) (node (node (lf 14161240211) (lf 8855211853688846254096) (lf 14161240211) (lf 14161240211)) (node (lf 66524279021593) (lf 103360468844592) (lf 66524279021593) (lf 66524279021593)) (node (lf 13060808272824844976194) (lf 846758100785922068) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3326221) (lf 118760409792580) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682645) (lf 94568469331996) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 945864779774967878) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 882798990016774186) (lf 68727060930605) (lf 68727060930605)) (lf 3440975)) (node (node (lf 3288670247) (lf 9298276000423524368428) (lf 3288670247) (lf 3288670247)) (node (lf 7583965263) (lf 6272559594774731063308) (lf 7583965263) (lf 7583965263)) (node (lf 8389599349) (lf 1062952873400696880) (lf 8389599349) (lf 8389599349)) (lf 13087408144))))) (node (node (node (node (node (lf 548869) (lf 107213926793240) (lf 548869) (lf 548869)) (node (lf 7046832169) (lf 8855274920576303972398) (lf 7046832169) (lf 7046832169)) (node (lf 50033618231379) (lf 7231790286609372577804) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320661) (lf 118760409694256) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13624369291) (lf 1135009371618508858) (lf 13624369291) (lf 13624369291)) (node (lf 62125695672337) (lf 1004413776973873164) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441649815) (lf 1098955282677628940) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658419772) (lf 8707709980683172020280) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 46731190542357) (lf 95667175669776) (lf 46731190542357) (lf 46731190542357)) (node (lf 136351858475176) (lf 122609103093808) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876131) (lf 972885281584218132) (lf 1876131) (lf 1876131)) (node (lf 3408153) (lf 972892981386952772) (lf 3408153) (lf 3408153))) (node (node (lf 121508719730829) (lf 100066027552796) (lf 121508719730829) (lf 121508719730829)) (node (lf 1026937276495052932) (lf 1004423676470984774) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788193594314358828) (lf 990885382684278826) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3293521))) (node (node (node (lf 1335443) (lf 783715955829489692) (lf 1335443) (lf 1335443)) (node (lf 8633913991695816810658) (lf 116560447045686) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929206034056162730178) (lf 972870987395973132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 129749620490288) (lf 16712130803) (lf 16712130803))) (node (node (lf 95117487743109) (lf 14631067738) (lf 95117487743109) (lf 95117487743109)) (node (lf 1089973376418857106) (lf 828743701672427540) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1794139) (lf 7453250299084138692628) (lf 1794139) (lf 1794139)) (node (lf 139104127525053) (lf 1098979471933440056) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12282159251) (lf 8855419019271705673744) (lf 12282159251) (lf 12282159251)) (node (lf 1126003273486450842) (lf 97862910869554) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 860261) (lf 1062930883168305172) (lf 860261) (lf 860261)) (node (lf 3309861) (lf 1098997069622706246) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614215221262) (lf 9298239962830412316700) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 180326886932550) (lf 1062972121162809418) (lf 180326886932550) (lf 180326886932550)) (node (lf 7449731119) (lf 8707709972986590625834) (lf 7449731119) (lf 7449731119)) (lf 3293533))) (node (node (node (lf 1105927) (lf 11275624488) (lf 1105927) (lf 1105927)) (node (lf 4094009357) (lf 117661569302606) (lf 4094009357) (lf 4094009357)) (node (lf 121510599237843) (lf 801717706465624076) (lf 121510599237843) (lf 121510599237843)) (node (lf 13872528070710259417144) (lf 972878686527619122) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892722831) (lf 774698303697911824) (lf 13892722831) (lf 13892722831)) (node (lf 499733) (lf 81370840555540) (lf 499733) (lf 499733)) (node (lf 68725718605853) (lf 6789203541226405904404) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 972886383780216892) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 927836086473162776) (lf 10537361555) (lf 10537361555)) (node (lf 103916399599773) (lf 1004411581171810364) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040911015) (lf 91264834207782) (lf 16040911015) (lf 16040911015)) (node (lf 3506485) (lf 120953259130960) (lf 3506485) (lf 3506485))) (node (node (lf 10805813393) (lf 117659019165736) (lf 10805813393) (lf 10805813393)) (node (lf 13624713357) (lf 118761349439570) (lf 13624713357) (lf 13624713357)) (node (lf 111225898279995991999184976) (lf 1098971775352045610) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3441009))) (node (node (node (lf 92368641507460) (lf 878304194132918326) (lf 92368641507460) (lf 92368641507460)) (node (lf 131403384971431) (lf 131956025983066) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206597) (lf 9002857861673805905932) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389615675) (lf 118759201833010) (lf 8389615675) (lf 8389615675))) (node (node (lf 87970662170764) (lf 9297861653864642740240) (lf 87970662170764) (lf 87970662170764)) (node (lf 828762948696850582) (lf 882798991828877354) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1135028616763703452) (lf 972878684514353172) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105597) (lf 118759873118268) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736280084) (lf 14630469656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750106329248) (lf 990899676537126980) (lf 140750106329248) (lf 140750106329248)) (node (lf 16040960235) (lf 891803992664358950) (lf 16040960235) (lf 16040960235)) (lf 3293509)) (node (node (lf 96218610196615) (lf 116559775957036) (lf 96218610196615) (lf 96218610196615)) (node (lf 43435743043599) (lf 134155385634932) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 101162049536048) (lf 16846332147) (lf 16846332147)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 107214866432024) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 116559910174766) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 666609717644263436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641205973) (lf 1098986069003108400) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 24740957921293) (lf 1117005970372755534) (lf 24740957921293) (lf 24740957921293)) (node (lf 91882494582086001678942224) (lf 1004418175020449804) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571270) (lf 1062968268711362572) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245805) (lf 7748515317645549535288) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 117108525670547) (lf 100065222246416) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550665770) (lf 14496292912) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892515) (lf 891794095449096212) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 1098997069488488516) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615939724) (lf 9297996768450533867548) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023109831) (lf 1062972120894373958) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 6936777505910978658346) (lf 16175177957) (lf 16175177957)) (lf 3277139))) (node (node (node (lf 1409392645) (lf 837759151358033948) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (node (lf 8929206034056095482002) (lf 801717702841729036) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 120960775323696) (lf 16577880279) (lf 16577880279))) (node (node (lf 11611021453) (lf 16107462768) (lf 11611021453) (lf 11611021453)) (node (lf 3825623061) (lf 891794096455729172) (lf 3825623061) (lf 3825623061)) (node (lf 121510733439179) (lf 9002776801278559600660) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513899808129212) (lf 1062968271664152632) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429905047) (lf 9150666003643397701648) (lf 14429905047) (lf 14429905047)) (node (lf 4094124077) (lf 122607492726834) (lf 4094124077) (lf 4094124077)) (node (lf 7852564549) (lf 990910675210174484) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 111057654382666) (lf 3309863) (lf 3309863))) (node (node (lf 1826977) (lf 94569274638376) (lf 1826977) (lf 1826977)) (node (lf 12175328513094792527882) (lf 122609640030288) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 972885283060613162) (lf 16175194287) (lf 16175194287)) (lf 3228003))) (node (node (node (lf 1237127) (lf 837764099630121004) (lf 1237127) (lf 1237127)) (node (lf 130304812884139) (lf 138552290541646) (lf 130304812884139) (lf 130304812884139)) (node (lf 121510330785989) (lf 7231952416195958210572) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775325369) (lf 7231970451485188653106) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13892706439) (lf 954842291477086224) (lf 13892706439) (lf 13892706439)) (node (lf 11363716799950966112276) (lf 1098959680724262932) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1567320846287716380) (lf 801722102901522452) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056431) (lf 972888582803505212) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 1080958476085461016) (lf 12550627475) (lf 12550627475)) (node (lf 16980091053) (lf 122608163815484) (lf 16980091053) (lf 16980091053)) (node (lf 1108016365720617126) (lf 6936777503711955402790) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506487) (lf 134148204068944) (lf 3506487) (lf 3506487))) (node (node (lf 1400995) (lf 136350717116456) (lf 1400995) (lf 1400995)) (node (lf 15906611397) (lf 122609640210514) (lf 15906611397) (lf 15906611397)) (node (lf 111225898279995991730552880) (lf 9003074050948594499626) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3252619))) (node (node (node (lf 1138699) (lf 13087719478) (lf 1138699) (lf 1138699)) (node (lf 130853629149350) (lf 138554572243056) (lf 130853629149350) (lf 130853629149350)) (node (lf 9003002018649834406084) (lf 8707745985290935238668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980599003) (lf 1098976173398556722) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 92368640737296) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 118758665084970) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778319) (lf 9002839851673342902292) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 9003002003250161090620) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 1117024657037197336) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 1062972120760156228) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 118758396723238) (lf 16040943819) (lf 16040943819)) (lf 3490121)) (node (node (lf 100617059360903) (lf 119858310889516) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 1098999263142862940) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 891816085010481200) (lf 16846315731) (lf 16846315731)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 1335320) (lf 1597573) (lf 1597573)) (node (lf 102816082665643) (lf 131953073193006) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605092925651) (lf 8707610877302113878028) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982863572) (lf 1062958370958917680) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9887652997285959254020) (lf 14228414548) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3959873587) (lf 76972794044428) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 6567788569145960087572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719085) (lf 9002893914660080746552) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 116558702747794) (lf 8855274904083629555728) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399648923) (lf 129749620613168) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990851) (lf 909808493958610964) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 118760544010310) (lf 3359007) (lf 3359007))) (node (node (lf 270359) (lf 8855392004271011168284) (lf 270359) (lf 270359)) (node (lf 963883583311200390) (lf 945866978798223434) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177901) (lf 972878685990748202) (lf 16175177901) (lf 16175177901)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (node (lf 4094009387) (lf 116560715481146) (lf 4094009387) (lf 4094009387)) (node (lf 51132995624981) (lf 891789696731316236) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 120953259130928) (lf 16577650871) (lf 16577650871))) (node (node (lf 6346382602072256233604) (lf 16912769148) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 958515) (lf 81370236452884) (lf 958515) (lf 958515)) (node (lf 9224371956933029675210) (lf 882786895388868628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 9003074058645175894072) (lf 1056887) (lf 1056887))) (node (node (lf 10330428900450345598996) (lf 1080949679992307736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860061) (lf 1004410481391730744) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676933) (lf 990873288862040084) (lf 15906676933) (lf 15906676933)) (node (lf 3506479) (lf 118761349333072) (lf 3506479) (lf 3506479))) (node (node (lf 1237135) (lf 8855220874082240544808) (lf 1237135) (lf 1237135)) (node (lf 15772278987) (lf 122610311200848) (lf 15772278987) (lf 15772278987)) (node (lf 16040911023) (lf 909820588586516522) (lf 16040911023) (lf 16040911023)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 11544059948) (lf 13355835527) (lf 13355835527)) (node (lf 129754989961386) (lf 131955623329876) (lf 129754989961386) (lf 129754989961386)) (node (lf 117112149942421) (lf 8707691942095406694412) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956054201) (lf 8707709977384637136946) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 44531361898509) (lf 1134986279256260624) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407757334) (lf 1004410480183771174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733455517) (lf 8707664924895688933396) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958111) (lf 118759872921660) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 1116988373152940056) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 909834883244310596) (lf 516155) (lf 516155)) (node (lf 8121032745) (lf 9002812839971183280166) (lf 8121032745) (lf 8121032745)) (node (lf 3440955) (lf 1098999269853921372) (lf 3440955) (lf 3440955))) (node (node (lf 827437) (lf 95669054717996) (lf 827437) (lf 827437)) (node (lf 129757137682628) (lf 1099000918718709842) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175186156) (lf 97861903990832) (lf 16175186156) (lf 16175186156)) (lf 3449251))) (node (node (node (lf 5033517067) (lf 1135014320695902262) (lf 5033517067) (lf 5033517067)) (node (lf 26941189365801) (lf 765688908842614796) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002017000365523092) (lf 909804095912099852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846250203) (lf 1098997068280528946) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 6420241635954756255760) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 1062972119015325738) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 846758099175309332) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 8707755023276515573828) (lf 3178765) (lf 3178765))) (node (node (lf 121508719730843) (lf 92369446043676) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630403) (lf 1004413780866187334) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 801734195516145706) (lf 15772246187) (lf 15772246187)) (lf 3260747)) (node (node (lf 8486322021408760414342) (lf 138550008840236) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978770998050958) (lf 134155384815720) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 118759872757808) (lf 2007157) (lf 2007157)) (lf 734172510832263184)))) (node (node (node (node (lf 1597575) (lf 138549404860440) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 9298239972726016966702) (lf 129205167038635) (lf 129205167038635)) (node (lf 133604958691475) (lf 7231889365801174908940) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147495) (lf 115454224498736) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940491) (lf 14362632278) (lf 9731940491) (lf 9731940491)) (node (lf 133603213598867) (lf 1099000914021089292) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354006221012) (lf 765693303735009300) (lf 136354006221012) (lf 136354006221012)) (node (lf 141304224653501) (lf 972888582535069752) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1237015) (lf 8855391997673941401616) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 882803389875388466) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 945837291111841812) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 972892981521170502) (lf 3178789) (lf 3178789))) (node (node (lf 221199) (lf 119857237147676) (lf 221199) (lf 221199)) (node (lf 5436399685) (lf 990902975072010314) (lf 5436399685) (lf 5436399685)) (node (lf 9298240007368016167084) (lf 7305757423382114566186) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178845))) (node (node (node (lf 1613957) (lf 774711505823563816) (lf 1613957) (lf 1613957)) (node (lf 4094042157) (lf 136351925076026) (lf 4094042157) (lf 4094042157)) (node (lf 64327672045637) (lf 76972793659404) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515496) (lf 134148204068912) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5301985295) (lf 1135039058432458864) (lf 5301985295) (lf 5301985295)) (node (lf 7852236857) (lf 118757188689940) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956382669815962) (lf 990873288056373268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 882808888037507132) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 11274616856) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 1004418177973239864) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274535) (lf 1098959680724336660) (lf 7047274535) (lf 7047274535)) (node (lf 3309873) (lf 120960775323728) (lf 3309873) (lf 3309873))) (node (node (lf 1318945) (lf 8855274917277769089064) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 129757338239056) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722695761) (lf 118758664962090) (lf 62129722695761) (lf 62129722695761)) (lf 3342701))) (node (node (node (lf 11342585991) (lf 1116999921515298860) (lf 11342585991) (lf 11342585991)) (node (lf 26941189349415) (lf 119861129461846) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510599237781) (lf 846753701128798220) (lf 121510599237781) (lf 121510599237781)) (node (lf 1121531563521802424) (lf 9002893911361545863218) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10035389081661512728588) (lf 6862891436130552741904) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107859607) (lf 1004418176765280294) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353237) (lf 7305739396888977145876) (lf 16980353237) (lf 16980353237)) (node (lf 8658067569) (lf 1098981670956695612) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 13825064984) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248526521) (lf 945863680263340100) (lf 17248526521) (lf 17248526521)) (node (lf 8255283307) (lf 8707709970787567370278) (lf 8255283307) (lf 8255283307)) (node (lf 3547567) (lf 1062970465587101788) (lf 3547567) (lf 3547567))) (node (node (lf 10847144912193109426215) (lf 100067101294636) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1062970471896088716) (lf 14967046248) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1990771) (lf 846777889042399280) (lf 1990771) (lf 1990771)) (lf 3375485))) (node (node (node (lf 13624254603) (lf 13087752250) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688745) (lf 1004410478438940684) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441748167) (lf 118756651696140) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926889492573) (lf 7231970454783723536440) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14161436819) (lf 9150359758868735950864) (lf 14161436819) (lf 14161436819)) (node (lf 12416639145) (lf 122608163455024) (lf 12416639145) (lf 12416639145)) (node (lf 1892581) (lf 8707709960891962720276) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 990899676335702084) (lf 3440913) (lf 3440913))) (node (node (lf 103914654638221) (lf 8855211860285916020764) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940565910645915652) (lf 1004418178912763974) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314408036) (lf 891806189405732906) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3457359)) (node (node (lf 3825541159) (lf 100067235512366) (lf 3825541159) (lf 3825541159)) (node (lf 5436465169) (lf 666609713886167052) (lf 5436465169) (lf 5436465169)) (node (lf 8121131093) (lf 1098981670956531760) (lf 8121131093) (lf 8121131093)) (lf 1080953530431176720))))) (node (node (node (node (node (lf 90119) (lf 100066497314840) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 9150422825756193669166) (lf 7046897705) (lf 7046897705)) (node (lf 63228026216531) (lf 7453151215494289850380) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104664576213) (lf 990899676335603760) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624500363) (lf 1135014320964337722) (lf 13624500363) (lf 13624500363)) (node (lf 62125695639569) (lf 76972189941772) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804250415255) (lf 972892977628856332) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672658288700) (lf 9002857885863061717048) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5704458261) (lf 8855220860888101011472) (lf 5704458261) (lf 5704458261)) (node (lf 1531963) (lf 6375997488) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 882786897804951572) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 990910678431400004) (lf 3424537) (lf 3424537))) (node (node (lf 6936696433977169445004) (lf 9297978754052024352796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630279) (lf 108858631249990) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 93465468076074) (lf 16175177963) (lf 16175177963)) (lf 3162451))) (node (node (node (lf 1597587) (lf 878297595318222876) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 117659958689846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8043744303020015894674) (lf 765688909446594572) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 134148203872304) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940485) (lf 14631329882) (lf 9731940485) (lf 9731940485)) (node (lf 8929061901273685835922) (lf 1004406080929234964) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 765693305882492948) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131228) (lf 945857083797553208) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642899) (lf 131951059927056) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486385306) (lf 118759201955890) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7852630117) (lf 1098959680724140052) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 1098987168515031110) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 9298275991627431346204) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 1098989367538212938) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 9002857878166480322602) (lf 16175194347) (lf 16175194347)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 13087604776) (lf 2617368583) (lf 2617368583)) (node (lf 7315365933) (lf 119860592590926) (lf 7315365933) (lf 7315365933)) (node (lf 119311307530437) (lf 8707664920497642422284) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528070710125199416) (lf 828760194950823986) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 11745222795) (lf 783705503086870544) (lf 11745222795) (lf 11745222795)) (node (lf 958525) (lf 122605479460884) (lf 958525) (lf 958525)) (node (lf 68725718556701) (lf 6936777493816350752788) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 891816087292264508) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 954857684640038936) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021037) (lf 1004413780195098684) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577781959) (lf 118758396264486) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 1062970465587003472) (lf 3359031) (lf 3359031))) (node (node (lf 1319069) (lf 119858042454056) (lf 1319069) (lf 1319069)) (node (lf 15906611403) (lf 122610043732050) (lf 15906611403) (lf 15906611403)) (node (lf 111225898279995991999184944) (lf 1062968270724628522) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3482023))) (node (node (node (lf 11275387012) (lf 954870335600754742) (lf 11275387012) (lf 11275387012)) (node (lf 131403384971407) (lf 136354072559706) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330671253) (lf 882782498147827724) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255135803) (lf 990889780731052082) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 6346436645261274316816) (lf 1204243) (lf 1204243)) (node (lf 1107986675685277862) (lf 1004410480452206634) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1826911) (lf 8117396136133673811988) (lf 1826911) (lf 1826911)) (node (lf 17249018097) (lf 1062968271932588092) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280076) (lf 16107044888) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17181409440) (lf 107759119622212) (lf 17181409440) (lf 17181409440)) (node (lf 16846266603) (lf 118758396526630) (lf 16846266603) (lf 16846266603)) (lf 3342661)) (node (node (lf 127005338443943) (lf 8855392013067104190508) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929465358) (lf 120953259155548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 1062950674377408560) (lf 16443662547) (lf 16443662547)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 113262784528408) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 9298113871936450363438) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 8707529812508821061644) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461525) (lf 108857020432432) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9887580933094851559428) (lf 1135020368882270286) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11216124826914795094032) (lf 118756651819020) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8191327264458147414166) (lf 8707854071681992327180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067245757) (lf 972885284000137272) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 117108525670533) (lf 8855256889685120040976) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550665754) (lf 14967046192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 972886381095862292) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 1062957271447568452) (lf 3440925) (lf 3440925))) (node (node (lf 8117414155484147122316) (lf 8043708243428550230044) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118211393151111) (lf 1098987168514957382) (lf 118211393151111) (lf 118211393151111)) (node (lf 132507057823917) (lf 7453286339975785627690) (lf 132507057823917) (lf 132507057823917)) (lf 3293523))) (node (node (node (lf 106501) (lf 878304192388087836) (lf 106501) (lf 106501)) (node (lf 3288703019) (lf 138550679928886) (lf 3288703019) (lf 3288703019)) (node (lf 1744981) (lf 828739301008605196) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 14496366640) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246853) (lf 16107724912) (lf 10537246853) (lf 10537246853)) (node (lf 499763) (lf 1004411578487455764) (lf 499763) (lf 499763)) (node (lf 138003542139091) (lf 801722100888240148) (lf 138003542139091) (lf 138003542139091)) (node (lf 9335178535360133824700) (lf 1098997068683182136) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 963870385950048390) (lf 9298239956233342550032) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124061) (lf 1098976173398679602) (lf 4094124061) (lf 4094124061)) (node (lf 958565) (lf 118757188763668) (lf 958565) (lf 958565)) (node (lf 3162411) (lf 1062960569982255178) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 8855211866882985787432) (lf 1269911) (lf 1269911)) (node (lf 12175328519691862294538) (lf 14496292944) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 8707746001783609655338) (lf 16040943823) (lf 16040943823)) (lf 3260771))) (node (node (node (lf 1368199) (lf 878304193461829676) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 117661971955796) (lf 130303739125901) (lf 130303739125901)) (node (lf 134705007206611) (lf 828739302619283468) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283609) (lf 846774591849726002) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892968591) (lf 9663873040) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 1099000914557960212) (lf 1499191) (lf 1499191)) (node (lf 1567320846287667228) (lf 7748434233061047418900) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 2056415) (lf 8707773033276978577468) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 1116987273641295896) (lf 14698111123) (lf 14698111123)) (node (lf 16980091037) (lf 1062952873400983612) (lf 16980091037) (lf 16980091037)) (node (lf 8121098345) (lf 801731998506172454) (lf 8121098345) (lf 8121098345)) (node (lf 3522871) (lf 1099008059235991632) (lf 3522871) (lf 3522871))) (node (node (lf 1466531) (lf 138549740404776) (lf 1466531) (lf 1466531)) (node (lf 14832672909) (lf 1062964968028889170) (lf 14832672909) (lf 14832672909)) (node (lf 111225898279994892218925104) (lf 828760191729549360) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3375481))) (node (node (node (lf 1812045835) (lf 1080963977066709046) (lf 1812045835) (lf 1812045835)) (node (lf 130853629149326) (lf 138555109113976) (lf 130853629149326) (lf 130853629149326)) (node (lf 8117540287063797563540) (lf 891789697402585100) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980598971) (lf 9002956961756329164850) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 8855193839290336739344) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 990885382885965866) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 7231970434992514236436) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 1062952873401057340) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186389) (lf 6346436651858344083484) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 1098986069003329604) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 1062940778773151782) (lf 16040943787) (lf 16040943787)) (lf 3162443)) (node (node (lf 6715398561535624495238) (lf 8855419034664868462636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532684431) (lf 129749620686943) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 909830483788398640) (lf 16846315699) (lf 16846315699)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 1597464) (lf 1138823) (lf 1138823)) (node (lf 96218878664843) (lf 136351119769646) (lf 96218878664843) (lf 96218878664843)) (node (lf 118211795902611) (lf 765688905688498188) (lf 118211795902611) (lf 118211795902611)) (node (lf 1117027414004498644) (lf 111056043720752) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9887652997286160605188) (lf 14228676692) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 102816619585683) (lf 122604942589964) (lf 102816619585683) (lf 102816619585683)) (node (lf 136903762043093) (lf 6936723450620822208532) (lf 136903762043093) (lf 136903762043093)) (node (lf 141304224719069) (lf 891813886658396216) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 116558232961156) (lf 9297996761853464100880) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393267) (lf 129757338239024) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 972888580119150612) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 108858631127110) (lf 3408159) (lf 3408159))) (node (node (lf 270351) (lf 9150539909450900865052) (lf 270351) (lf 270351)) (node (lf 1035941177349128326) (lf 1004418179181199434) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484325) (lf 8707691958588081111082) (lf 16980484325) (lf 16980484325)) (lf 3473751))) (node (node (node (lf 565253) (lf 1080953531236483100) (lf 565253) (lf 565253)) (node (lf 3020251149) (lf 117660227125306) (lf 3020251149) (lf 3020251149)) (node (lf 64327135158341) (lf 76971183046668) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 1062970465587003440) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (node (lf 7852154901) (lf 122605479264276) (lf 7852154901) (lf 7852154901)) (node (lf 8191345281055680184474) (lf 81369229557780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 7305793462074738245692) (lf 1056879) (lf 1056879))) (node (node (lf 1261038683667218452) (lf 1116978477548142616) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4094009373) (lf 891813887665029176) (lf 4094009373) (lf 4094009373)) (node (lf 16443547845) (lf 8707854076080038838292) (lf 16443547845) (lf 16443547845)) (node (lf 3178801) (lf 990907372917112912) (lf 3178801) (lf 3178801))) (node (node (lf 1826967) (lf 100066832859176) (lf 1826967) (lf 1826967)) (node (lf 13893197963) (lf 6980100176) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 972888581595545642) (lf 16040714415) (lf 16040714415)) (lf 3178861))) (node (node (node (lf 11208417415) (lf 13087637548) (lf 11208417415) (lf 11208417415)) (node (lf 129753983303820) (lf 136353669906516) (lf 129753983303820) (lf 129753983303820)) (node (lf 134704470319253) (lf 9002839847275296391180) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153058410315284696) (lf 9002857882564526833714) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 26940249612301) (lf 6198808649475800924176) (lf 26940249612301) (lf 26940249612301)) (node (lf 101717107957927) (lf 1004411579695415334) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 9002812830075578630164) (lf 16980353243) (lf 16980353243)) (node (lf 1153058960071049438) (lf 990895278289190972) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 8043618171440365453450) (lf 12214255640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 1004413780731969604) (lf 516151) (lf 516151)) (node (lf 108807751488355205487820840) (lf 972878685722312742) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506491) (lf 129756868477032) (lf 3506491) (lf 3506491))) (node (node (lf 1315106069726691332) (lf 8855220876281263800364) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 120959836651660) (lf 120960775348316) (lf 120959836651660) (lf 120959836651660)) (node (lf 140753663541484) (lf 118759201587248) (lf 140753663541484) (lf 140753663541484)) (lf 3506553))) (node (node (node (lf 9597722763) (lf 954870335869190202) (lf 9597722763) (lf 9597722763)) (node (lf 26941189365777) (lf 122604942131212) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002018649834291348) (lf 972888579582279692) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16846119099) (lf 990889781536456754) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161207443) (lf 7600833256674315042832) (lf 14161207443) (lf 14161207443)) (node (lf 3825541145) (lf 1099000916034355242) (lf 3825541145) (lf 3825541145)) (node (lf 876647) (lf 972880883537641492) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 9002902928456405270596) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 8855193845887406506012) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 108858027147334) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 828755793683021866) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342667)) (node (node (lf 8486322024707295297670) (lf 9150666019036560490540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998018190) (lf 1099008059235991647) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306159701) (lf 990895278289027120) (lf 66528306159701) (lf 66528306159701)) (lf 837759150552727568)))) (node (node (node (node (lf 1204363) (lf 138551552344088) (lf 1204363) (lf 1204363)) (node (lf 102816082649227) (lf 9298276001523035996206) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 7305676342096147333132) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 14496170032) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246859) (lf 14362894422) (lf 10537246859) (lf 10537246859)) (node (lf 837769598262853778) (lf 1004396185324437524) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354006221012) (lf 6567806583544469602324) (lf 136354006221012) (lf 136354006221012)) (node (lf 139104664527069) (lf 9002920936257845018680) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3691192343) (lf 117657408552976) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 1004410480989077554) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 118757188567060) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 990910678565617734) (lf 3195173) (lf 3195173))) (node (node (lf 778267) (lf 131951865233436) (lf 778267) (lf 778267)) (node (lf 7047012421) (lf 111057654505546) (lf 7047012421) (lf 7047012421)) (node (lf 1957999) (lf 7453331375972059414570) (lf 1957999) (lf 1957999)) (lf 3195229))) (node (node (node (lf 10000375941) (lf 819747502097350696) (lf 10000375941) (lf 10000375941)) (node (lf 3288702989) (lf 138550948364346) (lf 3288702989) (lf 3288702989)) (node (lf 51132995510293) (lf 1062926485121531916) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 1099008059235991600) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956875) (lf 1135043458626453624) (lf 9731956875) (lf 9731956875)) (node (lf 466965) (lf 122610043224084) (lf 466965) (lf 466965)) (node (lf 1810525) (lf 81370840170516) (lf 1810525) (lf 1810525)) (node (lf 974943) (lf 8707746011679214305340) (lf 974943) (lf 974943))) (node (node (lf 3959660571) (lf 1080956277062172696) (lf 3959660571) (lf 3959660571)) (node (lf 12685107373) (lf 122610043519032) (lf 12685107373) (lf 12685107373)) (node (lf 7986798631) (lf 9003074038853966594068) (lf 7986798631) (lf 7986798631)) (node (lf 3375413) (lf 14496366672) (lf 3375413) (lf 3375413))) (node (node (lf 2214830105) (lf 113260972589096) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 134148203872319) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722695729) (lf 990885382684540970) (lf 62129722695729) (lf 62129722695729)) (lf 3285391))) (node (node (node (lf 11342585989) (lf 1135001675037114412) (lf 11342585989) (lf 11342585989)) (node (lf 91277957943850287122169870) (lf 131955757547606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771141) (lf 972880883000770572) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153058410315055288) (lf 9002902918560800620594) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 82209907429036952849072140) (lf 7822122127965194256400) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 122610043371558) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 7453313349478921994260) (lf 14832803997) (lf 14832803997)) (node (lf 8658034801) (lf 972892980850081852) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569877) (lf 14227767320) (lf 51131384569877) (lf 51131384569877)) (node (lf 17248526497) (lf 1004418178778546244) (lf 17248526497) (lf 17248526497)) (node (lf 7315742795) (lf 882796791798988838) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 9003074078436385194076) (lf 3178821) (lf 3178821))) (node (node (lf 10847144907794660253702) (lf 102266124582956) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 129757137633420) (lf 129756868477023) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852679251) (lf 882806686598234160) (lf 7852679251) (lf 7852679251)) (lf 3391869))) (node (node (node (lf 11476787339) (lf 1080966176089964602) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688721) (lf 891789698409218060) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804250415315) (lf 990868890010124300) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366109) (lf 846777890384609336) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7748434236364146507923) (lf 9297933711458680799248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 107758515421232) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 9002857866071852417044) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 107759119499332) (lf 3522833) (lf 3522833))) (node (node (lf 103914386137229) (lf 95667980976156) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369674949) (lf 118760544133190) (lf 15369674949) (lf 15369674949)) (node (lf 13429734148749317144620) (lf 909820588183650346) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490127)) (node (node (lf 7046766631) (lf 8855256906177794457646) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434513) (lf 6567707499954620760076) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566549) (lf 891820483057057840) (lf 8389566549) (lf 8389566549)) (lf 1116982327450206224))))) (node (node (node (node (node (lf 155659) (lf 107214597963800) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 9297996778346138517550) (lf 12416524455) (lf 12416524455)) (node (lf 102158438020456222141603906) (lf 666609716033650700) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 107759119401008) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7453250302387237781643) (lf 13825761358) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 122604942393356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804116164807) (lf 990910674673303564) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 7305793459875714990136) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5704491029) (lf 9150368766067990708240) (lf 5704491029) (lf 5704491029)) (node (lf 67623924883483) (lf 14965932080) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990887) (lf 9002893894868871446548) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 118760409989188) (lf 3490073) (lf 3490073))) (node (node (lf 8117288054694580748428) (lf 102265050841116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5839118407) (lf 122608834904134) (lf 5839118407) (lf 5839118407)) (node (lf 16980484331) (lf 1062942977795948586) (lf 16980484331) (lf 16980484331)) (lf 3195219))) (node (node (node (lf 7158066364012550996100) (lf 819744752848519196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 119858981978166) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929188018558074372242) (lf 8707628891700623392780) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 118761349333040) (lf 16712130775) (lf 16712130775))) (node (node (lf 95118293082253) (lf 1080983768276009050) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094107699) (lf 882786897200971796) (lf 4094107699) (lf 4094107699)) (node (lf 51133398278171) (lf 972870987932844052) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131196) (lf 9002956965054864048184) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282159239) (lf 136349106503696) (lf 12282159239) (lf 12282159239)) (node (lf 1126002723126591642) (lf 122610043469874) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315693637) (lf 972892978165727252) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 9003074066341757288518) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 6420241649148895789096) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063694914) (lf 1099000918181838922) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194343) (lf 7453367404769078444074) (lf 16175194343) (lf 16175194343)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 1080956280485314600) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 131955220676686) (lf 7315234829) (lf 7315234829)) (node (lf 134704738771155) (lf 9002812825677532119052) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554777) (lf 8707691962986127622194) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892706443) (lf 819734300642705424) (lf 13892706443) (lf 13892706443)) (node (lf 7852236821) (lf 1062930883168428052) (lf 7852236821) (lf 7852236821)) (node (lf 1567320846287716436) (lf 7231925398996240449556) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2105567) (lf 8707755018878469062716) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 963864884028997656) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 103360469008444) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 91266444820518) (lf 16577781927) (lf 16577781927)) (node (lf 3408183) (lf 1098999263142838352) (lf 3408183) (lf 3408183))) (node (node (lf 1319057) (lf 8855419032465845207080) (lf 1319057) (lf 1319057)) (node (lf 14832722061) (lf 990907373118521426) (lf 14832722061) (lf 14832722061)) (node (lf 111225344864161882050265136) (lf 1098997067743658026) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3539313))) (node (node (node (lf 11275468934) (lf 981884785264377910) (lf 11275468934) (lf 11275468934)) (node (lf 131403384938639) (lf 138553095848026) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206549) (lf 972885281047347212) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599027) (lf 97863514849330) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570207763) (lf 6420223621556246741008) (lf 5570207763) (lf 5570207763)) (node (lf 1107986675685277846) (lf 1004413778987139114) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 778331) (lf 828743702276407316) (lf 778331) (lf 778331)) (node (lf 2105593) (lf 1098997068951617596) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663780156267462668) (lf 16643981336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17181376672) (lf 122608700686404) (lf 17181376672) (lf 17181376672)) (node (lf 15906726091) (lf 91266445082662) (lf 15906726091) (lf 15906726091)) (lf 3375433)) (node (node (lf 100616656707719) (lf 117659287601196) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929432590) (lf 122610311299164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 1098979471933243440) (lf 16443662515) (lf 16443662515)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 117658683621400) (lf 1204357) (lf 1204357)) (node (lf 10994736874783114616842) (lf 117659421818926) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 102158438020456222074355730) (lf 9002677717688710758412) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513108) (lf 118760543928368) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9887652990688889487364) (lf 963886881576763476) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914660876304) (lf 122610043158540) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061571222) (lf 1062926485121990668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067180253) (lf 882806689014251576) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85771907383428) (lf 9150404794865009737744) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550600218) (lf 6980100144) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 891794097059708948) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 1098986069003403332) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615890572) (lf 113260167282716) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486173319) (lf 1099000917913403462) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980517101) (lf 801734197529428010) (lf 16980517101) (lf 16980517101)) (lf 3342675))) (node (node (node (lf 4630618117) (lf 954870333855924252) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 9150666024534118629430) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995625029) (lf 846753699786522636) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 129756868476976) (lf 16577781975) (lf 16577781975))) (node (node (lf 11610988677) (lf 16644333688) (lf 11610988677) (lf 11610988677)) (node (lf 7852236851) (lf 909808494965243924) (lf 7852236851) (lf 7852236851)) (node (lf 121510733439131) (lf 828743699055116308) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872510601273245884) (lf 9003002001051137835064) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10330428900450345598996) (lf 774704900767711256) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389107771) (lf 1099000916571226162) (lf 8389107771) (lf 8389107771)) (node (lf 827461) (lf 1062968269248233492) (lf 827461) (lf 827461)) (node (lf 3326251) (lf 1098989367538090058) (lf 3326251) (lf 3326251))) (node (node (lf 1269903) (lf 9150359772062875484200) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 14967046224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 891806190077001770) (lf 16040943791) (lf 16040943791)) (lf 3342691))) (node (node (node (lf 1630343) (lf 963864889196724268) (lf 1630343) (lf 1630343)) (node (lf 130304812884109) (lf 119860995244116) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510330785941) (lf 972878683977482252) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303956283577) (lf 972880885550907442) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1187857) (lf 1080943082922508304) (lf 1187857) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 1004400584578973734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832853205) (lf 972875385979420692) (lf 14832853205) (lf 14832853205)) (node (lf 2023663) (lf 9002920938456868274236) (lf 2023663) (lf 2023663))) (node (node (lf 12550627467) (lf 11677319192) (lf 12550627467) (lf 12550627467)) (node (lf 139100905906333) (lf 891820484734795844) (lf 139100905906333) (lf 139100905906333)) (node (lf 66528037642281) (lf 801732000116785190) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 118761349513298) (lf 3359035) (lf 3359035))) (node (node (lf 368681) (lf 9150666016837537234984) (lf 368681) (lf 368681)) (node (lf 15906414733) (lf 1062972121699680338) (lf 15906414733) (lf 15906414733)) (node (lf 140753663541484) (lf 846774590507466800) (lf 140753663541484) (lf 140753663541484)) (lf 3408249))) (node (node (node (lf 2885787659) (lf 1116999922186387510) (lf 2885787659) (lf 2885787659)) (node (lf 130853629116558) (lf 666609717040283660) (lf 130853629116558) (lf 130853629116558)) (node (lf 9003002018649834406036) (lf 972886380558991372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315739) (lf 118759202029618) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 9150341744470226436112) (lf 12013707411) (lf 12013707411)) (node (lf 3825655833) (lf 93465468461098) (lf 3825655833) (lf 3825655833)) (node (lf 1827031) (lf 7305757411287486660628) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 9003074060844199149628) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230805) (lf 6420223628153316507676) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 1099000917779185732) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 1098969576328986662) (lf 16846250187) (lf 16846250187)) (lf 3195211)) (node (node (lf 8486322024707362447522) (lf 131952938975276) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998051014) (lf 129757338239080) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 103359462211632) (lf 16309182643) (lf 16309182643)) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 131952334995480) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 138550143057966) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361361107) (lf 6789167508031340363788) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135041812513980628) (lf 118760812396592) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 86321394720907) (lf 1117009268907638868) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213631667) (lf 1062926485121916940) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354006221012) (lf 972868788909555732) (lf 136354006221012) (lf 136354006221012)) (node (lf 141304224719037) (lf 972886383511781432) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 954848892909928580) (lf 113259361976336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 134148203995184) (lf 103916399583387) (lf 103916399583387)) (node (lf 1597603) (lf 909808495569223700) (lf 1597603) (lf 1597603)) (node (lf 3440927) (lf 1062958370958999622) (lf 3440927) (lf 3440927))) (node (node (lf 778273) (lf 8043744272225569259548) (lf 778273) (lf 778273)) (node (lf 1035945575395639430) (lf 118760812568650) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676909) (lf 9002839863767970807850) (lf 15906676909) (lf 15906676909)) (lf 3490135))) (node (node (node (lf 1155205) (lf 1116999920441557020) (lf 1155205) (lf 1155205)) (node (lf 7315234859) (lf 119859250413626) (lf 7315234859) (lf 7315234859)) (node (lf 46734814781461) (lf 118756651433996) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 1098999263142838320) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 1117024659922944112) (lf 3154255887) (lf 3154255887)) (node (lf 499769) (lf 945837291984273428) (lf 499769) (lf 499769)) (node (lf 9224371956933029675162) (lf 945837291111579668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 882808886426894396) (lf 1056863) (lf 1056863))) (node (node (lf 1261038684137005078) (lf 774711497837576216) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8389107757) (lf 1004411580903374904) (lf 8389107757) (lf 8389107757)) (node (lf 134156258156740) (lf 9003001981259928535060) (lf 134156258156740) (lf 134156258156740)) (node (lf 3211569) (lf 1062964968028782672) (lf 3211569) (lf 3211569))) (node (node (lf 1826959) (lf 8855256902879259574312) (lf 1826959) (lf 1826959)) (node (lf 15772377291) (lf 14966128720) (lf 15772377291) (lf 15772377291)) (node (lf 8855513644349823500462) (lf 909820590197129258) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244397))) (node (node (node (lf 13355901063) (lf 1080958479508570156) (lf 13355901063) (lf 13355901063)) (node (lf 129754989961356) (lf 138552693194836) (lf 129754989961356) (lf 129754989961356)) (node (lf 121510599237829) (lf 7231970430594467725324) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153058410315284664) (lf 882803388868755506) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 44532435656717) (lf 6346382602065745772560) (lf 44532435656717) (lf 44532435656717)) (node (lf 101717107957911) (lf 1004413778718703654) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 6936804515414115024916) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 103361072988220) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 1080963973643681816) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 107758515519556) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 828753597881057318) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 134154915053672) (lf 3522875) (lf 3522875))) (node (node (lf 1368103) (lf 9150368781461153497132) (lf 1368103) (lf 1368103)) (node (lf 129755929673868) (lf 122610312216668) (lf 129755929673868) (lf 129755929673868)) (node (lf 17181843694) (lf 1062947375842476080) (lf 17181843694) (lf 17181843694)) (lf 3187075))) (node (node (node (lf 10403029131) (lf 963877535123947578) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688749) (lf 846753702135431180) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 9002920912068589207564) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 1098976173398753330) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013756563) (lf 94567664025616) (lf 12013756563) (lf 12013756563)) (node (lf 8120639513) (lf 122607492284464) (lf 8120639513) (lf 8120639513)) (node (lf 942187) (lf 8117414150532183326740) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 972888583340376132) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638229) (lf 7822194192156302082076) (lf 103914654638229) (lf 103914654638229)) (node (lf 1728707) (lf 122608834707526) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 846770192460939306) (lf 1941613) (lf 1941613)) (lf 3359055)) (node (node (lf 1384489) (lf 9298239971626505338924) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 1099008066416705644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 103361072824368) (lf 68727597867093) (lf 68727597867093)) (lf 10939924496)))) (node (node (node (node (lf 1335435) (lf 774708756574732316) (lf 1335435) (lf 1335435)) (node (lf 129205167055019) (lf 102266795671606) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953375891) (lf 7453250294686092181516) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 120952453726256) (lf 8121147447) (lf 8121147447))) (node (node (lf 11610988683) (lf 1117010368419266646) (lf 11610988683) (lf 11610988683)) (node (lf 1089973376620322978) (lf 122605479002132) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16644776150) (lf 6789167512429386874900) (lf 16644776150) (lf 16644776150)) (node (lf 139104664527037) (lf 118759604486200) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838675991) (lf 8855401004873196158992) (lf 5838675991) (lf 5838675991)) (node (lf 846779546229620890) (lf 1004411580500721714) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7852597349) (lf 990873288056635412) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 118760544206918) (lf 3227941) (lf 3227941))) (node (node (lf 188431) (lf 136349911810076) (lf 188431) (lf 188431)) (node (lf 7047094343) (lf 122609103339594) (lf 7047094343) (lf 7047094343)) (node (lf 7584211023) (lf 846770193803214890) (lf 7584211023) (lf 7584211023)) (lf 3244381))) (node (node (node (lf 13221601413) (lf 878301994170105896) (lf 13221601413) (lf 13221601413)) (node (lf 7315267629) (lf 9298276008120105762874) (lf 7315267629) (lf 7315267629)) (node (lf 64327672045589) (lf 1098955282677366796) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 6936804531906789441586) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956871) (lf 702640708586242064) (lf 9731956871) (lf 9731956871)) (node (lf 958521) (lf 990873288258060308) (lf 958521) (lf 958521)) (node (lf 68725718605909) (lf 1062930883168043028) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 9002893916859104002108) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 783720896249823256) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 101162049855544) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 828753594659766310) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 129756868477008) (lf 3391797) (lf 3391797))) (node (node (lf 2214830097) (lf 8855364989270316662824) (lf 2214830097) (lf 2214830097)) (node (lf 14832722117) (lf 134148203995216) (lf 14832722117) (lf 14832722117)) (node (lf 62129722499121) (lf 93465468338218) (lf 62129722499121) (lf 62129722499121)) (lf 3375473))) (node (node (node (lf 92368641507460) (lf 11678277678) (lf 92368641507460) (lf 92368641507460)) (node (lf 91277957943849737030778894) (lf 136353804124246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311307415701) (lf 846753702739410956) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410180837560) (lf 9002920932959310135346) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 9731956877) (lf 85771570872336) (lf 9731956877) (lf 9731956877)) (node (lf 100617327796375) (lf 1099000915765919782) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053717661) (lf 828743700665794580) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050873) (lf 9002956967253887303740) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569869) (lf 1080980466318344216) (lf 51131384569869) (lf 51131384569869)) (node (lf 12617973920) (lf 118760409915460) (lf 12617973920) (lf 12617973920)) (node (lf 7315742763) (lf 882796793409601574) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 1099008059235991656) (lf 3227973) (lf 3227973))) (node (node (lf 10847144912192706764806) (lf 8043708252224643252268) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1695823) (lf 129757339123820) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 101160438923312) (lf 7718199347) (lf 7718199347)) (lf 3416479))) (node (node (node (lf 13624270987) (lf 1116994973108994106) (lf 13624270987) (lf 13624270987)) (node (lf 26941055115281) (lf 1004411577950584844) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311441748119) (lf 76972793921548) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366077) (lf 972880885953560632) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1220629) (lf 6715398548333900709904) (lf 1220629) (lf 1220629)) (node (lf 136901614297257) (lf 122608700391472) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990885) (lf 7305793440084505690132) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 1062957271447371844) (lf 3293461) (lf 3293461))) (node (node (lf 121506572181645) (lf 8855220867485170778140) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295801989) (lf 122610043633734) (lf 14295801989) (lf 14295801989)) (node (lf 13429788193594314407980) (lf 93463857463338) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3211601)) (node (node (lf 57727649128487) (lf 9150404811357684154414) (lf 57727649128487) (lf 57727649128487)) (node (lf 7583965201) (lf 6789068428839538032652) (lf 7583965201) (lf 7583965201)) (node (lf 112434676557187077582389332) (lf 107757508788272) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107212852920344))))))
set_option maxRecDepth 524288 in
private def p30934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7248125031839640c280bc0a9202d40ae1bb902a9ffb15847fe4fbb838e3fba215c5ef08553ec61b58fb09f5f07347d74fb786a63eda7bec4ed1f75136626c8f7c87ef13c41fb422183960882112c1cb0449088e0e58222896713b425943bd86ea0ef27b9c1cd1ee50fc627883f087df13c41f743f589e20fd2211c377084507ce0e481f283df07240f741f5839207d2113c1cb044d0a760e6829c85430734150442586ee10920f6c1c903d90e5e1b98396892713bc249449189de1242247c4ef091d0a960e682a4853f073414f42a3839a0a8a114c1cb04510e661b98398872b0dcc1ca439186e60e421c9c373072510a61bb8428891713bc245448d89de123225dc4ed097512de27684b6896b13b425a44b989da12e2817c373208d408e1bb9022a023072c80845178a2e40ba7f6c1c51fd93eb62778fac831f07340c750578b56175a82ac0a91fdd1c163e98704a0a707b40f9854304d941460788116a09f09a406480c100bd1c5638a81a2a09b141c30847978f4e1e5a3a4c7d30e91412e0a38184a093151c32b42678daa099c0dc504780b215241cc50458192031401350438a12006c0f85041997637d40ac8c38a07f40fc21c84351a0540fe69384411e05109e1bb8426a07b03047ce503b817a06e2388c75b0e2140e63368320870700ec1c150378b4e169428c47d18fa61f4281ac6c30d921a92213c5ef084d40ce7058cc1086e38a2213c0fb084d40c61ba85730a3140be284801b03e540b6026805e8e5f1d64397502b81e210a2814d0212049409e277849aa04b01340f9502389da13bc21150218a8e150c36a501f86ee03c4213501d8cda0c8a80dc377084d406601c8064a02f070c1a384e1202540563368324a027051c0c550118ae60214113500f8db217e4342500d8386029c0715007838a0d7a108d0070421402e13590098b6616bc28c421180de08427dec2391f79401e7c886f2a00b1b24360865ca0071b6c34250018bc6179c1934fff805e3fe27fec07304213fee30985e508d93fe6293837a9f7b149c2af836b00de00bc1088fbd06f51d8e3d287628dff1e9437f4ff78a621a7c3084ff58d423fce22c86129fe31b8c35547c18fba1f7c3e04fef8182038a7f6c34d1fd71b8c1b24fe9838e0d927c7c5251f1d3f9e33386df0da93f961b984f109de0e627f1c073041d3f8629685291e2110ae07d842a85a30d541684fdf86e6014c06683988533009c7bf829905cd3e562778f81004e050c0dc47318fd21cc2385c7df0e1519a67ca87768ccf19a433385189fbb15ac2db41f1839207c27e3c6e705fa0d9a1f9c4f1019a0fca7ddc66f082e12da7dcc03d1f1a009a7dbc66502820c320c7c5ef01f60a820c6c18d034a063a396c4f90e5a160216fc2df1d51197e01e817d021d196e32f86c30cb53ab63db871e9d371e443f487009aab19f42c042df85be3aac2998e7e8dd7080c11681d485bf15dc7e38d550a6e1bac16f4e4389f21cb63da87d70f511bae2ae8fb685bf15dc6aa85371f8e3ee47568e9b00f6313c0168fbb0e5a1bac38d82df0566390a7ddcfc71d3602146c9855f0aee355429b8fb900d608441828fba9fb716f42be4fd9819e01827ebc2471fab16ec7e9c55d0af93f1e6aa8ead1f8e00e41648ce29f8f3f1c6aa8ead0a06140401382c90566338c0778e429fa302cc0b5817503713f3e025804900163f247e6c31703713f2e3af87b78f961eda7e4c17b01c202ca7e3c04f1d2e0e7c74f4fc582ae04427decfbd0e59355629a8d551d1939fe7e08e8c9aab0e8474f42df9d52146c281850109fe13ec59e82c903aa338c0fb81fd058a01040778d5505460a8473f804d05be07c41898027018a06e40bb810e9f8718cc09582e69f833a7c7dfc3a11d511db63b68fbd8fae1d727ddc4ff003e007429a8ead05660a8c7214fb78a663aac7dc8ea90a3613ec035836d1d3e16ec7db857d1f0e0eaa7dcc237048e364c03c8c4e9f6f008400a83df07c20e5474b4fb5802a00340304fb38eda1f5c38d4fb18a5600cc220837a9f5f17b433a82a29f5b18cc095848e9f57056c04a4fa9826e3e9e3218fa58e0e1e9c3ea4fa388c2044a7d0c5a90ba93e7e0d481a704de1b3c1744f9d8b5609ba7cdc355023a187c16986430b071d143f487cc823319ac25b41138232003c089406980f202ca033c0690016019a2bfc58309e615fa2eccf8d021d174e2e986c50bb13e662ae85809f1b03b407581b887e716d41f946af89e216d41fb46ad8d5a1b043574f6f839a3dba001c00300023e327cbc4f107e53e563f487be9f271f5c3b64f918fae1cb27c7c67f0b011ece059878b803a043a378c6f10f151bb637687b29f1b15741d54f8b8ee21f2c3c44f898b023e1e3b687d70f691c9e3eb87269f0b0dc41c14f8381e2112408b4f81824a04a40134f7f824e048c0134f7d8cd6052425b4f7b89da0ec41f94f79867e3dde0e283649eeb1d3c3f487da9ee703bc150461980b6017401346138c3213fc3094f71984e30541238d86984f08fc11e822d184d30fe123823f187d3dbe07785e705413d9e0d481af031539267248f67057e0aa472a4e49856e39227b4c2b71ed13db6360814706453dae1598dce9ecf3d9c724c2c5055a39227b4c2c51bcd3d9e71f82b31d093d967b285bf0b7637da7b2cdf90b823bb27b1c05100aa06e27b0c03d022d) (ReplayFast.packedGroup 6 0x4114861516b8c0a1834804516984da09bc10b81e50a31459e0d48f96a12702ec84951658152070c0c5516382a619d425b5161817a02fc013515f827a198c186515d8c620baa8adc34906c90b4e310812105a545660e391578602453a8aac26f20f21b147bc51538e921d4a8a8c7510fcd453e3738366a29b111c2494fb980f2072c7dc514b8986130452b514985e6047430f82d29877091c11f8c3aa28f091c11f8c2ca28b08f462951439c7208f46475141848a08ec71c513f929227bc4ed854d0f8944f60ae815f1811322e6458247047e30da645ce2f047a322a89dc5790d1144e6095849281f3187431f40f581f203d40dc51378076019289ac411091544ce01c8110a263003400a8064a25f25cc4bc8281133944b60a381b8a257051c1925129802e006400d80150c31449e36085d6a16308942d690b0a24b0fe452451238b6a03341fa5121985e08d46bb50df8242437a88fc079223b15a4112511b8b1e174a88cc22500fa01e40715015868e405288bc92707f6292288ac1472039444e2f386148b931eac2e45111824218840d1874b05a1443e01b80b2a21b1044247506d827a0d4c0df906d02c203443f2c7e50e2543f687e814d0539442e2988610a1c316d4870510984d206cc17550fd831e43f414f51078ae2089a882c101037a058a881c6610d0d4406383874aa1ff41b40b446fb8df6058a87ec5ed096d43ee01c8060a1f31ebc03050f781620d0c80941438286042c0c34fb785263eda87ac293061943b609090eca1e703bc14e50f182561242877c285050626ba876c4e906a6188414990eb85a243a63a686be83d709bc0f181eb0605439e822826e87730ee420886c9096d43961bb83750969438e1498dcea1c3033413750df8c420b421dcc411096a123c1dc8f80a1bb0fcc8088fcea1b70ee40a884b8a1b300e403090d7802e043a86ac3b121a1434e2fe81071a6d3fe67fc81608f271e4c3bc46fd8242188437e50d18d821b14867c4b9219b06bc7cb41658e22059282ec4cf20b91bee387875481b704e437d80daa1971c1438950c9807a01a2863c7110d09431601e80b2a187085413650c186a61d3c377830d02360a4417350bf835e12e285ec1012177047409950b983c209ac13486cf03660ba285bc54900b20e5a109c33d04253f3e0668fcea16b021411250b380721ebc01350b18ae63e5a830c66b20c142be2348f84a15b03bc08a50a9843242a2855cdef048630d2844c4dd0c2541be2d4907e842741bc1098365034a06a484450a9852a009a853c6e91fd142960a181450c31428e0508f94861f04f418750a182860514013509f829606e2187c333061d427605582569fd7047409b47bf838e3faa2e4c7bf0b9140560a39014a137050c08581888d571b0c36486aaa133160484bc6f90f75425631586d4a127168c1f245e98bd21b52848c1c5211f1ba41b2425d8b460972846c1c52025422e02780608ed31da41d1506f84261b043628325035e41ba844d06f210f1b2c192430f8cc60c3a842c5690445420e29a8f84a10308f4610507f8dd2175a3c9c79308f141f60a49060a0f702b40868186a0f309a413785af044d1bee38286faa0ef02ec1f350758cea12ea839c5930ba541c6610822d186919c6338814b05360c9a837c21304d941b638687e58e0a04ca38ac70b0e291c4638887e4a0d708a412a5069809a07c2833c5a901863e8407183c91f2d419608f8136a0c715dc1ee5061876212e282fc0a901c541761d8905b82a619d425c46b58206058a2e6c0ab01c5171e2e686b50b8d416606180e2a0ab16d41fa5053818209b2823c58f1f413f460608fd0a053167c1c383e69ff31c2c3814fe3870e0e8a7e8c5ab04d93f3e2da826c9f931bc43b04fab8f921f9a7cdc0a9030d1c5e39787169aab116c08947c7838a0d9a3d7c049009606e237ec1a30f5d037606e85c90dfa1f1a3f8c5a907e91fbe059801500bd1fb621a8cb28fd716ac13547e981f617bc15147df807a3f423eec0151f9d1f660e490528faf072481447d380563eaa3e5c5251aa91f161798f9a8f4f071482a47a586d63fe23bec5611fc51d6e01b8fc88dd7148c375425d86ae09721d7c36d075d0b4e1aa82d287570db41d542cf86aa0b3a185c3530615097e1ab825e86f70dac1bd440b86de102a203c36f080d103e1b7840e88130dbc20443e589d60f923abc75b0ead1d363ad874c8e131d6c38446fd8eb61bf20d1c7a703451c3e3d3870e8ed71e9c3be47598f4e1daa383c7a70e0d1c963ac87248df31d6437c47a38f4a1e8a3c1c7a50f051bde3d286f68f1b1e943c6477b8f8a1dea3a0c7d30e811e4e3e987928ed31f4c3b447c98fbe1f723a8c7df0ea11cfe3ef873e8f571fa43d546ef8fd21bba3c8c7e90f211dde3f487768e9f1fa43a747458fd21d123dec7bd0f911e863de87a08f3f1f2c3cf47718f961dc239cc7cb0e711bd63e586f48eff1f643bf47378fb21cda38cc7d70e311e163eb87848d7f1fc435f47e78fd61afa3d7c7ef0d7d1eb63f686be8f571f9c35f44f98f5a13e23d4c7ab09f11c663d484f88e2f1ebc27c41a38e32068a389c71703451bbe38981a280131bbc004430986a60c22186c35306190c3e1a9830e88f313a423c43e789d60f9a1d4c36d07510eb61b683ac874f0db41d3440d86de10321c1c371070504662768118a04b)) (q (ReplayFast.packedGroup 6 0x13bc278853b0a722b4c8178b5080132dbc9238b5d08621774215851f00e21b1c3688bcb0cae48fc5a88539173e2b4c023808d163a00b4004408d973e2b4c01c8071011206ac0d880ef021e055c0c58be7053a00b40464be786da2f9a046c2cd05fe019c067808d03fa1bcc39381de97cf0c141888ae5046a3ff2004c36d16ce03a40044bdb8e5e2f8c01c82b3164e29fc077846b02292b7627784f115ba40bc5bf4b9f80722e1e103921895bf13bc2788adf205e2e3a562cb87173e2b125ebc04f20312f2e277849e976f48fc5c14b9f88be2f5a552c5331f091cbe3978aa515822b125c3d23117ad2d2e217923116c12bc62b4859a958b02241ea4ac18a6a45f2552d23115791cbe044842b035606c42168ac515822ac40c3807115e22b245c3872f08a22aa4290802f06f61d743b286f90e4a024c0af8aa51696092c54e86eb153d1cbe5608089035606c40c384ed157212945cf85230e5e2a940af899a8e5f00b41258a9d0e5e2a7a5cfc4ed13d52e1e562823d153d2d9e25291e896971a7c3c28f93085a0d445a58ab9094a47448f4856115420c4454e4b4b888e2af2578c071085a10ac28e855d16962ae42288aa9005e0dec3ae87650ebe3e4c37c87b7075a091c5784b4b8aba10ac8e88f930f6a091c2ae851d1fb62a7a595c5e7162303bc1514af180e24732562c46108d210b42158523005a265c5b0837b0eca1c940ea820316192a5616a8f6e932f08f4586498d8bce47e2215c42b16ce265c027898c932f13bc2158b6709e20e4c4c6cb8707362eda266c7d10f5910ae90e842b08ba2f6a215cbf30d9a1b1c276842b16ce13345ed83cd17ce48742228bcb07860f3c5cf8bef0d4a129433e8a66899b10ac5b38bf317b648fc5c38a9509de06ac0d884ed09e2126422b844508be2f9c5e58ac5030e056c2668b9f094a26341c38996899b13bc24c845f158a11145e5845717ce48e41e08af117de08e42af84cc80131bc4004442b97e610ac216922e885700d45f982c924422b145f9842b0bba2cac295837b0ec21ef43b286f90bfe48b45f38b1117de19fc5a5818124892c465628be71622055c922cd5517b52c461e883c5152a2edc5cf807116220232916c4ed09e21294261867d173e2fbc91c83c90ace0ef45788a9500d608d4049442b97e613bc276842a96572fcc27784ed248a10ae5e5837708562cac5ed922d248f1124909524597e614ac1bd87610f7a1d743c285dd081a039c562924517ce491c2ff863717b6116c813524797ce2b145f986c70da213b4527845b0bf21954532524597e614ac1bd87610bba1d743c2840d01ce2b1407292438f4200e4087815709913f960278fe4a45f110421a922f158949062129023001e13fc7c2523f89de13c4907523d88a6484a91dc445070548e627684f1246f02142b983bca46b1a8427152338bce0a8a588c0d9162148c62778498a45f484c5e5522d856a2b12915c6c703560d92910c4ef0c6e488253fc4ef09da29fa914c4ef09da13c41c883930a0a00541de519b806a466a913c04108be0452912c9690bf2259a911c93112c6130c4b45221893e2f6a90fc657093d097605d825ca43b13bc24c8bdaa2a319948a88fb6a437290c1fc8a5ca423484454a5219809a019290bc25b03b9484e27784ed242548562f29022a42703c42124a7f86ee10aa538ca7f205e29c2908c4ef09e20e7453f920f809e0e4a8eec55d0a4e4772906c1c90411482e2288382a4131b9432e5207808e0772902c0d9011d43ae30f90ea8f971f9c3dcc75106191e8e27b840c899b1f2c3dc87a30872056c33e84cca4071b2c2594e439c86469a397c56100de08d41d687750e5e1be4392820f011e09e40ea52018cd612ca8ffc071011d47f60a484baa3f712843138498a3f30c4415143ab80e215741d551f785aa07ca8fac66d0d4d47ce31991389f1301c42ae8f89075547c67e4837aa3df07e40ea51ed806a14bc1bd51eb8ca23fd28f4c0e90bbe10328f3c69d23cb14c430b51e38abe16028c4c53123114786286860ea3bf1d847d8457d8abe15f28eec37b1f973f2c2be51db886a0dea8ecc72323af1d8c7d8519ba33607528eac43706f5466e8cd8722a3a7091c0ea51d180e212941d651cf9d5a15f28e6c09309863e628e5c04d21f5472612b82510ad208a27fec5610e2e3ff28d4c223235208828e3c7490e2547160c081108ddb1bb42aa51c3823e03e48e0cfa5026546fe02681f4a37b12ac21151bb88c219728dcc50d0c2146de2f280f108aa406a8dac00b002e04528d9c06f011d037614180dca36315cc0428228a35f15841d551ad8f2e11e23c6c78d0e4546ae2a4805903e946a6282801503e946660389198a34f16ec2be51a588f6468e0278396a34301cc2b083aca33f01c4049519d88f612628cdc76306f5466639186f70125465e2f2860ea32b1bd404751938a3a3f6a8c8c5e7053d463e03780928deb1bd438f50af808242ba8c6c0392301462e34e8612a313179434e8616a30f01e411051858e3a1bb438f87b70a4608fc2de857d09ea155280fc47b203d460e01c8455230303c408a517f8a6a11741c150af8a6a42ba8bec0411f0945ee29a8382a2f3179481541ed809a07b28bbc3530cc61eaa8bac507072a45c28b9c1cb039209aa8b8c421092545be37285d08bd317b42f4516d99be0b2475150c3804e) (ReplayFast.packedGroup 6 0x3240f542998a260a623eec2490fb93f5e2948fd6880b149420251d5806647528d3c51d234d46161019184a28730ec8a1513b8db644ea7f5c1c11fd5434e26290d2a3a700b48e9520b805e0dea7eac51d1fa941ee26e907aa0530fe481451f9847247e28c4c44d2311079e3748366824f049c0f348118c6620428b8c5352415457e3159170a0fb0ccc8af501f8892407a830c4d520c13ffe26b907c86d70dac7ff511f849a447a8bcc45522f11fc606187f089b313b426c521d9b7e096c6b35211834a06bc0715205847608b46cf51f980de157c10751e780f20924024804d0fba41e411051dd9f1a045a8edc039022943c631990f0a2b707148ad502f89a640ba8bac61f05a144e603c807504d940be2088fe5829212da7edc92107f629127b9c03b00c13c9636786cb0be240da78cc0570725390e00b812522e935c66b883fb07fe291a6b8c91707f224925f9c56b07792f9e2a0839497bf1b3c277812909222f3e02981b883cf079c1744bc585860ab46674baf838602fc0dc4b87970e0e741cd8f4a970f3c941d08f18970735c47af81dd8a7607725bdcb7b05620b247354b7b9a4a0acc6654b7796ee0acc1588d1096ef33241648e5c96e72dcc73b82c919a12dce15982b11a752dae2f482a296b313c406181b896ab07241b985490ccd204689c812b088e1242407c80f102214625a8c79f0f1126562748a5e926b24d4082899496870a4c1654b1f9a3e0b247a34b0d86961efa584c5ad0a312c0e3658f96960302e41fe859f07cd2bfe03c822695cb1b1436586a495c3030c2e6c1c70b992b7e0e2836295af2e9c91c8af494b329645d787d895ab01340304ad18bce184252cca5915922d641cf87d8959f45f455a4ac988ba48c2562c31105cd2a5626680f894e303e43c887cc8f4712943d191d094b30e743ec49c788662f123ecd23f16ee48fc3ec8b4315aa2b5c4e382c31569271e15682b7159e2a5456247d9a47e2c042e086c70da6175c56a8ad715a2141427682030fb2002455a8a7114b22fcc48f8ac917062dcc25289c703d2081c7b78ac505522b3a3ecd23f15aa01345688507036e0ac415e8acf158a0b54103829f06221f6256ec17d21892b5e91f8adf05922b545688507156a0acc15f8acf158a0b547b94ad195c22b3c56b8ac51fca2b5456882bf056e002455a8adf168629c4077817d15ba3d82570cae105522b12570cfe505622b545cf8ab495bb118456e4ad185620af45678ad115892b3e27784f1159d2b6e01d8b8695af48fc56a8ad1840e01348fb4acf963e40bc5674ac989de13c456d902f16f52b1627784f1166e40bc5684a7189de13c45384a9f840e409254ec0790449296622a921293d3484453d491f89da13c403d83bc92370e745b047198302044a2ffcba3094a2f3a2c0cbe715c914e65f38b58880b19f42ff436f8bf62962046c01d022d0026004842b0b020234564922917160e745ef8ad716d502360468a9f1236002491c85810e32023421580890da61b1c2e8825506de2c249238b0c86df148c1b7922916010dbe2af8539160e0dbc27784ed0b76390c4f4840513d91d0616587410ea5246e0049239011a2b8238cc247046a2bca2c0c42b17ce00241e08aff011b00b4215800909da13c411e90270e461bdc046856707820ef45f3806b240a2d62046c42b204e1c7c3db823d0a46002491c8581153a02345644581a472022412a86d30d8e1744215823d0b021c6448f4581a472022412a90270e3e1edc3918763047a00b4291842d24720dec2c0845f17be1c662de89ee8b032dac572808d8abe3f6a004c42b00122ad4291802d123616048138719011a247e9188bde811b10ac291802d047a409c38c808d123d1c66391876316a21194233845b158916060048ab5123600b45818b150aba091c5aa8afb03021c64089408d8aba01c45a88581085a1194233808c96ab06ac363832906c9246e8ed83cb08562d447e58b5512362d728edc42b08ce116c1e5802d0a462d4456287650e4a409c58651cd81de043a813c02d0a4608f410181d492372bfc04481b703562d6407185c101b213bc276891a9f971b1c36985d696ab2f9c215471980122ad4232842d085614745a88719172a2c0c5aa836f0b7a3f2c7ff471980122ad422d8465085a10ac5b091dd0b7616f4583408d86da1c6c391876306f62d745b7808d0bba1c625cccf930755160627687230e3e1bdc3db80930b02055c33c84e2923f48c45cc491b9236248c201891e9ffb148c0ea4bf3830213b4233923497df15a41134be7873a0e8491f8b7696a3113c9094b1d8bce119c8f34ac596c22f8c8ed8bc48013002455ac42b156a0e7c91f8aac8e5f13bc2768445248100263978ac500122c745a88ad7247a1b1c368865509da2f142528a6496a300245a88bdb88562f2e91f8b7f175f0e7c5d74b518c6e117c8134b1d97322b5e22f923080132b14397842b17b6491c004836b0a4200bc58e8b51172a2e9c21785dd06f61d7438c84ef09e214ec29c8ad7205e2dca5a8c42b0a422d44017842f23a21db41bd4b518856491c5a84b1d958a1cbc5ed80090856491c58e8b51a47e0e745bd4b1d8e5e2c745628bdb001210ac91f839d16e504c68658130963b13dc3978ac517b60024217802f085614841bd875d0f0a129420680e524861d82569c00d044d00260048b54811b))) (q (q (ReplayFast.packedGroup 6 0x1c7c39c828880874aec0214b83a572323a023cef3008e3c3247ac45b0e31010e0fb851b008623d401691d30e361c8c7c887270dee16f42df8fb509fa2e0c2da82251b7e01bc8fc827d011d2e0e27e84fb0b6e490412c8f1523f236fc131853f1acd23d62de85bf18fd010e7da81f709fa146c0218c8f005a075439186f71e921f8c06c85b5236608946e4404383ee13fc95c90270e361c8c39387630a9a23d429a803b00c2010c00b804d04120bec18082a111f609f40ee8b830566354247ac5c10a3613ec47a92c1009e0e5c79f806108f600e479b91d51a71011e0238d60a5931b743e252c780762b52962d1db2587005c0304f099e120e7479052b79b9236b41ce8db098d7323c95b8c6aa58323d47a4839d1e2d43e636290f91f6a3ddc88752bd8c3e0474948520786c20d9c0e2835091eb3bfc2e08f0c8a7f14fc90347e387fe0fe447a4285850a1f8c95e52bf8562303295ec1c724bd4ad669682b11cdd3f7e07b8fdea45b1cdc38e81d4a05b00b437a91b2937700b400086f58dea07523f1c285137608b411f87e28e1b1b140e38365012e05c438647e38d8a071c1b284fd09f602a405287e30b6e2a740618dc109fa1b4c8168dad0a6a0df48ee92aea05b0e846e44c53827e059488149bb93de26ac13d89d3050a1f8e36281c706ca0294939925c8e1b071c362925d018224148aa463d820e27920b4c63d02cf059c0c881688c7b17e436d870d0e1e1f443f1900f0d121ae431e48ed806207523c5c6610f590a163c588ed03f20a1411f8c27047a48b4609428593de0a1447649b78c8a1f5438381398272064c09a48ed91ca1b1495a902d257a26b411d823f184e08f4959922d24de23b41b38c531f3e26da476c53504ca1b4c1ac81b902360bb42da89bf09d625d447686cb127a04048368c0d1376044c22a821d08ce12dc5f983daa57b26ac95dc23f047a450c95cc5c119014ade1ce8c70a05b239436281c506ce3de47bb84fd1356309c113800d20594ad695a89ab047e309c11e92b7062232441598c44a56f13fc27e823f184e08f41138c91003a0acc1518c44a56b26ac959c23b047e08f463049058d961b4c36286cf00aa099a3c5c78b120a2392958c7db0d054a9695289aaa55f4abc16482b11b964a0473c52af9a7a32a41598aff0622334a956c74922e918f62de863c8f171b141b28f77034e06a43c592ad050a073c4f7428585020a1447b52ad8d8a3ddc95689ad12ea24f411d823f020233ea956c8d5255a08ec11f828319f6040446052ad91aa49ac4eac1011a711e2e36987df007a1e2a46bc5f9020233f246ac8d50502235a46ac8d5050625b2472c8e711ca26b447c827913a948f61ca80c904d148860f8805924792b1627e84fb0d9e01341319221158a07d2625c3a118954aae487828312ad4aa6250849f0886124a953c14b0c31286650c82751255243e48782f705e2231a487c90f05de2342952c28311d523be4778283139d286e50d8275125a24ac95288e09437286450d897f254b0bdc2fc810119d54a8e46c81011189255e95182f705e2255a951ca2f05de25aa4dbc9b705de24f2816c3590da640b402f926f0f5d497e27e84fb1f76497c0714047808e0772950d1eb079a14da94fc37d0a6d4a7650d8275125923ce03b88f2a5372bfc19f8068a1f33ed401b88f31f6a1b4c01b875b21f14a660258492a3cf204424f4905806e40b48f348e7920a0a0c13b828111cd49ce060835924e54a5e06080e1006e49ce90c9272a4ef054c19341f180b207c202ac05524ed3e9e30f8fa71fd54a5639f8746a4cf031493352938bf60414698436f8bf20dba937c1af24de09a2948c5f90db20704947c63f13671f543838136920b26cc4768273120926ce13a827f13654a36467827512a1434e02b8483072d3f7e18982a29f9b267452990d314d52f7e5ef8fcd1fbd4a2e38287490fa24a2a93cc66321d93f7e2da86d307323f7c00a9278a51745d409982b50c7d4a1e2de8efe9a7334e494352899e7a16f479f4bdf8b6a2f7a7e6c5b50da6120c5f3801501923f3269cc5c10b7e34e2943cd230b7a3482942c6d90bf218fa8f3c6d3006e017c8f3904ea507013402582eaa5030c4457f527f91ee0a144d5527d8ed61f52479c17101652396472827b050a23ca92cc03d24b149ee49f827b126d49e602b8fcda0f23f341344bdf97ce0e4400a80c917be41e418b8268a4e7019436980150f5e49cc922527785b607ca472c8e504fa269a93ac42d022549ce18b9078a4e309f449f47698ed21de27f1c42d09411d9e1c38fe308f21e443b3524b8dba492a937c317010241e2936c317044d49ae4618285126d49a636982a1053e0c4c07981b8a4cf01e41345265870e11e2931c341054543be87788faa4c31b4c0be85d8a4bf030c2db525d838e0d9a92dc5f91d65275e13e89d6a4b305f43d95257803a02ca92ac4db0d4943fe0de90fe89c30784174411789c2045a4bbc10512ed494e37b91fe91af0a1446b525188b21282927c42d012b194425040918c3e190a000c09500020242926c1530975492e30f92498b86190c923c7d10f8549160608268a487070c0c25241809e0e5291ec5b517cd48d633e89f6a45b13f427d922ca45f001c049522d84c607c4914c015044948861318222a18745cc8615169a01245a2888c4e92221449e365912683d7) (ReplayFast.packedGroup 6 0x4b642504dc5845a08fc6e24e959d423a541ce8e889e1f0c8c4ee4ef5888a124a6b3cb871e1e0e7c77a4bdf8406359a021cbdf0ba6010a96cc41123e5359e0fc8d66a2ef08341498d90851b470431f419f8c3e45da0cdc1010d7204e206dc0db066a04040cd819f05194b5e4fd82931401036e0e0808b0202036a934c74524d149ee17b89f324d71b644f089dd13b613ac331829321d7047487552698e9e0b3c12d830aa3af04ac1754bdf8b16010a13cc8f704f2274a49cc2031e95046e87c89c88087046c02189648e5749ec14082771271010e8eb82770236253c93580c109fe49ac0e386c506ca1cac92e82fb24d2010c2988bdea4d7475c141811b1199475e08d894893a30fe48eb472b82362744935828104ee1b140e3836524ba1cac49c526b8d8a27440e3836524ba046c395927a93a3046c935828105062302470c8e112e924b64e8827f1259264e080810513254b5611e8c0e92ef04044bb52d193e20bcc4ed52cf8c3e0d54362859d1ef23fb451c8a6b0526198c36c90e9a1d245d2958c6c50b3a3de47f689111252198c8bb85f9256145461aa9150a5934b244f7529785f6497e0f08208a4431b14367897b85fa195a470c97b04fe238287cc92504fe27ba474c8e9050626a2477d0ef050223ba7e6c22d194d2f7e36281c706ca497c9308ac596f617045b949cf9a760e8468346b98bf21b6438187070f921f5434186b90c7d24ae4e7827f1255286e9108bde82373f3408d80430a621b1494b88ff13de286c967836104120d9c87c81a7158a4aac60b52cf82363f344f792cf25a216d496452d19ae208ec11e90f918b54b3e08d8fcd13de4b247e68359252e286c02185310b6a35c427f86d3040e49bc3d78061001e00e41508b7a943713fc021811b1f9a4a5c29888ff13de1b1436782fb024e0d84104836700c207840d381c5001e00e417392631435305e11e822d182d4b26492827514254aee470827512fd4ace2fc8688a52f019c7e6c11b00864a5c36281c706ca165492f80df24c214cc29885030a021b4c967809b07a2186407a84731f994a5e02184fd09f64acc3629296a49700dc07151d78a9a492a08dd1d70236019a923c5c3248e191295cc0c10d8a071c1b2925d0d961b4c93987d7001a41e28ebc043023613f427d91d7256716dc06181c725654a5e0e38365252e497a959d25f006e0f2403292a1809e0fc28ebc6c524ba071c1b2811b0e571cac9394d4f8dba15342e187c30fa2191448382810bf22732483c5f913e51cae01b925e8237010c298811b0e564acc47fc6c50d9e0c0432b47c584ee0a0c483472b82361caa3bdc277050623fa395c72b0c6e43e42a692a103ae076c10485b505da35c463f823d25711cae17d820903c2076e0ed828304fa274a0edc90304ee23da08dd1590236010c4f88277142a45642da8a4907f214c40ed461b9ac21d4a266c6610999076e06081c70d8a0d9427f925d05f649a492f926116f5046e95d82770dba1b140e3836524ba0bec10382ed03ee010c29985310aee13fc2ce854d0f8a046c08e861f01221dec3ea83f90e0e04dc0de92cf12fa16d44c7411b8b3a153413b86dd0da627ec2da80c124de28840dc83f902361dec2e18efd0c361f0c0ed87050fa21cac09a91d70c891f163e28d6f13f60acc06092691a9d4aee362925d05f60bb40e386dd0a9a276c08e80910faa1c1c92f8135015204044bc52b393e24abe1418926a543011c4ed8283121524d60808934a4cf070c82f47938f260f9a924ca470f322972814c1c316b13a6e148901c8f33047c5c187959d3604da3bdc6dd24911c260928428832b04741c3862108f21e543cc877b0e1240a40ca81369a1b340c686839d1a5947e61168daf9b5e0e746d4501b970e3c025c1c11f17053fe60d682ea9b6304748ba4dad897212cc0a6901a98e30474080828c98270e1c5bb4b83870e1cee30e8478851b06f47fc8132850b08b465540478a9a4b22021d2bb047a08b411f8043019e0a140fb84fb17064acc6d682590b6a0a3439a873b0e4e1d8c1039241008e304c29f8c70808f1b140e38365040e491427d85b524824564060825903ee13f428d926115fe0d046d885350c26011c2168f95806a0dea6d8c4fd255d36b695992bb045a08fc11d8043050a071c92f84fd09f616dc02e805b0186140c28084fd09f61b2c36280e1153a4b546d18dc907420e7c6d68dc51b6214d495091f9072e434c35286191f2a2d640a5835097070a14959830125664aec11e823f00860a1436986c5038e0d9496880c1040e49bc0dc8b83040e0174281850124ce3e0424f8f3f0b823d52968d2bb04ee08f4116823f09fa4b4496a8c8f0a9a285296aca9d1b81498601e9260a5a702947bf52d18b822e0c54e8dc8a5774aec4f752cf838602a492f52cd8d8a4972965c0f7037147e606191f8a5830fe44f052bf8c3e04747d452bb850a4acc18092b3050a0bec95982ed12924ae64f886dd0a9a276c30f811d0c861f543e687070e8a04d415882d0a5671b1492e8042a3f301dc03d8b5921a60fc28eac4a10822127a79bc44909253bce23b849e80870a1487c84fd0d8a3bcc2da8043047e309c11e92b3044608947bc8311001a0074622810f257d3bce87c8ef3047e08f427d9143248231c41cf8c809e2b04ac1744ef3850a43e4021c04313dd358638281389aa3)) (q (ReplayFast.packedGroup 6 0x19748ab81c5034e069447f84991cde1b3c30085e506a2124c80092290729058e2f386170a32009493141358b72169c2d485a504f204c402186c50d9e4be409a925d05fa0bb44f089d31cde26ac4ed875903b2279c1698621235a1d2a09ac94925f21b1492e92f90b7209e409889ab13c6429c17e82ed0b520ca436586c50b3a27844e989db0176041408e81d9026a1c0438187310e8a1c2c12f82cf04160a4414989dd1ef20c9c1a08979027627cc0de84c502c54cae34f8616a653136c24c532780c200ec1eb45b98b7227ba80dc0190729160e2c180909acf359c80d5325879e174a991c10524a916de283850d0b6d4c5e3899036a55b058c388900ea4d72f9c2495255823a187c1464a95834e123a483c4d11ef921560a7822484f309e44a447138c0a1b2c362925484f327c43628279038e0d9492e82ed0b7204c44f789d30b520d5c4f084eb017621544ed811d120e3fb41a0897913ba06f409e8293255a1c4a483c9d306ae1b1492e82ed0b5227cc36c89db0c3e04742ce890724d63de4986897890ab04c44e985b913de16a44f080bb09d6010c42a8853206e0d5c2d385a50d8a09e492e82ed038e1b3c97a911920d24c144ee8a951fda25e40de8101027a4c5c4f39321823e1f9298fc1f919312a56362827924ba4bd42dc89ef0b522784275804310aa214c81b813113a60d5c2d385a5038e0d94176859d0d9e27cc48386d9263e4c847bc89dd0cc641a498b8a9513cd4c864f986d9120e25e41a881bd02020a5c8e189e70256104c17581f123e54c7e362827925ea26ac3098644a63b04048e041438152137407192110286061c01c9160952b187454a531b839a0bac05493198366038a92ac58f24a94c1636586cf052e4c14175531782560bac0ca924123e549ee365841123e612cc2a083b11fb91916250864484f309e44f84f0f865a41b213cc13111ee252413c8f0f0d8a0d9c0e2897906c20ca40d385b913de16a44f084eb03820bdc080927b13b6047430f9316a4f716e44f785a913c213ac021885310aa40dc2d385a50d9e049c1738195052e2774836811f25e6279a787c13113a60d5c2dc89ef0b522524362859d05f63c3c7f68f7924f53c3e17d89db0c3e252408e82ed0b7227bc2d489e109d604c44e980b706ae07044bc81011e1e0ca498bd06d13ba0d044f989070db20a32787c949023a1b2c3628365034a3c3c98ac70102653c3e3a286ef05a204f41488f0ea627104c2475311834a0d92971c4c525c54be609882788b7316e44a452f3872a47ca2dcc1310b724bcc8ac92f8a60b06b41934b2d8386417a2dcc9f125e604c459685070b7214342db81c7260a417e061905ea6130404984530f882e0ec4259530d837a4c2e080828ca5fb15343214b2d8d8a4bf4021930b1fda3de4308829f13e21b149798f791fda497417681310b3a2cb2985c9f1260b1b1497981c706ca497417692fd12f2276c0de811d02024c141a089dd26130a4c983d1750e961c1c0975305a5fa1b14979925d12f204044ed861f023a06f436e82ed120e0a32981c03d021d43a62b1859a965b1b744e989dd13b627cc48383570526198c08e861f165a43a2980c1c9039a0b9297fc6cb0d8a136c35452fda5e604c436292f525f11bee83e8333027a1bea97dcbe723e54be64d5827b13a519062a68640a5ef128494952f585f64972979c13103b52c262d88b08a5e30a5c1734131826216ac4f752eb99d216f46734fe5882e3f92932c5b50d9e402472186188243048493247678ece2e0a3c9c1050bf60a323acc49508261cd6247848b02520e521d1c37706e6122a0cac1cd06ee17bc28c4131832a07dc2d785b30b6a010c2ce86cf252e25244f089db1cde13ac1fc8355023a0e8c8ac915711ee06ec0d381c5017249044bc81310f26279a098c493082610744f189eb020604fc09843a39292276c1fc825913e24b442a686dd008e02443ea87070eb23fac14387350e4e14fc1d152b9853a17c2401c8011006146242dc85910b61462737c85310aa14624a2c03700c924161018ea88ecf18743c887cd0c8506563628e6f24ba0bb44bb85ab120a0bf495c89ef008616d436286cf135615440ca88031286250480483f90c06195424a89470c4204843b341958b6a251424a89e113ce06544ed52b98b5627bc3628e6f24ba241417e89ab128a39bc362925d120a0bf40218651093226ac2a886c5038e0d944bb85b50d961b4c36788552012390c95c87d723b649141888b72920b16ac4f780431cde25dc2d986c5038e0d9450d925d0606241493f89ab0aa2127c2da8f1f25d6278293fd1f306ee104c80449058b5627bc73784a1120a26aa737c5ab24fd25de0e581c92489251636586d30d8a1f5c359492f92ee2514083892e9ad73e0424846b384061aca482c6c524ba0c0c4f886c5038e0d9492e85b30a9e07e46b5890505aa39bc1588d2d02da044a359c1f91ad519161018f568c8319143598640a5df1a84309527fa4fe27ba877d0ef13e94bb62c585d2a35b0e1c09091ac84f309e44d552eb870e279a384c4910e12122a974c07d044947e68fc822d1b7d3c4e79e8ef9073a3c4a973c4bb035a124a6e0c23f1b814b9605d879382421e4a971c68525c31c440b1419f833e1f6a6e0c22d1b814b7e49d8273129d4b761d284ba8f270e1c3108792a5b71d2416852d9893e) (ReplayFast.packedGroup 6 0x208e2d385a5104a208c1a88519223241a498246459362184c49d8a0d0bf6191249dc5f90c8923a63628131008625fc8748f79033e02a461348d58d8a1c3492e8193008e284c46a81bd05da011c47448d58b4e06f40ab86c5038e0d9492e82ed00861b3c97a835110be218450b90370db204042fc82972386283c398c12b20d20baa386c2f70326011c02186cb0d8a167438687311276284c2d4885f10c2285c4be8a0913f640dc36c8f791eee13ac30f88d514020ca48a88a1092771cc4496c1bd11d3285c4fd86d90bf21d9e30f811d26151cc609886c50e621d9c47481c506ce0bec49648e98262010c36286cf104a208c474903705f60d9c1b081a725e20d42398c131008606f450985a50b52169c4818a1704fe1b642fc81011362470c17d8731141d1c36023870d1416240c50b89fb03821b642fb93228e1b011c09886c50e1a24b417d8367038a25f2496c9b104fe240a474c8d904fe25ba3b3c97f11ca071417d83668e1b011c0ab8a0b0206184c0898047026217ec3b38285223e4b520c9c193008e076c4748fed026209dc4be86c525ea04c413b87bf06520d0492e82ed14021c344fd48e9808e04c414082771361064e023813104ee064c50a422f845a372a0cfc56d0445064e02386c503b6497417686dd026209dc14089b1142e4bd44fd861f023a17e431f87cd0e8a0b4496b8f79261a25f208dc61d023e470432140478b56011c4b2804712ce04c4140811b1fda1b147bb83291ef2011c2da859d0dba256c49d922512d2256427592970af2198c4aa819f0d05046e02385ab12ca046c023813100860a0447481930d8a071c1b28341065225dc2da86cb0b3a1b3c4b3881512b624ec4ac86dd201245ac275929712aa187c8a8892d12c5064e362811b038e0d94474834102620a04194925d05da011c4b38931127625744ac92970bf6041c09e895516860a4c3a1873d0e1e1d143a791750612064c117816091d304c4140811b008e1b1492e82ed0b6a16744b3895b127625a494b857913a2255208dc0470b562594023813105062332023c5ab008e29a402385ab0262010c08d8fed21d2286c4744c45847a31aa50dc9770d8a07141b382ed1ef23fb414085b50b3a1b3c4e588b114da28ec94b90090af21b6c3318a2b21da0a4c52f92651c86025c14e823d188923a6957813082371b1408d81c706ca0ca492e82ed008e04c414089cb133e4a5c5158a1b008e046c02188b10b6a2924098828113961b140e383650b5616cc53690e906a215e44748a5f093e0e441c38f2091d34a5c362925d12ee16cc54f88e894370d0451d870d827a036a08dc1310506011c49340db847a31c2023c0470236036a2d7c6630db243b208dc5ab0b6a291c275816314524a5c386811a82c71b140e2836705da047496740db8b56011c4ce81bd0b6a291c45588ad008604c436282f70202036c92e81630b5e28a4181861f023a04cc38087450f220b448a48b830526075c52e8a3911d3491410e92648b5f1b140e383650b5622ac2d985b525ea286c93f924882c71b1409885b50b56011c4ce82f701b6071c1b28101115616bc2d9804314a612840898d4f11d24a4c94b834102c628a451c8293199d036e6b889250116036a6a7c5ab008e04c40e789c895a708fc11e8c0c91d3010c874813113260dbc3b3c1130c2608fc69e404791d2011c3869297008616ac7f690e90d8a3de492e85af0b6604c42a68a9f22891c3602185ab1fda43a43628f79038e0d9492e85af0b6604c43868c2715a649ca023cfe511d2353c02181312212153436281c706ca0d0492e82ed12ee1b742d7912f0ece011c0eb9145a48a2bfc8a1476790d645ac3b3512f8a9a1b140e383650682497417689770dba16bc34f8767008e075c9228aff1f751d9e2da86cb0d9e28844358767201228947218413257144262a68113094234b40808105132143f62fb92549fcb353c36288e924ba0bb436e81310a9a3f942bc8a2d1342047404881bd26393f9602188e90d8a49741768d4f0a9a16ac87483030b6a16747aa849f1fca3d7c2fc8a2d13a2292a7f2c6c5038e0d941a8804324ba25dc2d985b50d9e18442898e430c322a7c10e92449f3f04042fc89b69a9f1b14474925d05da071c1b2897701824bd46a785b314361b7409882810b6a010c87e89bd24fe15343b389c29a9f16d409882810b3a27344de857907f2353a474c131050616d43628f9f038a3fb41b382ed11d24a5c7f248e98dba04c414085ab0b6a1674474813507f215342bc85f9248d3e7e88481310506242c1798f9ea21304c41409297254943f62d5912f037a04c414081010dba1b4c08989c10bf6470c4e1812b037249bc13188e10d3e0a127f2c6c51eee0ca47f686dd122e242c49484eb0c3e15e49584f9f8dba04c4141890b11be06f40808f9e9efb133c7be4f9f823a187c3c9813324aa246438085f30bf21d1449482d125fe0d041498910925b134420b90fd0be124ae925806491ff179430284a10e6923c61318f9e91df451c8a246a78d961b1435383d10d51238611f822d195123562698fe48eb3047430f928a8b73072c0e481cd221109e646a88e084bf23bc4954135925a0a0414188f0826309e42dc81350262010c12f47318d9e049c7e1812b05a72f9c0ca849284bf169c2d485a511fe097c3018e6e84bf0c0436283610d9e)))) (q (q (q (ReplayFast.packedGroup 6 0x3b6a47fc0ab008d23562a08398908b3b642de8ed6904b179c150482381860fc240dc2b319a52026365824906461e42402ceab0b7a3aa23d5c415091d1e5e94485c10b7e3d523c8c56d04511c4e2a083908533049c14c46b1874635aa338c1cb04a9169607785a48b5f03bc7b045a5a2c2144c15040db8d961b4c36280da85a701dc03a81b8850b03dc0d1c3130539014e0298394833f15b41124195810206e206dd02103e9011e09880db008e065413b894e832b036c4b28131008e036c96f911b01b6259c36280430346071c97a925d05da036c0ca819f1ef216942d385a90b3a1b3c054867109ba44a407186110e262f9c0d9828509221ac44078143103620242d78804833f036c4b48043008e036c36281a325ea429c194819506a21b642d4859d12b6253c40a881312aa13ac1ab90370c3e208c91189630cc23eac8074195808e068c0e385a501b6446491288d48327041c49840db832a064c06d8a68832b446c0ca81a301b60b4c0cf473188da11d42f286108d630ddc1b8846a8ce3070c289851502850b4e0e188af1162050a142cf37093d067e3628195008e3de40cf80db11aa29b42fe8a54832b036c098828504e6272c88d85d30086068c8538351038e011c2d2911905a6036c3c886c524ba0bb4098805d032a267c080810f0e610b4e01280230ce240da0cac3290b4a169c365849f05a6038c9308089079e0f444cf81bd020204e4381870b02c204ec3588327032a11ca3c8c0db126a044c2d280470f2204c2169c5a50b4e16a436586cf035e06cc05f82d3064d1e4625087319f9a2a7411e8c088e27070c90881868d6340043084645820223a2185c4cf09650a960d3931883470a940d1813104ea2332152c0470346253a142c0db008e28520d1c04701b6285406d813104ea249a0b1c7011fd5048608081bd0db217e492a40db808e058c0d187bf0682067c19486c524ba0bb415285a70b523fb4322813100861b2c367828501b6260c4188833131e261c30f8293206e36c43a587470f2e1d440908fb71332266c72188ff083a4ae206dc1010d6204f410681010616036c434886b262d1c361c284928d6306f42d48357143e21e443d8a31023a40dc27580bb02661c043a286ef229204ec09f825b146e241c18542858f7e0d047f6813104e6010c36292f5108621144b989b9206e04041068713050a2702185c1130942329a142c1130bf60a1411f869f1951068e15285a90b4a058c098864504ea011c48b84eb01763fb4098827511be06f413988eb06ae0bdc080833506160d040cf8911041a04f435882fb1216047414981a30eaa0c22358c131193e496460b430b9fda237c19a810106ae1b2c362836106ca0bec0d2890b0616067c488820d052632848798d8a8617242c08e82f7037a0c9480e8225010a0a440c784bb1b6224843a5813f03450a960b18fed026219141398193008e1b14964925d0f7e0bb419483411392267451c92f5041a04f451482931b62454c184416382c6011c322870d214e0ca4362925d05da071c02187310f223de42d481310d960a945258a2d147a187c08e820d052636c43a587470f2e1d445c1830b1f6e0c2453086b114ce0644817879314ad0a96023819f0262010c2fc88d5104a050c012851310d621ec15287aa904b073428a886910f21eae30891768f230bb42d485a506ae1b2c1a887ab134222cc45a8a4b145a06f4080903709d602ec08e81330e021d143c886ef1b622e0c09d813f052229845338327083a42d425d47ab86ae1b6419482ed0b4e16a42ce86cf0bf220944c188311066263c30f903709d618fc3ea87cd0f2e1d143d58b831b6219844cc8291133610748b18f2523d61cd2412c6cb037a0404474893b104a0ddc1ba924d114924ee0e581cd24ee228a412c6d9020217e40de9037104a49544118a2691d31984261813f2559209636c81010bf206f4309811324aa1d9e97b8a228e631b1492e82ed214e071c2d3813104e6010c36792f5139a210c42285f9206e1cc47bc819f137208340a189c10c262092398c9cd0db217e41a88973052e06f408091c30e62270a386c13104ea09cc47585a9122e13ac02187f90fee40dc49486d902620cdc386890b0c3e1d9c11f92b08ecf17e417b86d90ece237a386c6c505f61c349034163826219141398193008e1b1496489c9038e497497a82ed145223a40b184eb20be291a474c19314d617e436c899d0ecf06f43b348d58262184c250822d1b8d2096082823d050a05f4614482382a63df2387c4cf22c51c3636286cf05f60a5c1b381a705cd19163228fed0326011c09880431426217c430897d0b4a16a42d38519037a0bdc19a8101141213ac38689fb023a208c48187bf0682280496b813d22ea1d2c387823d02c1208e7f6897d020204c419a86cb0d8a022c7878a0106820d940d2901d064a0a6c1128079001a043c600470d808e064c50985a90c8a04c402185a70b4a1b14367870d12064bd40e789b08e1b28242758fed12fa040419a82f704fe26c417d812706ce0d840d3834105ce28040ca906d023e4bcc5074645808e064c38688d511d216a4362925d05da167450b897d14121b647bc84eb14020d4c331864513f64b5c8754645808e064c38688d511d21b1402192f50c8a1b1497a81c706ca1b3c41188250286072498d482586ea0dc426e80a907a9) (ReplayFast.packedGroup 6 0x16a4463879311921c3409382f707ce0fec4c743e7808e06ec09388c7119216a43c9870d07f61d52093c1bb118e16a43c988c90e1a1b1402386cf07ce19144c182fb024e0d841b3833d034e0b9c3f4873d24d6266239ec2f70c3a047c948464585ee4af21f3c1bb118e16a43c988c90e1a0bdc0dd88c7119216a43c9870d0db2070436280470b3a1b3c3aa81010bf20ce48e1864505f60d841b3833d034e0b9c14887e905961d0c39e876b0e9e0f9c83e838523e628d2322c1bb118e23242d487930e1a1b6402381c10eaa04042fc91c3067204843228a250ece1d046b087788ecf104408986130ecd1d5636c81c10d8a1b2c08085f90672470c4748a43148a048451082fb06c20d9c7e1833d034a0a443f487b914611c360e085a9133e29243aa83fb0e191d5608080470d961b1436782ed05de0d841b38a2b067a06940d38a3b05ce0a443f486fb097a130c25b8a648e1b16a452484eb0d8a011c19c810103821b3c38682fb06c20d9c19e81a714760b9c09e86631e1e0a443f4830d023e1bec3aa8a5f09861dac3a08a648e1b16a452484eb0202070402386cb0d8a28ac08e8f0f14760cf41b281a5034e0c8c148818f262a167436787450eee437c1f3870d14bd232602385a914da268452582f709d6232408082f703821b2c3628a2d023a3c3c51e833d06ca06941918291260d232652584eb13421b1408086cf05f6049c1b08367067a069c51e82e71e1e1fa408f92fb14c1231e0238091124e24a446f86d905ee04042fc8339037a23a48e18921123a25ac0de81010d8a1b2c17d836106ce3f0c19e81a505221fa448887b98df612f425b47498fd247ca3a0c59d07ce0f941c283a51a9d03e608f89b301f106ee362804722b6024402386cb0d8a1b3c3a482fb06c20d9c194833d069606ec0d281a705ce0a443f487b91cea1d044be827d13391d067928741020228e453586fb11d212f425b8dc68e8309f417b8101142e28042fc874120f91ee673a88df124e04043dc84bd096e24a447489208f7324a437d89108d6b131435a47498122011c4968329067a0d2c46388c91cea1d24514827d13f51d262ce835505e6187c46887b91346262436c82930cc636c43a387490ea21eb40ce830c8f7328e4080811d05e61ee2468c27d12fa09f446881010bf20bcc50092d716864a546d848d1823a0bcc50381010f730a4c09e8f0f1b621aec3dc87469193234446489ff145d2326790811d05de28144c08a1d0526040483e8f0f0ea61af496d48c78b3a243c49388d9119e231c45f88c911a61b741aa861f0526198c83e87530ea21d243f381a122e92366485811d124e187c487891511b2238c46d9285052631c248ac121037a0474984891496230bcc0904a37807203b4088492d815e0244023825720020bb44968b111cea011c2cc8a369623400417686c506ca06ec49681a5012239d4485811d11be04044b581330e021d146d8829105264074488492d812240ba492cc9704b6329a3c9c0b9016e2822057c04720e602ba1b7c5f91acd0abe2e085bf1ebd02be02380b1015d05a61618d24815f022404880470d8a40bc057834b06c20d9417682fb1cea06ec0d282af06de26745148101023a05a409986b70e023c3c3a28a391d3636c21b7c6dd04fa25f40b489fa855f1b14023834b06ca06ec73a836105da1b2c492890b0dba187c08e87931f5624620b4c11d02021b2c3629255026617cc38086a90e8a12f46d882af21fd02be0488e7502d2011c057809f012240bc17b81c1125a2674535810106721b642fc8121238623a45148a5d14c60bec1b784cf24f524b636286cf04fa217c496886112fa0bec7bf810106c20a64173824f067a2c449754169812205a48174ca9820232a20b4c0891cea249446f89290dba06f4080833911d20bdc2fc91c31b8e05a448e84bd098a246493d896a82d30ce40b4503b9d3e3d0431c8f3ca05f3c944934e3f99ae0ac471f50018412013406d4a0d941a009a7f2c2091f9b00dc56a4fab8696166426d8ff086df044c4c9836f0c2633aa4ffc27d13fd3df607793029ec303bc0589302885303ec2144f5b80a6124a79bc03700c128de51b827d125b24b44be4f25942a3c8613e8a6892d724a4466890b0242237a468c96b12a609f44684e75929e259413e88cc9b970d9c0d382e89b8f2484531827d142135ae0c5845b0309353e36586cf25cd186e2c685d28123024402385930c3532a614986fa8c8b260c5168645144d31ae0168c088c37174c048c6c525ea024430d896491ff0bb492e461b8122186c650805b01b623fc02386c51fd2092c4b38c6b129d32861fc895a98d7153490e461b95c2011a048c0470d8a456c04880470d8a186c92e92f5161a0bb451b461b94d20246362925d008e1b14176915b11fe15dc02386c50c363fa497a8b0d067a0ca436e854d18d604e4080897d1306261c4d0811d05260244638c66324d21f32635c7070d721f540488a2c8c373fa497a833d161a267c5158a3b14da0404149861b20f9283636980f3259523fe02386c511fe3fa40e3833d04aa0a945064b839a660ac473a4a37933a29ac0908a288c8b06f43224a0d8da61e44506903a943f053c9534a1b85ce081c1754a0d81021e4216fc4a105bd27462df8f5a938715345b9493b96e60e7c5bb4935839a03dc30c4917855a39aa483ce4d0566)) (q (ReplayFast.packedGroup 6 0x13940e181b921422d4601c82c9154d131e27384e90bba10c42638b51080d131e273867d0862131a03dc07b004d2c5e01c85dd09ce13a4123802d162e1c6c39187850dee101c207842d000e03947e28092962f00e458b8d8885a70b4c0708f3696db139c27484350bba2db43d24ba585922aac224918c973319f42634b8d804e03847c64b6d9f92101a03ac07500f63e5a1d3c4eb09ce15741d34b1783ee019254cc07107511e063c0910916d91e068888acb007644645fa878115322f845d284fb0a362fc41cf85bb00622e3402791a308f62f445cc86f100c608fc58b4ba5a2322fd427584e71f0a0f0c2168445174a2f442ae83a71f1644a25ccd12908660f345f54781a2222b2c01d911917ea13ac27384e9005644547c28bf109f6146c1cf85bb048e2e345f0804f234611ec5e880e700c61bc4894840f086613dc5f591a7077e1ed45cc8ba480c713ac390878103aa10040fb80cf00c544568888acb228a1e0488a515f82b644a48a8cb51099144568888acb007644645fa84eb2229451621684e70de21e848948bd108962fac897c15b099144a627384e901ce102288cc4eb09ce14cc1e78f8515320f2c1e0842d17d62e940ad807109920ea43cdcf930f3544465f8911122122db402091191f0944468888ba522122db427584e70a662fd42ae83a71f261ed47218b16a24b03c40135111a24a444489483b117c213ac5fa8bf10b76291c25086e5073e173c65b8b8ca25344445fa84e717e216ec2e98a62a24b44245b6911988be2f8288ad119222a100288cc5bf162d445606c8b16a22344241e08b6ca2130e845f851078dc60d821d6c55d075943fe29791eea1db18043038b08a1d718a436a509980b24262860c6270cad42d611e822d18513d8e7b181f499130b241598cc698df319c637839d191142662a48394992f1acc64b50778c5e12427bac319220d35462f4829e912f225c44c85fb1179225e2fe85f9112d1a1611e902704063542144d22d05110c3e36c8663061e3dd4342506d8bc6178436a505f8cde4c3a59ecb3d037140ce31286230a3140b630e86428e77047c39d501b8dce497209bc1c1026d403e36f86a4a0030d3485349118a52244269fc627092107ee69f820503f53dc62b383bc8e270e443898f258a8a1b52790c3d9154a0f5278ad0b704de16d43894f0fa2e6009c822804d04dd355e0fc82011aad09c60e482709deb166c1ed4d0b9a163482762c53123c2166a4d9c9b31c053a6e285901a9977141c029477d8efa381471b844119753a6627d85050b3534fe69f8de29d2b0d247f44c53837e0cec0458c529d0f15942cd476b89b61ab2399cf651bdd097612e90930ed61cca52cca59085539d637285d69c871574708c23f232538360ad815f1961342e680839d1a1535de1b98d769c0f298c53584c3133925ce4e684c312e51fb674a87ed1d1e0e6c74c4a3d984e28f24d1c17f1345380631593129b630bcc6d84dfd8b4641da6e3c62b1c85362629491d29b0f18cc78a41f18a9207c26c2c12522bd35ee1a39114877343941dc4d47809e4a620fdc1fb1a8d35e6249849e9a7f07f469f4d778a8214626b0c00f002e019251eca3d1ee208d461e454397be150a6a2c011003201926a1cee307423ae265bc04f17cd325e71681fd1a8931c61cd83a11d892d0e2a083e92481297e36586cf092606b425b4989898e1d7e3cf875e8ecf26243b390328efb1df4660843b19651df621f843d1c15150e71081fd1a8507be2a181ee8e2f158438b877c947b08dc7b84a3180e646ba517c1cb04a5287666c8ceb086a3382506c5231ebd281e29185290a5e3c32244c489097528165028441086e3a9a502ce9308723a2a4ffcd81046e38ba4d9ce31088232e24d1c03d089e41424c4d03308721104700496b9c4608dc6bf492d87d23f7248ac1cd141910a62f784289223157c11c806f2132023a487c23f047a3202468c2471869232646888c891d308dc6c448e39b0a08dc71c48db984e04c246cc2371af1234e11b8d7a8eaf234c3ab8e0707363842469cdff1c1a0e7471048d1848a08cc6c348c99aee08dc6fc48c78942215677a849e8fdb3a541d0839f1d0d1f9e17992548f97091c62f47b99c1e38b41ce8e028f2730dc7168d810eef148c39e47678fda32da3abc39f074237f23aacde11c5a18e4718474387620fc23a0c09b25a51cf611a902c8e1b40e442a901c8c8b116c250461b81560f5a2cec4a1082a127a0b0c13b02c10f9e970868687cb4494534430d815609520ddc53115a106661a9861f05e20a4c35f874d0eae02be8ba81990619024602380910d8a456a048c1bb015e011c04885910696095a096c47f0259049e2c98670812306ec2d480af0122011c36586c5024e259c466893112b625a4912894f0f2606fc19c84eb06ae0f9c19e836106ca0694191859d05da0f922cec0d90c362b4463143e792d224c419c86cb0d8a16743678959027a198c1f3895505f60d9c86081a5034e1f6c173900f0fd212f425b922287cf198c36c861f05261f9c3a8907c87cb0d5c27583390db21b2c362859d06c20d9417d81a5034e255430f83e512c20f9c0c7832312b204f433182930f950f9e2ce86cf09260e1431f927d20ed0f964aa86cb0b3a0f94191927912b10f964aa86cb0b3a0a440c790df22221d2c09f876b12c64b741f241278376) (ReplayFast.packedGroup 6 0x30c1fa4a6f80fe1dfc1c080630f02139c24a8a4f146f2f9421d843f0f3b2d948be8ac28eff139c2748a5a80ff139c274807f14b613ac27483b11485132e17c8a9080ff01fc1df838116c9020e2208435146e2ada03fca6f0efe132c553807f01060ef40d781ad06ea018c3c08a7707ea12041c58a8108b61e72540c4e7114613945278a81088210d40b78ab6954f1dfc1ba80630f0213ac27384e5034e06a44518a4514de29dc1fa848107162a9c5278441086a2adc0bc8a80954f1dfc2738381092a258c53282f715231af40cb81a10d6e3ea2540c4e31fce128253bc6cf07d2124a537c38108f60e6c5c2407f8efe29bc221847f08f60dd43c084e709ca06e403f88a3149e1104272839b155603c48594a6f94de1dfc1c0878114ee10d45e44a7788b6139c5274a6f8f0214ac1e38a77086a2d4437887611f620dec0178a6e94ef1e041648ab68f3b0e043c08bc9158610d45a886f123bd1e1e061900c8eff1e0427584d50762133c520876f8bfa292a370c01100460442046c00d0119132e1db84ca8a371b842ea44cb89d6139c1d98a4487031e1c2658a7707020e8428d8a7917c216ec27583a70ede1dfc200804f006e3f6228dc787099629dc28d878107020e8402782c9154e116c58b8a908f0f132c28d80630f0d132e28d8a8107021e04265879d088a2afc5e3479d95da2a02265c06309961e041c085bb14ee13ac5c6879d0efe10040678a898076422a540ca770a361e041c083a10b76147c5b184c70cfa2d6c2bd8a8916a529de53b851b0f020e041d08063073e2d3c5c084c7174a0e0a53bc51b0742018c1cf8b4f0f0f115c1c1451b8f020e041d0851b16be1e1c5ea84c717851e1e28d838100c61e045e18383077e10b45cb8b511f160e9a28dc3a116be146c5468787079a2f523c3c78107020e845af85bb0a3e19f42bd83c3172d146e3c0838107422d7c2dd806309d60e0c216844b17aa2e343ce877f14ee10021c0c51b07020e845b443818a361e043c38a8107a20f241d08b63073e2d3c01b804f155e0e045ad847b234a483c2a08afd9f2e030c0304aaf885a10c4548d19d16b52a0628d8a81074229e45a98a9915221dd254bc39f169d2a061d087810a361e1c5408a79073e2d3c5448b5b16a21e3c548c72515f92a2627384e908f6483c1d88a5a95030f141d08b63087e10c45538b5b073e2d3c80f8507234929f601c908a8f0f146c3c34a7781b22c2a3c3c3a116bd146e031878109ce146c1e783cb07821e1c5468bd5172e2a643b986f10f420e0c21684c916a2056c5e1845315751e1e03184cb00c61e041c184e708be11143c3878916a22a245e38b93156e2a640ad877314e71e84264478789d6139c3b8879f0f0e2a445408a6f09920ea4039815d00d629cc53b824b223a2fbc1f9905b14891e1e3cf877109ce2a645cd912f155d146e3c084e717ba146c3c38a9714fa2a645d083bf17d22bb422f8445158e2f340ad915116a12bb6031838294fb146c5ee80630f021dcc3788b5124762f323c3c03f17ba1e040318f8508be0b24563451b80c6132e2168382875f159c28c407389d6139c0398561075d0e065a8878f0e4a2bf45a08a7880c71e0427d87870a66018c5f6839f17122f748d28bcd0a662fb41be838117d20f341df8a9717422a643ba8725204e2c4a1c0c4e708622d443c4879f09920b240ab8113158d018e031853309fe13f428d837d0702132c1df8be5098e2f2416491811585132e5ce855d074e1dcc7c986f10f421ed45f58b4909962f2453e8be507b219f45c68f99087e08ac11b8ac315de40ac82d8afe94fb2fd45f844cb89ce13a42ee84c716a2103c5f2843901ca471456140638a36139c274839f0b76132c53e85dd0702131c1be8aed17362dc402783cd1502091c01682c900c62abc3788bd7081e07dc03080e5019e04440ab89ba95db0e9c2bd87730de217f45a84a7d8b7613f428d84fb15da3e1c1d3857b1f2619f43da8f7d1fae0f3453e91a515193e1e5cb91a516e115ee2ae83a71f0e15ea7becb811f1e468a576c5bb17262de42ae83a724823e4c1f987b51fae3f542bd8a89045608dc33e83cd153a2bb23cdc3a70f362e32265c39f07863df42654ba5888a2de2265c4fb09fe146c1be8381077e2e9492083b109952e965be8ba516f1132e8d18f8f09962f0c81582c91575132e33e804f0b76139c23d8a89048e00b403187a109960b240ab8113156d3e3e5e3847b17a93df61e185bb073e140c280851b09f6139c27485dd0702131c1df8a911702091c016804f2482018c1da86f11efa009a55fc4c705922f5422f8abe9f1313ac2748a43132a16a48b74f7d81ca103a5f8c2c917e12fd616482c5158606045a44bf1a0a22b0a57ed02715f92fae1228f8e97c30f1c5a94bd18bfa3e225a0c2c505920acc5a08aa716362e660be8f7c8f0f1e1c3c04a9989d6139c54c4b8d89ce2e625a8c4e709d2177420347878a06140428d84fb09ce1394274878707420e6c5ec8b852482434c02791a308f62f2421a85dd080e1bc43b08b5101860dec7d88029005e2b0c54982d317192d46030802906f51e1e5b2839f169e013c3c38b5100c11e1e5b2839f169e2d7c27d91a308f62d6c2ee9241009e434c27580cf01862f4457e85c117c21e1c3bf840097c3139c274840f080e0394073842d22662a9a5e8c5030a02))) (q (q (ReplayFast.packedGroup 6 0xfb44cc8105095e298426c91b7091112be27482f500c626541f6899909ce296c257832f146a19d47ff44af8cf213a417a8063132a04141f6899909ce296c21684af0c2e178c7ff44af80c613a429a85311f1229742578b69158e2d348db8181179a10bc5f444af8b7e16ec58743ed89d2040c0ab842d0be61aec0ce81970d6e044c24483ed14c11226274889b113a139c52d84e50cd643b487586d5144a19241778aa287db0ce425742f585ea030c1f6848900c6139c27288a511462484532862707fe298c2d4906d0daa173c29885650a320e2c1d783c107dd122627383ed05ea030c490842d00c60ffc53185a909121d0e29885ce8913139403184e7018624841ff8a630b5241b431b90470c1d121e364848707010fb61f682f5035e4184272806320da10b4244860f094228da244c3ed07620fbc1c5837305ea1394031906d0196030c0d981a9085a189c36a867315262a5c24784ad1e6e0f521f6c2f5036610b403186cf0b6216b41f6849306ee179454983ae85eb0bd47bd848905ea1d0c23d8063154e0fa434384d51fe52a9e17a86cb09121d0c23d83e9097606940318a978ca20d9a404c5030a2a183a35ac2f3251d12be26290c70d690bd6216880905ea3e5c25783f0952714d47c280110a3112be1b985a90b5a018c27388a314c635dc1ff85350a6224841eb83d30c3602a44f5899b09c643b43508a65066a15345a442f5901229e4244842d00c612bc17a847b075d29e62d8838b07e90ebe55383a1152d0bd621684891012128403184e70ca2258c4518a7907ea0e2c25783af0b9e298c1ff8921151a0bbc17a8a2725ea2712546cb3f07422cc253cc5b107d212bc8f987ed05de289a404c48900c6139c27285e710123f8c3288fc312c6289c1778b3f20da0e7c1f48b34901312241f98f970b52139c4048a628e13018c2f285e70bb61c22404c0630bca179c2ed87090b760e842e08a8d22fe2c6c40484e709d22d4c5ad8a7901d2103c7c58a989013139c2748809079e2d4c5ad8ae301d2103c7c58072951b45fc5b44809a23e2c4a384c4e709d22e745948bc901d2103c3c48771074e01cc54c8bed15de447c549448980c613ac27384e909122aac36785ad0b6a1c242ed85e70bca0c2c24783e9035a2e5c5e18b2501d2103c3c4877100e60ea454c8aeb00d62a344048a9c8e131b3c2d6842d00c61c2450785351f0a00446bb4aab885a018c2728f9707ea41b41c58a0f095f0dd429a8f85002201fa1d7c3750a620eba244cf7b1522018c25785e50d9e0e8c2d685b109121462548c063146f14d4507cb5f07422f62257c6cf0616123c1f483ea89131b2c25781ad076212241f844af802216d42d485ad0d961b3c21680630922123c1f48f851ffe22ac42f883107fe1fdc5078b59095e054c1ea83d310f202ac429859b066209dc34f8af8941f14542168063034a418430b479d8a0e142c1c587808e6b0534013441d8c5e0ede337841d0a320edc259441d883a18ac39a478196120fbc1fa83bb036641dc28c43eb835a06cc58184ba870306bc1f584ba8617123424581b30d9e0fd2041c2f31f4d018e031838117b101fe1d9851880c713ac27384e900fe020c52d8a4500c611ec1f788230b5224841ff8a6280c70c2c1c080630f0210b45e4843508721e7220bc3ef07e21b3c0d984928107105c03f806309d228dc041837715222aac53088b3141d2aae20b807f155613543b74aab81060c2c216919c952313a47cb83ef035e11ec8308a60810728dc20b807f00c62a44537837301063e5c54081af116619ac25d408380fe1b2c25d91fd06160e0403180830f012a4634384e909aa298251bc30b0bfa1e02041c42d0706020c5b2476f87de0fc436590be8d0f12cc25a86cb2199105e27587810616105c3b744cb82a641d220bc30b0702018c3c084d5085a28da185c07f09d613a434384cb0616290c5208a4b08221344900430b89d2105c265868700fe018c548849506152a46449889514ae2a043358b09083a247626a84b28617018c03f84cb0d0e12848ea830b1f2e0fbc0d78373096a2a0426888b28617132c8ea84a100fe1b2c18544cb80fe0e0427584e709d2296c5228a4f07e612544b18a6509962a444e28f9701222c3a343c78109ce24743438a4f092a17e45324a9189ce13ac52281a9018624841ff8a6315220bb40f34687923a1e042758687148212542fc8a488d0f018c03f891d0d0e3e5c1f781af06e611ec54084b50fb7133c449468780fe2474365868708220c2a343c5a90d961b3c031807f123a1aec35b8893112a294c58483ff083a24646a784b323fa12ec2f880c3071a12f44c881a502a2054c1488915146641f405283330e9e1f6c1c186870aee0f5a507c41d161124762748417949a13a403f84eb14860fcc50784e714b60e0403184171f2e0fbc06180c7019624741cb83ff0a0a2974267905b21a228d411485cf15de164c10689e6882f13a444d84eb1486139c52d889d0d962c2420b830a95030fbc7cb847b071606bc33784ba94df353c1f7466f8cde19cc28c407f89d613a453783b1148629bc1d8807f0702018c3c08be5146e0e04216841115022f2251bc4eb146e2902537c07f07022f94537877f094210b45408bc908f61114553cb8507362d92540c3810f02131c5a88bed0de20f041e4876116ca2a4c295920a94ef) (ReplayFast.packedGroup 6 0x3dd41ad86d4958f189c3d54ac38d9e1b1432e4abf8c02181c28c4abb8692401a55bcab70b824a1a55bcefd0b7e3c32256c6e7095928e63848a38908b1b1482943999eca2112118c6e323e9083e2a2862707310776118825b0abe0774002820e955f080c0fc8d6c95571edc2bf4aa78c4e123a551c26f1f3a010c8744a9788ce1c6252ec56914b92a56125911c9527080c0fc8d5e842f143410b4a918406355a546c6c315292a062d5809094df1b0c36785d694bb2fbc111807d04dd1e562b4824d0b351cee08f87950e7523562d488d4949303041374a43818616a47cb47c18ad2093457f45c58f821712122c23b048a090c61e4a378c66475a51acdd905623302513c4ab0851085e10b900a944b0cbc1498fb722a6437a50ec2b3058a0b246624a0f941e0ac41618e54941f33f41568cd4940b07841374999823a471c6d8499586724aca3a4c7491f8525d627e850d0c2d2586006803720d5256e7fd8610924310ec90548a3895645e244dc34b06c9224e52c906c8fb713bc84a470f88221c3a20cc13d061105360a6841909691f3e7c681148f9b00e4892479d8dd20d823c0c66d1fe11dfe1a591068edf071c833475f8dd249720f7c1ef0bad1d0e2d5907e8e6b13ec28386168e130cbc0574195844201f40ca44ad85fa18a432e4423895a108a35eca0514391aee21491f28d6f3aec75b839f1d691ad61ea8f7107b90e8e1d1848f037203c48b046959912396c1588d068d0f14bc2918e8e8d07149c290852b1ebd0fb61f68ef084e3072c138412382464b2c339c62905cd180e85081848ba314a48e78d888b9f362401692530e45168e00e800d021d13662d192e489ab38345fd815d185d12be0718d70890f11cc24c441d976e10ac1cf8bb287db3c8c21a8f1a87d7177420643bb8776335421a8ccc8777110421b8e6c877324f40808974815f0bc4149861f0cc602bc3e69284876f1ba42e840af8e8a1d3c05743af83e2033484c43818c16180c28c42f58b661b520d0c1c3014e062a0b2d0370bad05462f284510c1d01fe0a8873480f700dc03d406385ea13a4275807f1486018c2f986bd032e068435b90990702283c0b2849512b6292494782ed05e6361c51041658702283c03181650c9a12820b2c07f05ea0e0427592410a0e32dc2748a43141e12040b284e7148a018c27283af0c1e19ac36a43af85ea01fc1c084eb141e42642748a4300c619446c38a8d12b60bbc510438182ca0e0c03f84eb02ca222444384e91486139c522806308ba118c208837f076e0ee431781ad22190bd60b284eb00fe222444384e91486139c522806305ea283c1c1917108c6107489a42f580c645fc1d7419d8ebe13220b2c0630a6a13ec03f9241075d01fe17a8a9102ca01fc0ce806321aa1a54267861685eb01fc0b280630c9a435434a8ff280ff139c03f82f505ee258a185c1c706bd0bd60b284e705ea1b8c53342f585ea059427386e914c60ffc2bc892115c227aa17ac07f05ea1f3c3e4816500c617cc35d84e70d6e1ba453183ff12421b8c5708a6713d62cb4341833b13350bd603185f30d7a1adc31f407f82ca1dfc0ce86c500c6139c45288a314ca19343728a6315220ffc49080c314f201fc7cb419d833a018c2f285150a2613fc0b286c50d86139c2748a5b05ea123c7d681ad034e06cc0928a2712c63e5c1da8f8106161814301907b14ce2994588899a8617139c2728a4f17860e0c8598b5f086e2aea17ac19d02ca018c32684e700c61af40cb81a10d6e29942f98672833b018c2f281650d8a1b041d883ef07023e5a0b2c06305ea0fb425781650bc617942f0819d07e6105c26c83eb0702123c7cb84590b52294c1ff8709123215342a88a5522b227020cec06302ca179425783ed05ea139c27283b1149e116483683e90615059625783ed05ea018c2e7848707761164449816516120ec4540416585ea018c25783bb08b2173c2988fa114a60ec403185310a6a12f42f986bb033a065c26b84d507ae264452b8089067205921ddca9107da173c24384af05ea13943ed83ba890f0ddc1ba837314dd0eee584879d0f0219bc28c83bb1f2e121c36a45cf895e0bd426cc06309ce293c2318459141d12be1f6806309ce139425788a5114613642e7838b07d241b43438a9100fd1a1e03183ed09ce12bc35b86bd05ea293c2f981970342125434345cf89ce0bd42578a4f07da018c2f986bd032e068435b8811144e173c3018a650d6a258a2e7c3ed095e139c17a8a4f0b9e136445188a500c62c241fa81b307661464317914d20ed173e0318535075d136627384af114622941f6806309b2173c20b83ef0bca2c222e7c4af09ce0bd452780630be61af40cb81a10d6e173c301868794ca19ce4b182f7251d173e25784d909ce228c4528b090b9d1366031853509b1173e25784e707da0e2c45188a500c63e5c061892107fe298c3a185190b0a3e82257c3ed05ea018c1d886870ede0ddc2f28411071611ec44984af219e19cc3378a9309b314c41e944af80c616b45498a0e89130ec486743ed87da0bd42748a4d09ce13a452d83b109ce13a452d80630d0e111c2288a0e87db13a417a8a4d09ce133c52d416582ca400a17ac3ed0c6e10b4031861309ce13a417a8a5b00c6135427384e914b619ac21683b11b5a179434343ed85ea13a44b082f5132a139c2748a5b00c6)) (q (ReplayFast.packedGroup 6 0x4c1ba837700ca07dc38b8ef71e0612943ff880708da043c0ab8b9b10a2029c63389bb000213cc3798f9323a1201e4488bc717362edc44c47ff86ee0dc47818025002610b421981151a051c5e009801b00ca07dc1b983770a5e00d40ea87230ec60dec2178f1b07363cca34ac37106e63c1478e839b1e75145e00d801300c9126e7d784b288e30dc40098e59239a340a1f1c025002647121c4c6e706c10da623886a108d90d1e29781d4866740fc7858d31086e3d420fdca9103f50c3e010850f202a0d1c0a381a10449099e09e83330cc62e920b9c0ab04a1015602a8bd502e600940098267021e0c3c41981c706ca144c28086e70c22084c1b488b51162235c40a436986720cb4442430f8026071c00d830f22ae0192187c013004a043c289826704260a8c5d0850106e20dcc1bb8611061e222c41b88bd110220641a9813d037a04041c4886f052632a4177811d199212f4239836887132e8444585130a0218441b9837723e6304c44f436989d6144c280861106ea225c68c83e30fc90c3e28985010c220ca40098025021e099c109837306ee20a4187882f0ffe145c94991f309350c3e44b85130a021844109837306ee0c3c442887510161b6408382f7037a470c43191f310ed0c3e289802504260a8c1878369100e20721b4c13d037a040466a829310ca21cc33186d917490c3e09e83530a26009410982a3174209641b9837506ee47cc5bb830f05ee06f40808d1915960da444688a107c64c821b4c101037a0bdc09e86630db22e948e1888e861f0dc434a837316ee08ac28985010a1e0da4284837506ee2074406895d101e131408383bb07120c3c6948d190bbe14bc38b4829902a144c280861100260094087837106ee11cc25e832904ce084c00d82f700ca4a5c28b810110c604e409e87030e16441228bc82d10721c244144267838e145c8ab9297123a145c0608267040e09ba48ec013004a043c28985010c220a840e381e7115a270c45845178182099c13780132431099e00d801300ca071c36283650a2e030400986d304ce176418885010a260dc41b99157108b18443bec69516ee0e745b945178026030400d826900ca1b14103925c84cf071c010850f06a2089c422836480ab05cc5ea891d0f7e0d04010850f161a089c82986d3018241e4371925d038e009428481550372081c02a417397aa070c0608513004a1404010850f06e20ddc7f681731736099c8aa8be90542145c5cb9157044e18447e890530d8a011c7bb8bc90ef92fa6133817317363fb428985010042143c1b88377252e2d343088be9067e089c7e890531792011c3bec473112e1df25f4c0c10042099c8aa81c30036143c284836506be1b148fb9053172e089a133c01b0a12004c5f4929700c905ce060900d17d64a5c0e180c100360084287850922aa05cc8298227067e2e5c8fb835e82e7070c36786c50da61b2c92e8f7705b605cc1334beb8182144c01280210a1e14241508be922aa2e5c11390530d8a2a7c92e4be981823a5455d86c5153e09ba5cbc33f172d2f9e50e8a0e97cb0b740f94be1838a455a38ac11d06aa1c548824bdd86e60ddc08e811f17b321ac8f9889c97ab006c0098060979b22c436e88ac900f1c244034bc98a02143c1b88375069205f477a477d86e20dd41bb877d1c3238dc71484a51121218e431880b110204844424bc786ea0ddc9004bc38dc60d04988901c976f20cc2628894976705f42394ba5820e17f4971491d86ea0ddc335891c974316d41b98375019a0fda5cec5a907dd2e6e0a490e4972f3db47bb4b93a4661fa407b811897130bf431482e7034e3f1a5c2c5f921692e06027894496e33a8c15b8eda96d333ec1648eee96cb2dec5b983a10d292d8e1628a0e96bf136c2394b5ba1c22f9c137468f8d321a3c36a4b53878a3e5a5a7c53115fd2d360e38fc6841f019c02789451f76083a5a4cce71d1e10dc752420f841e019a1a1c34320952c9659289c88aa711ec23943858a8a18cc8d1420f841e0e142a98047169209cc140907f14252d264e9827b20fe27ba5a0c0c30ed3071c0714553841e0e14023907f16810e165a6820f03e2154c57089cb1ac248fc0278385241e2f9c4de876913921ba45a4925c8ed315341fc87688aa707c41078b0d038e2d340278d451ac248fc1b98a9104f60bb4570920f17ce2d244b28a6914d6154c36c8c970942050c7cf899c8ed31da46fe4b498dd2429c19e8b48969b013c10781f113622b8450a8553161a0e5428384fb142e285430885f903f235ba5a4c30316d628da5a0c9c9136209dc4d54b3f84ee25ba59acef91e82110468e4b3193ba1c244ed4b0b8dbe195c32e860909312b162a2862723452a9e0279136925707e41018c10841f2cc4027820f0186071c495420f809e083c80c81f1241e0e5424a84fb0a0e0e0c3738d61038e49747e3865105422a9c5ef8a9307422dca553cac51391083e91f804f0dce071c032894522620d9401d9211054a2d64107920f072a2f9c32a8aa709f6141c36a868d0c2e44345854b318dca175c594c5a9196d2c96475827d136115962b185650da92c6e69882b3199d2c5e2cb85890a312c4e27186b4961f098484f8bee84bf097c8774b0b889a1ad2581c6c306cd2bfe80485190ad209b257cc993020e24ca577c5630ad2414a576c23d18b92bae27e91b895c7) (q (ReplayFast.packedGroup 6 0x1b1436580b5035e06a42dc832710d221e41aa836522ae0ca440988af03821b740cc82931b1e0c1c4cc44df8392072c3f544d590be07dc0e481cb0022413a269c7f710be09c41fe888689a317dc76d4271819a16d413844cb8396132c266c22d047a3062265c1cb22410fb60e5859904a505ce0e5817282a70734507413f82a604fa1f3c001018604ac3198a1b16b224d403b80e286ef0c04033437588f642da1b9c323063e15c454e4371892a34fa187c6470c9a1b52166c6cf0d8a1952165cf6b1bf5074626084c514cd058e26a90408283316c76a815b19e504fe0e681cb0cea0c9a090c12b0c664aa487840bb86021dfa00dc1c31ad5004e1248f748003000400d80130a2e456403040558b26094a012c1310ead008636586a880032f5441c80bb116200042bb858f179a22b41f3880d0a9a00842e14001907202ec4588001179a22b41f3880d0a9a008402a85ca804322c44208025112a1f0c3e885fb0c75000601280210a1e048409f85ab09420894000413f8a3602ee09f88b1017617dc45a40bb827e144c28080250c1e0dc405d83ed1e15015628985010a1e142402a8e6f04ee207202ac05510c22c3413e87f8827f009444a40838dba15340414133823a0bcc8658fea82430dc41ba861a81771284012c8b103a204841b98377108222748f9886b102a0bcc0b180bb179a22b44068025106604cc38387d525f904ce40a81bd06e60ddc8f990bd10d5009643582cb114a139c41488410a2600941508d7b10f6199414986bf0e9a36c205dc0bb037a0b3205dc37514862224179811d05962294273882902661d148a481d7207a218405d86ef027e0504419887b09be0c3a099c70102660404166d0011065058e40a837306ee47cc43582f3023a0b2c45287f90382058c3fc880b09ce20a43a286ef059a45d40a082911af621ea1f3c88907f222b2166c83310521fe409f880b0ddd0b2e2688bc6851b1b8c92e41d1902a048426d8ef305ee1874012837100260ddc235846d0be6074407f810f02721c0c383873f0faa0b2c31f832921222f32117cc9d056632aa0cbc33f0d29048609088b48307305c4284121902a04844198183103a22c436c822f06ae134c16685a1051a065c42088a5099a4a12166c1c50692423c456428d916217e436c822f0a26140430884dd06e20ddc23980ff10822f7414641218a2614043088013004a055c087822f0202207412c8121208622c42fc8ceb002600940ab810f020206f418182cd0db217e466091c3263e20ba090c10107ce0bec458812110d50f9e42d8cea845f22c417b88148307144c280850f0a1239bc45886d907ce0bb41b885130a0218441bb8013004a060c0878473097a20842fc822f0aee1a243f087d110824a12117c50107ce144c30880210a1e015411284cb06b608bc41b85d5008e23a2117c22f1c79132e0c1802100261404410850f00aa089451e80b3004a043c289861116d2429c41b43e786e2144c280861106ee004c0128183021e11cc25e850f10420dd4426835109961ffc2cd883707ce20642fc8eb3057a34f21f3c5130a02184433083e6906f15e4456466185ee496a1f3c83f106e22a445c81bd0202198409f857907cd1ffe0c1802100261ba492e80b30a261404308850f00aa0894458881505ee17e43ff48519aea08d4616484d8f3a144c2808611002600940c1810f0a1e2084456859b0af22da20c1c84d0a261404308818306e20dd426e83d483070dc41bb81831765213642685011042144c308885110b717e445848518042143c02a82251b4a08b46fd484d89a6208428985010c22143c284837506ee216c42885f91dbe3b3c25284dd1dd52086010850f00aa08941948339066e0cbc410884d22561b047bc486381822812269c4d3173521061b983770c3a187c5ec483f8db61b6445c483986e60dd4411480b817202dc405482f86e60ddc42091f3107d00061f18000905b1b8c44d482986ae207602a8860901f095c12a833d045120362cf85a1101722245d08860900f1b9c7bb47ff9b2e08d462a43e39b8a27fa0e9c1d3184608f46c041d3845a08d461b41d180020dc41b981d1055a074c15882b31016201c3ff83e31a191ffe01280130ffe34c2403c2b1101a0dc41ba83771a0611b468a8d271a5612942178806901b00040e882ad03a60ac4159880b004a004c1bb810f02fa203c4068c85047a389a407c013004a043c0be800106ea31d411e8e16901b004c012810f0002074415681d305620acc405817d06e22034633823d1c05203600081d1055a074c15882b31016004c012810f02fa0454216837b0eba1e145b38c87047a38aa405c02506e2004c1ba83771d723b747738ecb19ea045421684671dc247c45b347ff8302043a1f1c46707c51c5e31482e48d2b051c18f46179d860e74771400180020dc41b9861707363c4a30bc00106e60dc478f83a11e2511c6789839b07423c7a1f6c37106e60ddc1f6839d1e9e10d47ab411789d2139c207400186e2000408b84711e160ab41588eb9152e340a238c2b3022f0dc40008e59022e3c2c1648d03058a3ae40c08470822f0dc400081171a06144c012801b0a02004c150861715a20af474682ff00c9185e1b880010d420b0c75c41178a260094280801308ce045c30b40018036004c000806089e714bc8cd4001819e1a54012801b06e2) (ReplayFast.packedGroup 6 0x4ec2ff891f069a25d209dc237069a25d448f813b15cd05ce25e81b1035620cc0c3922b01ba0d3c11583290cf225d448f8ba3046e2b9c940883081bb20e427680dd02e612fc082896282e720e406e922b069a04144b440dd81ba48ac1a68a5681bb20e425e81b1035620cc0c380ad013a0d3c91584ed149e0af40e784a5138213bc52684ed149e0cfc5198a2514460bec0b99023167502e605c859f0af2037241cc833156920de276834d14a11cbe55e8acd086210ec55c872f155120ce915834f02fa48c44cb8a8e880710ec5ae434f869e20dc41c84bf245612f40d581b1030e02c41a689f2869f48ac07f817d242620cc1a78403107520ce909922b02fa03fc41b8839097e20cc41dc009151520e691584ed069227aa41bd22b0692278a201c4ef09da279c4f5840313c520ce27784ed14c2299c2018a5690632d14590817d05622ac2417c2b1164d20ae4158acd05662a82415c2c905622cba40dc2c9103520a61fe8a52904f082403347fd8ffa049424648218592330a40fc1cd103b374c1598e249033379c1598dcc902b33041598cac901714c499544d789ae0524405405780ae2f3a409c4c318a5203604285730449202e0e18f9a9007032c01348018152490a3ffc1f107e642623fec48b21e218ac15047fb81ce10323fcc7492132361a3fbc6cf0d8a195a3fac04101e2114c08a47f38a823c923f5c41b0bce03f2000c00115fd1f860008b4e8fa3000455f47cd80022c5a3e2c00121cd085e00082168f8700043e6438180020e0203dc00100f519be000866e80ff000403f46038002180a0b2c00102c91eb60008f0e8edf00048514759800242823a6c00120651d0600090ec8e7f000448a471780021d0238ac00121511bbe0008a1e8d7f0004852469580022c220a1c00102851a2600090c28ceb00048b04667800245a2332c0011f71198600090088cab0004859463f8002402a31dc0011fcd186600086668bf700047bf45f780023e022f5c0010c31009e00080268a33000428c45d589ba43da2e5c7c51431171611690808b872fe41648c288b7319f42bf45a584c6095446d454f847a08fc648451b87aa12cc2228f20816702cc1eb4517896e1ad2289c32916c51426374876e8a0300d487f41738a2a05ca09fc413027d0d1e01a834689bf125456344238bd6108a26ac52b1241134e267905e802701e400944cb80c62aca1f6c06316090d8e0318b5686af018c5da433b80c62ec219bc06315b10cc60318b22865f018c59c432b80c62ba2193c06315090c860318bb8863f018c5c842f980c62ea2172c063177d0a660318b7484f7018c5d64233800209641389044841b0bcc95f419785e21d620b9c62d0531054e0e685a4827f141c979413b84924a6a05bc2f31fd502ce1ee84d7077901560618f96803f08cc60a401980aa3fb400f401180320044030401f803e01542cc8a2f003f07340e580552072007c42580b3016e0a4c42487bf05ca134a059c1cd0396015481c832a803f007c0e681cb00aa40e4138820d10f1007e00f885307da015200fc13b045607340e58055207209c400f8011027e02cc3fa84d504ea305209dc0550f7e04ea09fc7bf00a904ee115801f002202cc4188331099502de13881cd0392072c6c58dcf04b6352a057c063168d015613881cd004607240e5801100aa05cc05b813b015e20ec42e81d9027e065c40f84df067204040878c94827f01540b980af04e204ec05b883b03b207340e4884b064e0a4c6a5413b84e20c7c2d080b70a06144402a90a702e6166c0e681c9039604ec09f819702a6219c413883d10e22124261833b04f61b6c2bc8d5b03fa142209dc5030a22015485381730b3604ec138831f0b4202dc02a817306ae07340e48a37015e20ec42e88011096213c36d866309d20c8442c861d0f5a1f442a782f920590c860e681c90a0102be18f85030a22015485381730b3602ba18fc0b70a06144402a90a702e6166c13881cb108e215c13988c882a707340e481cb06420c7c3648ff8816f140c2888055214e05cc2cd81c70a2a07340e582e522b20d94360861106420c9c09d832f02a602da197c5030a22015485381730b3622ec057885c82a7054c05484ca82a72164384884a815f09c40e580ae827709c40e5886d109202be13b88c880ab015426982e510d1015602a8515039a140c72483890c21015626983010a061454308827104b20734011801f0396004402a8b63021e065c19380b12391015626988b30602140c28a861100aa09c4057827d039a072c05b8197027617e46fd413b839a438c43f40b7839a008c008810f143a054a057c1cd0046072c008832f0ffa02bc2fc87f502a6065c087405580aa1fec13880b7039a072c02a8817116e0704384887d027e065c18f88a7106a04ec27384c306721c5202ac1cd004600448488055021e2d8c0a983370bf22162172c1cd03920bec17282e30d86069c1b1450f86020e22284c5c52205140617e871689bf145428185110a16200a26ac82b01161fd2197c1cd03960cbc19c87f5032e1fca269c0190022017a02ac1cb00a90cde115801f0022424405984ca86570cac425833510550cae195832d103d0c9e193832f066e212a193c85d0656220a183c6c503520d9a138c85f04e2221c26a884309be22ac2cf84eb039a07240e5897722e609a43fb84d30d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20da41dc2bf1a4920e62df85b8906f00b48ff483381de050c0874831857e3302417c2b31cc520ae6e0896a846b41c404485c5046a35fa3f3c7e7149520a61648cf28fe7160415047e787f229aa3efc3f9131d1f762b783bc8f5319bc25c44f999720ac46ea40078a4a15741b684a50bba1ea427c87710de2001a3ecc2c3058a33023ebcb1b05920ac473947cf9a3a0ac473147af81c6484407e86748f47052c013472f81560a9238cccb70ead1c4e1e48a4284db27241fc88eb14ee26f210ed0310ad20f5a0a7c21d029e421c13646d58a660002369c3110fd11b4601c84248c7719b41a086a8895f07c48d582ff1f850b767e386e7226212bc7ba836485b70b7416d863b0d9b02040dc46c78c5225ea347c0e101be0d4c0dc40578d9e151402a83948013002402b466980121fca187c009061d19960048d508cb3002458745658012159232ac0090d1d18ee0048ae28c4300243e74195801206521d1c00907450bd600482f485a7002416941238012048a2ffc00916d517a6004906c8bb3002438945c980123d8a2e3c00921d516be00491dc8b3f00245d74581801217a229cc009225913c6004866481eb002407a44ef80121952276c0090f5d139600487de8983002481044af80121f5a254c0090c7510ae00487dc884b00242ec441d80123e32201c0090da906e600481b88287070c0a143eb82061f9a1d6c74d0cb10d4e004816b0bb10d361f990b0839f00240e4868b0d26161c8108518836f00dc90c40ad805a4652004d22b001210745ed88f517b6002420e84ef015a115c24c40ad836e10ac1ce923f015a2ab41648b8e836f02b45b782c9155103762328718815b48ac0568009083a47ac06e8009083a2d840dac46322f50376215922b015a002420e91eb06f203720ccc531033106c6907854a8357002c86b40ad8d8e06ac1b34009836a1b440568009036e0d340db835309de127c0d841b787d600240e78b3308560e740db41cf801202b436384ef0da20eb40e743eb857a2ad21d6c45d243d06de91f8b36836300240db81b5035606c459e82bf17c50d3652c846103ae0ba41a64353801202b436386d12376195a1a7cf930f0a1e8a1a6c009036e06d40d581b1167a3dbc1548b26839f00240d881b7036a06ac59e413b8072043a004c009015a12f40e78adb173e04ec23941cf83ae2962004c42b001202b40e7845d1795073e0e7800909de0d34328849e869b03fc05684bd08da29fc41741cf801202b455a846108d203720ccc5690d3e092c2cd4007875a001c1f5413b94fe20aa004c42b0a461b4c0db826f027606641a681cf069e002453d434f885602b42168f950eca1c9481389e8869b06dc369826f02763f2c1a682b3058a0b2457b8afb17322ad21a6c42b036e1b4c137813b03320d3488f853909e235c42e080ab13de08b42c0434d897a13c41e992390a7235c42e080ab13de0d4c1168af2833310ac25e86cd0d8e3f2c0cc83cf0d4a0d3c2018bbb0b7a0d32201c3cf0d8e1b3425e86a5069e170491f8353073e2e2a1a9c6c70d9a12f4352834c869f2c1c58a85bb069b19f453541cf801229d20cccfcb001206dc0d584f1095e2a1a004c2c9001104ee21585231632080c09d8b6f1f96066454d800902b608f44dd80d91781066627883cf17822fdc6b882af047e02ac4f7413b840602b42168f95006a1d9439290270dd60d1c54d8af5047e447c5fb40338a4200cc1bd40ada46210ac05680dd923648fc5bf40ad81ba2ad40cc813b015a05ca0ccc13b12b905ce080899081bb2b0406e413b81ba05cc29a813b08662b3a0b9cb4b0277037490a80ad02762d7421e8113157104ee06e92150a6a04ec8be8ab88277037490a8ac9138d037609d84bd0d9a1b1c27784ed09e21a9406e8f7107820074212817303322f4c2178b6e833310c42014173815a1b1c36684bd02761a942c7859901ba13c41e48991036e06ac52089e3033220a40b94199836e06ac543808b02e7038c48c413b815a05cc09d8a5682e713b40e88173097e26820b9c4ed03a2266a06ec0ad09da03740b98199039e07442c78a62839f13b44cd4199897e13044d0858f133905ce06e817309da13c40cc84c107f229120ccc0dd02e602b41fc84f1131d05ce0b98bab24262f0421f872e82e710c45e040dd81ba13bc2788a41149a0e1c2bb813b14ae1b3436384bd0d52163c529859913c613b452784a909e229041948173068228cc0e78199123220a41418b010cd2171a0ccc4f11482167c36384e522b24bd452a8a230dba06620e7c1cf13c505ce09d8a570b1e294c2cc89e309da293c25487d903ae0d3c0b9813b14ae163c529859913c61b3436384bd0d520d041a6835314650d3e36981b704ee09bc505434d869a13c4520859f0aee1b1c27286d10b921b7452a86570602073e0e789c0869b13bc52686c70da218743108a5512f6288a0b9c4f107f2290209dc0ad132213b42618a4e81bb02b45d380dd150626440ad81131561037616482b3156216bc59040ad81ba02b409d8ba7059220e209dc0ad01ba20e425e81b1035620cc0c3834f07920b2456b823717ed02b606e8839097a06c40d58833030e48540568433087a2e541e18b5c815b12f40d881ab1066061c91580dd065202b41e4869f23ca179c41840ad897a06c40d58833030e48ac90a80dd015202b41a78173106e) (ReplayFast.packedGroup 6 0x3f1c17e88f10b8d09c61ac82da83e71b8c1818366825b17146744043814a1adc34f86910d3608ac4468569036e0964138858f0b2a0d045f78015003a03140f986cf008e010c33082cd24420d6414e81b9025a17c20f9c25904e2100c137821f0a8e07ca35bc74310ce06dc35b8281045643e244fc8c1050624f2433c22b01822a8c131907f0456030455180a5111a071c0dc81b704b209c474c8af1041e40942998b4d0e2e04ac3fec49f11311ade475828313911abe0c787fc83c3002c0f046318fb618bc28c462d8a1a089a23ec47d08e5188e2508c8a836f1d0c0db45a5893e322a29bd2cd20a512ae255923687a748dc1e942618cd20e5210fc6310c5a14620dbc25904e2029411581b7043e227c10481e503c6098479b8c270b4a219c45086e717c23ed40308f750076100c3118ac50d5e15cc81886b7070214da450c8ef252e4aaa44fc21f036e08ac180804703d6081c8708f3710cd225e6aa83dc90cf35c448746b790ce044c5694261819a09846b88dc08c9f1d6c2768f36843f016c02e81b704564a5c8ac81c7008e29240f28a9f24ba1b8c7dd822b008e414c060825904e2029489c864f0ede223c10f83508c9f127c3cb8957047e3aaa2e2c2b11c8d13c6324864f080506de12c827104564a5c27888970412010c0f281e31e6e17142b48261036e08ac79b85c5014a3ed40308bef007200ec18886b70dce430444f46b7a5561ada44bc4f1014a08ac103830121c2011c0f5806104d6225c01c803b06820c4474c8af1248214c43be44f1a52e096413880a504560304577805d00b645640e380471492414c0f28a9f036e0d9c34d8af10a663fbc8298aef018244e427887c1111e0c4444fd0b70ef9227611a822d047a30941d08c1a8d6f08f435b8c50913731b4632839d18fd226611e8c6e912f297413545c59f9e35c42e24895856631022e1c22d047a170a448c0fd0465223e12c8271044e17dc445488d862e02045f7488b862e06e2433c867050622264c98af912b92216348869b080521fe3258653080521f67e1849e90e706b437781948fdf115c1ec47b1a2e203f2043c5eb0cea021a39fc3a11cf51ade6258c4c8aa7154c25046598d6e31c476b839d1d8118066d78dbe8b5716746bc45558e9a195a021c5b3008514fe3608322899b151c5f2423b837217ec2e441e1802e1eb2021c6cf0d8a010c023856321d21f4432b41b78a621f84438859a81971b2c00c803701c2016c377873f0645029611f823b014a032c12c822b1dda080c29181b721c2356c29d81e1018209bc0238637099a1c9c3d885550b823b62266c53f196e3b1a0f0c23b014a08fc11e8c611dda3b641cf88791d8d06de11d80a5047e3bb41168da3047a3184065826104c606dc75e8ed9073e3b1c84c83c31f2d06de1d08ed8814b032c05285ab0bae1b0426681b70f8207847ce81af064606a41158079207a0f4400c8037221e1fbc3e243e19d0a0b2466b41e1814a032c2d585d70d8213340db822b0b1601e43e08569003200dc026802702960c8c14d80f30a3219640f280e100bd06de11d823d18be316c11d823d07c10296065822b03c2030443980a500321802052c873099a032c0f0822b036e029403c87c10032038437785eb0cb203cc80e40a5819613340f08873036e08ac03c801903c602940138af10a62030407084f10cb203cc5f3487381963eec0f0482985361462353c8291db50786065822b03c221cc00c887d0c032a8c1378595008e198430086a690fb032479b48739f9a078606581e121c208f411d8d7118b5078611e823b18be08f411d80cb03c2315c1e08c5b07e642641cf8c5883c3032c43981e503c208f411d91cb153e300415e8c4890e708f411d839d041e3162438c6930bd11fbe0778188899b08ec11684cc86e7081c83440cb847608fc3f7822d01961efc438911f038e0d941158a9d0dce0dcc06f805b09e22bac5b440cb8fde08fc11d887304560dcc180804720fe21f488f80791db235c485880cb1e6d21c643f8da28fdf08ec11e8c5f18b608fc11d823d18c20f861d08c5710e214cc1c1917f08be318c1648c0086e708fc11d822b041e1fbc07090a701be0d9436283f5110a203488f83731d9a3b647638aaf07c23d944df4885847e08b411d8da3240a36846cd83c90b82080c6ce83e1137d1fbe01b822b11ce42443f7488388c2184a439c30b10e608ac43e888304120dce01b804d06e5220e115823b10fa08fc11e8c6111033ed488e4373953a01e42828373044121fe6d083cf1b320e84902487d847e08ec1168da3099b13346d083cf1b320e846cf487b898207d243cc04f1e6d21de904865b0a621d3243acff307a90dce00c802703ea052c14a837290e71e74473487184762bb2437c0ef004d21ae02492a090cf219c0828107117d219e465810111b9084610891b290cb186435248618f3a079c7da875a89b3250449f894309b2251a42fcc3f1c79215e42b88f690bb243c4688e2290b717dc2494859813e0f6404282548e5f012c397806082ab05540dc42c79be60b1c718485787f62782428c2c91469213e4698e12909b360c11b8e34908f23bc423484b9ae23a7a424c15b0a5226ea423d1471bc9210e1e78c4e9083026c2f54837847a20da41fc4ed00c120f66c485b99d5a16e2251c4f70aae103425183bc906f036437ac02d0dea)) (q (ReplayFast.packedGroup 6 0x35843d1930308561dea021c0130456060c1e78043223e033c107822123f2068c023826d050209cc50941a38306004c11580a501c2251411084ed02e20f3c6b0901b0dce2d3498181a304f22d92110c22b014a060c01b8013128a037c070875f20fe13b40238171084a163c1a883130026060c1e78043223e083c5b286510459060e009818300cd065644581948307060c0098043014a08ac6b091311a8a309c11282210a0a0c5c8348241047a08ec0e3833f09de0ee211ec5d30307004c1078043014a44c454a8182802708ac11e8013014a07ce01b81f2802708f40098043045609fc61383b71f6a067a13fc23d008608ac44082350d6e060c1d0804f1ee61b1a116c471045a36aa13bcf091ea908f61159159008e41fc00941b78942215495483d483071adc11e839f0469004e009804303060ddc37381b7095a401411fc209009a21ea0dbc0130456010c0c18be10dce0ddc0db80a50412013411f80610c8e00e416e827715a509e632482778d3e14c42b2859a84bf2cb4920423fa092195c31481f48447025c3b741b7847e060e8ac8013808606dc2e585c50026060c12f80130306088c2d2425f85ee23ba111c22b008606dc7da85cb0026060c02380a506b6309c111822504421f6c27e83410c2209fc2e441b78026060c2d2822b04f2483402181830026071c6138873041223bc052825f06220cfc7e18957036e09da13cc183002609e46454277a28609dc02186d115a615344a98101130109e60c1822b014a004c3118043184e088c0e5805d008e127c0e3835b080612140ca8311067e09e422f889684f3071c15287690f5e167433a425f808608ac6138209235204ac0ca42238ae2088a009c183047e004c11580a501be0384021825f04f23fb436888e104eb2594080899c84bf0d048c3423f806e029411581f391e63ed4327401380b600dc0c18043014a08ac009920d041207cc13c823f05b6255a113c09b0bed07ce06f80e1006e21cc54e807903e5004e11580a501520d4406f80e1014a0cfc0c1822b0086011c1ad82fb002609e401b82270136064443688b7102e20d458888ba83231bbc2fb81b88027037c07080370396004c4398a9d00f2100c0dc85050a1a17dc31a418380860294115825f0b9609d414a869f1fda0d0484285c505ee060c17d8190852b08ac021825f014a3ed454a829504ea172c3d68182852b010c12f85c904ea08ac2e58047014a0d6c38b8b8484eb08ac12f80a5006e23cc7f28359107d097e11580470086029402d8275241a0a5434d869104be14cc2c38403043e21ec104425f84ea029414a869b0d22097c02d822b008e100c0218209098207d41708fc3070a1ff214ac25f04561eb4236822b00863a6402d8275041207d4906825f00ba029411582a50ed20c2414a427584be01741158043014a09d434f8341210a11f42998f850b86117c0e9447d814a08ac0218341210a227211ec22d047a307213ac25f0456011c052835b0e2e09d4236c22b008e14cc1e08af100aa1adc85a823507ca17042fc8a6a84eb071c02180a504ea038a184cb2d248222640a184a084eb02f454a889c84bf017402d822b008e010c07080df079e09d4906925d0dc63a641e883c9013601540139241083a03d412f8ec508da082424f91f303e9097e02184730942097a13ac3cf01be03841158047014a0d6c17d83090d461a7c3488fed0682100c368866504ea1f5a184c05b079e037c070805d1d3218e438b83c90152026c02a83510da2009c92086ef037203cc3be4275893e11f4250423f847e08b46ca41918086029419485c50b960b7429b811d04ea0a4c6d8874b0e8e1c1c3a8812f03220c2202fc05f0b8d1eb62988aeb0b350ee65698101167e0ee23d1c0430456037c36891870ef7010c13c88e1077209cc4a8810112fd1d6e2ca8587043d1c5e2f4910a85b7071c06f8717013602a416d81b88c731444281859a830742d435b863903051d0e7e190b68d8f08b411e8c1a84470c6411146b7845a08f46124283876a3e5a13ac283122609d45014283850609dc4804309845a0c2229bc77b0a6d172694e828304ee24222e2d28d050609dc46242dd85ba17122aac3010aa917169468101257516ce5888a288a6f243413a89fc85bb0a0c13b92a285b71e8c1a84295a4ba1b0c371930105ce0d4414a867484f320ac2df85c1045a372212fc33304bd09c65348a391451097e5298277141508ee395893c844f127c1f141f38a0a08ea0dbc1a925d214142e44043836e010c115806720a649140e38537008e16cc7e38a9e826b087c201405f8d920c541734043836e083c02180a5045607cc16d804703c2017c060826f128a09c4645849f1f860c443a4405f8456011c1db80a504be017c006803700722b4c13c833f1fda089c09a8aeb04ff17e42a7427984fe08ac080827884ff227c13f8281119d07ce0db80a5045607cc19f80672262030411391550a0a40920f0c01503c107ce11580a5036e083c02185c500ce35840e3874302762b4c0f982dd24de13b489b86b7048324ac1208aae8d6f450c1dc85bd188907ce0db822b014a019c6b0813b038e0304898820f008e07cc13787ad06a2409401d831109f6141c42245c5836e029411580790eb600dc4a2921924de13b216dc6e717121b1c7e382db0622071434683508a8f00241c942db8dce) (ReplayFast.packedGroup 6 0xa417680671a8a44c46b09211038e406c2778675007608d4183d25107a908d615e883084230fc418383ee8053019c6a291311ac2033c9088fbb038e19d4277802900761ffc70a8cb5058637bc1088a9507ad084661a82351afe158410882b105920c146e992331c491ffe6a280671ac219d401d83d71a8a019c6b09211038e44c427787ff20360a3465785cb056206ec6e647ff9a8a019c6b08675007648440e3913109de01943ff865111751ffe1818067054a019424f8633036e019424f863300ce48440e382a516b235146b08675007644c427787ff196e28dc45781bb11771d7c1d0889e91730af4685434383860d0a2cfcd610b3e019a1cdc39b1a1d172e2e58de68b3f40642cf813a916f0af465a48ada41e468c2d8805480cb019c45681c70076484403248b581e204ea459c607095122c60e3806589da0192457c8850f7d22b613988ab841e11c2139c8a9154e09ca454c2db1c3920fe10985b68c531b9c314883e914f32d4452c2c91c4922863a39232913f32f41648e3a913b1a743d648158c5215920f2c1e51029222e01a888a91333b5463e81591a3d225e64381591a55087628284fd0439223e7838d2d08823d5a446c4f71c21222e016803118051e5e0a385fe852b0a546f746758cea1da22f8c6cf0d9617c434a46b38d661e5c4d64881901a28f2255c3d709560f72439cda90e7a3192436c5330705219e29189ba8fbf1f7c4ce485f89fe166a42ac2011209214634a83f4909f1984137484d804a019a422c84505860ab466848459ca20ac467c483f85fa372a41dc13120fd1b5640b86d48a9f153c42f483580262132414c013109d0fae0de83ea839f16540e742f38db20bca000c81700011f8640b87e08c07006430147c58026238a333d1730f89085e27e82168c7f004c46445ed902e199a147c8170c7d0a1e00982868517004c147418380260a2a0a7c5ed0305011e36e8046818b03140a7463b8dc618ea280c0130a01137e09284de824f049c008481792ee004237ec4e90df90bce17990fc85a70054169428980260a223fec6d91329174612385d08e2b073438a47f1888e465a098c01302611fbe11281d28fd734041648f008f470b0c1628cea8f2738241238c308437004c65f824717f5052e0a5821a8ef732cc1588dd08edf381463480d91df50876286821c8ebf382c1648cb28ea338bc7018d811f7a30da120c24122d90b9e1eb83bd099e0f720ecc5e703b10096839802485c70b9c98085fa845b08b40e482e28e970954114874784aa0c4412b473f84063a8209fc49f027e1282389c49f0b3a47ca1b4c3450fd20da2140c96712b20a044b447098e7e3a02363c3450451086e00c821b06491ade00c86748c9f378c1d08ddc83f3150c10181f915260e6c6b14649936a27344e587091371191e4c18709130d190e14e8dc7053d0c265e283088c6b1bbc2ff4631942e27ec50a87091401086e10d88290645188e30987eb22150a6e00c821906460a6c2f5460f8bee123a2ffc0810451049e01280ab024d0096012875e8b9318c42014025804a081c374802520ae41a489384c083cb03fc4284025838e172417d802503ca26aa2e4c1e50ba617241e785ff0c1e41fa2ffc7130ba5172681e85c914de174c01281e5019e0a9407180bd223a4bb483f813116521e4c24f849324761d5a2e4d15906061b940f285d30bfe175c2e483cf0c1f04c438c45ffa24e0794908905909da0c0c37285d700ca0984098803b0ead07662f280fc83070c5414f4025a23607dc0ec907f0d9e429c0e38025128a060c941817106260d42012c1c703ee35146b080e30cea00ec83f8b2903ca0092050c0970142009a2d7c49f094211248f941fb862a17fa0f7c20f0fd907660ec81f70b5d07662e9858f0dca175c2d485a703ee07bc0fd9241192e19440f28131207a183c24a89db13c2274c4f381d9070e3502307c5d703ca04c481e89db13e6274c4f181d90bfa35222e5c2c9195d07be372905703dd172682c8b810fe1171624f8633118d142625f89ea80ff01fc25a430999ea0ac472741e583ca35142e981c703ca358418483cf007619d40714309a0fe142418445c3854a1eba2d7c6e906064972238cf1308e23bc41cf8f068b4b104435a45378c5e152a0d1c125034512b670582b31ba1121601e85ae88fb195c8bf865c8243048424f446d88ba184a215c4fb0a0e183a212cf171dfe0e747a4441d8fde3e1213cc01304f10ee60208f8508ca0f6213cc2791c110e1624f8df2862f0e74619430980261c6214acdf7073e37aa0f2c1e5214d090e00990aa803f0a541218013003d0b766fd82c919610b6e71683a11c050a560099120848b004c1228c2f048e37e20f2d15903c909e600988d883cb079400985d3079e0f24521871920fd079689382a500b6079400981c70dd241fc82c827907821c62140c70912a9079651e85d30502447c81e911f03ca030403c85690456004c02e80e1079e223c8d18756850308ac2e9875f0ad2081c81e92e90ed109e62eb82610d9e09e213fca6f05cd09e60db82739c5a383c1cf8e1c808703840214241857a20ea11ec1c111bd08ee2b38f96845b087c1734221810249b20f3c1c503cd068e20a848c830713b44a240a58dba190a023c6d914d5010e06f841d0bd5004e0098067014a060c07080130086174c4a284ed02e2))) (q (q (ReplayFast.packedGroup 6 0x22f645e88cc906320c453648bd9252237c588890a8a7314e411445ff8316404c2ff48bb9b0a1f3245cd0b71f5a46aa147cfcf21320a3c65d8268912309a40d781b31121200e063880280a301441fa40218d8a008245ac38b0a6d1a9e353848e90bf05a416282c3139d05e642f890682df05e40b781b891630b0c1628d068d53186435442eb8bf60baa455c6c30d4d22064d084bf133516de14f85b70cc9217e16289168d9b1b3416282ad1ce51b3677382b31c9d1a9e36486cf0b9105a60b486a685e34b44178466f8cde12ea03ec07d0d99213600792568cef0f7433b83d6832b4ba40ca42618932098424945718d1a0c3a18ec31d0ae10bc64a082f11299042e87092368013042c0b58009004d20fe0df88cc9063130c53248138c0a183428c45b98a5216e40ea46778762138a2b8c5710ced0e4684c83908fbb03dc15047798ef2390235acf690d6a0afc6fd43919b0e0e4478c854505d10ee61dc83d68f97161c28c47c38af21b6c4094489899e12223bec2c51cf91de61598ea28e57030497446e181ee0a8a35acf691bb51ace3738ade8caf1a541f746298c52340a324c2b11c9508be11782b105923642314c2b11cb1172e3e58eec8b8b0f741eb84b10fb9150e286885e8a4f0ac473343a5899a04043ef43139a5e0ac473842739c9a0ac46794169858a05a20fccf010566395a0b8c2d7062606e209ac6930d1604d2014c029128a012c03380370d1e09cc014806701c207e41d28945079e13b402580df0dce0d940b880ab002600a40338025006e486493785270a862f7c55785bf13dd09ce0148067128a07e407083a50dce0d942768037243218a414282730aeb45fc0f243a58052019c05581f90052019c4a2804f006e48646b086e70c52406c2e584710ca20e920fcc1f90052019c0558029128a012c027806701c2171446385751605171601483cf00ce009401b921904e6004c359457580522514025804f0b8a0c0a2a5c1950ae907e6033854b0b9600a44a2804f006e004c90c81f91355172e0148945009e1d5a2d3c01902fa1b822cfc66f096d15be2dd8e3482f716ec65f417182f605c40dc455189f641322a5c0ab0051150e009896d13aa26b2293c0130e56252a212c5a70a950e9609887f30ef90b6e14e877c850f1ce414342d58692063212ec349248507c667382b11c8907b682d87e881ef03dc07981b882ab32e41648e3080cb0b0c032412186b20cf40aa40b3947a0c4412240658562373a014c06724220b6c0338769017a3eec12e81f1041e004c014812100ca1fb480d8201135e0bdc49b40658052019c7dd825d0ed202f40908a071682033c0f8820f002601941d2884d05da02cc49b89a9135a269c84987790e0a109413685bd137631fa059c25d00ce3eec0f88769017a2d040328bdf03da41a45a682d509f6141428380b305ce044c30a8b7a84bb07c41078065005221342b3825d05da019c90881c70ed22d0492e84ed017a1b041e28517117222d43e185030d6909760f8820f00ce1fb40148769017a2d047b882a5242207c4107884d08e235842cf825d06061b9c328856f16c909765a692d883e307c40338769017a3eec06780651bfe00a47108e230a4e30d4017885d0242097440686f91afe1eec2be85510e79097661a885d024246cc4068d7e83e3019c5a081c71f76484406780651bfe00a41d283c50a5e1d5c70f8c3517ae07c465a81870a86056c39e897104ba25ba26bc6df0cad0196033921100ca0b6e01d88b0845b1b3c362847c83df08d42e5406585b607bc0338769017a3eec009802900ca048410089aa80cb1da405e806524ba1b041858b41051a406c7dd82a5242200a44268567078a145c26b833d0b2e1fa411681ed1522192226bc01313563a648348a9083df01940f782db89ae0b6a3ffc69f220d1ad67f68abb0b350b6e03282db0d6a019c80d830b0ffe0f7447a8ff504691ffe16d80670ed202f4032925d0d8200a480d9211078a3dc48ea85168e1f166412a8257068a46c235ac0650c9d135e5a08066877b12ac12a413f995e0ac46e6412184aa15cc4074065805221340338d452262358490882a5038e19d42778b590076048438784a10dce0bf43288065099a0ef426b87df020204fc10786b48e1f019c6a28d610cea00ec16dc8ab05b504860338d451ac219d401d9211038e13b41528b59226213bc014884d0ffe133483d87df0202048437382fd0ca21254907813f0d6b15bc3be413f99660e8465e41218606127c09f870f02424b6435a470f872a4264282915d077a1c3c15147ff80ce35146b0867500760a9490881c716b244c4277884d099a41ec3ef8101115632e23f5c5b70bd115be3f9829d054220fc098456b8d8a3dda2b0c22b11011336650896484db040409c40658ad615bc43f402980ca00a41078067054a15841368d4500ce358433a803b2262071c90884ef00ca00a410782a5099a2f7c1ea87eb06ca1b0c37381b68fd7342c00991eb0fd6359c8ec834684db019c0328029041e0a941368561a036497436181b684db35140338d610cea00ec89881c7242213bc42680650052083c009856110463eec15280cf04da26ac36786c50b6e06dc7f48b4d0ca20cf414f877c8ac335140338d610cea00ec014820f03f213360339211038e13b47dd82a500ca00a410784cd03da2d340db402980ca) (ReplayFast.packedGroup 6 0x39e41588d3c909f072402c8026863727bc2a689f08103020418d862d0dc120fe45584929063110c07e46838d063f823fec3e115e10fe651483f914411fae0d980fd10051f8e0de883e8f93150c8f246e5803a105430746afa1e21aba102c6e504091ebe1568cac8f271e4c47d47ab8b0e17223c9c01313ae27d23c5cb3113e11cfe0328cb082db05b4087420591aa175a100c20504021cfa102ce21040a377a3c3c59300c50bd63e8874d05e91df66f782c31969052e00e814b045110ae21591970cdd12ee455848e822b04548c084ba88b31164769476f8dba1b6c4d241ff80261e4a05cc6db017107760ff81dc8ecf205c42741fb8d8207ea38bc33f21191c362d888b48adb119c9774343814e0d0a118c3410461085e40b821684cb15b413246fd839a21ba14dc29b0649021e02e80868aab1b9c2aa40078862001a347c02510c1032e06f80ca87fb00f43474353834a0d4a05cc3fd01711a9e1aa86fc83f71b2c0fd466b9102264231ac9f313d6130c4bc4617a0b619ac86d8bee8b9b20c44cf45b385d24734724456b86c20d7c36291668a8f1f8c4f7427d84fa27ba29fc01313b223f413e89f68043008487445379d32150c00045178ad6066a28ac759031505060a08898897703ac24943e18ad21c34842426584ca4ba2174c2e90f460f82244c489057e2dc2244c77d16e10ba615e82b7057e33f20f4c1e905d111e607b829c88b30b0c68e443999ee0b2477544339f2e0fc42d8839684d309a421f84311a350dde291883686e71a547cb43078c3a047c538847885b700c40168c0682831e2c0a0426f84d23cd421c8d1e84d3349479c84331e8d097684c83f31171018e03180288427185c75c40638b32081c10983012216018c570825d04960d6c92287ea84bb1664109830100c602ac0e3805d22161454103853115a23fa43628a4904d209740d6c01d0ce9018e10985990602442c2f285e1040e2bac309826f0a6243640318f3707a2351c24f895a80c7081c2cc821306023ed488585e500c606b41ad871708e21d5c7f9849f01220f5452f90e117e506b62cc821306023ed488585e50bc617842988ad100c611c47f9849f092606b40d381b30a2e415412e421380c6084c18082fb0eae024416d830706b60cf43328b64860f217c32c42db80c60b6c18082130eae0244238805d040e0dcc1a4810f093e008c1834373838e017400c837304d219d400e80ef04b90b6e109806306ee0bec20f845906b60d2486c875701221a9a134c01904a215a431a417782ee05b42764213840e018c22c824b248a09a402490fb05f6084c20f82da88b3018c32c82c51acd0e6e1d0839a883f003c96143078a6e22ea12ec3650a7e47220cdc80307e9054e67682c91d7d018e12e80631686066c0a9865101560c1a0a9c06304ba32dc0cd87870a8246944658b430d9600a410381f70b3208ac05583d5242212ec271849508b6054a1b9c0990085066e031825d1686013c2cc8f370336194443a419b84ba018c1158377009e018401c8541234a00a410381f702a723240cd406384ba166403181530ca2127c241802900ba128423080ab2422442c31185150ce9054e014830104ba1664031849f090611ec014820700ba07dc115857705da12842168589015648440e382fb0b9a2d0413780bd1d360dcc239851702a61b041b28329083e13341f287df04da1ae43f3441f89e607e21b9cb41038e128417684bd0c8a1ebc1488643067a116426683e50fbe09b438087030e8a1f246d887fd1459018e1bb806283371d9c46641978c3e0474947406380c617cc2c48597009e097403080391e6e00a410381f70b3208ac2bb82ed0942127c928842d2216154456885e3072a0bec13784890fb6438436b819703360dca0cbc41f2446065c1ff8a6b133a16cc534441f9706065c1d0876e80c709740278061001e00e424f847b00521664250847309ba107c25084dd099e0bec2a38063032e0ffc4b28a6914522c4453546a78fe62d922a3c4a109ba2dec22c835b0fe5107e027825d00c200e425084730052081c14790e1049635c422c43a389e638121b9c4f31bfd066e1b9902f117a0e8c20f83390335107e4ce808313050e8e4d08101136e15345354373a4462e0c4b3854d12c9097612e837315c232da1b9c25d0a8232dc2da837306ee23244544215842a08ca12ec8cf0b32165c2c480ab242200a402e872f04ba071c2e68b410a8e02f49208e9b0bd615143d5425d81564844014805d0e5e0e8c0e385cd1682151c05e92411d3617ac2a2848f083e097458943a3822646048ed81c30046151c1d186c30d4d0a0e01388030505233e0148301009e16644678531221615442f085e500c20e541cb8039091e256c0d98b5284df02c413748cf8052013c030800f00720bec3eb829d067a05a442f8d42919b13cc3af48cb8a82468a03dc80300f60fc2464c20f196e4384048454796b2151a1c9d1ab051f3f3c14740c99e2a03240668392918b39dc1d08e5a851f0a3c84c84fb247900260ba800884df0d24137825088b311646aa816884df456c0e284dd0d8a3d9c13785fe918337b46fa84a51be11e2e0ae815f180d16866f782c51c4909ce13982c3055a332a0cbc8bd124d018e031899f008e22f44988983134226744be899b03820d5430f81970b421e2a45fc15b02be33e2119c23304d1)) (q (ReplayFast.packedGroup 6 0x1547b980c6830b33b41d08cf8818f07f41ef84fb0a0a16c402a83ef0a8a3e5c0638185040a018c2074205a21e22f42cd41fd83fa16c41f7838b071e08120c2c5b107de0e3c02a83df151207f47cb838b0a8a152410281848803148c2978efc830b06a40d7850509f63cdc0c288850b36018c41343df8b620fbc1c780551e6e4c9a0fec4010b620fbc1c5838f0a9201541f983df094607f424f8f37192e074c61b8e2d1c2e36040168a311f663ff20c2d0fb0309128e2d883ef00aa103c2d883ef00aa29f42008f97018e0e3c1f985070a0a13ec25184b5097e1d2c30881e4897f164c7b98062896b14142cc84b384ae1b1c12a44a38b620fbc02a838f1e6d10062d88f9703520fbc1c5838f0a9201541f98507094610048ab820914fa0bec030841f00760a8424f92b50f9e0e8431444a3a0e616c47cb80c707de0e3c02a83f30946141479b8061101e00ec03144a38b6201541f7840f8a92209a206c1a922ad100641d88e483fb16c4282880d25d23e5a0efd0e10a92448a06bcd25139e034e6988d3b01a6303c1e78d3d1a4a16ec06b8401079a34dc68c803b03fa0e0c27d8503073e34448d28d2900fe12940ef44019a4a013c1cf8d1083fb111469280d71a32034c60783cd1a6e34a4252803b1a760e7c688804f03fa12d403f84b3035e3a6c3658f7a83fb349469d839f1a22034c60783cf1a7a16ec01d81dfa11623ac0558cc1002627b206bc0d30786303a069c03b1a76034c0fb81fd24323262069cd2501a6346469d8523106e3302069c3c11a7a034c1df8d3681a734ec4748d3b1a4a16ec123802d007636241cf85d10e361c8c38f8d1109ee157c2ad85590e4e1e1437b87830f6e013c655857f0396021433d8d31004e0394069838309f6468c8d284771a52103c25f840a81a713dc27a842d088a34a4251840b081a0f7c23b84c3094e100485b809301a6035c64c80050d4e077a475c8ef11e223ac6078d07198234ec2918d250ba620dc1e08d1891e323ac9928d0680071ed43dd8f930e4a000c7fe48eb91d63492477c8e91a7523ae1d08d3a91d3080c660483f855200ca166c2cd1ce91f6e2eb85a90e311ece0c688570bef05044bc4187835e06a40c345e3831a25e202cc53100b215241cb8481072a072432685650a32178c2f387db0b6a12ba277c4610129027601e809d0f6505ae2fb883e813b116c0ba816b002202740be909b09dd194e3298f76801300f404e800891cf0d7c546836091c7380c2178e2686a706bc1a9409f813e1bf2242d27509e5044601e8111090a107a46fc0131872091c71a448581c2037c242450988be044a08ac8df08be0e0c27d91fb022a126212fc50913e5045601c825f0229237e20f9226861b166418648c59e6e013446e4763888612820b6c3ef04ca0fc2076c0ed02d91cde36182d90fe51c76920847080a342dc8918050891722ac24543fd87fa36dc6d383a11b650ff61fe8db922fe36d21fecd7d07fa0b146ce43fd87fa0b2465143fd87fa1c74009817702fa307c296802903ee26ec06790fa8e3b055c1fec03b05920acc65191cd1b190eee020845f21590dde34f87ac868f14c474390e909e21eb2019c8df0776396c0198d531cee07f42918e731bb2004c1bb8e79068e23b46c48cd5188e489c07583fc868f39ac73b80331bb217040678d5303fa1c7c39c828a830700e47c140339cee3764101871d1cb6004c1a3839d1cba152439187630306033c8e580328e3b1c7473c81831bb239ac06c88e28e3b39dc38e8e5d073e39aa38ec8c51cd61c7472f8dd91cee080c0098fd50f6a239c3dd471d8306376473580d90786311a0c1c0291cee39ac4748e5f03060e7c72e4183840e39dc6ec83771cf216f402682030a46004c0e48549072e3f0c8d5839304b202140c187370e3a409c4768c471c923354124804315b923a61bb8e791bb239dc10180131faa0e7c3da87bb1cba239e7c9872521323ff41ef8002877739dc1d08e6a8067335401983bb073a39cc8d28e5c91bf237c73b48e3879e311a1bbce6b118a0f3c62383c11cbe39dc6ec802903ee0dda462c8c51cd52386103802891bf39ac1cf83a11cba2a2472d44ed83560124005835302ea13b2376cd890ba21c7427a86ec9163013c24a88ad00c11f662e4885e85bb1f6416e47918cc21e420a9c8b102a52376104802891b70e448f948d9805a466445c48d783ee00a246ad18f212e478a469c0392589234601c802915aa08223d5c18d0f5625e2459c1c9116504de08f8136919f044c65c444988924602466c543054118b614e829f003a18b2464c44f230122f632a83d48e5302ac394485b8932189c42d48bb89e63772332c40305b2199245cc02d03a901468d5805103e916462c88062916b02dc8808db08fd706bc3f544838906127a44bc34904ad1eae3d5913d112d1eae67a8c5d02b63b82394c0c321c21eaa143c979129227c458889da84b7485c12d82870e510e9601283a48c97192c329826091330f3c1e686ac8f5701e4858456f8b8215ba34dc53300c5150634d86910f5509be2a0892c84d309a413748819e9a091c641408185ae02040dc48758b7a060a437c5c113a10c762c0831d08051ade29d81de8ce3018c338416f83021adc0b748618d3a3b12399c769017a203a1ccc3990e65217e33483968e1f166438783da8d771aec7e1481b9036) (q (ReplayFast.packedGroup 6 0x48203dc03700f505a60e182228297006428a40658652019209ac3b100a904be05580d281eb13740c540eb8c12403a06dc2ed025d034e012825700360942065c04108a6414205fc3c10ead014600987aa808f04c43dc401b8036011c0288569017e08842b4872b0396071c0dc802900ba0c3407580f30fad02fe028830b0ad21cac3b4802911c2447c3e0807901962922028c02900b601742cb824d0496006c0238569039648441528051043e286c38a87e91f5a02fc031818f24be122485b91b110460c1a05fc3cb070606848e6846e80a3093415280290b2e092c00d80470ad201440c7838300ba072c1868fe915c23eec36186c10d8a1b940d8814a80a32384014805d009a122418380c300a2036c8d58a7680a3072c0ef85ed04c61a2402884210975015e2c18db08037006c0238057039603043e08079079e00a407086ef0bd6010c1e881b9024a03d424340579f76006e00d856925d2447c3b4401b808e006c12580570796018c6aa82e880af092c185824b0036011c34d8063078200a402e83830a12015c458882301a5015e02b869b00c600a402e83c10396016c91d807f0036092c2848047017e1b2436086cb063a2f9a05fc063223e15a4014801b0496142402e92110782011c0e580bf05361f3425180d3860e05a205fc1cb035a08a202bc59900ad02360a0824312f1015e02380570c76421202bc5992652136c2b482250d46006c023808d00ae195409882dc80af1a642b481cb0d9e18bc069401b8f4e015c2b48797223e006c125833f2109015e09a8569093202fc02b41358ad2003401c911d068608a205fc1c3002a02fc094853880af126488f81c30ad2015c23f81350c0623242ff41358ad2092c0ca4057954a12648fd911f038615a459682a501c6124c9749099031d011e0db8531026a1e542b48af10052016c0cc81cb031e23741e0917f215e45c417682a5008e22b402b848e808f208c245804708b106de0cc8029040e0c2a09ac1990a6215a40e5869d0d2604d428c88130bce0e0c0db81d71126098c88f870f0ff906de29881cb0ad204d440983830a32179c3e8802900b606640c783e110e203045ad813109421ee209ac5990a62141c349868b098209e488f81990ad2072c11386690ffa0894842880d003a405c46e882522261d6c09a82d71022168c0db8695070e116213cc0c10ecd089e34e8609039614c436f85690d160bd43e8874d0ffa089440686690c2e10a400e882523e62c2c0d1c2ff0051063e03188dc82871a5402a40d38b2a18642e440898112008c18380250052016c10380d3031e004c0b087570e320e545248505153a050a0c7d2c113dd058613c83a10f89050e2b083d681a70094014808922b20f9402d8023060e0e1c06980130262214c0a18e990fce0d1c920836e82871efc09cc5950a81034e01287570e3222a41ca8481115e3a62044d01b070e00a402e920d01a6497418686c3028600742d586b080470e1c011838309f64904044813902c20f7c1de4161870e189c04486e708f904e601183830a0600ec06983868113008c1c1850300760e1c0698387004645ec1c184fb248202248fd848d0d5e1fd43eb408980460e0c27d924122f600ec1c383bd0922124c224802905fe063c49d4023804600ec1c380290112483406981390287426446e413986e20ef2044c02922b200a40118307070e04e417d80888273072c4298e9b077a0a941e78829073e1f12044c02507ca00a4176805b004600ec1c384cd02861f7c0de80d3077a0e5428381c7061a105437283a522fe117c09c87010e061d1438580890b860a446d883f88113022406f87dd0372144c0b040d3844e0a92011c029038e0e1c31586270d860df4183836501a622ac0e58023039a214c00981a301520f3c981857507c5068e0098a3d03a63fdc22f81e481a7009436181c706ca1b3c1c386330c5e0f7c54f8a4905da490431383e500760c1c266851102861f7c1d2830d024a10540d1917f08be09b406987010bf21d141c785c30522190c6d8834114590e3e36786c901be0f0c1e7854a861b210433a4307861a0c1c1c7802900b602ac152838711ba426425a838309f63eec0fa44b586e20df41de86c30d9218ac43d80c10bd90ef64638490861b00a41808029040e0c1c02e80ab054a0e1c18684a107062a9427d84fd248212443678a490e650c361c3802900ba0e3c183830d00b600941be814307ca02ac1528b0d0cea371c20a8611077a0e9422f80d70bf21f9a186c02501560a9426681cb0a0600644348e9b061a3e143f3837107ca0d2458887de860f00a401280ab060e19c490643078052016c05582a5070e0c1c1de84b50f0e095430d80850ae61714173864b094112d61c380ab054a00a418383df09264264104440f85ce12821efc6c324b90ef6247848d0a8a0e52183c02922b202ac01483bd00ba0e1c0558307082a19d2183c4a1060e3efc74643bd8f0e0ef21c7c029071e0bec1c8438f81560a941c386330052286c0e6805d23e603ec33a4387808e0c1c0144047808e009426687df037a0094266802922b2486c1f290650c3a1cec3cc8707073e1f540528a46860f009426682f722b20f92023c02922b2009426683e505ee127c7f687e70bf2486c0128047060e0e7c1c38f57110e050c30942058b461bf20fec3cf00c5031e2d883ef071e) (ReplayFast.packedGroup 6 0x9362f3824d06823584151424d8d2e4bd207dc1171f5a179c07d9262822f1a3434b819d022e1a5c35081b9004a067434f868d0bce073412686950cc209ec075865109320e443a48d87053613047ee905a84f7127c25088110cd2490208bc5c7022d06e634f81b8849b183430384a08373060c0af86a107b906761a091908307179c1a0829f0306039434b868d0cca0b8446e41838bce0d04151801d0d422e4c29a815f039a1a545f983d882bf0d047f685e705460d2c42641338bce07341ee8bf30a6a1a5208fcdd7056232fa08bc49f0c660392017c02f02650446017811e81d300bc3f240e58d2e1a3420140658e7e01943d740e391ee0ffc4f740cb809643ea04bced3058a3d02039c01305b900fe07180c3011100d65968088805f032c04b8035005e00fc13d82f90ca2111c112403f805e00fc01a8b7d16f219440dc402f807e0a640178035009e09ec4a284ef040e132c1f6833700e61e342804097865e09ec01f8299009e025c15e84ca812f00bc014803508c243ec2d38111012e010a065c03504f645fc1b140af8e860e4a01fc27b005e02bc01f8307006902be1b1839d06ad01ce21b912880e32aec089402f806a00bc26580cb08ce039403980af06f20f5c0578321006a00bc26580cb064e228c17c80710f1e1c941ab818305322f5c0fb8d8881cb0cc407791da815f00bc065824d015e00d42658b1d0662119c13d918b006a1944153832e819700bc2658073006a139c27480cb064203a408b80af0d3e067417c91ed0eba1e14203840923d2176c072833123ca3dbc91984611f5a458c52d411781d20cec039832709ce057c08b419d88aa179440540e9867601cc21782f9005e132c216918c819701cc1bc9062805f0c9c039802f09ce03a419080cb067610f41f987a4819709ec074835703060a6401a80cb05f2113403985e506f211ec8de83d683070e7403940e981d20d5a08bc32b099103a606582f900e60c9c273852101d20cec21e815b033a482a074c073006a14c434e844d232e0e7413d82990c9a013c23d842310bd032e1938073086e44a43c486f10ee21e7c3b0836b0642139c54c831f078a44bc19d4073864e00d41b190af099645ec01a84e7085a118c228833b22be0be2038c5df01d2045a01ac07305ca0c9c065803500e20be40c183630882268c265418380e60c9c1e680ca80e310d40384035819601cc193803500e30f341b1403581960b9403883210a4a01cc193803506f61d747c983a7078e0c7a065c2e500e20c8419d80cb03060d8c5c6832b8f421d848f6418380e60c9c19d80cb00e20c8417283c30f360c7a065c07106420b9433e852500e60c9c21d836306ae0f0c18f857b0b7a0fb2039c07105ca0c84039833b01960b2426540cb83060be433e83bd0fea0d8a039c2e500e20c840c182f904f6110c065836300e60c7c51382b3066101ce29284eb00e60caa065c3bf063e13ac1d587750df2060c17c802d048e0b248cf80cb0995060e0c1836307520c7c26383bf06750ea627583ab0ee61bc40398b50830700bc5b640cb82ae032a039c525048e2f42038c3e106c60f9426584eb09ce0f7c039807107521dd437c82e50a560cac21a802f04f60be41f68013233e055c0c1407380e60c9a1efc3df063d0f961f083df00e60f9417243f38ec2056c53943e5864e0c7c1b1852b08820caa1f0c3df00e60b942998327063e0f841e5833a87c3139c54c87730de21e841f084cb087e44ba1f0d17d08a610b45a882f887bf01cc172832707be0f041b143df86ae0f7c26a87650e4a409c1f643df878a0cea1dec4e709aa10ec4c4432b95321db4905424d899623d413d407385ca09341e483d1079e0cac18f8363067601cc21d8f930eba47b2126c3ed0026447c12684eb09ce0f241f989df0f820f4482d406f80de01c41fe4189828e0cfc0c443b79502175a0b9c17312b9029e05380d2874b004c0f74395862219921c7c2450f550e1e963820886df0dbc06b8371856200ca1b7c2b3104101f603e8f748687040409b431d8eb220020e8c66b229607445274185887a0612186c2a9057a3342183c45d21050bd615f80d685af06cc7ad40a58c3e08547d280a4842b06f485d400d801a007410a429b892a1aea142c2fb0efd09e61498056826707040994163848a058c2f1416da24620340b64261a16e137c427413799f233cc1288ced026e0e7c5448cee84a333e41d08cf283bb3e4439381dc830b10ec06b4137826e02ac069813799e632c40c28025026e33ec00985bf19f2147467a802922fe07dc1288c0104c20efc41b8cf084c3035c09b8cfb19ee1ab491a425181ae04dc67d83cd113248d467b4137826e33e2121c7b30b2635c209bccf5026e090c658820f03ee0f046788cf3079e30048bf80d70a3e20da121ccef073e33ca09bc18519e5047e08f90cb026d04d609a83b12405089e08a8508844b11ec24b415982b225e205ec0bd005248342f5422395020eda085c10b2361088640183f0843f22ac307415982b233ec606815f1a690576917810882b3087c0ae81591919087e630815b1dd1077e6058cbd1a66004c45f89788373111c25040f3804a0a7414285b701e62d620dbc2ff029e21fa0d8d23b09f646920d6c1cb0f21003e00786e483431b3c39b419986821e020cac58d0d35006e012801a831f47ec13041218692))))) (q (q (q (ReplayFast.packedGroup 6 0x236010819c805700ec0108023083a0ee41ec886b026e118c12b8afd02620b1a010c02b00420f041e7803b10d6034c030405190d61cbc03080551046050c70088ca805700842c982211da6008c010842d079e0f041e5822b08be111402881371daa316c76481411da200ac09940518042164c110402187960f3c011805108be008412182210119090e01083cb079e008c028845f088a0f0401d8025224e023428d82431fb6004c460402180a245fc1e58533049a16a4010424d878201540bcca8907dd01461e583c1079e14cc0bc829500a242bc010824c852b05e41108ed2849b21ac02a90fa844302246b8417982f20f3c1e5805082f33b4c2c28023004a0f042998019215e114c53e8b9d0916215c00982cd070902360c6808c80a301446f9416f8cae0fc42f285e70fd501ce84e92410186091431f83c301360d32011c02322f601cc0b7802300762a940128137003200a41cc805b213a27944a58103063a25e20b7c03b22f605bc544841f00c201340bc8023026e2a941cc85d3052a004c11083c3031a095c31e89788443004c356841f026e006411083d9049a02c4444424d93ee27d42a384d113c905e65528019077e0f341cc85d30442091412b89f50a8e279476c8edb1d923b5c6ac85f5053505be011917b02de068c01d8f8509fe107c1508be682df008c8bd82e88047044c01180b10152032a011c02905720a9401d82b9049a006435f81c322f605bc5ac80ef004605e215cc03b2589093600c86bf22c9080609b82bd1c7d05368a085ca822f013c126408f829a126a00bce1d002e023c46b81170402229c3288dff196a1df41588dd30bce00747fb8aeb09e608ac42e92811055080608b8dff011e005c65a842d08823894328849d002e32d408b8dff086e386c23d8756822f005c65a917f1149023e047917f1c4a005c65a82c11bbd005e1008039002e045c40f88331039080601c8117215a207208bc4ef060e023e0478dfe802f00e403091b508c2005c01c81170b41023e29783790402023c01488dd241a01343ab90fb0a92426486980cf057230d4908873d205235fc00d885d09090ae61698042817f1a7c349836503520fd41f88131017d0a2e2f481ce84d31a8c88340f78bd6037c07b425f85760ae406b415d9cfe057412f8e9f1bc2174c06c884282bb09a4145815d07860b7e4358f72851709a4425425f84d23aa474f825f1bc2004c09885c120fe23e2134ce9f04be37840988fc11d1a05741e180550045097e6f0825f019e02ac7548855189e148c39e90271b261c7c00d8739100a0a2a12fc25f1cfd057674f815d04bf3a7c754839f15123a5a112c2c91d2505c60ee871a82bb2d0401140ad815a3622088c56f1c6504260b886e081ab42b40bc40d199d20b24759409385860b1406b406d857e20fa017c25f13c5001649c8c83005a22047a58ffd1e9a461431b800507ba3d043228108800b24e4641802d11023d2c7fe8f4d0e3e1edc7218f2f230a1c8c37b871b0e4e2ef41df8f47022200ec06a80d702b61f4c04980cf01a200140368061005e013435b8d6881ab3d0406a8115822a044a088cf4d19063d1c440802d1e9624e47fe85bd0e461c7c2e887b70abe15fc6e186811db6057406b811104d21b4c5bd415d91023d346418f47127200b47a58ffd0b7a1c7c3db857f230a174c1ee815d098a3d0408a893282bb24e406a8f4d1e9616f40ae40d59e96117c06a903a82bb174c4af40d59c4a3d346418d8905da00b406a8f4082231bdc37f815b02b9035638f87b70e461bdc37f871b0f0a117c22b8445111a0352084cc831e9a3624712801301ae3c04279842d086e3d0479c8f4b230a2e1c31b822481ab035c79c80e700262ef47a3826902b61f4c3fd840b0212034406a84a702210b6601b8256854f161443b413381ce04ca13dc02b02b604ca03fcce7195e01fc66c83a119bd01fe46b807f19ce337c1cf8a8919b501fe67380cf0052483403f8ce9079e006c5ff8777193d01fe014805b004a00ec66f85c100260e7c6718cdb0362338413d83cd078602ac672807f19ba12944f6427b99c645fc06b851d0b822ffc13d83830dda18dc16f427b99c6115c672827b0f761c946c44189838a0622151c01313dd04368e582088143070c84d801901420634086814a853f006c829429b8aba0db428f853b0bfa1cb214cc5c10b7e323a13dc0131071023e45b8dde80df033c037808e849b01241fb40cb9f6a032c87d804909c906e677c8b3509e506b600e8ad082b3004c12b818d02b1067612b838e830b0614279418385923b6a0afc45d08ae3d72099c34f0de6467a08cc03921f6045e0bb810e81f70af417a40eb8b021f5a072c847117501e66a38f36808f01e4887401d8d1a1a7c34b86a1022e011c0758607033a171c00e81b907c63fb408980cf0cf2039407d892f1a5e329c6048c6b122103ee072868d0d3e011c34b8607033a171c00e825481cb1a3434f86970d42045c02380eb0c0e06742e3801d03720f8c7f680ab01c900762f38311131a00740d640e5826224bc4674047833a011c07282e105b22372023c0fb022e1a5c34f868d0bce073412681830232185434a827b0bb2011a08cc69f0306057c08b85e71fbe1a84306842702320a642f382a3003a04cc1ed4299868a0c440988305084e38ac471875084f7045c1a28b2b06d1) (ReplayFast.packedGroup 6 0x5f40ee81e30076057c1c184fb248205fc05b90fa82ff078c0be8f4d192200a40fb81b71eba0efc0bf41b79eb2035c0af8029097a0f641618b431dde03ec40d8eb3036e12820afc1e31eb2324401481f708be057c06b815b1512153c06789ba83c73c447af83a11e9907760278f271ebe0e7c7a6417f9e6220dc71e417d8a52283200cc0190d5105061b782bf028105d63a6865c8163157c70881dd0f6900260be81e3003200240be817502fe078c84d8019007a145c007817d212235c4014830102fa424400b80b10143028407b41e383c605f440341e383c600f4856817d1fda184c36641e38162078c054809c83c705f432984a083af009c0f186668213042415041cd808625320e1c00f05f601120d8c2c51ed50676349828a832f097c3d14183847223520bbc8090855020e014810d003f05c401488e121f600540c181ab02ee1e1c848808300f6438488e801f01c6005a0c1d0fb0092012c00a878709c905c622f886c82df01fc1648eb08283035c01982ab06dd04f611083c510d504d60d58039040904ce007925c825f332c7338d4d1cd2363c01881710dd504ae03f82c31d05047615e82b704a1021e9088086823722cc26b406d80da2062088c259051103e610b90e105cd03de00980f383b627ba074c0130f250116009804481b734ac1648f5281a701b43bc40c187aa0f5c13484e2816f030c08981c30c4102d64378110814f0c0401440a394ee022202fc0210e11010e053805f05ee17e436c8043002600a447b81c1032e03e44ed89e70c6604ac05a8979016e274c051827c816f00a405084e0816b004c02f82f70bf21b6402180290672040413689b70d720c6c2bb8222814f017c17b85f90db2010c0098025014e25e4080831b136d029e02f82f70086004c0078023067e05743c5849f165a1fe202fc0a5008700a45f0813100520c04373838922ae069c33c835100be010c00989790202276c17790d900fd029600989f081470bec0f340a1802627c401482fb05da00ac00988f70026276c30f8949016e22d4383829105261f544ee9285178627ca04cc02b011b00a4041c01306020bec022c9ef13e223dc4ed8083129100ae0988a4903ae00a443180250086003c92e86d7002644fc4f840238616003e0e3802300ae010c014800f026603dc01182fb014e0114515899f023a06f408083390156034c19e8a3b0cc600ac3a9870501b5011617d80a705da02843ea8707008a0234323404585da09b2007c023161a071c0078045067a0d6c06082fb11ae2732022c00f008604cc07b8023014e2c340698a6d1342028c2a68101239a3482007c043026603dc01180a7161a071c176804500320d940698a6d13421b5c36180a3013215340de8101014a211408d8a2d0da2043c0898a6105f60bac2fd83af0b56003a022c12f00460cf4021813301ee029c58682ed008a1dbc4d289851316153413c404580462c3451680f7037a010c011833d02662c340228a3f0dba1534106404581ee0404021830303ee0ca401180a7052604f408e8355037a071c06782ed042a03a438080b50e8a1d3c36882cf05a21064656853d008a096a060c0f3018211e2099c023161a00945358023014e009409a8043026504d619c899c814f0d2405341338046071c0128133067a0d9406982750d82028c09b8353239a0c8a099c02500520bec13840f78086008c07b812f85f600a207bc0ab01a60cf45868280814317e4320408d867a04ba02bc0ab007d010e8ac8028805704f487a4023804600ac8ac88d7135500ae01182ed00520bec01289f1129227bc4ed831b0dba00ac1068fed037a25e2015c02513e627c44f789db06361b6c3c5828700ae0cfc7bc82911ed9008e00981c7002e00fc00980170046238439480888047004c00b808900520c04011802a806b073407b402b947a02a43e28013002e00941cf816110520f8c1e181b1079a45fc02a813515ca01cc41a40238026005c011802900b608ac0e3802506ee00fc01a808901be0f3c1e883c90da2208c21985531151008e00981c7003e18fc1b283c90d8a005c02a80888043008c021846308d200848bf808c8043008c021846900560064010802901ee0224139407b9ae2005a010c021008645fc0158140808704cc03d8043014202c486c413380f6010c06580a180f6008c232845f004200a40fb81328087008c03d84650052016c050845f03ee008400c85a3008604ca0a0ced30ba635c203dc137005600840a085d300f5050601581370112060a03dcd71030501d61c3806680e7381c2a685cc8057008c00c802b00e605040b7837d00760f0c1e6869510d601d4237841b0826200c2194075878621ac367803b08a617c403a80ef119601ea0b7c14100e600ac011803b003211141be83c30be221ac014806101ef038404d80f6828300ac01d83c310d62bf2039c02b0042008c01d801922fe42bc8b8853508c60f0c435816f018e468c03a86cf00e501d6307809b00f101ce00c80750506183c10f84df0d562baa015c02306fa067401d802b077e008c0a0845f031a00848bf86ad088a0ec41d983b5003205ac544838b04ae01cc31a8438833b008c0a0845f005245fc1748301093d058e12b81628283050401441438a521bb20a0c02b028242bc1df808c828300ac1df81f7004204ce12283991dca3174770883d1dcd)) (q (ReplayFast.packedGroup 6 0x440148209023213040f78519026203aa000c023000241bc01480230002009c02890e90b36159c08b805500163cdc030803b07a9008e01480271d321ba428584fb0a0e0592000c029004e00040098023079e005c11080890dd2415c7da911d03a5008e000801324821ee2000c00107821c72000c001241a002c0288027005e01cc1e7803b215e05440118857002e20ec3d640238046071c0d685c280e70004005802f004e1eb434783d480170f2c005402f804e01cc028920d005e416c3d481a502920d441af402f8412013403090fb007611d401780da80e701440008027004a0a34874859b0ace0154110801720760292028c001004e13ec29985310b16014492e86c50e3a01c65a083c900a90146454801301c640ec4f84001800214c432d4001a2ae06a480d80110dce009c04385050a1a159c2b185870b0a20542b28001158a189c1fb822100f6004c29f804309b1009e2c48597004e406c0088086804f014400580270412093c55d85970b320f5403883b115c20464398895b03a2036a038d099001901460138209009a48341278abb0b2e16642c983c107960e0c01d80510442018492e92110d8212e4038402786c21b041af81a506162aec2cc8593004e0f041e58a89097208446b880719e7a01cc79d40278616002c2cb859911ba013487d895b05d1002e01383c50016406c373802900220d9c0d482a703ee2b0c7cb807b1ae2004c2798ef88017002c1348071078a0f440638e99113a01e40f78013005207dc081835d018200fc0dc410383ee497406040c7824e1e742c581e70dd2449c1a8816500520d9c82b823f034e0a5c13f40c181c606e203cc56b0e39002e1e883c500e209a403c80110b2e16240059189010e06ec2a880c111ce122c12580af104d03068d1800c810f1b9c0ba400b805207dc1e883c500e209a403c841f0b2608ac043800b03720ba4110833d0422031c0a083970fd23eb414e408787a20f14038826900f200a42c98061027a07dc11581b880f308ac01491590036484415281c703ee4834043803f0c4606e2038c3d100e2137423380790f0e00e406081c7239a00fc06940c180e2137486c407980e2137403c800f21b101e6038846709b6113c1e2865b00f20094374883b0bae005c3aa85a9222d01e674c871d0422097446e407180e2040c03c4027885a009c03880c10207044c0c08f7721221b9c07cc1c311510306216802700f3044c0c0900680e31e1c03840678d820d82013c42d078a009c35180670b12165c3c38349067a138c03c914f20361b9c0d28011075a462439a866e80f31a8c216861306661fa40a04067804e1a8c21683c500ce01e42c2812710ee162c0f386e91076138c1b389b3034a05da03cc067004e1a8c1e28e990a8618e403c901b0dce0d9c3e381a9200a0304009813112f2038c2e38f9708062cd468e86270fc2040c26c40c1936601ec298837280f31a8c2168ec51366004c4f78b350b82223a033c0270d46003c0338543014e3fdc4d9801301c62cd2033c83b1151009e21683c5004e019c05380790b1e162c847883b212206944d9817709c501e621681c310c226ca033c027078a09a43ce856b1d321c72013c42d078a0f442c985990b2e1e1c1858abb07120d7c060856b034a35c40bb8b34801b00340138079200e019c07c4079804e436403c8067801a0af43f6400d804e019c180800c81f3046403c4091804e231407c807911c202443ab40f9804e13b487d400d801a1d5a03ccd0b073601e2048c47111ba0b2400686511acd01e66858cff073e3412013c02900f203848ab875700f202ac04d802900b601740098471001a1fb490680270e260bc203cc02903ee033c03c801b01f2022403c82a5242200a402d805d0eae0094238912314ee030c4118b2d076a024409880630b2e48343fb8851004e3e8c0ec4079854a4844014805b00ba11c41ee83d7025e072c10e8085004e01e40b69123165a12cc3a586771aaa20c203cc3d7010a1d5c10e83dd054a00a402d8471246e12ac03c82e70962063c00686c510fd04be503802903ee1d5c0098025019e03e412a89ef053216fc39e92b680f300a490683d700ba11c410e808509560b9c42d807881f31004300873d113501e6238849f00520a9403c805d241a03e42d5867481f31b0c36486cf0c660a7c11f407988e20a943f683dd25521b0c47f400d88e223840979123033601e40158063042e0034055840e80f3066c097912308e223840eb86cf0262018c7da841f0942127c07c803700f208cc221813a83af11c47da841f025e448c40b802911c2075c1358037043a103c097819b00c602620cdc12f2246205c238802911c200945408a6f084a3e7420f8fb503ae128424f81b305ae00dc95485a4825f00a4048907f025d04ee20883d2825f11c400781c303c604bc361835b0942127c32c8257058a01e42238d66825f00a417d800f0386078c20f801101221fcc8ad813b025e0b64139819b044104be014809105f6003c20f87f30386456c09d8b6503c63ed400888e106960cf457589610452066c6b8812f0562342a0e1c1c30051078e01480630385046620f811883bb1b9c86041b7800a005a0cfca89118d05fe2de82a282bf20340cf8116816f02dc7a6815f004a02ac71e8013055e27ba0afc0b703ba3cda05bcf5f1e9a02dc1cf8f26816f) (ReplayFast.packedGroup 6 0x2c0378140813f42bc0058e4900da00ac08c408584020adc161807e80df002c22e800080d71a940a786ac80c714b40be40578a4e3482020ca77045a003201ad17f00c500ae002802b004a004c4f7800f038e406c3b48b41007e02f4060854d1d423cf424f859d11b60bc2015c0ab0152003c009802900ba406c09986c30dae00d404d82e3003325e40128949037a276c17889f106364afa002c1c700ae02ac06d88d7000e033c002800b0036006401582bd1d4100ae11580db000e235c16d8ffd01b6235c00380cf0056001400d80190782002c1e582db04561c6c3918f930dee01bc63e8c73189a30848d084a518f245c41608c82800b036c01588d7000e033c115800519023d2469188670a46056c37a80411e89001606d802b11ae033c1158005077e01ac63f85cf1e5501ae06d802b000a0efc00382db11ae08ac7fe871f0f6e01ac0638c7280d708ac06d88d7000e00ac16d8ffd0e3e1edc39c87230dee147400283bf004a033c37a886700de02b46898157039601ac00b802924220a942de88751c2217ac12c85570e9603f42258888800b036c46b8007019e08ac1ec80dd000a31f468f87771b1202b46de871f00d615cc39c801710ea09643a582b11cc9001611580db000e235c01580dd07b20b6c0678ffd0e3e1ce404f8019039615cc04280170052484415285bd10ea17ac2dc8259000a1d2c3d8409f8456036c00388d70056037416d8ffd0e461bdc06787d3013e16e4641917f18f503760678c7f1e86212469040db801e036c46e8ae12131036e1bc800c81ab0bfc0f4407980f205ca04bc2fb104901061df8f2c800f001c0158041215e025c22f80d4818f390c00b4097a15e025a003c02b000e42bc1138f41173e036a00fc4ed01563cda003c02b000e237400f90af1e81007e22f81130012002c27781b6800f00ac46b80c7000e037447a845f02260024005801f056639a200fc7f5003e0acc730401f803e0acc732401f8be6007c21885dd005a362412387210b720acc3de8e670a9a101206ec82f000f1fd4005804101de0eec0fd8f3d1aca3ccc79f851f0a7603b406e810f0cbe12dc79d815718f619f4003802d1e52060c6dd83110215031e01580c70776036e15f815c818f17cc069409f8b7a005a015c02b20e600340158017013e031c55b800b1d120a3c12582b71d6d031e04f8efd018e319412c8685002d031e00680c710f1027e04f8eb701b60adc74440db813e3adc06d82c31a01036e01580eb013e095c75b800900720ab48e68e56813f03ac006802b013e0f741eb825504de46c43a383191cae0ac415481f91a023a24278856c813f03ac77f80db013e081c01582491b523bf400b80b11ab9027e015800d1d12013c01b82bd0552340404f8e5681d7002c744800d018e013c87d80ea81b700341078016818f00a401581c7019e005c0fb9159001e0c2c19e8401018e2adc127824b10e5031e744802512ae3be424f83e70ff100ae00b81170056049c08180f901b6031c77f800b009a04c41468e991df207d403883910b5d045e07c80c7022e3bfa093c0f9018e3bfc012811781063be2081c0f9002e036c0068039009a07240988549216e490414180ef095e00ac87d40f9818e3bfc0058e8901d70af468040db8052031c77f800b0411031e2bb80171dfa174c0bf40c1851a004c0e689f8814b0af41548cd280c7002c0b880c1059205c405280c702e2035c299923b0016018c15e8ea680c705c406b83cb0016018c15e8eae80c705c406b8533070610b40058063002603ec6f340c7879e002c06380fb18a9031e00582c9018303ec03f40a582e20f041e780a518ee0b2460240a582e20f0400580a501820b246848d13073e345a060c0fb1d3902960b883c11512006c06783fd00161ddc07d816e814307cc1b040878e8212a203cc1050325018e073827a808b0c04359400b801600a402283010dd20edc3ed4045801629bc299800b004a00a401d83010046127c030923b1a8d007e44a8c828017008c00780291f6a0c04008849f0942002c0ca806306fe2a2491d858902d5002e01483010942003c00f849f040e0bec008804500f61c340058531068e18143e5400b801e00a418082fb008a107c00588cd03c900666038d210eee3292005c0870b2a163c03c85910dc600a4180800f00160d940e1849f094206a403d84db14f20062043c5950b1e01e42c8800f002200a417d83010d460d04005808d093e128403d81390d2a104c23990f30be101e6014830100f2128401140798b320f042c780290602003c005808d093e111403d8417071a3dca039c18d0bed014619c8342805f1f8c11e40238002029c0058593107622a400585931076005c000800f0dd2175c2d4885720ae16141e78fb50fdd002e000800f00161664046807b0046009e1e082de8017002c011c0010f0e03e2005c023038a00041e783cb0e2e002c8ad82d506921b1401c818b029605140f591c88017000401380130015008e014800100461e1c1e583c103fa08ac007802f1ae207dc0078f3d1e5231ec79d852311b2056c86c8d1c805f00043c383c1001e0b7a005c07b0a6643a400540238002009c009800f00f600bc8748022805f000401380130a6622a2013c00f01c6028400b40238002003c00988a900170f040bc4001800216642ca85870ffe441c14686e30d22))) (q (q (ReplayFast.packedGroup 6 0x2442358b5f013a0f72048c083013e03c432f8090813f020c7f6809f0122036c0a085ef24c5027e054808d00dd024600084db07b9021e1a087e8810700043b5407b81520232037c75f00de227a01ec0a900f5009627788d7044e00f4012800b00d2020c12381ff062e30ea041c4ef11ae089c0398e0b058a04646f4407389e610b4085403d8072002c004803d0226473421684f3095900ce0d882cb055a00ca034ce2f00e601a42308e3d058a04646fc40699c7201cc71780251c2604541ce8e08807b002401e822b015601a431f40739c5e01cc65f917f059238f2039ce091c7201be1d0801680db007c065405d814e046a02cc0751bba3a3c10180011d2216f405489c90412004c343800d02ba00941ba803f00fe11dc476871f0f6e1c6c3c2807f1d16039c74885bd002638442bf918509ee19e431b840b085a184c35e40038aba080c00980031c21013602e804d0ae2194402c404d8d9601748bf804d0019017605386070c12401402683830019013636f866924822b1402640598dbe0d82029c001062501363038086802b00540af40358002225a002c0050461009e31280d4804706340ef400789e63a3a002c00b04d218ea000c00b000e00040148209216e077402c80228003001c01a806d013e000474c8053019a008c01380050142005c005864f010608d2002c09f002627bc07480e30a9a00147a54035804601b404f804d0026038c003800b0052082484c80010106002c01a853104810136003800b0052082484c806d000200d4298812c806b027c2cd90e90475009e04f87ac800f01340368001013e009c00980e3001a0de41e785330796001c0c38537006901360268013004f005c013800c809b01341e78090809b01b404f80e3002e00a402689ef0002150c74c805d001a103436a405d80da045a026c06d013e038c00b806d013e038c0008e99001a0de41e085330796001c039805d006a14dc0d780c90c6a2c7a01ac06d013e03ca000c06d00de002c01482090b0e1654026800d006a0002026c04d02622d5437180f880df0284037800c8143009c00b406f8b0e16540058029041242dc06e806d04d201bc04f807b0142221400586b48143002c36283e9002e009c05083d480df1654036809f00161a7c0e7819d0bce04c403d85b5017e1ff4057406d804601b4298800b018e1dfc0dd887d0c2610b404f85510c223fcc2368abb0456037c03d84d300de034c8df406f91ae082403783a281bf008c03685310016031c3bf81bb10fa18442f085510fe2034c0938209093e351c0fa40d3804601b400580c70efe06ec441846d001a0a3c125808480db01b40058abb0016034c09a824080db04cc125806d00161dfc04f82211f9e037c01180c70b2e020c07d800b0106009c097807f07420892099c00b15760ba401c85b280db002c09981ef0d6a01b419e90f28267002c063802310fa002c55d813503dd031e0638028825b020c0f740c78b2e1624011812d018d04be0fb822b001600d40418e8f00fe13cc164842d1692465c758412d801608248bf80590019047669c811d1979023e0f6808e824f02a406fc8d701bd048e0758824813749c404d411d82f6005a020c2ad198d00160028040804f00140134075800a01d2008c0110b3d028600280a0810f004404340f3800a03ca046c005011900be002802e8233001408c4083800a020a08dc005033d045e00281da80f7001403d40e9800a03a207bc00501ed011e002804681970014065410f800a07ca086c0050219042e00288d281c70014071409d800a0272081c0051ee503f600288c481f300443ec40ef80222192076c0050a7d03ae002841e81c3004414140df800a2c9206ec0111155036e002884c819f001486440c980221ea2063c0110aa9030e00290d88183001479b40b5800a3ed2055c00524b10296002910e814700148624069800a01a2030c00500c1026e00288c2811300144814071800a248a008c005002101be4b989c480bb14d4037405b814a04b202ac00511a1010607485f90a7d00fe85b8208805700145444025809e006e00290fa80330af409b400f81522722002c005001e00ac00b8089018600fc0148019004a4834933801b0d9e1b143fb87410b5a16c423e83810081006e04480a30036237402a83b500322b140619267005200fc02e80250a92046c130917b00831f2433b401b811201541da801901462b140618f7b24ce00fc014805d03ee00ac01280cf09ae237413081d109c630e47198e370a3e1cf46c1801b016a237c4f7403f803200a402e802b01c2037c04d8017241a17ac0448123008200fc8d588dc808300ac00b80890082006201fc0c321ba064406440198052006401f800c803302ac0448019007e00ac454849f038e0f9a00cd20d00b602ac04480c3007e00ac454849f0906071c063925d16b205a436b86c50dde01c402a901102c2006201fc1c7018200ac01f8016818f071c01f40c18056005c92e80890d8a0f0c02a40bd81b602f40a680a904ae031a05ec0211d7603040058e81023a008405e40db806e0084060908b0019031e1cc89ee804f027c01340c1805637da05eca7d001902b629a81ac815700ac00b40a98ba6027e04f80a9006a0032054c00b004a027c03a8470806b00a40fb8034813f2ca483f406f835a01ba013c0271ae101be2998383013e) (ReplayFast.packedGroup 6 0x16f470888590aae235c088880e804b45fc27c401d815a068c0914017801a000446b8063002e2dcc0f2881b015616f40078207003a035c1598c93004a2ff412480b1045d009600988d71172050c38f85f9155500761648370802f002400e8155001a03ac05a81030096012400b84ff0bde0e0c23784cf024201ea00ec009001a03ac081804b0342017200bc3590211003603a800980120304027800c8013007405388e1002e002408c802500f602d4000834b0aa22bac40790e124820032012c01311ae1dec27c801fa49e13ca00ec0090232000402d801d003e02ac012401f81fa0464004834b003a000402d8529002e02d446b80131116075400f8aeb004a203c2de8110803f18dc8c28024803b04fc15482bd1959005e004811916c9002607580290012209417d80fd11ae00a40758009104a263485c9233062a007408c80010026228400b8613085a13cc00f802a802f004c04e86e70b8e04c400b402b80b20af46594009823203ac014800906b60bec3f9829d067a04c4037400981f6000446b801300fe016416481851d5e057427980090d7a18dc3b140098d06004c46b80fb00fe23b4164800903de4614758402780b20adc1548e4a80330adc00c4025861a07c2008c01105861922008c041026d001600088d7136202440088005141600ac0138a17142a08c436e894f0be63fb44be83eb004a27ea015c035005e0014505808911ae26c4015850f129e0bec50a81c1020a0bcc4fd402f800a282c008808901220ca419f8341067a25f450b89d30116131408385fd02ce1c4489d400580220224048802f13a6001419f834112fa285c0df808b0f8602e4508905d1411001601e8011005e00144e98089000200dc4be808b066a318201ec02f13a6004404880010af2285c26d8198806f00440178005038a051c07a402f802200bc2ea8011067a235c4d8802f105a285c01582fb13f6143c50a894f162225f2017c011006e07144be88d71362004419e850f142a253c01582fb13f62c4450b402b8022253c19e800104a6086455d910706be0d844be8a17034a1b040288323007206ac37e4011929e004450b8011004e280446b89b10002285400989d3050a0d2c4fd8fed04a60a4c4be820b1b620cb48a98418804f235c4d88a17017600d2008c0130cf2235c4d88011038a274c55d915700550046017897d0022009a015c8d713620bec3184027942a19e446b89b10c62009617d803c8023280404886db0002235c4d8830122ae06940d382670202282c012802b0ce6009c14887e90df612f42618a110022182c94f403d82020bdc01240358026274a012c15d003601fa00fc0a10132010c04d401b804a007c04f8025003e00a40868301026207ac00d401f8002007c12b803511ea14241ee4025804a0152004c0fb01a10016014810f007a0114023800903120014009808d21120b72023d007007b011c01e80a3019e01dc0338324807b011c174804706c20e24360803c808f036c17d930300f60b744128064807b036c01e807b05f620949818064807b00f406280a4807b00141af81a5064a2bac54e40059fda00a41a080050dc6036c5e1809706c100de3368faa8057253c17789fa802b013c0604013800200ac023863f006e004c1158061007a00542da81e0808f00ac115810e8057011c42380c9017e0914061804d0a9e00ac0098069015e02a2026c047002607bc035845b017d011e035801300d208ac0238245147a020413281a9036601f40638079009a02cc2a788830562086a063c35b072902ce0408049056a006c10d40818026031c066808101660792066c847018e0afc2a740a9808e02a42bc8a56818f031c42380c9808e01340358883057a086a063c06b008e0134441821b002601a404082b100f102fe0158013018d02ce122802b017d020651e8245008e08ac05983510c5a071404040c7a0c601a2061c8f500d502fe009806900d623d4831404d947a01ac05f8651071219343e3804d045600a446e835106220c645c4830f04c608fa05fc0470dce004c034822b014e09142a787c702320d4410d80b3056a01e60098078815f086c22081fe80f3091c615402b802601a40159143002e091c1cf8c3280d700046454047815e3fb4115804700d601e2023c013015e02fc15e8fed04560b0c6ed800b0c7e011c12240bf802602bc07f8fed0456007434f811f048e08dc1588d73008e30aa057cfed018602bc009807f017e0aa415b8cad003a04da05fc3a5015f002c11580af043608ac0578013001601a47f68237008e326a057cfed010e01ac08940a98152294a055c0a902fd028605489ee813f02a407b409d8152038a04cc0a901d902460548a1280e302a4038408781860024043809108d213bc04c808d11510266004803481233fb43098be10051021e00584ef1915020e12282570106021c16e89790672044c03589f2810f01ec2d98039032d020e80382570106021c122808d815227bc04c8116810702a47f68257010603b404c900681070b1416e80830d69021e16e86b500d219fc041c0251c6101ae054809f013a000426d80830dbe0bf4046806b03c9020e04f809d0122136c041807b03ca00f4050808708dd02861be837f09b60004572849f0142049409480e08143127c0009035118e0e2c37180ee813f01d4048409d9fda030a048c00109b6)) (q (ReplayFast.packedGroup 4 0xfc13b400d801e000c01c90ad08d210b400d8001010e001446b80e5056e37ca001c005001a0084161800f22e245fc01d8001210606d400a83c3011e34b40028021058632e4000811d1a5e34746938d2b1a2a000c25283fb00e1005612b816302b202ac011400d801a005c00c80151a19006600282c3002a084a00bc00f001a005c32880eb0182209402791e70129005e002801900fe0b0c02f8e7c801b0004007800504ae003400b807b000a37cc1618cb8802f000412b865124a201ec0b1400d800a095c00c807f02560b0c0068dda801f00240008005001e00840368082801f002401c90ad001e3d84065400f885a0004002801311ae095c04184f31d7a37a4006c0ab0179002600280930042054c09b82c9017a0e8476d4005823200240068017003a45fc95a88d70012005c8bf800d003a009427c917100760004009802b023a003c05082070492224449280048057148c46b8009002e45fc006801d004a13e41e18013056223b4029871f015616f43db82491fa615f46c640258012005c006801d22fe4ad4004801722fe003400e8025005e014c604802d0056409a017c2b10062002400b800d003a00940da917f0026235c029852911da1c8c37b802b18862e0c02b80d90fa500ae38f87b70a52002400b800d003a00940da80010156) (q (ReplayFast.packedGroup 2 0x21c000801311ae42bc0398026800f0004002808500ca002c12b807a800700040028e490066002c12b8083017a02ac05b82b31ca500060078003010e03f40078003010e00e48568469085a001400988d7000202f415b80068003000c00d8001000a095c00791831ede3eb401c90ad08d2021c00680290156) (ReplayFast.packedGroup 1 0x201b40014001800a00040048007002200848bf8bc4800f00140008009010a004c46b801f0611000e00280070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30934 : (runProg 6 (evenMask 217) (s30934,get4 s30934 0) p30934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h44 h48 h68 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s30934 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4058 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z981 18),(R (R Z5450 u48 48) u112 112),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6890,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z2992,(R Z7525 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z237 65),Z4508,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1195,Z6071,Z1195,Z1195⟩,⟨Z2223,(R Z7020 u104 104),Z2223,Z2223⟩,⟨Z3197,(R Z7640 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u26 Z471 26),Z4801,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u96 Z1438 96),(R Z6368 u88 88),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u113 Z2528 113),(R Z7130 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3432,(R Z7753 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z716,Z5100,Z716,Z716⟩,⟨(R u102 Z1757 102),Z6587,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2778 u38 38),(R (R Z7406 u44 44) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4128,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,(R (R Z5628 u48 48) u112 112),Z1070,Z1070⟩,⟨Z2125,(R Z6939 u104 104),Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z284,Z4692,Z284,Z284⟩,⟨(R Z1285 u90 90),Z6120,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7071,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3222,(R (R Z7670 u104 104) u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4894 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u95 95),Z6420,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2544 49),(R (R Z7155 u104 104) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,(R Z7789 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5189 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1830 36),Z6623,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2815 63),(R Z7441 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4232,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1092,(R (R Z5819 u48 48) u112 112),Z1092,Z1092⟩,⟨Z2156,(R Z6964 u104 104),Z2156,Z2156⟩,⟨(R Z3095 u44 44),(R Z7571 u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4734 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1304 26),Z6156,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2355,(R Z7094 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3248 127),(R Z7698 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4939 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1530 96),Z6495,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2632 113),(R Z7311 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3566,(R (R Z7826 u44 44) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5294 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1956 102),(R Z6652 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2878,(R Z7472 u104 104),Z2878,Z2878⟩,Z3827⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R (R Z4356 u48 48) u112 112),(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1167,(R (R Z5859 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2178,Z6990,Z2178,Z2178⟩,⟨(R u63 Z3127 63),(R Z7612 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u68 Z390 68),Z4765,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1382,(R Z6296 u88 88),Z1382,Z1382⟩,⟨(R u102 Z2394 102),Z7112,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3292 127),(R Z7723 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z692,(R (R (R Z5043 u48 48) u76 76) u112 112),Z692,Z692⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z6552 u44 44),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2719 49),Z7360,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩,⟨⟨Z948,(R (R Z5393 u48 48) u112 112),Z948,Z948⟩,⟨Z1978,(R Z6687 u44 44),Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R (R Z7507 u44 44) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4074 u76 76),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5484 u48 48) u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2105,(R Z6896 u44 44),Z2105,Z2105⟩,⟨Z3003,(R Z7529 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z247,(R (R Z4636 u48 48) u112 112),Z247,Z247⟩,⟨(R Z1204 u32 32),Z6079,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2230,(R (R Z7028 u44 44) u116 116),Z2230,Z2230⟩,⟨Z3203,(R Z7645 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z481,Z4812,Z481,Z481⟩,⟨Z1468,(R Z6380 u88 88),Z1468,Z1468⟩,⟨(R u113 Z2532 113),Z7137,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3439,(R Z7761 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z720,Z5135,Z720,Z720⟩,⟨Z1782,Z6595,Z1782,Z1782⟩,⟨(R u102 Z2789 102),(R Z7410 u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3701⟩⟩,⟨⟨⟨Z35,Z4140,Z35,Z35⟩,⟨Z1075,(R (R Z5647 u48 48) u112 112),Z1075,Z1075⟩,⟨Z2134,Z6945,Z2134,Z2134⟩,⟨(R u127 Z3051 127),(R Z7556 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4704,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z6132,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2303,Z7080,Z2303,Z2303⟩,⟨Z3226,(R (R Z7679 u44 44) u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4900 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R Z6439 u116 116),Z1500,Z1500⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7162,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3501,(R (R Z7798 u44 44) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z744 79),Z5200,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),(R Z6631 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),(R Z7446 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4262,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R (R Z5833 u48 48) u112 112),Z1110,Z1110⟩,⟨Z2166,Z6971,Z2166,Z2166⟩,⟨Z3101,Z7577,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z343 79),(R Z4739 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z6164,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R (R Z2370 u38 38) u48 48),Z7098,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3253 127),(R Z7705 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4948 u48 48) u76 76) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1540 96),(R Z6523 u116 116),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2636 113),(R Z7319 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R (R Z7830 u104 104) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5307 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1960 102),(R Z6663 u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2883,(R Z7486 u116 116),Z2883,Z2883⟩,Z3847⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),(R (R Z4454 u48 48) u112 112),(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5869 u48 48) u112 112),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2182,Z6997,Z2182,Z2182⟩,⟨(R u127 Z3152 127),(R Z7616 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4776,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1392 u95 95),(R Z6323 u104 104),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7116,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7728,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z697,(R (R (R Z5053 u48 48) u76 76) u112 112),Z697,Z697⟩,⟨Z1659,Z6563,Z1659,Z1659⟩,⟨(R u113 Z2733 113),(R Z7382 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3654⟩,⟨⟨Z952,Z5405,Z952,Z952⟩,⟨Z2015,Z6695,Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R Z7512 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4100 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1048 u17 17),(R (R Z5499 u48 48) u112 112),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2110,(R Z6929 u116 116),Z2110,Z2110⟩,⟨(R Z3013 u90 90),(R (R Z7536 u88 88) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z271 u38 38),Z4656,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1235,Z6087,Z1235,Z1235⟩,⟨Z2240,Z7036,Z2240,Z2240⟩,⟨Z3212,Z7650,Z3212,Z3212⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4845 u48 48) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1478,(R (R Z6392 u88 88) u116 116),Z1478,Z1478⟩,⟨(R u113 Z2536 113),Z7144,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,Z7768,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5174 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1812 u100 100),(R Z6603 u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2794,Z7422,Z2794,Z2794⟩,Z3716⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4174 u48 48) u112 112),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1080,(R (R Z5683 u48 48) u112 112),Z1080,Z1080⟩,⟨Z2142,(R Z6949 u88 88),Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R (R Z7560 u44 44) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4716 u48 48) u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z6140,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2329,(R Z7084 u88 88),Z2329,Z2329⟩,⟨(R u63 Z3232 63),(R Z7686 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R (R Z4917 u48 48) u76 76) u112 112),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1508,Z6455,Z1508,Z1508⟩,⟨(R u113 Z2572 113),(R Z7166 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3536,Z7817,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5218 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1899 102),(R Z6639 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2849 127),Z7459,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4296,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5846,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2170,(R Z6979 u116 116),Z2170,Z2170⟩,⟨Z3113,(R Z7585 u116 116),Z3113,Z3113⟩⟩,⟨⟨Z356,(R Z4749 u76 76),Z356,Z356⟩,⟨Z1364,Z6248,Z1364,Z1364⟩,⟨Z2380,(R Z7104 u116 116),Z2380,Z2380⟩,⟨(R u127 Z3258 127),(R Z7712 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4963 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1551 u90 90),Z6536,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u36 Z2666 36),Z7330,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3591,(R Z7836 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u26 (R u18 Z881 18) 26),Z5311,(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨(R u102 Z1970 102),Z6671,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7491 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4466,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1181 u95 95),Z6040,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2186,Z7007,Z2186,Z2186⟩,⟨(R u127 Z3163 127),(R Z7625 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4783,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1398 26),(R Z6340 u116 116),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7120,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z7736 u44 44),Z3324,Z3324⟩⟩,⟨⟨Z705,Z5065,Z705,Z705⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6571,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),Z7397,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3665⟩,⟨⟨Z966,(R (R Z5413 u48 48) u112 112),Z966,Z966⟩,⟨(R Z2025 u104 104),(R Z6707 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,(R Z7516 u88 88),Z2961,Z2961⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4116 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1057,Z5506,Z1057,Z1057⟩,⟨Z2116,Z6935,Z2116,Z2116⟩,⟨(R Z3017 u90 90),(R Z7545 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z276,Z4672,Z276,Z276⟩,⟨Z1277,Z6099,Z1277,Z1277⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z7067,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3217,(R Z7657 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4885 u48 48) u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1482,(R Z6400 u88 88),Z1482,Z1482⟩,⟨(R u113 Z2540 113),Z7151,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,(R Z7781 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5179 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R Z6612 u44 44),Z1817,Z1817⟩,⟨(R u102 Z2799 102),Z7434,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3724⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4188,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1086,(R (R Z5702 u48 48) u112 112),Z1086,Z1086⟩,⟨Z2146,(R Z6955 u88 88),Z2146,Z2146⟩,⟨Z3086,(R (R Z7564 u88 88) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z309 15),Z4724,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1300 26),Z6148,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2345,(R (R Z7090 u44 44) u88 88),Z2345,Z2345⟩,⟨(R u63 Z3237 63),(R Z7692 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4922 u76 76),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u26 Z1519 26),(R Z6467 u104 104),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2597 49),(R Z7170 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3547,(R Z7822 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5254 u48 48) u112 112),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1906 102),(R Z6647 u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2859,Z7467,Z2859,Z2859⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4306,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z5851,Z1129,Z1129⟩,⟨Z2174,Z6983,Z2174,Z2174⟩,⟨Z3120,(R Z7592 u44 44),Z3120,Z3120⟩⟩,⟨⟨Z369,Z4753,Z369,Z369⟩,⟨Z1371,(R Z6267 u104 104),Z1371,Z1371⟩,⟨Z2384,Z7108,Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R Z7716 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z688,(R (R (R Z4998 u48 48) u76 76) u112 112),Z688,Z688⟩,⟨(R u96 Z1644 96),(R Z6544 u104 104),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2701 49),(R Z7346 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3613,(R Z7848 u44 44),Z3613,Z3613⟩⟩,⟨⟨Z922,Z5326,Z922,Z922⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6679 u44 44) u116 116),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7500 u88 88),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4498 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1188,Z6063,Z1188,Z1188⟩,⟨(R Z2214 u44 44),(R Z7016 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,Z7632,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z450 65),Z4796,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1414,(R Z6359 u88 88),Z1414,Z1414⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7125 u116 116),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3380,(R (R Z7749 u44 44) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z710,(R (R Z5084 u48 48) u112 112),Z710,Z710⟩,⟨Z1712,Z6579,Z1712,Z1712⟩,⟨Z2768,(R Z7401 u88 88),Z2768,Z2768⟩,Z3683⟩,⟨⟨(R u18 Z971 18),Z5417,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u36 Z2036 36),Z6886,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u26 Z2978 26),(R Z7520 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R (R Z4036 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4060 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u18 Z983 18),Z5451,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2084,Z6891,Z2084,Z2084⟩,⟨Z2994,(R (R Z7526 u44 44) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z238 65),Z4510,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1198,Z6072,Z1198,Z1198⟩,⟨Z2224,(R Z7021 u104 104),Z2224,Z2224⟩,⟨Z3199,Z7641,Z3199,Z3199⟩⟩,⟨⟨Z472,(R (R Z4809 u48 48) u112 112),Z472,Z472⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6372 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2529 113),(R Z7132 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3433,(R Z7754 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z717,(R (R Z5123 u48 48) u112 112),Z717,Z717⟩,⟨(R Z1762 u100 100),Z6588,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2779 u38 38),(R Z7407 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1071,(R (R Z5634 u48 48) u112 112),Z1071,Z1071⟩,⟨Z2130,(R Z6941 u44 44),Z2130,Z2130⟩,⟨(R u127 Z3045 127),(R (R Z7550 u88 88) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z285,(R (R Z4694 u48 48) u112 112),Z285,Z285⟩,⟨(R Z1286 u90 90),Z6123,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2295,Z7074,Z2295,Z2295⟩,⟨Z3223,(R Z7672 u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z550 79),Z4895,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1496 u95 95),(R Z6423 u104 104),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7156 u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3495,(R Z7790 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z741 15),Z5191,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),Z6624,(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R u63 Z2826 63),Z7442,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3747⟩⟩,⟨⟨⟨Z88,(R (R Z4238 u48 48) u112 112),Z88,Z88⟩,⟨(R u18 Z1093 18),(R (R Z5824 u48 48) u112 112),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2163,(R Z6968 u116 116),Z2163,Z2163⟩,⟨(R Z3096 u44 44),(R Z7573 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4735 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z6159 u116 116),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2358,Z7095,Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z7700 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4944 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1534,Z6500,Z1534,Z1534⟩,⟨(R u113 Z2633 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3569,(R (R Z7827 u104 104) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5299 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1957 102),(R Z6655 u44 44),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2880,(R Z7473 u104 104),Z2880,Z2880⟩,Z3828⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z4424,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1168,(R (R Z5863 u48 48) u112 112),Z1168,Z1168⟩,⟨Z2179,Z6991,Z2179,Z2179⟩,⟨(R u63 Z3128 63),(R (R Z7613 u44 44) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4767,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1388 u95 95),Z6311,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2397 u112 112),(R Z7113 u44 44),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7724 u44 44) u116 116),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z694,(R (R (R Z5047 u48 48) u76 76) u112 112),Z694,Z694⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6555,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2727 113),(R Z7367 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3639⟩,⟨⟨Z949,(R (R Z5399 u48 48) u112 112),Z949,Z949⟩,⟨Z1990,(R Z6688 u44 44),Z1990,Z1990⟩,⟨(R u113 Z2943 113),(R (R Z7509 u88 88) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4076 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5490 u48 48) u112 112),Z1023,Z1023⟩,⟨Z2107,(R Z6898 u116 116),Z2107,Z2107⟩,⟨Z3005,(R Z7530 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z261,Z4644,Z261,Z261⟩,⟨Z1205,Z6080,Z1205,Z1205⟩,⟨Z2236,(R Z7029 u44 44),Z2236,Z2236⟩,⟨Z3208,Z7646,Z3208,Z3208⟩⟩,⟨⟨Z492,(R (R Z4834 u48 48) u112 112),Z492,Z492⟩,⟨Z1469,(R (R Z6383 u44 44) u88 88),Z1469,Z1469⟩,⟨(R u113 Z2533 113),(R Z7138 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3452,(R Z7762 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z721,Z5137,Z721,Z721⟩,⟨Z1808,Z6596,Z1808,Z1808⟩,⟨(R u102 Z2791 102),Z7412,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4142,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R (R Z5648 u48 48) u112 112),Z1076,Z1076⟩,⟨Z2135,(R Z6946 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R (R Z7557 u44 44) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4710 u48 48) u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u26 Z1291 26),Z6135,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2326,Z7081,Z2326,Z2326⟩,⟨Z3227,(R Z7680 u44 44),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z557 79),Z4901,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1505 26),(R Z6440 u116 116),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2549 49),(R Z7163 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3505,(R (R Z7800 u104 104) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5204 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),(R Z6632 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),(R Z7448 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4266,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1111,(R (R Z5834 u48 48) u112 112),Z1111,Z1111⟩,⟨Z2167,Z6972,Z2167,Z2167⟩,⟨Z3107,Z7578,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z344 79),(R Z4744 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1311 26),Z6167,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z7100 u104 104),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3254 127),(R Z7707 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4949 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1541 96),(R Z6524 u116 116),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2645 u116 116),Z7321,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3578,(R (R Z7831 u104 104) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5308 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1967 102),(R Z6664 u116 116),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2884,Z7488,Z2884,Z2884⟩,Z3854⟩⟩,⟨⟨⟨Z194,(R (R Z4456 u48 48) u112 112),Z194,Z194⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5870 u48 48) u112 112),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2183,Z6999,Z2183,Z2183⟩,⟨(R u127 Z3153 127),(R Z7617 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4780 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1393 u95 95),(R Z6331 u44 44),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7117,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z7729,Z3318,Z3318⟩⟩,⟨⟨Z702,(R Z5054 u76 76),Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6564,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),(R (R Z7389 u44 44) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3658⟩,⟨⟨Z960,(R (R Z5408 u48 48) u112 112),Z960,Z960⟩,⟨Z2016,Z6699,Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R Z7513 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1051,(R (R Z5503 u48 48) u112 112),Z1051,Z1051⟩,⟨Z2112,Z6930,Z2112,Z2112⟩,⟨(R Z3014 u90 90),(R Z7537 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4658 u48 48) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1236 26),(R Z6091 u116 116),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2241,Z7055,Z2241,Z2241⟩,⟨Z3214,Z7651,Z3214,Z3214⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4846,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1479,(R Z6395 u88 88),Z1479,Z1479⟩,⟨(R u113 Z2537 113),(R Z7145 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R (R Z7777 u44 44) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z727 15),Z5175,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1813 u100 100),Z6607,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2795 102),(R Z7429 u44 44),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4176 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z1081 18),(R (R Z5689 u48 48) u112 112),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2143,(R Z6950 u88 88),Z2143,Z2143⟩,⟨(R u127 Z3063 127),(R (R Z7561 u88 88) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z294,(R (R Z4718 u48 48) u112 112),Z294,Z294⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z6143 u104 104),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2342,(R Z7085 u88 88),Z2342,Z2342⟩,⟨(R u63 Z3233 63),Z7687,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4918 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1510,Z6456,Z1510,Z1510⟩,⟨(R u113 Z2573 113),(R Z7167 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3542,(R (R Z7818 u44 44) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z751 79),Z5219,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1900 102),(R Z6640 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2850 127),(R Z7461 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4298 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5847 u48 48) u112 112),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2171,Z6980,Z2171,Z2171⟩,⟨Z3116,Z7586,Z3116,Z3116⟩⟩,⟨⟨Z357,(R Z4750 u76 76),Z357,Z357⟩,⟨Z1366,Z6256,Z1366,Z1366⟩,⟨Z2381,Z7105,Z2381,Z2381⟩,⟨(R u127 Z3260 127),(R (R Z7713 u44 44) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4964 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6539,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2667 36),Z7331,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3593,(R Z7845 u44 44),Z3593,Z3593⟩⟩,⟨⟨(R u26 (R u18 Z882 18) 26),(R (R Z5323 u48 48) u112 112),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6672,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z7494 u88 88) u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4468,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1183,Z6043,Z1183,Z1183⟩,⟨Z2187,(R Z7009 u104 104),Z2187,Z2187⟩,⟨(R u127 Z3164 127),(R Z7626 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4784,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,Z6344,Z1404,Z1404⟩,⟨(R u49 Z2510 49),(R Z7121 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,Z7739,Z3372,Z3372⟩⟩,⟨⟨Z707,(R (R Z5069 u48 48) u112 112),Z707,Z707⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7398 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3666⟩,⟨⟨Z967,(R (R Z5414 u48 48) u112 112),Z967,Z967⟩,⟨(R Z2027 u104 104),(R Z6708 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,(R (R Z7517 u44 44) u88 88),Z2965,Z2965⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4118 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1058,Z5507,Z1058,Z1058⟩,⟨Z2119,Z6936,Z2119,Z2119⟩,⟨(R u63 Z3023 63),(R (R Z7546 u88 88) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4678 u48 48) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1280,Z6100,Z1280,Z1280⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7068 u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3218,(R Z7662 u44 44),Z3218,Z3218⟩⟩,⟨⟨Z512,Z4886,Z512,Z512⟩,⟨Z1490,Z6411,Z1490,Z1490⟩,⟨Z2541,(R Z7152 u104 104),Z2541,Z2541⟩,⟨Z3488,(R Z7782 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5183 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1819 36),Z6615,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2801,Z7435,Z2801,Z2801⟩,Z3742⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4190,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u18 Z1087 18),(R (R Z5703 u48 48) u112 112),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z2153,(R (R Z6956 u88 88) u116 116),Z2153,Z2153⟩,⟨(R Z3092 u44 44),(R (R Z7565 u88 88) u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z320 15),Z4726,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1301 26),(R Z6151 u44 44),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2347,(R Z7091 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R Z7694 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,(R (R (R Z4933 u48 48) u76 76) u112 112),Z618,Z618⟩,⟨Z1520,Z6472,Z1520,Z1520⟩,⟨(R u49 Z2598 49),(R Z7171 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3550,(R (R Z7823 u44 44) u104 104),Z3550,Z3550⟩⟩,⟨⟨Z758,Z5255,Z758,Z758⟩,⟨Z1911,(R Z6648 u104 104),Z1911,Z1911⟩,⟨Z2871,(R (R Z7469 u44 44) u104 104),Z2871,Z2871⟩,Z3817⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4308,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1130,(R (R Z5853 u48 48) u112 112),Z1130,Z1130⟩,⟨Z2175,(R Z6985 u104 104),Z2175,Z2175⟩,⟨(R Z3121 u116 116),Z7596,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z375 u4 4),Z4756,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1375,Z6272,Z1375,Z1375⟩,⟨(R u102 Z2391 102),Z7109,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3266 63),(R Z7717 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,(R (R (R Z5032 u48 48) u76 76) u112 112),Z689,Z689⟩,⟨(R u96 Z1645 96),Z6547,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2705 49),Z7351,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3620,(R Z7849 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z939 u17 17),(R (R Z5348 u48 48) u112 112),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u102 Z1975 102),(R (R Z6680 u44 44) u116 116),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2912,(R Z7501 u88 88),Z2912,Z2912⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4500 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1189,Z6064,Z1189,Z1189⟩,⟨Z2217,(R (R Z7017 u44 44) u104 104),Z2217,Z2217⟩,⟨Z3191,Z7633,Z3191,Z3191⟩⟩,⟨⟨(R u65 Z452 65),Z4797,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1425 96),(R Z6360 u88 88),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2525 113),Z7126,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,(R Z7750 u104 104),Z3394,Z3394⟩⟩,⟨⟨Z711,Z5085,Z711,Z711⟩,⟨(R Z1737 u38 38),Z6580,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2774 u38 38),(R Z7402 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3684⟩,⟨⟨(R u18 Z972 18),(R (R Z5439 u48 48) u112 112),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u36 Z2037 36),(R Z6887 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u26 Z2981 26),(R Z7521 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4070 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z985 18),Z5452,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2095,Z6893,Z2095,Z2095⟩,⟨Z2997,(R Z7527 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z239 65),Z4512,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1201,(R Z6075 u104 104),Z1201,Z1201⟩,⟨Z2225,(R Z7022 u44 44),Z2225,Z2225⟩,⟨Z3200,Z7642,Z3200,Z3200⟩⟩,⟨⟨(R u26 Z475 26),Z4810,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1447,(R (R Z6375 u88 88) u104 104),Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z7134 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3434,(R Z7759 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z718,Z5126,Z718,Z718⟩,⟨Z1765,(R Z6591 u116 116),Z1765,Z1765⟩,⟨(R u102 Z2782 102),(R (R Z7408 u88 88) u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4132,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1072,(R (R Z5639 u48 48) u112 112),Z1072,Z1072⟩,⟨Z2131,(R Z6943 u116 116),Z2131,Z2131⟩,⟨(R u127 Z3049 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4696 u48 48) u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1287,Z6128,Z1287,Z1287⟩,⟨Z2300,(R Z7075 u104 104),Z2300,Z2300⟩,⟨Z3224,(R Z7675 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4898 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1497 u95 95),(R Z6431 u44 44),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2546 49),(R Z7157 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R Z7795 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),Z5192,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6627,Z1871,Z1871⟩,⟨(R u127 Z2834 127),Z7443,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4240 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z1094 18),(R (R Z5828 u48 48) u112 112),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2164,Z6969,Z2164,Z2164⟩,⟨(R Z3097 u44 44),(R Z7575 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4736 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z6160 u116 116),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2367,Z7096,Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R Z7702 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4945 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1535,Z6504,Z1535,Z1535⟩,⟨(R u113 Z2634 113),(R (R Z7315 u44 44) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R Z7828 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z5303 u48 48) u112 112),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1958 102),(R Z6656 u44 44),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2881,(R Z7481 u44 44),Z2881,Z2881⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z4444,(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1171,(R (R Z5864 u48 48) u112 112),Z1171,Z1171⟩,⟨Z2180,(R Z6994 u104 104),Z2180,Z2180⟩,⟨(R u63 Z3140 63),(R Z7614 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,Z4768,Z406,Z406⟩,⟨(R Z1389 u95 95),Z6312,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2401,Z7114,Z2401,Z2401⟩,⟨(R u127 Z3295 127),(R Z7725 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z695,(R (R (R Z5051 u48 48) u76 76) u112 112),Z695,Z695⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R Z6559 u116 116),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u113 Z2731 113),(R (R Z7378 u44 44) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3641⟩,⟨⟨Z950,Z5400,Z950,Z950⟩,⟨Z2001,(R Z6691 u116 116),Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R Z7510 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z5493,Z1025,Z1025⟩,⟨Z2108,Z6899,Z2108,Z2108⟩,⟨Z3008,(R (R Z7532 u88 88) u104 104),Z3008,Z3008⟩⟩,⟨⟨(R Z269 u38 38),Z4648,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1207 u32 32),(R Z6083 u44 44),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2237,Z7032,Z2237,Z2237⟩,⟨Z3210,(R Z7647 u44 44),Z3210,Z3210⟩⟩,⟨⟨Z503,Z4835,Z503,Z503⟩,⟨Z1470,(R (R Z6384 u44 44) u88 88),Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R Z7140 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3454,(R Z7766 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z722,Z5167,Z722,Z722⟩,⟨Z1809,Z6599,Z1809,Z1809⟩,⟨Z2792,Z7415,Z2792,Z2792⟩,Z3704⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4144,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1077 18),(R (R Z5649 u48 48) u112 112),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2136,(R Z6947 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3057 127),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4712 u48 48) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z6136,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2327,(R Z7082 u88 88),Z2327,Z2327⟩,⟨Z3228,(R Z7681 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R Z562 u76 76),Z4902,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1506 26),Z6447,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z7164 u44 44) u116 116),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3517,(R Z7801 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),Z5205,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),(R (R Z6635 u44 44) u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),Z7451,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4268,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1112,(R (R Z5839 u48 48) u112 112),Z1112,Z1112⟩,⟨Z2168,(R Z6975 u104 104),Z2168,Z2168⟩,⟨Z3109,(R Z7581 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,Z6168,Z1341,Z1341⟩,⟨(R (R Z2374 u38 38) u48 48),Z7101,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u127 Z3255 127),Z7710,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4950 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 Z1542 96),Z6527,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u36 Z2664 36),(R Z7325 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3579,(R Z7832 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5309 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1968 102),Z6667,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2885,(R Z7489 u88 88),Z2885,Z2885⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4458,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5871 u48 48) u112 112),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2184,(R Z7002 u104 104),Z2184,Z2184⟩,⟨(R u127 Z3154 127),Z7622,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4781,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,Z6335,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7118,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z7730 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z703,Z5057,Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6567,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z7395 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3661⟩,⟨⟨Z964,Z5409,Z964,Z964⟩,⟨Z2022,(R Z6703 u116 116),Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R Z7514 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4108 u48 48) u76 76) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1052,(R (R Z5504 u48 48) u112 112),Z1052,Z1052⟩,⟨Z2113,(R Z6932 u88 88),Z2113,Z2113⟩,⟨(R Z3015 u90 90),(R (R Z7539 u88 88) u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4660 u48 48) u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1273,(R Z6092 u116 116),Z1273,Z1273⟩,⟨Z2271,Z7057,Z2271,Z2271⟩,⟨Z3215,(R Z7653 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4848,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1480,(R Z6396 u88 88),Z1480,Z1480⟩,⟨(R u113 Z2538 113),(R Z7147 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3462,(R (R Z7779 u104 104) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z728 15),Z5176,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1814 u100 100),Z6608,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2796 102),Z7432,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3721⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4178,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1082 18),(R (R Z5694 u48 48) u112 112),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2144,(R (R Z6952 u88 88) u104 104),Z2144,Z2144⟩,⟨Z3068,(R Z7562 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z300,(R (R Z4720 u48 48) u112 112),Z300,Z300⟩,⟨(R u26 Z1298 26),(R Z6144 u104 104),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2343,(R (R Z7088 u88 88) u104 104),Z2343,Z2343⟩,⟨(R u63 Z3234 63),Z7688,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4919 u76 76),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u26 Z1517 26),Z6459,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2575 113),Z7168,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3545,(R Z7819 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5243 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1901 102),(R (R Z6643 u104 104) u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2852 127),(R Z7463 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4300 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5848 u48 48) u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2172,Z6981,Z2172,Z2172⟩,⟨(R Z3118 u116 116),Z7587,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z367,Z4751,Z367,Z367⟩,⟨Z1369,Z6260,Z1369,Z1369⟩,⟨(R u102 Z2382 102),Z7106,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7714 u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z669,(R (R (R Z4987 u48 48) u76 76) u112 112),Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6540,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2669,(R Z7338 u44 44),Z2669,Z2669⟩,⟨Z3595,(R (R Z7846 u44 44) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),Z5324,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6675 u44 44),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7496 u44 44) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4488,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1185,(R Z6048 u88 88),Z1185,Z1185⟩,⟨Z2188,(R Z7011 u44 44),Z2188,Z2188⟩,⟨(R u127 Z3166 127),(R Z7627 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4791,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1408 26),Z6348,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2514 49),(R Z7123 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,Z7740,Z3375,Z3375⟩⟩,⟨⟨Z708,Z5070,Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6575 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,(R Z7399 u88 88),Z2750,Z2750⟩,Z3670⟩,⟨⟨Z969,Z5415,Z969,Z969⟩,⟨(R Z2028 u104 104),Z6711,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2968,(R Z7518 u88 88),Z2968,Z2968⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4120 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1063,Z5508,Z1063,Z1063⟩,⟨Z2121,Z6937,Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4680 u48 48) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1282 u90 90),Z6112,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7069,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3220,Z7666,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4890 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,Z6412,Z1491,Z1491⟩,⟨(R u49 Z2542 49),(R (R Z7153 u44 44) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,(R Z7787 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5187 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1821 36),(R Z6619 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2806,Z7436,Z2806,Z2806⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4202,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z1088 18),(R (R Z5704 u48 48) u112 112),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2154,(R Z6957 u88 88),Z2154,Z2154⟩,⟨Z3093,(R Z7566 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z328 79),Z4732,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z6152 u44 44),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2348,(R (R Z7092 u88 88) u116 116),Z2348,Z2348⟩,⟨(R u63 Z3242 63),Z7695,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4934 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 Z1528 96),(R Z6476 u44 44),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u49 Z2609 49),Z7172,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3563,(R (R (R Z7824 u44 44) u104 104) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5288 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,(R Z6649 u104 104),Z1923,Z1923⟩,⟨Z2872,(R Z7470 u104 104),Z2872,Z2872⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4310,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1153,(R (R Z5857 u48 48) u112 112),Z1153,Z1153⟩,⟨Z2176,(R Z6987 u44 44),Z2176,Z2176⟩,⟨(R Z3122 u116 116),Z7604,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z377,Z4761,Z377,Z377⟩,⟨Z1376,(R Z6276 u44 44),Z1376,Z1376⟩,⟨(R u102 Z2392 102),Z7110,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3269 63),(R Z7718 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z690,(R (R (R Z5038 u48 48) u76 76) u112 112),Z690,Z690⟩,⟨(R u96 Z1648 96),Z6548,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2706 49),(R Z7355 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3632,Z7851,Z3632,Z3632⟩⟩,⟨⟨(R Z940 u17 17),(R (R Z5359 u48 48) u112 112),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6683 u44 44),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2920 49),(R Z7502 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4502,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,Z6067,Z1192,Z1192⟩,⟨Z2218,(R Z7018 u104 104),Z2218,Z2218⟩,⟨Z3194,(R Z7636 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z455,Z4798,Z455,Z455⟩,⟨(R u96 Z1427 96),(R Z6363 u88 88),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2526 113),Z7127,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R (R Z7751 u104 104) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z714,(R (R Z5098 u48 48) u112 112),Z714,Z714⟩,⟨(R u102 Z1755 102),(R Z6583 u44 44),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2776 u38 38),(R Z7403 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3686⟩,⟨⟨(R u18 Z974 18),Z5440,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2040,Z6888,Z2040,Z2040⟩,⟨(R u26 Z2984 26),(R Z7522 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4072 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),Z5453,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2104,(R Z6894 u104 104),Z2104,Z2104⟩,⟨Z3002,(R (R Z7528 u88 88) u116 116),Z3002,Z3002⟩⟩,⟨⟨Z244,(R (R Z4634 u48 48) u112 112),Z244,Z244⟩,⟨(R Z1203 u32 32),(R Z6076 u104 104),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2229,(R Z7027 u44 44),Z2229,Z2229⟩,⟨Z3201,Z7643,Z3201,Z3201⟩⟩,⟨⟨(R u26 Z478 26),Z4811,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1467,(R (R Z6376 u88 88) u104 104),Z1467,Z1467⟩,⟨(R u113 Z2531 113),Z7136,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,(R (R Z7760 u44 44) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z719,(R (R Z5134 u48 48) u112 112),Z719,Z719⟩,⟨(R u36 Z1770 36),(R Z6592 u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u102 Z2787 102),(R Z7409 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4138,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1074,(R (R Z5643 u48 48) u112 112),Z1074,Z1074⟩,⟨Z2133,Z6944,Z2133,Z2133⟩,⟨(R u127 Z3050 127),(R (R Z7552 u44 44) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z287,Z4698,Z287,Z287⟩,⟨(R u26 Z1289 26),Z6131,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2302,(R Z7077 u44 44),Z2302,Z2302⟩,⟨Z3225,Z7677,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4899 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1499 u95 95),(R Z6432 u44 44),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2547 49),(R Z7158 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,Z7796,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),Z5193,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),Z6628,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2837 127),Z7445,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4242,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1095 18),(R (R Z5832 u48 48) u112 112),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2165,Z6970,Z2165,Z2165⟩,⟨Z3100,Z7576,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z341 79),(R Z4738 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1307 26),Z6163,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R Z2369 u38 38) u48 48),Z7097,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3251 127),Z7703,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4946 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,(R Z6507 u104 104),Z1536,Z1536⟩,⟨(R u113 Z2635 113),(R (R Z7317 u88 88) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3574,(R Z7829 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5304,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u102 Z1959 102),Z6659,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2882,(R Z7482 u44 44),Z2882,Z2882⟩,Z3832⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z4450,(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1174,(R (R Z5865 u48 48) u112 112),Z1174,Z1174⟩,⟨Z2181,(R Z6996 u44 44),Z2181,Z2181⟩,⟨(R u127 Z3151 127),(R (R Z7615 u104 104) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4769,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1390 u95 95),Z6320,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7115 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7726 u44 44),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z696,(R (R (R Z5052 u48 48) u76 76) u112 112),Z696,Z696⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z6560 u116 116),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2732 113),(R (R Z7380 u104 104) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3652⟩,⟨⟨Z951,(R (R Z5404 u48 48) u112 112),Z951,Z951⟩,⟨Z2002,(R Z6692 u116 116),Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R Z7511 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4098 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u17 17),(R (R Z5495 u48 48) u112 112),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2109,Z6900,Z2109,Z2109⟩,⟨Z3012,(R (R Z7534 u44 44) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R Z270 u38 38),Z4652,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1208 u32 32),(R Z6084 u44 44),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2238,(R Z7034 u116 116),Z2238,Z2238⟩,⟨Z3211,(R Z7649 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4836,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1471,(R (R Z6391 u88 88) u116 116),Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R Z7142 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,(R Z7767 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z723,(R (R Z5168 u48 48) u112 112),Z723,Z723⟩,⟨Z1810,Z6600,Z1810,Z1810⟩,⟨(R u102 Z2793 102),(R Z7416 u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4164,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,Z5650,Z1079,Z1079⟩,⟨Z2141,(R Z6948 u88 88),Z2141,Z2141⟩,⟨(R u127 Z3061 127),(R (R Z7559 u44 44) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4714 u48 48) u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 Z1295 26),Z6139,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2328,(R Z7083 u88 88),Z2328,Z2328⟩,⟨Z3229,Z7684,Z3229,Z3229⟩⟩,⟨⟨(R Z586 u4 4),(R Z4905 u76 76),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u26 Z1507 26),Z6448,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7165 u44 44),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3525,(R Z7802 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z748 79),Z5206,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R (R Z6636 u44 44) u104 104),Z1897,Z1897⟩,⟨(R u127 Z2847 127),(R Z7454 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4290,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1122,(R (R Z5843 u48 48) u112 112),Z1122,Z1122⟩,⟨Z2169,(R Z6977 u44 44),Z2169,Z2169⟩,⟨Z3110,(R Z7583 u44 44),Z3110,Z3110⟩⟩,⟨⟨Z353,(R Z4748 u76 76),Z353,Z353⟩,⟨Z1362,Z6244,Z1362,Z1362⟩,⟨(R u102 Z2379 102),(R Z7102 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3257 127),Z7711,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1546,Z6535,Z1546,Z1546⟩,⟨Z2665,(R Z7329 u116 116),Z2665,Z2665⟩,⟨Z3589,(R (R Z7834 u44 44) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u26 (R u18 Z875 18) 26),Z5310,(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨(R u102 Z1969 102),Z6668,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7490 u88 88),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4464,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z6031,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2185,(R Z7004 u44 44),Z2185,Z2185⟩,⟨(R u127 Z3162 127),(R (R Z7624 u44 44) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4782,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1397 26),(R Z6339 u116 116),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7119,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,Z7732,Z3323,Z3323⟩⟩,⟨⟨Z704,Z5058,Z704,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6568,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R Z7396 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3663⟩,⟨⟨Z965,(R (R Z5412 u48 48) u112 112),Z965,Z965⟩,⟨(R Z2024 u104 104),(R Z6704 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7515 u88 88) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4110 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R (R Z5505 u48 48) u112 112),Z1053,Z1053⟩,⟨Z2115,Z6934,Z2115,Z2115⟩,⟨(R Z3016 u90 90),(R (R Z7541 u44 44) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z275,Z4668,Z275,Z275⟩,⟨Z1274,Z6095,Z1274,Z1274⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z7063 u44 44),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3216,(R Z7655 u44 44),Z3216,Z3216⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4879 u48 48) u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1481,(R Z6399 u88 88),Z1481,Z1481⟩,⟨(R u113 Z2539 113),(R Z7149 u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3463,(R Z7780 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z730 15),Z5178,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1815 u100 100),(R Z6611 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2798 102),Z7433,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4184,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u18 Z1083 18),(R (R Z5698 u48 48) u112 112),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2145,(R (R Z6954 u44 44) u88 88),Z2145,Z2145⟩,⟨Z3071,(R Z7563 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),Z4722,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z6147,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2344,(R Z7089 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z7690 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4921 u76 76),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u26 Z1518 26),Z6460,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2593 u82 82) u116 116),Z7169,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3546,(R Z7821 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z755 79),Z5244,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1905 102),(R (R Z6644 u104 104) u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2855,(R Z7465 u116 116),Z2855,Z2855⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4302,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5849 u48 48) u112 112),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2173,Z6982,Z2173,Z2173⟩,⟨(R Z3119 u116 116),(R Z7590 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z368,Z4752,Z368,Z368⟩,⟨Z1370,Z6264,Z1370,Z1370⟩,⟨(R u102 Z2383 102),Z7107,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3264,(R (R Z7715 u104 104) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z671,(R Z4988 u76 76),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6543 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z7340 u116 116),Z2700,Z2700⟩,⟨Z3596,(R (R Z7847 u44 44) u116 116),Z3596,Z3596⟩⟩,⟨⟨Z917,Z5325,Z917,Z917⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6676 u44 44),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7499 u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4492,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1186,Z6059,Z1186,Z1186⟩,⟨Z2189,Z7015,Z2189,Z2189⟩,⟨Z3175,(R Z7631 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4795 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1410 26),(R Z6352 u88 88),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2518 49),Z7124,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3378,(R Z7743 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z709,Z5081,Z709,Z709⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6576 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,(R Z7400 u88 88),Z2753,Z2753⟩,Z3680⟩,⟨⟨Z970,Z5416,Z970,Z970⟩,⟨Z2029,Z6712,Z2029,Z2029⟩,⟨Z2977,(R (R Z7519 u88 88) u116 116),Z2977,Z2977⟩,(R (R Z4034 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4126,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1064,(R (R Z5594 u48 48) u112 112),Z1064,Z1064⟩,⟨Z2122,Z6938,Z2122,Z2122⟩,⟨(R u63 Z3025 63),(R (R Z7548 u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z283 102),Z4688,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1283 u90 90),(R Z6116 u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7070,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3221,(R (R Z7668 u44 44) u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z519 15),Z4891,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1494 u95 95),Z6416,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2543 49),(R Z7154 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,(R (R Z7788 u44 44) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5188 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1824 36),(R Z6620 u116 116),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2814 63),(R Z7437 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4204,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z1089 18),Z5707,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z2155,(R Z6958 u88 88),Z2155,Z2155⟩,⟨(R Z3094 u44 44),Z7567,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4733 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z6155,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2354,(R Z7093 u88 88),Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z7696,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4937 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 Z1529 96),(R Z6483 u116 116),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2610 49),(R Z7308 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,(R (R Z7825 u44 44) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u15 Z760 15),Z5289,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1955 102),(R Z6651 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2875,(R (R Z7471 u104 104) u116 116),Z2875,Z2875⟩,Z3826⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),(R (R Z4354 u48 48) u112 112),(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨Z1155,(R (R Z5858 u48 48) u112 112),Z1155,Z1155⟩,⟨Z2177,(R Z6989 u116 116),Z2177,Z2177⟩,⟨(R Z3123 u116 116),Z7611,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u68 Z380 68),(R (R Z4764 u48 48) u112 112),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1381,Z6292,Z1381,Z1381⟩,⟨Z2393,(R Z7111 u104 104),Z2393,Z2393⟩,⟨(R u127 Z3291 127),Z7722,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z691,(R Z5039 u76 76),Z691,Z691⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z6551 u44 44),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 Z2707 49),(R Z7359 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,(R Z7852 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z941 u17 17),Z5392,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1977,(R Z6684 u44 44),Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R (R Z7505 u88 88) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4506,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1194,Z6068,Z1194,Z1194⟩,⟨Z2219,(R (R Z7019 u104 104) u116 116),Z2219,Z2219⟩,⟨Z3195,(R Z7638 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z459,Z4800,Z459,Z459⟩,⟨Z1429,(R Z6364 u88 88),Z1429,Z1429⟩,⟨(R u113 Z2527 113),Z7128,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,(R Z7752 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z715,Z5099,Z715,Z715⟩,⟨(R u102 Z1756 102),(R Z6584 u44 44),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2777 u38 38),(R (R Z7404 u88 88) u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3690⟩,⟨⟨Z977,Z5441,Z977,Z977⟩,⟨(R u36 Z2049 36),Z6889,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2986,(R (R Z7524 u88 88) u104 104),Z2986,Z2986⟩,(R Z4052 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30934 ok30934)
