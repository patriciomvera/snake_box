import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s36208 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 846753702739410956) (lf 57349)) (node (lf 57727112241161) (lf 981890282822516800) (lf 1098993765584617520) (lf 57727112241161)) (node (lf 12101532530699875680264) (lf 819750794793762862) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 7047258181) (lf 122609640030256) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3244363) (lf 7453313349478921994260) (lf 11476885643)) (node (lf 62126769446959) (lf 6715371526736136437776) (lf 1098979471933636664) (lf 62126769446959)) (node (lf 7583965263) (lf 9298167921729048674362) (lf 7583965263) (lf 7583965263)) (node (lf 16175194347) (lf 1099000918181838922) (lf 16175194347) (lf 16175194347))) (node (node (lf 172037) (lf 3473789) (lf 111055640854564) (lf 172037)) (node (lf 9076653868811560468630) (lf 837761893560287256) (lf 1062963868517335120) (lf 9076653868811560468630)) (node (lf 134705007206611) (lf 8855446081551400173658) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023667) (lf 111055640756232) (lf 2023667) (lf 2023667))) (node (node (lf 1564827) (lf 131952334995480) (lf 6936804525309719674918) (lf 1564827)) (node (lf 1581121) (lf 1135030259721961496) (lf 1581121) (lf 1581121)) (node (lf 6241869901) (lf 936830092729516052) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513900345000124) (lf 936857579513495560) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597579) (lf 3522847) (lf 8117504218126684389388) (lf 1597579)) (node (lf 12349415590) (lf 131952334995532) (lf 7674728338052042227762) (lf 12349415590)) (node (lf 1053955576127045770) (lf 954858784151928878) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986798631) (lf 122607492726834) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301985295) (lf 3342675) (lf 8117450179329202356244) (lf 5301985295)) (node (lf 133603213631667) (lf 7895990169053459496976) (lf 8707854098070271393852) (lf 133603213631667)) (node (lf 123709085573265) (lf 9298113881832055013440) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129454063665) (lf 122610311299164) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159239) (lf 783715955024183312) (lf 1098976173398310948) (lf 12282159239)) (node (lf 105565532897448) (lf 1080959575597105176) (lf 105565532897448) (lf 105565532897448)) (node (lf 5839151175) (lf 108858027065352) (lf 5839151175) (lf 5839151175)) (node (lf 17181868216) (lf 882798990016725000) (lf 17181868216) (lf 17181868216))) (node (node (lf 6509830161) (lf 1080956280485314600) (lf 6936777505910978658346) (lf 6509830161)) (node (lf 680003) (lf 7896026211044618059816) (lf 680003) (lf 680003)) (node (lf 1135030266232520916) (lf 107758515421220) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105583) (lf 129749620686856) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 81370840072212) (lf 13221666949)) (node (lf 129204361715851) (lf 1135023667417153620) (lf 9002947954557074407474) (lf 129204361715851)) (node (lf 59929625501773) (lf 9298167915131978907694) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040960235) (lf 936856487451033668) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398537) (lf 3539297) (lf 8117513229723985657876) (lf 44533509398537)) (node (lf 7852154901) (lf 7896071233846752313360) (lf 936856481612562500) (lf 7852154901)) (node (lf 120410953392339) (lf 963886874261880908) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679251) (lf 882782497342062600) (lf 7852679251) (lf 7852679251))) (node (node (lf 14698111123) (lf 981891930814890000) (lf 936856480001851428) (lf 14698111123)) (node (lf 138001260109979) (lf 105558217064472) (lf 138001260109979) (lf 138001260109979)) (node (lf 794709) (lf 882810539720867852) (lf 794709) (lf 794709)) (node (lf 9298289549712696230074) (lf 882803388063301640) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1368103) (lf 100066497495094) (lf 97863514603568) (lf 1368103)) (node (lf 5839118407) (lf 7896071247040891846696) (lf 5839118407) (lf 5839118407)) (node (lf 106390194929471084095471648) (lf 129757338239012) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067521) (lf 801717702841630732) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1140924423) (lf 3522875) (lf 990873288056373268) (lf 1140924423)) (node (lf 91277957943850287122169870) (lf 1135030264486920288) (lf 7305793459875714990136) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 7600923351756606799930) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408012) (lf 945864779774967878) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5570207763) (lf 3408241) (lf 891803990382395428) (lf 5570207763)) (node (lf 65424633258023) (lf 8855364976076177129488) (lf 990900776652734534) (lf 65424633258023)) (node (lf 51132995625029) (lf 8855392031758801862734) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566579) (lf 891794094777597960) (lf 8389566579) (lf 8389566579))) (node (node (lf 10478164998020239884300) (lf 105557613084696) (lf 1098992666072973348) (lf 10478164998020239884300)) (node (lf 8389140541) (lf 963883575726948376) (lf 8389140541) (lf 8389140541)) (node (lf 138003542139035) (lf 81370236092436) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 882808885621522440) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 127005875364007) (lf 927848738104918074) (lf 1098981670956531760) (lf 127005875364007)) (node (lf 663623) (lf 9298086847040151207976) (lf 663623) (lf 663623)) (node (lf 1876163) (lf 990885382885965866) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 76972793659404) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 7674728317161321299980) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 1080969474624847936) (lf 129749620686896) (lf 31338833158153)) (node (lf 50032947060747) (lf 837765193303277614) (lf 50032947060747) (lf 50032947060747)) (node (lf 7315693605) (lf 129757338239024) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140957195) (lf 3457357) (lf 8707691946493453205524) (lf 1140957195)) (node (lf 62125695639569) (lf 7600815242275805528080) (lf 8117450201319434911804) (lf 62125695639569)) (node (lf 62127843434513) (lf 981890277923455040) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 114356189388880) (lf 16040943823) (lf 16040943823))) (node (node (lf 14228299922) (lf 3383707) (lf 129749620228132) (lf 14228299922)) (node (lf 3825655833) (lf 954855485616750616) (lf 1062970465587101788) (lf 3825655833)) (node (lf 134704470319253) (lf 76972189384712) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 129749620129800) (lf 16577880279) (lf 16577880279))) (node (node (lf 1564815) (lf 783718705078321192) (lf 882796793409601574) (lf 1564815)) (node (lf 96718788228421268288176160) (lf 7084333443002902364200) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 68725987057741) (lf 1004423673115541524) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056891) (lf 1062958370958917640) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1089541) (lf 3260709) (lf 990868890815528972) (lf 1089541)) (node (lf 32438747488267) (lf 954876381639639118) (lf 8117459203021131530290) (lf 32438747488267)) (node (lf 51132727140427) (lf 1135002771931103278) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577781927) (lf 1004410481660166204) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892722831) (lf 3391835) (lf 8117459186528457113620) (lf 13892722831)) (node (lf 1089971177395601554) (lf 9297942718657935556624) (lf 9003074060844199149628) (lf 1089971177395601554)) (node (lf 123159329751184) (lf 9298122889031309770816) (lf 123159329751184) (lf 123159329751184)) (node (lf 111225898279995991730552880) (lf 129749620686943) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 31337759301653) (lf 878304191582781456) (lf 990893079265738788) (lf 31337759301653)) (node (lf 67623924949035) (lf 954863182198259736) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804116066455) (lf 115455096930312) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 97859890708488) (lf 8389615707) (lf 8389615707))) (node (node (lf 15101075617) (lf 864786796906020910) (lf 8117414162626811232298) (lf 15101075617)) (node (lf 1728707) (lf 9297978760649094119464) (lf 1728707) (lf 1728707)) (node (lf 138553297944788) (lf 111057050353700) (lf 138553297944788) (lf 138553297944788)) (node (lf 2056431) (lf 666609713886167052) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 6567788569145960087572) (lf 2617319431)) (node (lf 15906201741) (lf 1080981569252753494) (lf 8707854092572713254962) (lf 15906201741)) (node (lf 51132458639373) (lf 7822284278442500816950) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943819) (lf 1004418178778546244) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849072136) (lf 3309923) (lf 990873288862040084) (lf 82209907429036952849072136)) (node (lf 3825508373) (lf 9298023783451228373008) (lf 8707809066472044118084) (lf 3825508373)) (node (lf 120410819158163) (lf 1135023662652096588) (lf 120410819158163) (lf 120410819158163)) (node (lf 111830139851395719213236274) (lf 990868890009567240) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 981886983751221386) (lf 1080971122617221136) (lf 1098986069003108388) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 981890277923356696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1549291054145634328) (lf 1004413776973873164) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68727732019261) (lf 945853783786012680) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 56627600613383) (lf 963870386754863158) (lf 891813885987192880) (lf 56627600613383)) (node (lf 56630151012359) (lf 9298023796645367906344) (lf 56630151012359) (lf 56630151012359)) (node (lf 1013431976714698912) (lf 860285396503117862) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2105597) (lf 909804095509135372) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2751668233) (lf 3440961) (lf 6789203541226405904404) (lf 2751668233)) (node (lf 131403384971431) (lf 819734300642705424) (lf 882806689014251576) (lf 131403384971431)) (node (lf 131405532717199) (lf 8265006138411358617658) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177963) (lf 1098987168514957382) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013707411) (lf 3539313) (lf 1062940778772611108) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 9298113855443775946768) (lf 8117504252211544850506) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 9298122896727891165262) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 990873288056143880) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 778273) (lf 5100822552) (lf 1098999263142838308) (lf 778273)) (node (lf 16980091067) (lf 963886874261880856) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 1004396185324437524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067049149) (lf 990895278289027080) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8486285992611741450374) (lf 1008913531397734458) (lf 990899676335603760) (lf 8486285992611741450374)) (node (lf 581641) (lf 8855392010868080934952) (lf 581641) (lf 581641)) (node (lf 1892547) (lf 101161445556272) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 9002812825677532119052) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 7453376395475658784780) (lf 1335429)) (node (lf 57728186064937) (lf 113260637044812) (lf 7674674294856513683506) (lf 57728186064937)) (node (lf 99739700883462732043010058) (lf 9297996778346138517550) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443613413) (lf 882810542271004722) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731940491) (lf 3457359) (lf 7674692292762348781588) (lf 9731940491)) (node (lf 1466419) (lf 8264898028930557345808) (lf 891816087292264508) (lf 1466419)) (node (lf 62128917192781) (lf 7822347334334842257472) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040714415) (lf 1098992666073096272) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 102265520676922) (lf 882803388063301668) (lf 1237015)) (node (lf 4362543145) (lf 1080956277062172696) (lf 4362543145) (lf 4362543145)) (node (lf 134704470204565) (lf 6375637000) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 828753594659684360) (lf 16577650871) (lf 16577650871))) (node (node (lf 270361) (lf 92364077334563) (lf 9002947947960004640806) (lf 270361)) (node (lf 869299194305118368) (lf 7895990182247599030312) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6241820749) (lf 1062972117538930708) (lf 6241820749) (lf 6241820749)) (node (lf 1007735) (lf 1098989367538040840) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 81367081975828) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 1008919579315667022) (lf 7748542335944778924082) (lf 10994736881380117200906)) (node (lf 59928551710789) (lf 8043735274921919152174) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161833) (lf 990895278490615868) (lf 7584161833) (lf 7584161833))) (node (node (lf 13892968591) (lf 3244381) (lf 8117477200926966628372) (lf 13892968591)) (node (lf 3825623077) (lf 8855256889685120040976) (lf 891820485338775620) (lf 3825623077)) (node (lf 131956429430928) (lf 8855446067257749012544) (lf 131956429430928) (lf 131956429430928)) (node (lf 1153054011731837136) (lf 134155384815720) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3825410057) (lf 107212048007184) (lf 882808885621522468) (lf 3825410057)) (node (lf 94905178124558541550600218) (lf 1135007169977434136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108007568553853078) (lf 6980100104) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 108856349163528) (lf 16980599019) (lf 16980599019))) (node (node (lf 319523) (lf 954858789453594670) (lf 891806191687614506) (lf 319523)) (node (lf 97926681115943859833552900) (lf 7822257249148155150376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778331) (lf 115455096930340) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 7453151215494289850380) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 6936741465019331723284) (lf 4765048839)) (node (lf 15839084684) (lf 1008926176385433690) (lf 9003074055346641010738) (lf 15839084684)) (node (lf 100344827939109294114897932) (lf 981884780365316150) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 107759119622212) (lf 15772246187) (lf 15772246187))) (node (node (lf 87970662170764) (lf 3260777) (lf 1098959680724336660) (lf 87970662170764)) (node (lf 7852236837) (lf 981863889644388368) (lf 9003002007648207601732) (lf 7852236837)) (node (lf 8929188018558074372242) (lf 1135024762163740748) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 81366276538376) (lf 16443662515) (lf 16443662515))) (node (node (lf 6241296397) (lf 92369915805720) (lf 1098987168514752548) (lf 6241296397)) (node (lf 4362575931) (lf 113254932774936) (lf 4362575931) (lf 4362575931)) (node (lf 51133398212635) (lf 990868890211549196) (lf 51133398212635) (lf 51133398212635)) (node (lf 68726792364093) (lf 1098976173398310920) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88859811120682653817520134) (lf 1080963977066709046) (lf 1098979471933243440) (lf 88859811120682653817520134)) (node (lf 963883583311200390) (lf 981877083783921704) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 843877) (lf 1004423674323501094) (lf 843877) (lf 843877)) (node (lf 2105585) (lf 1098955282677268492) (lf 2105585) (lf 2105585)))) (node (node (node (lf 5033271307) (lf 3547567) (lf 7453286327881157722132) (lf 5033271307)) (node (lf 1071961176664260774) (lf 927820693310210064) (lf 8117477220718175928376) (lf 1071961176664260774)) (node (lf 8781650092566125265038) (lf 1080966172667117626) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517101) (lf 1004418179181199434) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013756563) (lf 3309941) (lf 846770192460890148) (lf 12013756563)) (node (lf 135802102669491) (lf 9298122862643030704144) (lf 990902975675990090) (lf 135802102669491)) (node (lf 7852433477) (lf 8265123246295321624660) (lf 7852433477) (lf 7852433477)) (node (lf 16980549861) (lf 91262015537160) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572614215221262) (lf 116553869975576) (lf 801731996492890150) (lf 86441664369572614215221262)) (node (lf 532543) (lf 1135023662652096536) (lf 532543) (lf 532543)) (node (lf 9224371956382669815962) (lf 1004406080929234964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 891820483057057800) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 26940786663461) (lf 105564055633984) (lf 936857579513495600) (lf 26940786663461)) (node (lf 5436383241) (lf 9298122875837170237480) (lf 5436383241) (lf 5436383241)) (node (lf 1925283) (lf 107764957872176) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 7674674273965792755724) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 7674755338759085572108) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 117660831105100) (lf 846774593460338738) (lf 89464347826477860678565896)) (node (lf 129207314800843) (lf 8043645202929371578414) (lf 129207314800843) (lf 129207314800843)) (node (lf 1892455) (lf 1004413779524010034) (lf 1892455) (lf 1892455))) (node (node (lf 1140973579) (lf 3195219) (lf 7305793440084505690132) (lf 1140973579)) (node (lf 3959840787) (lf 6862972500923845558288) (lf 936852083566051388) (lf 3959840787)) (node (lf 6510223377) (lf 7896161332227578953792) (lf 6510223377) (lf 6510223377)) (node (lf 62129722695761) (lf 122609640210514) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691175943) (lf 131952334995523) (lf 945853783786012708) (lf 3691175943)) (node (lf 106115288719529) (lf 95662612267032) (lf 106115288719529) (lf 106115288719529)) (node (lf 1098995421161226388) (lf 6375735304) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753999134904) (lf 936839987327189000) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 2214797329) (lf 954855490918711336) (lf 9003074048749571244070) (lf 2214797329)) (node (lf 1153027620231119008) (lf 6863008542915004121128) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123709890978005) (lf 6375735332) (lf 123709890978005) (lf 123709890978005)) (node (lf 909407) (lf 1098992666072973320) (lf 909407) (lf 909407)))) (node (node (node (lf 4630683653) (lf 3506473) (lf 882786895388770324) (lf 4630683653)) (node (lf 15772016811) (lf 1135020368882270286) (lf 7748569357542543196210) (lf 15772016811)) (node (lf 59928551710733) (lf 8855401021365870575662) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 1004411581708681284) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175854089) (lf 3408225) (lf 8117504222524730900500) (lf 26939175854089)) (node (lf 4094058517) (lf 8855274904083629555728) (lf 8117477227315245695044) (lf 4094058517)) (node (lf 102158438020456222141603906) (lf 963883575726948428) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541456) (lf 76969035268104) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 483355) (lf 954870333050617872) (lf 103361072824356) (lf 483355)) (node (lf 138001394393259) (lf 981886979388424216) (lf 138001394393259) (lf 138001394393259)) (node (lf 5839167513) (lf 666609717040283660) (lf 5839167513) (lf 5839167513)) (node (lf 16846315707) (lf 6979715080) (lf 16846315707) (lf 16846315707))) (node (node (lf 1400995) (lf 1080959579020197934) (lf 846774590507466800) (lf 1400995)) (node (lf 125357547602052) (lf 8855274917277769089064) (lf 125357547602052) (lf 125357547602052)) (node (lf 1827035) (lf 12818645028) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 9002677717688710758412) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 882786895388868628) (lf 13355901063)) (node (lf 26941189349415) (lf 1135026965952036954) (lf 8117414170323392626744) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 7896161326730020814902) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 1098986074036666436) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114359947894924) (lf 3309933) (lf 801731996492808228) (lf 114359947894924)) (node (lf 11363716799950966112276) (lf 7822347307946563190800) (lf 8117477228414757322822) (lf 11363716799950966112276)) (node (lf 6241820755) (lf 1080987063388209228) (lf 6241820755) (lf 6241820755)) (node (lf 16846315699) (lf 801722100888010760) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478164982626674442252) (lf 107214597963800) (lf 945870276460675108) (lf 10478164982626674442252)) (node (lf 8389107771) (lf 123151745384472) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 1062926485121916940) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 936849882931986440) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100616656707719) (lf 878307492936286266) (lf 936852081955274800) (lf 100616656707719)) (node (lf 5436399685) (lf 7822347321140702724136) (lf 5436399685) (lf 5436399685)) (node (lf 106994141370981130044981282) (lf 882798991828877354) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 882782497342357516) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10403029131) (lf 3293509) (lf 9002812830075578630164) (lf 10403029131)) (node (lf 35737416622121) (lf 1008885487810838544) (lf 9002947957855609290808) (lf 35737416622121)) (node (lf 53331750412365) (lf 8855392020763685584954) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211047) (lf 111057654505546) (lf 7584211047) (lf 7584211047))) (node (node (lf 172051) (lf 3219847) (lf 101158828245028) (lf 172051)) (node (lf 7010591510958326464662) (lf 9298167898639304491024) (lf 945870277937086544) (lf 7010591510958326464662)) (node (lf 51132995510293) (lf 9298239993616737894484) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 101158828146696) (lf 2023543) (lf 2023543))) (node (node (lf 1564833) (lf 117658683621400) (lf 91266444820518) (lf 1564833)) (node (lf 1581247) (lf 1008926169741606936) (lf 1581247) (lf 1581247)) (node (lf 6510321755) (lf 891817739512496148) (lf 6510321755) (lf 6510321755)) (node (lf 139104664395965) (lf 990899676335603720) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 26940786663433) (lf 954868679756480547) (lf 1062960569982206000) (lf 26940786663433)) (node (lf 860241) (lf 8855446054063609479208) (lf 860241) (lf 860241)) (node (lf 8929278100447367282850) (lf 111057050353712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 9002839847275296391180) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 286725) (lf 3522833) (lf 8707709956493916209164) (lf 286725)) (node (lf 31339370061861) (lf 981891934036115520) (lf 120953259130928) (lf 31339370061861)) (node (lf 1663051) (lf 7822239238048180518958) (lf 1663051) (lf 1663051)) (node (lf 7047258149) (lf 120952655151152) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624369291) (lf 3260747) (lf 7674674278363839266836) (lf 13624369291)) (node (lf 62125695688721) (lf 6862945479326081286160) (lf 9003074058645175894072) (lf 62125695688721)) (node (lf 5436465169) (lf 927847081589702720) (lf 5436465169) (lf 5436465169)) (node (lf 16175194343) (lf 945870277333106768) (lf 16175194343) (lf 16175194343))) (node (node (lf 696341) (lf 3506557) (lf 114354578391076) (lf 696341)) (node (lf 1515577) (lf 864783491727163416) (lf 1098992666073170000) (lf 1515577)) (node (lf 121510330785941) (lf 9298167939321234718810) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023655) (lf 114354578292744) (lf 2023655) (lf 2023655))) (node (node (lf 1826971) (lf 131954482479128) (lf 828753597881057318) (lf 1826971)) (node (lf 96716463925156082222497824) (lf 1135039055815114776) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8389369947) (lf 945837291984273428) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513899808129212) (lf 945864778902454280) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335443) (lf 3178789) (lf 936825695286984716) (lf 1335443)) (node (lf 12349415590) (lf 131954482479180) (lf 882803390479368242) (lf 12349415590)) (node (lf 1053962173196812426) (lf 981880382318805038) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911047) (lf 1004413779926663224) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956875) (lf 3211609) (lf 882786897804951572) (lf 9731956875)) (node (lf 133603213598867) (lf 8043564121643404345360) (lf 9003002003250161090620) (lf 133603213598867)) (node (lf 132505178595473) (lf 8043744292016778559552) (lf 132505178595473) (lf 132505178595473)) (node (lf 111225898279995991999184976) (lf 1062970465587003455) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14429642887) (lf 819744752043212816) (lf 846777889042399268) (lf 14429642887)) (node (lf 1531963) (lf 1135002771930857496) (lf 1531963) (lf 1531963)) (node (lf 7986667591) (lf 122608834625544) (lf 7986667591) (lf 7986667591)) (node (lf 2056315) (lf 891806189405683720) (lf 2056315) (lf 2056315))) (node (node (lf 6510092321) (lf 1134999476013858856) (lf 7231925411090868355114) (lf 6510092321)) (node (lf 1614019) (lf 8043600163634562908200) (lf 1614019) (lf 1614019)) (node (lf 123160135155924) (lf 122608700391460) (lf 123160135155924) (lf 123160135155924)) (node (lf 2105567) (lf 134148204068872) (lf 2105567) (lf 2105567)))) (node (node (node (lf 107762072780933) (lf 3326251) (lf 1062930883167944724) (lf 107762072780933)) (node (lf 8633913991695749628042) (lf 981902379597906006) (lf 945853785262669874) (lf 8633913991695749628042)) (node (lf 51132727140365) (lf 9298239972726016966702) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846266603) (lf 936856481008582724) (lf 16846266603) (lf 16846266603))) (node (node (lf 82209907356971112272592904) (lf 3162467) (lf 945837292588253204) (lf 82209907356971112272592904)) (node (lf 4094107685) (lf 8043645186436697161744) (lf 8707800059272789360708) (lf 4094107685)) (node (lf 133605092925651) (lf 981901273039798348) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679219) (lf 891789696731021320) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550627467) (lf 1008895936393117712) (lf 990899676335603748) (lf 12550627467)) (node (lf 138001260044443) (lf 927847081589604376) (lf 138001260044443) (lf 138001260044443)) (node (lf 6510256153) (lf 882782499154460684) (lf 6510256153) (lf 6510256153)) (node (lf 2072701) (lf 891810587452260360) (lf 2072701) (lf 2072701))) (node (node (lf 30239724216359) (lf 107214598144054) (lf 1098976173398310960) (lf 30239724216359)) (node (lf 6912860231) (lf 8043645199630836695080) (lf 6912860231) (lf 6912860231)) (node (lf 141302345474257) (lf 134153237332004) (lf 141302345474257) (lf 141302345474257)) (node (lf 8657969249) (lf 828739301008506892) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 81370840170516) (lf 22541666230281)) (node (lf 91277957943850287122137102) (lf 1135039058432458864) (lf 7453367412465659838520) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 7822284280641524072506) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788191944845590604) (lf 990900776048754758) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5570453523) (lf 3457393) (lf 936839987327189028) (lf 5570453523)) (node (lf 65424633159703) (lf 7896161305839299887120) (lf 8707854103567829532742) (lf 65424633159703)) (node (lf 64327672045651) (lf 9298113889528636407886) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389566565) (lf 909808493555515400) (lf 8389566565) (lf 8389566565))) (node (node (lf 270363) (lf 107215269134360) (lf 1098993765584617508) (lf 270363)) (node (lf 1024061) (lf 1008919572671741976) (lf 1024061) (lf 1024061)) (node (lf 138003407855819) (lf 122605478903828) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 891816085010481160) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 127005875298439) (lf 963877535123947578) (lf 891820483057057840) (lf 127005875298439)) (node (lf 7047094343) (lf 7896161319033439420456) (lf 7047094343) (lf 7047094343)) (node (lf 1876131) (lf 1098971775352168490) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 1062926485121531916) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 8117450174931155845132) (lf 1106053)) (node (lf 57728185999397) (lf 1080971125838446656) (lf 134148204068912) (lf 57728185999397)) (node (lf 58829979639883) (lf 7822257252446690033710) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852564549) (lf 134148203995184) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140957189) (lf 3490125) (lf 9002839851673342902292) (lf 1140957189)) (node (lf 62126769446929) (lf 7822176171160722800656) (lf 882808888037507132) (lf 62126769446929)) (node (lf 6510223437) (lf 1008911876090331200) (lf 6510223437) (lf 6510223437)) (node (lf 16040943791) (lf 122609505992784) (lf 16040943791) (lf 16040943791))) (node (node (lf 116558232961156) (lf 3506559) (lf 134148203610148) (lf 116558232961156)) (node (lf 35737953558569) (lf 963862685005709336) (lf 1098999263142936668) (lf 35737953558569)) (node (lf 134705007206597) (lf 105013292728328) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 134148203511816) (lf 16577880247) (lf 16577880247))) (node (node (lf 1826959) (lf 819747502097350696) (lf 891803992664358950) (lf 1826959)) (node (lf 96718788228421268019740704) (lf 783718699239850024) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6510321741) (lf 105013293416468) (lf 6510321741) (lf 6510321741)) (node (lf 1056887) (lf 1098987168514752520) (lf 1056887) (lf 1056887)))) (node (node (node (lf 872488965) (lf 3309861) (lf 8707854071681992327180) (lf 872488965)) (node (lf 58827831894059) (lf 963883583041880142) (lf 891810589734125618) (lf 58827831894059)) (node (lf 59928820162635) (lf 7822347324439237607470) (lf 59928820162635) (lf 59928820162635)) (node (lf 15503777959) (lf 1004413780195098684) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222795) (lf 3473755) (lf 891794097059708948) (lf 11745222795)) (node (lf 1089973376418857106) (lf 7084369458605781860368) (lf 7453376426261984362564) (lf 1089973376418857106)) (node (lf 131955422773392) (lf 8265123235300205346880) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279994892218925104) (lf 129757338239080) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1677910025) (lf 864780748316999696) (lf 101162049536036) (lf 1677910025)) (node (lf 94902964506261946789871642) (lf 963870381587218456) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1108007568553951430) (lf 120952655151112) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 101158828245000) (lf 8389615675) (lf 8389615675))) (node (node (lf 123158188531856) (lf 878307492130979886) (lf 9002857878166480322602) (lf 123158188531856)) (node (lf 1613893) (lf 7084387486198430908456) (lf 1613893) (lf 1613893)) (node (lf 138553499295956) (lf 122609103093796) (lf 138553499295956) (lf 138553499295956)) (node (lf 2056415) (lf 6567707499954620760076) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764803079) (lf 3244337) (lf 6936723450620822208532) (lf 4764803079)) (node (lf 15906349197) (lf 1080981571400237142) (lf 9003001997752602951730) (lf 15906349197)) (node (lf 59928551661581) (lf 8855301946572114755638) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 990899676537126980) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907429036952849055752) (lf 3342691) (lf 8707854076080038838292) (lf 82209907429036952849055752)) (node (lf 7852204069) (lf 927820693310636048) (lf 9002956971651933814852) (lf 7852204069)) (node (lf 120410953375891) (lf 981902372551442508) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 76972793364488) (lf 16577896691) (lf 16577896691))) (node (node (lf 6241345557) (lf 1134996725959720976) (lf 909835981346619428) (lf 6241345557)) (node (lf 9224227824150619963546) (lf 1008911876090232856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 936825694683004940) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 990889780730806280) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 56628003266567) (lf 963877534855512118) (lf 990893079265738800) (lf 56628003266567)) (node (lf 56630687883271) (lf 927833887450169384) (lf 56630687883271) (lf 56630687883271)) (node (lf 1153045214564941984) (lf 860290894061338662) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 990868890009763852) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 79790579942186610048679940) (lf 3473729) (lf 6936777493816350752788) (lf 79790579942186610048679940)) (node (lf 131403384971407) (lf 837748699420622864) (lf 8707746009480191049784) (lf 131403384971407)) (node (lf 8781650092566125297862) (lf 8855301948771138011194) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484331) (lf 936859779543466058) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161191059) (lf 3539315) (lf 93461709930532) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 8043744265628499492880) (lf 936859780147445834) (lf 93696104730989123407757334)) (node (lf 6241820741) (lf 8855446074954330406990) (lf 6241820741) (lf 6241820741)) (node (lf 16980549875) (lf 81370839941128) (lf 16980549875) (lf 16980549875))) (node (node (lf 221199) (lf 13086851096) (lf 129749620686884) (lf 221199)) (node (lf 16980123837) (lf 981901273039798296) (lf 16980123837) (lf 16980123837)) (node (lf 8191345281055680184474) (lf 81370236190740) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 103361072824328) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8486322021408760414342) (lf 1080966176089964602) (lf 107759119401008) (lf 8486322021408760414342)) (node (lf 7047012361) (lf 9298113868637915480104) (lf 7047012361) (lf 7047012361)) (node (lf 1892515) (lf 122607894986800) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 6936804511016068513804) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 7674737324360576057356) (lf 1597573)) (node (lf 57727649128457) (lf 113262784528460) (lf 8117396152626348228658) (lf 57727649128457)) (node (lf 99740291179273090748661770) (lf 864786791067549742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676933) (lf 882803389875388466) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731940485) (lf 3490127) (lf 8117414150532183326740) (lf 9731940485)) (node (lf 3959873587) (lf 8855193839290336739344) (lf 8707755018878469062716) (lf 3959873587)) (node (lf 53331750395921) (lf 7896134310629814681664) (lf 53331750395921) (lf 53331750395921)) (node (lf 8855513644349823500462) (lf 990907373118521426) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3691192343) (lf 105564055560256) (lf 891810587452260388) (lf 3691192343)) (node (lf 4362543129) (lf 1134999473395925016) (lf 4362543129) (lf 4362543129)) (node (lf 1098999269653364932) (lf 14965571592) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896633) (lf 846767993437601800) (lf 16577896633) (lf 16577896633))) (node (node (lf 270353) (lf 92369916100648) (lf 990883184466690086) (lf 270353)) (node (lf 1153027620231151800) (lf 8264925063722461151272) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389369941) (lf 105014500835364) (lf 8389369941) (lf 8389369941)) (node (lf 1007727) (lf 990906273405468680) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 801722100888141844) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 1080977171206242382) (lf 8117477217419641045042) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 8265096203806836424750) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040680) (lf 122608163815484) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7600842263877932630150) (lf 3277149) (lf 909808495569223700) (lf 7600842263877932630150)) (node (lf 3825623061) (lf 7084387473004291375120) (lf 8707755023276515573828) (lf 3825623061)) (node (lf 1728595) (lf 9298167925027583557696) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 1099008059235991647) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 84626873552489231146975240) (lf 927831143100301328) (lf 891816085010481188) (lf 84626873552489231146975240)) (node (lf 103916399648939) (lf 864793387331960856) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798001593970114710) (lf 14966128648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 111055640854536) (lf 16980599003) (lf 16980599003))) (node (node (lf 352291) (lf 963877534318641198) (lf 936842187961401386) (lf 352291)) (node (lf 125908377182341) (lf 7896044225443127574568) (lf 125908377182341) (lf 125908377182341)) (node (lf 778327) (lf 122609640030244) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 8117234002149041668108) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 801722100888240148) (lf 11208351879)) (node (lf 129754989936780) (lf 1080983768276009050) (lf 7231970454783723536440) (lf 129754989936780)) (node (lf 1695823) (lf 1008906378532192310) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 122608700686404) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114358941237388) (lf 3178861) (lf 9003074038853966594068) (lf 114358941237388)) (node (lf 7852236821) (lf 1008885487811264528) (lf 1062957271447568452) (lf 7852236821)) (node (lf 8929206032956583854226) (lf 1008926169741606988) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880275) (lf 747678904554258440) (lf 16577880275) (lf 16577880275))) (node (node (lf 6241624085) (lf 92363473354776) (lf 990902974870536228) (lf 6241624085)) (node (lf 4362575931) (lf 116553870311448) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608357357961242) (lf 1004423672578670604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 846777889042399240) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 100617059377319) (lf 1135007172595253302) (lf 882808885621522480) (lf 100617059377319)) (node (lf 1035941177349128326) (lf 1008898681950797864) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 876645) (lf 1098983323579875366) (lf 876645) (lf 876645)) (node (lf 2105569) (lf 9002758782482003574796) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2885804043) (lf 3178821) (lf 7674647256766074994708) (lf 2885804043)) (node (lf 1071961176664260750) (lf 954842291477086224) (lf 8707773031077955321912) (lf 1071961176664260750)) (node (lf 8781650092016033906830) (lf 1135009369000869946) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 990902975072010314) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161240211) (lf 3252619) (lf 891806189405683748) (lf 14161240211)) (node (lf 101717107859607) (lf 8265123208911926280208) (lf 8707854105766852788298) (lf 101717107859607)) (node (lf 5704818709) (lf 9298140914424935563348) (lf 5704818709) (lf 5704818709)) (node (lf 16980549845) (lf 93461307228168) (lf 16980549845) (lf 16980549845))) (node (node (lf 1319067) (lf 116559171977240) (lf 846767993437683750) (lf 1319067)) (node (lf 516155) (lf 1008923970718318616) (lf 516155) (lf 516155)) (node (lf 1810525) (lf 882810540257738772) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 909834881834975240) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 31338833174565) (lf 107215269232704) (lf 990900775847247920) (lf 31338833174565)) (node (lf 860229) (lf 8265123222106065813544) (lf 860229) (lf 860229)) (node (lf 1990851) (lf 107758515421232) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 8117396131735627300876) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 8117477196528920117260) (lf 1597575)) (node (lf 12349415590) (lf 119857706909772) (lf 9002857882564526833714) (lf 12349415590)) (node (lf 120410416439435) (lf 8265006131814288850990) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047274567) (lf 936846585403932722) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140973575) (lf 3227987) (lf 7453367392674450538516) (lf 1140973575)) (node (lf 7718002739) (lf 7084333429808762830864) (lf 8707800054874742849596) (lf 7718002739)) (node (lf 7583965201) (lf 8043735284817523802176) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695729) (lf 1098993765584724050) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5838921751) (lf 89619861536784) (lf 990889780730806308) (lf 5838921751)) (node (lf 12953526455) (lf 954858784151683096) (lf 12953526455) (lf 12953526455)) (node (lf 9003002017000365523092) (lf 105015306240008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753999134904) (lf 91266444738568) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 4362346521) (lf 963862690173468712) (lf 846770192460939306) (lf 4362346521)) (node (lf 565315) (lf 7084369471799921393704) (lf 565315) (lf 565315)) (node (lf 139103322218715) (lf 105015977410596) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 1098993765584617480) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 891794094777729044) (lf 4630814725)) (node (lf 12550758539) (lf 963886881576763476) (lf 8117504239017405317170) (lf 12550758539)) (node (lf 51132727140421) (lf 8265123225404600696878) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742763) (lf 909834889686761540) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175837705) (lf 3473761) (lf 936830093333495828) (lf 26939175837705)) (node (lf 7852236851) (lf 864770298393133072) (lf 909834883848290372) (lf 7852236851)) (node (lf 102157552558725185994768402) (lf 981897974504865868) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663525072) (lf 801717702841434120) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 745499) (lf 963859940119330832) (lf 1098981670956531748) (lf 745499)) (node (lf 138001394393243) (lf 1008908577555300376) (lf 138001394393243) (lf 138001394393243)) (node (lf 794711) (lf 105012755988492) (lf 794711) (lf 794711)) (node (lf 16846250203) (lf 129749620228104) (lf 16846250203) (lf 16846250203))) (node (node (lf 1466531) (lf 1135002774548742190) (lf 882803388063301680) (lf 1466531)) (node (lf 1026937276495052932) (lf 9297996775047603634216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1827031) (lf 6980100132) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 747674506507878412) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 891794094777827348) (lf 13356032135)) (node (lf 26941189349391) (lf 1080987066810892384) (lf 846777891995222072) (lf 26941189349391)) (node (lf 114912858300615) (lf 8265096208204882935862) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930637) (lf 1098986069003329604) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1204243) (lf 3342701) (lf 828753594659684388) (lf 1204243)) (node (lf 11363716799950965997588) (lf 7896134284241535614992) (lf 8707773038774536716358) (lf 11363716799950965997588)) (node (lf 5704933445) (lf 1135030259721961548) (lf 5704933445) (lf 5704933445)) (node (lf 16309182643) (lf 828743699054886920) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020239933460) (lf 107214866432024) (lf 990906273405468708) (lf 10478164998020239933460)) (node (lf 8389107771) (lf 131948912148504) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 1062972117002059788) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852565098911132447113276) (lf 990893079265738760) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005875314855) (lf 102265520750650) (lf 990895278289027120) (lf 127005875314855)) (node (lf 581701) (lf 8043708250025619996712) (lf 581701) (lf 581701)) (node (lf 1892581) (lf 1004410480452206634) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 891789696731316236) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11476770955) (lf 3342661) (lf 6936804515414115024916) (lf 11476770955)) (node (lf 26941189333009) (lf 1080943082922508304) (lf 990893080071340088) (lf 26941189333009)) (node (lf 62127843434573) (lf 9298113878533520130106) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 122609103339594) (lf 7584211023) (lf 7584211023))) (node (node (lf 204821) (lf 3375485) (lf 103358119936036) (lf 204821)) (node (lf 9076653869361651925158) (lf 9298239956233342550032) (lf 990906274210873424) (lf 9076653869361651925158)) (node (lf 64327672045589) (lf 8265123247394833252438) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896951) (lf 103358119837704) (lf 7986896951) (lf 7986896951))) (node (node (lf 1826977) (lf 117660831105048) (lf 6936777503711955402790) (lf 1826977)) (node (lf 1564859) (lf 1080983764853276696) (lf 1564859) (lf 1564859)) (node (lf 68725718605909) (lf 891794096455729172) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 107759119400968) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57727649128487) (lf 954868679756505152) (lf 990906273405468720) (lf 57727649128487)) (node (lf 663561) (lf 9298167911833444024360) (lf 663561) (lf 663561)) (node (lf 1876069) (lf 122609103093808) (lf 1876069) (lf 1876069)) (node (lf 3408145) (lf 7231970430594467725324) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 7305793435686459179020) (lf 90119)) (node (lf 26940786647049) (lf 1008911880586788928) (lf 1062970465587003440) (lf 26940786647049)) (node (lf 50033081294923) (lf 8855256906177794457646) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852630117) (lf 122610311200816) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3293515) (lf 8117396136133673811988) (lf 13624500363)) (node (lf 35737416572945) (lf 7084306408210998558736) (lf 7453367414664683094076) (lf 35737416572945)) (node (lf 62128917192783) (lf 954868679756578880) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 990906273606893648) (lf 16175194319) (lf 16175194319))) (node (node (lf 10000416900) (lf 3539325) (lf 120952453464100) (lf 10000416900)) (node (lf 4362543159) (lf 92364077334552) (lf 9003074071839315427408) (lf 4362543159)) (node (lf 134704470319301) (lf 9298240000213807661152) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023639) (lf 120952453365768) (lf 2023639) (lf 2023639))) (node (node (lf 1237135) (lf 138549404860440) (lf 846767996390572070) (lf 1237135)) (node (lf 96718788228421268288241712) (lf 6715398561528040243240) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 53332555767885) (lf 1004418175557320724) (lf 53332555767885) (lf 53332555767885)) (node (lf 9335178535360133824700) (lf 990900775847247880) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3195173) (lf 8707800028486463782924) (lf 1597587)) (node (lf 1507497) (lf 138549404860492) (lf 9002893911361545863218) (lf 1507497)) (node (lf 8634058124478159274122) (lf 1008901980485681198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911015) (lf 882810542942093372) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956871) (lf 3342681) (lf 8707745989688981749780) (lf 9731956871)) (node (lf 837769598262853778) (lf 8264925050528321617936) (lf 1062952873401057340) (lf 837769598262853778)) (node (lf 132506252353681) (lf 8265105220901695832128) (lf 132506252353681) (lf 132506252353681)) (node (lf 111225344864161882050265136) (lf 1098999263142862940) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14429905047) (lf 878301992559493136) (lf 891813885987192868) (lf 14429905047)) (node (lf 33539064487979) (lf 864791188308672536) (lf 33539064487979) (lf 33539064487979)) (node (lf 5839052823) (lf 111057050353672) (lf 5839052823) (lf 5839052823)) (node (lf 8389615731) (lf 93465468026888) (lf 8389615731) (lf 8389615731))) (node (node (lf 12953329809) (lf 819750800632234030) (lf 7674647268860702900266) (lf 12953329809)) (node (lf 1630403) (lf 8264961092519480180776) (lf 1630403) (lf 1630403)) (node (lf 1135030266232520916) (lf 108864469516324) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105535) (lf 1099008059235991560) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1105927) (lf 3359023) (lf 1098959680723779604) (lf 1105927)) (node (lf 12684976269) (lf 1008923975214694486) (lf 9002956961756329164850) (lf 12684976269)) (node (lf 59928820162573) (lf 837769591349788726) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 1004417079266902084) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907429028706310520840) (lf 3228003) (lf 8707809040083765051412) (lf 82209907429028706310520840)) (node (lf 4094107669) (lf 8265006115321614434320) (lf 9002947964452679057476) (lf 4094107669)) (node (lf 118211795902611) (lf 1008922871206674508) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896979) (lf 909804095508938760) (lf 7986896979) (lf 7986896979))) (node (node (lf 14698111115) (lf 1008913528579162128) (lf 107759119400996) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 954868679756480536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 696345) (lf 1004410478438940684) (lf 696345) (lf 696345)) (node (lf 68727732084845) (lf 909824986230177800) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30239321546759) (lf 927841589735833654) (lf 846777889042399280) (lf 30239321546759)) (node (lf 5839052807) (lf 8265006128515753967656) (lf 5839052807) (lf 5839052807)) (node (lf 123709890896033) (lf 134148203995172) (lf 123709890896033) (lf 123709890896033)) (node (lf 8657969217) (lf 846753699786424332) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1677860873) (lf 3375425) (lf 1062930883168043028) (lf 1677860873)) (node (lf 91277957943849737030778894) (lf 756683904919994384) (lf 7674728341350577111096) (lf 91277957943849737030778894)) (node (lf 131405666967695) (lf 7896071256936496496698) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788193594314358860) (lf 1004423676470984774) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10134659219) (lf 3482023) (lf 990883183660941348) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 8265096187314162008080) (lf 1062958370959196230) (lf 93694038668630720082395158)) (node (lf 51132995624981) (lf 8043744299713359953998) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566549) (lf 936830091722391560) (lf 8389566549) (lf 8389566549))) (node (node (lf 270359) (lf 5100560408) (lf 120953259130916) (lf 270359)) (node (lf 12953559227) (lf 1080977167783411736) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 860278798225293332) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 909830483788398600) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6715398561535624495238) (lf 981891933633462330) (lf 909834881834975280) (lf 6715398561535624495238)) (node (lf 5436399625) (lf 8043735271623384268840) (lf 5436399625) (lf 5436399625)) (node (lf 1925351) (lf 97862910623792) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 7674647252368028483596) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 882782499758440460) (lf 1138821)) (node (lf 57727112224777) (lf 1135012670153392192) (lf 1099008059235991600) (lf 57727112224777)) (node (lf 50033081278475) (lf 8264979110216524578862) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852564517) (lf 134155384815664) (lf 7852564517) (lf 7852564517))) (node (node (lf 5167521805) (lf 3359055) (lf 7231970434992514236436) (lf 5167521805)) (node (lf 11215908654132681310224) (lf 7895963147455695224848) (lf 8707746011679214305340) (lf 11215908654132681310224)) (node (lf 7583965261) (lf 1080969471202000960) (lf 7583965261) (lf 7583965261)) (node (lf 16040911055) (lf 1062963868517261392) (lf 16040911055) (lf 16040911055))) (node (node (lf 116558232961156) (lf 89619861889040) (lf 828760191729549348) (lf 116558232961156)) (node (lf 35737953558553) (lf 981877083783626776) (lf 1099008059235991656) (lf 35737953558553)) (node (lf 121510330671253) (lf 81370235961352) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 91262686642184) (lf 16577781975) (lf 16577781975))) (node (node (lf 8191210140627507527822) (lf 837761900606865448) (lf 8117504232420335550502) (lf 8191210140627507527822)) (node (lf 106115557171361) (lf 7600842277067709333544) (lf 106115557171361) (lf 106115557171361)) (node (lf 8389402717) (lf 81370840555540) (lf 8389402717) (lf 8389402717)) (node (lf 1056879) (lf 111057654333448) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1062926485121990668) (lf 1409359877)) (node (lf 10994520702000933650442) (lf 981897979403911246) (lf 9002902918560800620594) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 8855364992568851546158) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108016365720617126) (lf 936852082962071612) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13892706443) (lf 3490139) (lf 9002902902068126203924) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 819734302119346192) (lf 7674737355146901635140) (lf 8929061901273685835922)) (node (lf 1080987069898670224) (lf 8855419045659984740416) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192107217) (lf 134153237332072) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677893641) (lf 878307490117713936) (lf 1062950674377408548) (lf 1677893641)) (node (lf 94905178124558541550665770) (lf 1008906378532012056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 999917328870719638) (lf 122610311200776) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 103358119936008) (lf 8255135803) (lf 8255135803))) (node (node (lf 1335331) (lf 95668450983982) (lf 7305793452179133595690) (lf 1335331)) (node (lf 5704884293) (lf 837761894768394280) (lf 5704884293) (lf 5704884293)) (node (lf 1826911) (lf 114355585286180) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 6789068428839538032652) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617368583) (lf 3162419) (lf 747678908983590932) (lf 2617368583)) (node (lf 12617859212) (lf 1135024766928781398) (lf 1062947375842918450) (lf 12617859212)) (node (lf 59929625468941) (lf 954863182198439990) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250187) (lf 1004423676336767044) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697059469) (lf 3178857) (lf 9003001981259928535060) (lf 114908697059469)) (node (lf 7852204053) (lf 954842291477512208) (lf 990899677141106756) (lf 7852204053)) (node (lf 8929206034056162730178) (lf 1008923970718318668) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846332147) (lf 1062926485121237000) (lf 16846332147) (lf 16846332147))) (node (node (lf 6241394709) (lf 1135014318145765392) (lf 108858631045156) (lf 6241394709)) (node (lf 9224227823600260169882) (lf 1080969471201902616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398278219) (lf 1004417075508805644) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 97863514603528) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88858040197222780681601030) (lf 981884785264377910) (lf 101162049536048) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 954855485617045544) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445746397716005126304) (lf 1004410480183771174) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050849) (lf 76972793561100) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1138699) (lf 3506497) (lf 7231925398996240449556) (lf 1138699)) (node (lf 131403384938639) (lf 864770297587499024) (lf 9002893914660080746552) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 9298023806540972556346) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091621) (lf 1004417079669555274) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013723795) (lf 3178869) (lf 801734195516096548) (lf 12013723795)) (node (lf 101717107957927) (lf 8265105194513416765456) (lf 8707800062571324244042) (lf 101717107957927)) (node (lf 7852499029) (lf 8265105231896812109908) (lf 7852499029) (lf 7852499029)) (node (lf 16443662549) (lf 1062930883167813640) (lf 16443662549) (lf 16443662549))) (node (node (lf 188431) (lf 113260637044760) (lf 134148204068900) (lf 188431)) (node (lf 138551351550138) (lf 1008922871206674456) (lf 138551351550138) (lf 138551351550138)) (node (lf 9224371956933029675162) (lf 122605479002132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 1062952873400696840) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8486322024707295297670) (lf 1135009371618508858) (lf 1062957271447273520) (lf 8486322024707295297670)) (node (lf 663621) (lf 8043744278822639026216) (lf 663621) (lf 663621)) (node (lf 1990891) (lf 103360468844592) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 7231952416195958210572) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 8117459182130410602508) (lf 1138823)) (node (lf 57728185999369) (lf 116553870311459) (lf 9002839868166017318962) (lf 57728185999369)) (node (lf 99740291233316286277107722) (lf 7822284274044454305838) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443547845) (lf 1004410480989077554) (lf 16443547845) (lf 16443547845))) (node (node (lf 79174300680324) (lf 3539279) (lf 846758100785922068) (lf 79174300680324)) (node (lf 3691405331) (lf 9297915697060171284496) (lf 8117477222917199183932) (lf 3691405331)) (node (lf 62127843418129) (lf 8265069192104676802624) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 1004423677276291154) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 113260637044803) (lf 909824986230177828) (lf 5838675991)) (node (lf 3825541145) (lf 837765192095219736) (lf 3825541145) (lf 3825541145)) (node (lf 990909030104334484) (lf 122606686879752) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248985273) (lf 882796790993436680) (lf 17248985273) (lf 17248985273))) (node (node (lf 532513) (lf 92364077555752) (lf 1062940778773151782) (lf 532513)) (node (lf 9445602264933595545760) (lf 8855220874082240544808) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8389369933) (lf 93464864047140) (lf 8389369933) (lf 8389369933)) (node (lf 1007711) (lf 114356189265928) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 828743699055018004) (lf 4630618117)) (node (lf 12550791339) (lf 1080977173353726030) (lf 909824988243640370) (lf 12550791339)) (node (lf 59929625469003) (lf 8855392014166615818286) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 1098981670956818492) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3318163) (lf 8707773011286746021908) (lf 1187857)) (node (lf 7852204083) (lf 837748700628860944) (lf 9002902928456405270596) (lf 7852204083)) (node (lf 63228026216531) (lf 9298239982621621616704) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507124990160) (lf 666609712007053320) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1269787) (lf 927848735286345744) (lf 936852081955274788) (lf 1269787)) (node (lf 103916399648923) (lf 102259682131992) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510272597) (lf 129749620613128) (lf 6510272597) (lf 6510272597)) (node (lf 16980598971) (lf 114354578391048) (lf 16980598971) (lf 16980598971))) (node (node (lf 417827) (lf 981880387217866798) (lf 9003074050948594499626) (lf 417827)) (node (lf 125358554259650) (lf 8043618178033072422952) (lf 125358554259650) (lf 125358554259650)) (node (lf 778319) (lf 120952655151140) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 666609717644263436) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 828743699055116308) (lf 13355835527)) (node (lf 15839232140) (lf 1080983770423492698) (lf 7453331383668640809016) (lf 15839232140)) (node (lf 61028197556295) (lf 1080963973643862070) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 1062957277017636932) (lf 1941613) (lf 1941613))) (node (node (lf 936836693155233932) (lf 3244397) (lf 765703198936973348) (lf 936836693155233932)) (node (lf 7852040213) (lf 1080943082922934288) (lf 1098986069003403332) (lf 7852040213)) (node (lf 8929206034056095482002) (lf 1080983764853276748) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 765693303332175880) (lf 16577880243) (lf 16577880243))) (node (node (lf 6241624077) (lf 95668450738200) (lf 111057654333476) (lf 6241624077)) (node (lf 68723839311931) (lf 117653516156952) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825608357357895706) (lf 76972794044428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 882806686598234120) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 96218610196615) (lf 1135014320695902262) (lf 891816085010481200) (lf 96218610196615)) (node (lf 1035945575395639430) (lf 1080956277062467624) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 876647) (lf 93464864096298) (lf 876647) (lf 876647)) (node (lf 2105537) (lf 828739301008605196) (lf 2105537) (lf 2105537)))) (node (node (node (lf 5033517067) (lf 3227973) (lf 801722104512135188) (lf 5033517067)) (node (lf 1071961176664227982) (lf 963849490866044944) (lf 8117504242315940200504) (lf 1071961176664227982)) (node (lf 1712209) (lf 7896134307331279798330) (lf 1712209) (lf 1712209)) (node (lf 1135039063399416036) (lf 1004423676739420234) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161436819) (lf 3449251) (lf 909820588183601188) (lf 14161436819)) (node (lf 135802102669479) (lf 8855419019271705673744) (lf 1062960569982451786) (lf 135802102669479)) (node (lf 7852433429) (lf 8855446078252865290324) (lf 7852433429) (lf 7852433429)) (node (lf 16443547861) (lf 3221520392) (lf 16443547861) (lf 16443547861))) (node (node (lf 1319063) (lf 116553870237720) (lf 882796790993518630) (lf 1319063)) (node (lf 516151) (lf 1080981565829988376) (lf 516151) (lf 516151)) (node (lf 53332555817037) (lf 882786897200971796) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104664527069) (lf 936856480001851400) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 22542605918217) (lf 927847087293972544) (lf 108858631045168) (lf 22542605918217)) (node (lf 565257) (lf 8855419032465845207080) (lf 565257) (lf 565257)) (node (lf 1990819) (lf 122608700391472) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 828739304229896204) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 909804097522712588) (lf 1204363)) (node (lf 12349415590) (lf 123156241842252) (lf 7305793456577180106802) (lf 12349415590)) (node (lf 1053962173398212802) (lf 8855301942174068244526) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7047274535) (lf 990889780932476978) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154255887) (lf 3277139) (lf 7674728321559367811092) (lf 3154255887)) (node (lf 92487031319406406267060242) (lf 783705505100316688) (lf 9002947960054632546364) (lf 92487031319406406267060242)) (node (lf 62128917192721) (lf 8265096213702441074752) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722499121) (lf 120959097700444) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159251) (lf 107212047581200) (lf 97863514603556) (lf 12282159251)) (node (lf 12416639145) (lf 963865983540641816) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653250196) (lf 107758515421192) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16510779576) (lf 1062940778772611080) (lf 16510779576) (lf 16510779576))) (node (node (lf 6509830169) (lf 981877088682983464) (lf 936842186350526506) (lf 6509830169)) (node (lf 581699) (lf 819747496258879528) (lf 581699) (lf 581699)) (node (lf 139103053766869) (lf 103360468844580) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105595) (lf 120953259130888) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 936830091722522644) (lf 10000375941)) (node (lf 15772115115) (lf 1008922875703066708) (lf 936846586007912498) (lf 15772115115)) (node (lf 59928820162629) (lf 8855419035764380090414) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 909834883244310596) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361882121) (lf 3490145) (lf 8707800032884510294036) (lf 44531361882121)) (node (lf 3422855189) (lf 7600923328666862616592) (lf 8707773037675025088580) (lf 3422855189)) (node (lf 102158438002440724053245970) (lf 1008919572671742028) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 828739301008310280) (lf 1990771) (lf 1990771))) (node (node (lf 6107389979) (lf 963877532305375248) (lf 891820483057057828) (lf 6107389979)) (node (lf 102816351084699) (lf 1080966172666970136) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510272537) (lf 76972189581324) (lf 6510272537) (lf 6510272537)) (node (lf 16846250171) (lf 134148203610120) (lf 16846250171) (lf 16846250171))) (node (node (lf 2751766533) (lf 878304194132918326) (lf 936846584397054000) (lf 2751766533)) (node (lf 1026937276495052932) (lf 864783492532666408) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1827023) (lf 14966128676) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 765688905285795852) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 891803995751956615) (lf 3473723) (lf 909808493555744788) (lf 891803995751956615)) (node (lf 26941189316623) (lf 1080987068958376032) (lf 8707709980683172020280) (lf 26941189316623)) (node (lf 131405666967755) (lf 8855392018564662329398) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314408036) (lf 1099000917779185732) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1543675923) (lf 3285391) (lf 846767993437601828) (lf 1543675923)) (node (lf 1499191) (lf 8043708236831480463376) (lf 8117504250012521594950) (lf 1499191)) (node (lf 7852433491) (lf 1135039055815114828) (lf 7852433491) (lf 7852433491)) (node (lf 9224480056519836713138) (lf 846758097832804360) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020239933452) (lf 105557411520536) (lf 114356189265956) (lf 10478164998020239933452)) (node (lf 532541) (lf 138546787221528) (lf 532541) (lf 532541)) (node (lf 138003542139083) (lf 1098955282677751820) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 101162049536008) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 127004935774343) (lf 107214866579514) (lf 103361072824368) (lf 127004935774343)) (node (lf 7047012421) (lf 8265069178910537269288) (lf 7047012421) (lf 7047012421)) (node (lf 1925349) (lf 1004413778987139114) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 909804095509233676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624254603) (lf 3424585) (lf 7231952420594004721684) (lf 13624254603)) (node (lf 62125695688745) (lf 1134986279256260624) (lf 8707854095871248138296) (lf 62125695688745)) (node (lf 44535523155985) (lf 8265105217603160948794) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 1062972121162809418) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704458261) (lf 3391869) (lf 107756703318052) (lf 5704458261)) (node (lf 9076653869361651925142) (lf 783718697226534936) (lf 8707854109065387671632) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 8855446079352376918102) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 107756703219720) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269911) (lf 119859854393368) (lf 7231925408891845099558) (lf 1269911)) (node (lf 1564855) (lf 1135026961187029016) (lf 1564855) (lf 1564855)) (node (lf 6241869909) (lf 909808494965243924) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131228) (lf 1062957271447273480) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31338833174537) (lf 954870336271843392) (lf 114356189265968) (lf 31338833174537)) (node (lf 7047094281) (lf 9298239969427482083368) (lf 7047094281) (lf 7047094281)) (node (lf 7315726437) (lf 114355585286192) (lf 7315726437) (lf 7315726437)) (node (lf 3440913) (lf 7453331359479384997900) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155659) (lf 3424537) (lf 7453367388276404027404) (lf 155659)) (node (lf 57727649128485) (lf 1008913531800387648) (lf 1098999263142838320) (lf 57727649128485)) (node (lf 58829979623499) (lf 7084387489496965791790) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693637) (lf 6980100144) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3342667) (lf 828743702276407316) (lf 1155085)) (node (lf 62126769446953) (lf 756683907336044560) (lf 7674728343549600366652) (lf 62126769446953)) (node (lf 53331750412305) (lf 963875879145537600) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 1004423677142073424) (lf 16175194287) (lf 16175194287))) (node (node (lf 116558232961156) (lf 3359103) (lf 6979715108) (lf 116558232961156)) (node (lf 3825655849) (lf 927833887449874456) (lf 1098993765584797778) (lf 3825655849)) (node (lf 117112149942421) (lf 107764958093380) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023607) (lf 6979616776) (lf 2023607) (lf 2023607))) (node (node (lf 1564823) (lf 138551552344088) (lf 7305793449980110340134) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 6862972514117985091624) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510321749) (lf 990873288258060308) (lf 6510321749) (lf 6510321749)) (node (lf 9445872510601273245884) (lf 108858631045128) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 8117513225325939146764) (lf 7158066364012550996100)) (node (lf 1400875) (lf 138551552344140) (lf 7748524321546269409330) (lf 1400875)) (node (lf 44535388921925) (lf 1080959575597350958) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 882808887433527356) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745239183) (lf 3359067) (lf 9002893894868871446548) (lf 11745239183)) (node (lf 1089973376620322978) (lf 8855220860888101011472) (lf 1098981670956892220) (lf 1089973376620322978)) (node (lf 131956429430990) (lf 8855401031261475225664) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225898279995991998988336) (lf 1099000919389798492) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 963870385950048390) (lf 837759150552727568) (lf 936849882931986468) (lf 963870385950048390)) (node (lf 32439015923739) (lf 100060658843672) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116164807) (lf 122609103093768) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 1098971775351734280) (lf 8389615723) (lf 8389615723))) (node (node (lf 15100813457) (lf 837765199141748782) (lf 7231970447087142141994) (lf 15100813457)) (node (lf 1663171) (lf 8855256902879259574312) (lf 1663171) (lf 1663171)) (node (lf 138553499295962) (lf 111063492804644) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056439) (lf 666609713080860684) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1543577607) (lf 3457327) (lf 747678905225494548) (lf 1543577607)) (node (lf 15906349227) (lf 1008923977362178134) (lf 990889781536456754) (lf 15906349227)) (node (lf 59929625468997) (lf 864791189114060854) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 945863680263340100) (lf 15906726059) (lf 15906726059))) (node (node (lf 82209907429036952849072140) (lf 3260771) (lf 9002956945263654748180) (lf 82209907429036952849072140)) (node (lf 7852236857) (lf 8855301925681393827856) (lf 8117513256112264724548) (lf 7852236857)) (node (lf 133605361361107) (lf 1080980466318344268) (lf 133605361361107) (lf 133605361361107)) (node (lf 7718199347) (lf 936825693675814920) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698373275) (lf 1080953530431176720) (lf 1062957271447273508) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 963875879145439256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794649) (lf 891789698409218060) (lf 794649) (lf 794649)) (node (lf 68727732019293) (lf 936846584397053960) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 56628540153895) (lf 927848737836482614) (lf 882806686598234160) (lf 56628540153895)) (node (lf 47834057990151) (lf 8855301938875533361192) (lf 47834057990151) (lf 47834057990151)) (node (lf 1153045214564942032) (lf 122606686961702) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8657838145) (lf 882782497342259212) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2751602697) (lf 3408193) (lf 1098959680723877908) (lf 2751602697)) (node (lf 96218744414351) (lf 783705503086870544) (lf 8117450199120411656248) (lf 96218744414351)) (node (lf 131405532717255) (lf 8043645209526441345082) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091627) (lf 108864469794886) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403094675) (lf 3506545) (lf 91266444738596) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 8855391997673941401616) (lf 1098987168515031110) (lf 93696104730989123407855654)) (node (lf 64327135158341) (lf 8265105228598277226574) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852564565) (lf 945837291111350280) (lf 7852564565) (lf 7852564565))) (node (node (lf 270351) (lf 10939367448) (lf 1062970465587003428) (lf 270351)) (node (lf 139101174472891) (lf 1135020364117164056) (lf 139101174472891) (lf 139101174472891)) (node (lf 138003407790235) (lf 765693306889125908) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180221) (lf 936852081955274760) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8486322024707362447522) (lf 1008908582051905594) (lf 936856480001851440) (lf 8486322024707362447522)) (node (lf 860231) (lf 8265096200508301541416) (lf 860231) (lf 860231)) (node (lf 1990887) (lf 122607492284464) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 801717706465624076) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 8707745985290935238668) (lf 1204357)) (node (lf 31339370061833) (lf 1135014321366990912) (lf 6936804531906789441586) (lf 31339370061833)) (node (lf 99740291233317385855918146) (lf 8855274920576303972398) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 6778560549) (lf 846774592856358962) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797105876965343236) (lf 3408207) (lf 7453331363877431509012) (lf 9887797105876965343236)) (node (lf 11216124826914795094032) (lf 8043537100045640073232) (lf 9002893916859104002108) (lf 11216124826914795094032)) (node (lf 5436448785) (lf 1135012667535753280) (lf 5436448785) (lf 5436448785)) (node (lf 16040911023) (lf 1062972121565462608) (lf 16040911023) (lf 16040911023))) (node (node (lf 14228299908) (lf 95668450910254) (lf 846774590507466788) (lf 14228299908)) (node (lf 31339772715033) (lf 1008898681950502936) (lf 31339772715033) (lf 31339772715033)) (node (lf 134705007206549) (lf 12818087944) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 801731996492808200) (lf 16577781943) (lf 16577781943))) (node (node (lf 1318945) (lf 864783498371137576) (lf 936839988938145830) (lf 1318945)) (node (lf 141300197728441) (lf 7822203205952626606120) (lf 141300197728441) (lf 141300197728441)) (node (lf 68725718556749) (lf 122605479460884) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056863) (lf 1062960569982205960) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 1098955282677825548) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 1008919577168183374) (lf 7674755359649806499890) (lf 10994736874783047434250)) (node (lf 51132458688581) (lf 7896161322331974303790) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584161895) (lf 1004418178241675324) (lf 7584161895) (lf 7584161895))) (node (node (lf 11745222791) (lf 3539291) (lf 7748542319452104507412) (lf 11745222791)) (node (lf 4094107699) (lf 7822239221555506102288) (lf 8117459212916736180292) (lf 4094107699)) (node (lf 1080987069898670224) (lf 9298140903429819285568) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419347153) (lf 134148204068959) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825410069) (lf 89619861962768) (lf 1098979471933243428) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 1080963973643681816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108007568553951382) (lf 12818645000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 107756703318024) (lf 16980599027) (lf 16980599027))) (node (node (lf 303139) (lf 927837191689322542) (lf 882798992432857130) (lf 303139)) (node (lf 5167947781) (lf 7600896320263237877800) (lf 5167947781) (lf 5167947781)) (node (lf 794719) (lf 115461539381284) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 7231790286609372577804) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 765693303735009300) (lf 2617434119)) (node (lf 15839232170) (lf 1008926174237950042) (lf 1098976173398753330) (lf 15839232170)) (node (lf 100344827939109294114947140) (lf 963870381587398710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 107764958167108) (lf 16846250155) (lf 16846250155))) (node (node (lf 114909770817677) (lf 3211625) (lf 1062930883168501780) (lf 114909770817677)) (node (lf 4093943829) (lf 963849490866470928) (lf 8707854102468317904964) (lf 4093943829)) (node (lf 8043744303020015894674) (lf 1080981565829988428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662547) (lf 1098955282677071880) (lf 16443662547) (lf 16443662547))) (node (node (lf 4093812749) (lf 92361661374488) (lf 1062958370958917668) (lf 4093812749)) (node (lf 1548349) (lf 1135012667535654936) (lf 1548349) (lf 1548349)) (node (lf 67626206978123) (lf 945832893937762316) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329235005) (lf 1062947375842476040) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88859811084653856798556166) (lf 1008906383028650038) (lf 1062950674377408560) (lf 88859811084653856798556166)) (node (lf 1035945575865442498) (lf 963862685006004264) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1153045214564843680) (lf 1004413778718703654) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249050817) (lf 1062926485121433612) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2885787659) (lf 3522881) (lf 7305712375291212873748) (lf 2885787659)) (node (lf 855780147877691534) (lf 79169937670160) (lf 891813888269008952) (lf 855780147877691534)) (node (lf 8781650092566125297806) (lf 1008908577555447866) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177957) (lf 945866978798223434) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 3277173) (lf 828755793682972708) (lf 14161207443)) (node (lf 101717107957911) (lf 8855401004873196158992) (lf 8707809069770579001418) (lf 101717107957911)) (node (lf 6241820693) (lf 8855401042256591503444) (lf 6241820693) (lf 6241820693)) (node (lf 139104664576213) (lf 1098959680723648520) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 778255) (lf 113262784528408) (lf 1099008059235991588) (lf 778255)) (node (lf 1564735) (lf 1080980466318344216) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 801722103908155412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719037) (lf 1098981670956531720) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1384489) (lf 1135014320964337722) (lf 1098986069003108400) (lf 1384489)) (node (lf 7047094341) (lf 8265105207707556298792) (lf 7047094341) (lf 7047094341)) (node (lf 1925315) (lf 122608163455024) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 7453313345080875483148) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 891789699013197836) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 116559171977292) (lf 8117414167024857743410) (lf 89464347826477860678582280)) (node (lf 99740291233317385788735498) (lf 7896071250339426730030) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 134156258156740) (lf 891817741525762098) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 1171471) (lf 3162451) (lf 9002857866071852417044) (lf 1171471)) (node (lf 7717969971) (lf 6715398548333900709904) (lf 8707773033276978577468) (lf 7717969971)) (node (lf 7584096337) (lf 8855365002464456196160) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 115455701016658) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175955) (lf 123156241842243) (lf 936846584397053988) (lf 3691175955)) (node (lf 35737953443865) (lf 864786790262095896) (lf 35737953443865) (lf 35737953443865)) (node (lf 1098999269653364884) (lf 12818186248) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17181884660) (lf 891803990382395400) (lf 17181884660) (lf 17181884660))) (node (node (lf 794657) (lf 107213658619944) (lf 1098969576328986662) (lf 794657)) (node (lf 1153027620231151776) (lf 9297942731852075089960) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 105181121531399715726983244) (lf 12818186276) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 974959) (lf 1062963868517138440) (lf 974959) (lf 974959)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 846758097832935444) (lf 2483200005)) (node (lf 11745452171) (lf 1135020366734786638) (lf 9002920932959310135346) (lf 11745452171)) (node (lf 51132458688525) (lf 9298113871936450363438) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255283307) (lf 891820491177246788) (lf 8255283307) (lf 8255283307))) (node (node (lf 26939175854093) (lf 3375457) (lf 9002920916466635718676) (lf 26939175854093)) (node (lf 4094058533) (lf 7822257235954015617040) (lf 7674755369545411149892) (lf 4094058533)) (node (lf 50033618214931) (lf 954876376337989708) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731837136) (lf 76968229961736) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 221203) (lf 954852740864573456) (lf 990895278289027108) (lf 221203)) (node (lf 138001394393267) (lf 954865381221548056) (lf 138001394393267) (lf 138001394393267)) (node (lf 712789) (lf 134148203995144) (lf 712789) (lf 712789)) (node (lf 16846315739) (lf 120952453464072) (lf 16846315739) (lf 16846315739))) (node (node (lf 1368227) (lf 1008901984982138926) (lf 828760191729549360) (lf 1368227)) (node (lf 116561454579844) (lf 8264979106917989695528) (lf 116561454579844) (lf 116561454579844)) (node (lf 1843423) (lf 122610311200804) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 8707529812508821061644) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 846758097833033748) (lf 11208417415)) (node (lf 1433647) (lf 1135026963804553306) (lf 7674692312553558081592) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 1135007169977614390) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 1062972120760156228) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 114359947894926) (lf 3260781) (lf 91262686642212) (lf 114359947894926)) (node (lf 11363464596172407341076) (lf 1134986279256686608) (lf 9003074065242245660740) (lf 11363464596172407341076)) (node (lf 1744981) (lf 1135026961187029068) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 81367081844744) (lf 16846315731) (lf 16846315731))) (node (node (lf 10478020867438598586380) (lf 107214061027352) (lf 1062960569982205988) (lf 10478020867438598586380)) (node (lf 499771) (lf 119852807847960) (lf 499771) (lf 499771)) (node (lf 121510733439179) (lf 122604942589964) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 891813885987192840) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 127005338443943) (lf 864793393975787578) (lf 909830483788398640) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 1134999473396219944) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 942187) (lf 882810541734133802) (lf 942187) (lf 942187)) (node (lf 17248952545) (lf 846753699786522636) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9597722763) (lf 3260741) (lf 8707664924895688933396) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 981863889643962384) (lf 8707800052675719594040) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 8265096210403906191418) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 111063493050442) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 3187075) (lf 97859890708516) (lf 1220629)) (node (lf 100617327796375) (lf 8855446040869469945872) (lf 1098989367538286666) (lf 100617327796375)) (node (lf 64327672045637) (lf 9298167936022699835476) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041812513980628) (lf 97859890610184) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1319055) (lf 116561319460888) (lf 936839987327270950) (lf 1319055)) (node (lf 516143) (lf 1135024762163740696) (lf 516143) (lf 516143)) (node (lf 68725987057755) (lf 1004410478975811604) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527037) (lf 945863679390810120) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727112241189) (lf 927848738507571264) (lf 990902974870536240) (lf 57727112241189)) (node (lf 7046995977) (lf 9298140890235679752232) (lf 7046995977) (lf 7046995977)) (node (lf 1597603) (lf 108858027065392) (lf 1597603) (lf 1597603)) (node (lf 3326221) (lf 8707691942095406694412) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335435) (lf 3490079) (lf 8707773006888699510796) (lf 1335435)) (node (lf 1384614) (lf 123158389325900) (lf 7453367409167124955186) (lf 1384614)) (node (lf 981897982089117834) (lf 9298023799943902789678) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798663) (lf 1004423675128807474) (lf 7986798663) (lf 7986798663))) (node (node (lf 5301739535) (lf 3293523) (lf 7748515297854340235284) (lf 5301739535)) (node (lf 102816619585683) (lf 7822203192758487072784) (lf 990895279094595644) (lf 102816619585683)) (node (lf 132506252353743) (lf 8855392024062220468288) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084153393) (lf 120953259155548) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14429642899) (lf 756694357259911184) (lf 1062947375842476068) (lf 14429642899)) (node (lf 12953526441) (lf 1008901980485435416) (lf 12953526441) (lf 12953526441)) (node (lf 1761367) (lf 122608700391432) (lf 1761367) (lf 1761367)) (node (lf 17181884600) (lf 1098969576328445960) (lf 17181884600) (lf 17181884600))) (node (node (lf 4362346513) (lf 1008898686447255592) (lf 990885382684278826) (lf 4362346513)) (node (lf 614467) (lf 7822239234749645635624) (lf 614467) (lf 614467)) (node (lf 139103322218709) (lf 107764957872164) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105591) (lf 1062970465587003400) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3244331) (lf 945837291111481364) (lf 13221601413)) (node (lf 15771984011) (lf 1080980469741125716) (lf 8707800049377184710706) (lf 15771984011)) (node (lf 44535388872717) (lf 8855446057362144362542) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 1004413780731969604) (lf 7181262891) (lf 7181262891))) (node (node (lf 44533509398541) (lf 3514795) (lf 9002947938064399990804) (lf 44533509398541)) (node (lf 7852154917) (lf 7822284257551779889168) (lf 8117504248913009967172) (lf 7852154917)) (node (lf 102158438020455122562727954) (lf 1080977167783411788) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986913395) (lf 846753699786227720) (lf 7986913395) (lf 7986913395))) (node (node (lf 12550627475) (lf 981874338628845584) (lf 909834881834975268) (lf 12550627475)) (node (lf 138001260109995) (lf 1135009369000722456) (lf 138001260109995) (lf 138001260109995)) (node (lf 712729) (lf 76972189679628) (lf 712729) (lf 712729)) (node (lf 16846119099) (lf 846774590507466760) (lf 16846119099) (lf 16846119099))) (node (node (lf 10773348921001831055364) (lf 864791194952532022) (lf 990889780730806320) (lf 10773348921001831055364)) (node (lf 1630279) (lf 7822284270745919422504) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 129755190755364) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 76969035464716) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13745036271623) (lf 3506491) (lf 936830091722620948) (lf 13745036271623)) (node (lf 25841409253391) (lf 1135030262339436640) (lf 9002857885863061717048) (lf 25841409253391)) (node (lf 114912858300559) (lf 864793388137316410) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749317144652) (lf 1004413780866187334) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3422724115) (lf 3375473) (lf 882796790993436708) (lf 3422724115)) (node (lf 30239992635415) (lf 8265069165716397735952) (lf 936857581124190278) (lf 30239992635415)) (node (lf 5704933397) (lf 8265096221399022469198) (lf 5704933397) (lf 5704933397)) (node (lf 2007157) (lf 882786895388639240) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998019837231116) (lf 105564055535640) (lf 1062963868517138468) (lf 10478164998019837231116)) (node (lf 8389140541) (lf 954876376337989656) (lf 8389140541) (lf 8389140541)) (node (lf 121510733373595) (lf 105013292859412) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245805) (lf 1098979471933243400) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100617059360903) (lf 927843788759089210) (lf 1062952873400696880) (lf 100617059360903)) (node (lf 4765294601) (lf 8855364989270316662824) (lf 4765294601) (lf 4765294601)) (node (lf 1990885) (lf 936842187357421610) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 990868890009862156) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11476787339) (lf 3162443) (lf 7305739396888977145876) (lf 11476787339)) (node (lf 35737416622097) (lf 6420223621556246741008) (lf 9003002001051137835064) (lf 35737416622097)) (node (lf 6510223439) (lf 8855446063959214129210) (lf 6510223439) (lf 6510223439)) (node (lf 7449731119) (lf 1098989367538212938) (lf 7449731119) (lf 7449731119))) (node (node (lf 5704458261) (lf 3416479) (lf 108856349163556) (lf 5704458261)) (node (lf 9076653869361651826838) (lf 819747494782369816) (lf 9003002014245277368400) (lf 9076653869361651826838)) (node (lf 121510330785989) (lf 9298167937122211463254) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986667575) (lf 108856349065224) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269903) (lf 123158389325848) (lf 7674647266661679644710) (lf 1269903)) (node (lf 1564847) (lf 1080987063388209176) (lf 1564847) (lf 1564847)) (node (lf 68725718605901) (lf 1004413777510744084) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345131196) (lf 1098986069003108360) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57728185999399) (lf 963877535526600768) (lf 1062963868517138480) (lf 57728185999399)) (node (lf 860169) (lf 7084369475098456277038) (lf 860169) (lf 860169)) (node (lf 7852597349) (lf 115455096930352) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 7674692288364302270476) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p36208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172a2b8c5b90ae115b62dc856c8ad716e42b5456f8b7215ba2e4c5b70b91171e2db85c68b9b16dc2e6540f874a50b2a05c3a9281517de2fb940ea6bf16ec9af538b83764e2a9b4c37d26d10eee02083baa86b1a1c35c480791ea201aa19c0eb0219206640c8170906f23d441b485391ea214aa18c053031950be34386b2a85b016c31583d6a85702bc0558026a853167c2e55427a0c2476c0a78fdea84b137427a84f1213d13461d484d0a8470dfc0539356a84306541a9941f8272056aa0ec1971182056c40ac8711029506e39a8346a8331a0c34085f8a82f505ca0c815302aa3ad2a0ccee9029e3b22a0bcedd1d7e05447b452cba14e137c96554158f3e1e9c3be44d18db61342a09c3a907461462a08c7cb0ce21dfa900d1ef20ce13a490044d181ea1342a07c5e9003607aa1a4c37b0691210e4318842a81b03ac269540b8b7216ec26654098c5218943dc5407846a0d1aa02c73506914e463e59390a68f0ea42684845a68e2112a01c09d04c550062ec81d10fda232a1a5c37b06954ffe1bd8735069509d61bf8274a7fb06cc037822ca7f709c49fcc68f0d1617e29fbc1b300de08c21ccc7db073140ae9fb93f9201610c481553f9a7ee4fe4217900ea7f310d49fbd01f2036111c80353f5a0aa04b479553f38f4e1e7438f53f186f61b34368834ca7df10dc21992cea7db00d49f453eb836601d411853e98c0e0ec243cc8b510f14f9e2f285e70e814cb6315932ca7cb040c0ad483f86f21f6c0d4839490671f3c3c147ff893a06843e185af0cfa0ddc04e8323116e22ec48488e5102e211448387ff11c64f8413180c701921a9c35482270c3a0124037802b0c7617f41188841107e22d447987e7118a20cc00485d903a2045c37d81710f3604d4391834aa7c71f6c0d48396a7c319f41bb8283013a09829efc7cf072d4f763e08386a7b716bc3e1849d0b814f660d28396a7af20ec41153d5a76e1f243dc53d3874a16f42dd83d6a7a3069c9d945cf8fb6173a9e7c075045d213611b82390845036647b884c81a703640bb80d2a79b09f41438a9a8b9f16dc0d485cea79703d426a42e986ea0ba29e4c5350a7a2d4a9e3c3a500aa02c41eb53c585da4cb29e1c07d083d4f0643293bf921221129dec12d206207d482353bb91724ee647f880ca76f1cc439785f8a76b06949d9c0a701ad4ec6881917703ea3cd29d7c6490d2507a60db81e8a75b01f4210532d836e4cb29d2c3790faa0c6c1cc5025a04a4b0c9d292b6a04b4eb4219843120494eb6976844b20314eae1bc8398a75305ac06353a7827615529d2c439086240229d1c67d04fa1aa29d0c67d0386098a237c5bd016211ba9cfc07d08454e7639b84c70ad94e5e2d781a3272e17049cdc86d117b22fc45e53998faa1cbc375836b0efd4e5e0d1838aa72b1cb409e832ea7270dec39e93918d021ee29c7c5b906f61cfc3dc43b980820ee29c6c6f30f014e2e36d80f505514e260539387834a03429c2c6cb0e0617e29b8c5d926e2198a187c317061e311a3f7c82511f21fba9c1c6870d6d4e06074937f807a0412390c7350f711c76390879f0e394df646a8826a6f7083490753798e96113433153778056111405e808ea6eb081c90753738bc2176c1e9537191a623dc461536f8c72197a9b6c63b0cbd4dae43a88d591e623529b4c711024a0bf243fc87f11ee21ca9b3c69509554d96010800d077106fe01a81b30c1e06fa9b1c60b007213f41d853618db21cfc155535f8e22049429747f190fe23dc3f8535d807e0ee29adc6850d6d4d660bb817504ea1ebc17f53578d0e09d2087c7330ad90426087800f02114d4e2db85ce8ccb0e9c9a946618cca174c33046bba69e041235ac6b50f421aea9aac639086a198a9a9c651010a10829a8c73d068d4d3e07380e503194d361d18613077111be348846ea6970e8c22d83b90bba1082139c37f04e51e1e2de869108e51e163c2879d0f0d4c960dd9324906b16f423747ed8fda20d29a4c79b0d52241c9a3c90911bd4d1647b887e8007000c000861d039d2226472888887770e8c1dd50f58c7618e487a483b91ee20ea467c63b2689227621a91e88fcb1f9444e47e18fc2233a9a2c8d30cc54d0e331887f11ee234a418c8f910610eee30a8511077509be1bf826e910b0e8c1dc47e98fd222129a0c83111f220f2417c8f7105d4cfe479883ea67b06742d7849300c6170499dc0cb267322ec99bc8e50ffd4cd608f8123004d4cce090811d004d4cc62dc80a9014a009c264856d0ad61934210439786f20e5a997c09d04fe0322996c05b03d54cae42b890911f50e261b88388a65303a415453278f4a1e8411b8272a64b03a436882a8a6474c8c933843324e14c8e21b844924c54c8699092730896498a990c439086649aa90ac44b2509483e0d781be854306dc2f382a103d90abe157920f264244ec158921a855f485416382af05864482990c2b50596443a98fd0fb057e46e2907d20f242b485415d82d12219485689782b724294c76140828b1531483e891920f057e497a34cd31d0d3a1a648ee531da3be1a849525319a6324c6e2468497090232f298cd31719b2126456a53178916123c23b8adea62b014c02b818ca62700fc1de5311807a0432860c4db09d643027d3d311262600ac0178fa6a6274c4476880331d694c460168031006e3ada987c1a3070d) (ReplayFast.packedGroup 6 0x4f72a71c235292e05fc9ff54e186c21f041c454df8b1a1efc20954dd846a1e743d0834b02fe525aa6dc8bb11ba4cdc45b93bf0512027433e93a311ee080406447ff85061ffaa6cd49729af1ea41a554d58e560cc2a69c615077953463e094cca99f1f6435c54cd8712532e3ac94c99196219aa63c67708b1531603280c8a987025c0b586aaa98300fc1db54958f8a5252a5fc16b293952f6416887aa9774efc3fc54b98b36172aa5bc72d080a1552329c2390ca552d604980d2a967028422c54b18e7e15c2a57c13702b552b633785f8a957024c0488026a95315c42b784c10b55529e24e828b28c5518633d9460a94b027c22c83eb0d51528e2ef82a8a94309fc04e949ca93f00f404a549d871251b406342a38e7204fc151834ca93719f41409494a933029ca4bc23504e547fe12591fea92b51cca49c8e90d4d51f632d87bd0b2a04ec39484050eb251f42aa4819a7722062a48c759120b2054482548f8152035aa46c13d0e5a0cc2a1fc15d287e031aa45c13d0aa950a6a148412a7534ea40ae54898c260ed2a43c4750b9d52162608568a90719ec22b54818c560f52a3fc13b0b061ca42aa547d90c6240aa3dc1470e7e15baa3cc0fd02b551de3d785308d570cc411382728d4b1aac3c686a4a8eb065c2095473832a51c63e28388a8df1e4c353546d900221b2a35c0a704e551a63e38388a8cf05448315465814e5122a31c7c707124e6e9cd8412a8c3027c22b545f91ba1aa2a2ec15d2776104aa2dc7330add516633d83c108b123a643788e8a8af069c2e55455834e4d4aa29c80910d951460e08300a89f104ca26c8bd11cd512e44687f8a8931a1c13954478d2209caa22c67f04c54806a129200a88703249e786a8a8830574065943fa66e2042a1ec7e510ed50ee3948552a8531d64a03c8cb1171500e9ed933901914fee100910687330de41cc53ef908620829f6c7e7103d4cee24e933b27b54fa60b8879aa7bb031c35393cf900623a29e6c68508e14e9e39488e2a743027c064539791ba1a9a9c8c68704e1218643088c0a71b03d436d82aaa6f3002c00b810ca6eb232c3ae53598eae18143ac47ff86f61ffa998c0a326614cbe1bf93faa5975094965530f8c0a4de2485c27d274124261b89396920f16dca1448ff88724fba47ec44b27d923e6398939091ef0ddca0148f586fe501a479c289279923be1b893dc91d70e6c9f448e58c7e4f3a35bc7d90d6d21361d3884c91c716c49d348bf82f24d6245ac7c9271922b6301937487170dc41c5426186ee0982118c1b3046108ce0d98232845f06cc1174417873e105a2e0c19f265d104e2d785c085d70dd417541d1836207420e7c1b1039d07360d881cc84c70ddc131432d873e104a173c37505cd0b961ba82e4853b0dcc196426586ee0992116c1b3045906d60da829c90e30dc4987438786e20e1a1c2c37107090e0e1b8838287630e6c1d844bd874212f225cc3a1097112ee1d084ba8aab16c42aa44578b6a115a40dc871103521be438886e90c321c4430480390e2200a0b8c8bf02e1204e45f8812911722fc4454893917e224a431c8bf1159200645f8800901322fc404400990c60022416c86310591fde43187f68fcf22d43f347f5916a1fd244fc8b5113d237647288e291232394448484791ca211a427c8f5109d21f647a887c919723fc47e48a991fe22a242cc8ff10b1231e48488c68fd724243f548a79212229a446c9091119215e484885690a3242442848c991ba23ba459c8dd116522c647988b0910323cc440484b91e6212a3f9c8f30fe5228e47c88a2918723dc46147dd91ee1f7244bc8f7112d1e6e485879a918f241c3cd46c991d61b222ecc8c70bb1231646285d89187230c2ec48219196176240fc8c90bb105c640f8170903b20740b8481b904205c240bc81b02e11fae40b817080131fac00447e78fce00223f1c7e300111f7e3ef80088fbb1f74004480d832e16bc2e088b911fe203409c815b11fa1cac3ab88b72873242442b943785820cbaa16c0410a1a0ef2195c37306550cbe1b9832e86630dcc19845538b62154a22cc5b508b110461cf8410882b0e7c20a440f873e103a25fc3a1097d430627990c0a8370deca0d410f8b72043a1ccc1a907314c4e1d19312a80b0deca02540d875250329e2c62b27894f6e0d093daa7d718fc9f553c3874e4f0a9e5c6db27954e7e1d3939ea6c70e6c9b1536183764d829cac37327294eb61d393ac87730e8c1dc535d87464d729cec5b927394d5e1bf9356a6a30dec9a8427186fe09c213bc37f04ed11ce2de84728ad316e42b443b787460eda1dec3a307790ed61d183b4884b0e9c212441f874e107a20ec3a708394ca60dd932888db16f4236446b8b7a11aa238c5bd08e10bee1be82fa85ff0df417f430186fa0c02266c3a909990d361bd834c868f0dec1a3434586f60d120f5c1b703d5079e0db81e683db06dc0f642a583760a92154c1bb055113561d484d4899f0ea426741e5836e07921eac3a507a914ce2dd85328a6316ec298452f8b7614ba17cc37d05f10bf61be82fca64f02ac99342ad83760ab2153c1bb054d0aae0dd82aa848706e412143d7874a0f5a1e9c3a507a50f3e1d283ce87a30e941e84421874e1082211c3a70845134e1d484d28a5716ec295452d8b7614b21c9c37907250e561bc839487230de41c845cb8b6e)) (q (ReplayFast.packedGroup 6 0x58a641781cea6d7342c9b5860b1b3d4dae685837b06fa374c6e14da5801e007404a4d7387624dac32f4d0b9ae658acb148d0b1b4a0b547564d0b87ea342ab16c01d054958ae1bd837d2a954f7632d93dcac530fcc6b94e598bda0a9a6b9c29106f60df4aa58e5905aa35cab13c45b09554c3e31d930eac4b153420a5623a6fa197a9aac58326a95886141828b162d587e03780711bae582c71d561d84aa093432382429ccf18fc9f793ea9acb359430186011b3d3596727860f1b71346e68d8e671ac9586e2f28674ac331f8431948458506556442288f6ac2f0a2c1418c14ac2b19149d656138aae1332b08c5e703cd58361bd837d06fe57f615382a50bce005c0f64e5986f60df472c8dd31c21399eb068e4f2bfa0f6c733560f80de023ab06d5fd07e60f9c71b560b86f60dfcaf3c651010a090a68dd5e71a35582631f832cac0f0a2c1418c12ac0b2aec54e828115a9580e2f284209c2f002c4424d1b9aca346c4424da586f60df46e947ef8fde483a6bcc5b5014205c268dd5fd06f60df41bf800b001e01040f685e7055a346c6bc8da5057a385a68dcd1b1b160fac685536788a602d49b34d1b86f60df415683e91a1e0af468d56018a161c5aaffc89f105557f61be837f2bf718ac02d81ecabf3005404a55f7904620ac41393450fea2354196808f0912197aafad51502b557ce22d8664abe301d431f8414abdf18542859312abdb0dec1be95eb81ea1b6c15655dd8c8a19d26c9c7430ce935966b28d92abaf1a6c32f4dd38da20a9a6e5c01d0215372631d93f69acb57746e482bd056e0afc6b28dcb2bae374a3f9c7f3104d575e1bd83792bae0422af4c8250fc2209c46a86030d36197c2ea8632abcf1e943d986150e2d57963d287b30e3d578e36380e3097957862849432abbf1e943d9871aabbb0dec1be82a72a961b446b282d51ba5576e1be8379064157663d287b30e2d575e379836caab319f4aac54dd893e53729e6c4a3279957561af88eeaba70dcc39588c6aba32144432549d8f8a067c145949ca97b52f490755cf837206dc13855cd8fa21acaa79c6d929e5572e3958758ab93420c93c82d5224d54d6013942b2a69571e046819302b9571630a935cab871f5c0d384a50b99570613982750472075c2fc55bf834e1294a6e55bd8c8e19d2a7ac0a129e956ee3cf87af0d65551e2bb87290f7e065ca6f83632a8d56e60a3873f0ad956de3e495b58de61c6aad9c7d30e3556c6a36838aab5f04e4395832eab5b0da49ff55ab8e1e0c02ad4c575080a11e497455a78fa656962559352ab4706842439512ab431bfc08d82eaab3f0694acec31f2b25566e2ca9490ab33196c5825597a4123e84102916aab2b08248835407a80e1d72ac9c7d5275552461ad9490ab235644ac9912b040a4732ac9c213041a43e2ac8cf2b1eba081c77c558fa66a14c2ab9c1972ae556360928532ab170d6ca1455898e5250a2979d02b11fe4ae422592f2ab0f03cc077818cab0b130429555838b1a162c5ae558188e6129aabfc19b06be1f04abec313070d55ee3e087290afe533217bc2a105ed55e634880b108e154fe08d953e855f552c1574859866221644335469834651a2abbc72d291555d609d857d27c955ce09c872d0af20cc4a9b815ca72f165432d87bd032e1244a6f9397285153960c987bd011a5392a81c8c72a054ea60c9880110264ea2ab7c08d0326124cab75571813e064c243956fa9be55b699c80c6909b1a44a2380b104ea21340ea81d707aa11caa88c7c30342544242ac11b0dfe05c442a82e8aa0b541406340b9898214ba05bc13906e6064c05c8157016e02ecab5c817100e04ca05cc80f1016201c3f580b902655546aa88141054955a602481d0aa831a44aa05567848e511c255556584de558e0c28300aaa34e2caa882a6aac31f6c2e5555f81f606440ad555d832e1244a6f555b8e521d62aacc2830d4d555ea9b815aaaab0afc79e555386ca4f8aaa8c6d90ad9553e44888baaa9b0a4c9ca54e9850653a2aa5c0e9054955260928530aa8f501c3ab54298f7e50a2aa2d42b04e9550e1d483a70ad555060588274aa7f1bfc174553d802e0412a9dc81b1129512ea2580c8aa630c649d5879f0f4254c2a9cc90502b954de409885ea92304e4395949102b94e5e45d8793272d20362c6880caa6b08dc13955338382089c138552f83a609c413787af2a5d54c60e982752a5f061417f54d986ca5362a96c235288f02c4a23552b8382085aa94c7f710f552be07c94aeaa4f0704111552584924e0aa91c17f01ad548631383d4a8c7068ca31551f81d2042aa8ec1a70f9a4d4a78ccf951e0607dc78c551b915222e2a8cc3892a2f0574a8ac81310d9544e04f80c6aa2319ec04f93dca9cb196ca7254dd8fae4d4aa6cd4dd046a0e5c0b9817729b1543e3d49496aa1b077c14f8026aa171f649ec5509844e535609c835b29a9541e0d293de85ef0bdc1545505a66e2072447c8a9111d540e46f86a6a88718c4033944291b7198c3fb88daaa033f7c7ec842f1fb953fe202888d08ad53f611a824ca9f710cc8f654f98e121ee2a7bc40529eb19fc22b54f38daa1ee2a78c7d9072d098633f8260a9df1f8441254eda9da112421b91e4a9db47a421991f6a9d7193c12154e98cfa22dc45d93bf11ba4f8435382270caa094aa73c7330b361e0aa72c09d0cfa) (q (ReplayFast.packedGroup 6 0x3b4477181af0c1a01c4119882322660b4416582ab05523b7476d832306660bb476a8ed327ee483c733884103921f9a119c5e50c6a0e8444b88c30fba12f428f83cb21e5072e35e90d505820b54462914b1f8a179431a86c10052003c1d08f091e023bdc32380711de63fa4450889f10860024941881f03960b3477c41cb8bda18d415582a906460bb411981cb1de14a0e2ff8f06a29f01c421b96249fd3135c0058fe90979452e0d781b31e12191c77948c5918a0b4c2f6800f05aa3bcc77b8fbd1df5231603781b3005218142f686350d82135c007800b05aa3bdc462914e9f8b002c00780290082135c7e24fe98a3e14847f448c58bca18d41d08841267e227c3f388c5097a147c1e58fe89f8b3f14899d133057e0b0476851339db20b5477b4fc58ca219142f685e50d820e8415582a906463f147688f091de6038416681b300de372477c884105da227c3f38ef1097a014428f8fe987aa3bfa7e2c6510c8a18d40d782d50c1a0b2c7768ed51db63724176933f1da6231430e8eea8d7b0104014800f00163bbc7858fe900823bbc0708f0b21aa135c8998fa5059e3dbc7e28f91001e003441d8897057a3d4494184230a9612fc35e914aa50717b432882ab1e4e0c8c6e451339f8a3e4478580411dde038486a84d7001e003432284230a9644cc41d8897097e366c2eb86bd1ea20b3c7b782471e4e453e9fb8323055544ce78580411dde00a4007800b1fd3208c9414fc59f8a3e940388f0b035e010477780e10052003c00583a1057a0b3c1648f511ede3d7c1238f270c7e3e8c3018fe9104620ec9fb832305560a9435e82ed22663c7a7e2c0411dde3c2c014800f0016182495492830872208c413914f268a23547e28f98a5531fd441592839fd23e8a8a7c0710c7257da8a5c2ab06460ccc6e48f26a26718fc41d87dd1186072c472512d87a63bfa892c333223f0b0477b50f387aa3b82877c5211dc1438631f806f082a221c42187f7105a08bc047827b241d3fe625985731ff1435619683b49ff315a42a6843719853fa6301920f057a0b240f781f71ea23d7c78f82ed2c7a3f4e2f381ea9fa319142104fcf8ca2108a1d9d4ef241d0cb601f80410052003430a86130766074426f832c9f8b18e421c87df1f724d9c32f4fb980e210e4047432d865a58c22bdc20520c50cb619684dd1ddd0cb62ee85fb065a15ec26e90b708420fac856845b07fa42fa2bdc57b09ba434a2bdc57b09ba41122bdc4390c7201c4106920f104620ac41393450fea23543ef841526ee023c32f866308a6152c2bd80b50d2a1d0c25585a921710cb626e8fb883a3003cb1981d107fe0cb27e1c823241d3ef619982aa8fdb4d7c15447df80e218e4b1d432d87423bb47688eef1d6a1b0419643c585560c8c1998dc91da90cb60d785df0bf60afc16882cb1db23b7476d82a905560bb419183331da63b5430e863b27de37220e8c5df0bba17ec2ed8029001e003400580e103a21b0419682d51e123adc1698efb078a228442182c11dee0aac19183331b923bca1e2c3a1097a12fc28f854b07aa108c77f8f010c3601c431c8439142a0f149f6432d8bbe17ec3ef87ed05aa1b040708fbb05820ff42ee85db222e3f0c44d8881065a10e488a842108b63ef2196c3fd222e176c1f5911307a658bc229911500e218e41964fc3897a147c1ea8fbd87d6444a7ddc2c1223d1fb616a87ed0d8203842ef85dd0bf6176c16994a30556080410a83eb07423eec420889f097a12fc28f854b07aa108c7de4fbb9f760bb4ac847ed8bb617ec16a86c101c2177c2ee83a105a60b3415482ab0fda228425e84bf0a3e152c1ea842307d63ef619191252266453c8a582ed066610e487090f3142a187473347ed86460b7442187ed1f7a3eec176912d2246372419990ee9f770c8c8748dc921ba0ccc86a47df8d820e847dd87de9f830bb40f54fbd8c3a55a27ddc2d505a60b3415482ab1f9e3f147e182dd05da0ccc7dd8fbd0362187410080490c7650023efc2c105aa3f020e8c5df0bf600a400787df1fa23b3c0e882bd1fd107467e882c903a23fe26e1c4a107a5074610682a905ba0bb47e9861d009207446e1920e8fbf03842ef8029001e0e84b1b916f1f4a06bc10682c925060af492882cf05520aac95482dd05da0ccc8cc91b50c3a012403781d110621f7ab1bc5df0bf600a400783ff1e160af41678f511ede58f41558f1f06460ccc0fb96371e4d58f616482a905da3d7ab1dc439065958d617682a8ac67177c2ed800f001658cc86890411dd658d41ea963987d242aab1bc63b241e4f5c9fb563589664d7c15f82a920e958ce259963307aa4d7cb1a916d057a0aa4927563585820b54154911cac6758cc8a682d525cd58ce1f48fa305aa3c1ab18c4df09ba4342ac6c7112b1958be2ee85db08b60f4caf6c01508414d0e038863908724d0c196540d806600bc760536b8476050c1a253638c1e00ec9074dc3906220926dfc557281934be1f983f51a5d071e3e38412838b06c40e281c727d936be3f588649b4f0654a8c4d9b81c61b1c25f4d5f8c221bda69dc4e91a170adc70848f18d36393a274cd0b26d634ecaf6837b06fa0de4152954b054e036c35e85ed0da2366c1b68dc31b5e367c6af874309d2092c6df8da711e21ba26d3c4e9113e21e425f93630a9610c49cf8da69b37370c6af82d31b35) (ReplayFast.packedGroup 6 0x3a54038839f0b7616e42de8d631982330c65b8a15076212d425b840b10e61f744618045078e175a6b1cd7309b63a52441c4e11ac613ac44144158b6e16e42be8414910710dc4414d63886e35cc3d585b70b7239242a684151ff113866b98e711cea38fc2708449110716dc2dc8cc30af2331243acd7f1b1235cc6c2854d086e1eac7fc85b70b7210562c38cd2837f139426b81bf1b1235fc20a8d9110ea14146bb8601006a4ddc43d882d1ada22b46b148759b1210dc6c2854d1ac6180c43a81551ae121d601982471ad243846b6441580e210dc26b84e50bfa18e44418d850a0a35dc01a83b110e621d49a288d50829220e31c843709ca453c9a288d30c7217f4aeb8d6c837f139426b85110a12373c711806f036606fc74a8e751c9a0e8431f8601006a10cc1d8887310f620ec44b8e531f7a387c07186c7097a00244618521008a175e30c93d31cc906fe27284d70a2214246e78e2300de06cc3d187b1110639c471f8601006a11241d8887310f6225c4168d9b0bae38546d5871f037e0c0c0fb8d8e9c2b142473883a109ae16ec2de80e3097a0024290804507a2397a6cdc89710760e8403781b31ca63ef470c80e30d8e12f400488c30a42011430c93d31cbd220e31f91251c9215348a788871106210c3f28d9b1c2a394c7de51258c7e10dc3008035076221cc43d9345105a453c6d988ad1c013ef636880e90555394e19193f69c470fcc6ed4dcf8a1214442db85bb0b72373c7148e491c7e39342a688ff1c4538a61f984e4882b4d5420a4e239996334c29e8b569b9f1394123851107e639340aa8e289b1f373c7118e1905da4c92699c6d11f791ac6006801d0209139671086b11ca613941dd8d8e89cb13940968d329b5f36bc1c345a18eea16dc2dc850f0b413ac6309942c9d5710cc1d84e99994233e41408c369d1716e42de80850ca2109273dc7790b492d9e36882aa8d630fd469944e58b7213942db86b10e86169a358c5b70b7a2d9c75586b11d163a6473d8e53094e44b42544e999d322d9c3d587a316ba3ac4379877e9d6313945ae87791c413a6694184e49cf744942188e7a8d631ed43d185b708ea1ac474c8ea116b211ec5bf4ea188f212145ad4e998b6e16f45b18e3396a212445b24b678b7216f440f8e7b1c662df45b3840516b938ce27287751c431e8c6dec7b10e2d139675085b70b72139499f4d57a9921d52272cdbd1aae363c27282d51d6113966ab8d8f1d420af4710889f1d32139437985b70b724aa244fc5bb0b72227a6abce3302123a843d587a30b6e16e4379877d0496207c6ab8e7b086e2d642bc8b56a79700eca5e83b0a6ef11241d84e339c661eac3d1878126cf1bcc0844e339c663a840a98d8ea67f4cfc5bc858d16f94cfe2bc858317014aa65b5857916d909860508260a50716dc2dc85a29fd33fa4209512da25a452e0c5817b0c264d74068512d8f6a1e8c35951258b7216f49e1881f1aae112c75550f39dee0e2a877c7c3093a4f6c7f4d44d0d513f16a948fb89f831f141c24ef7a8be21aa779d4c90ead3b5600585db11093b4e12c81ce9b270bb419048c58b7616e44624d738d9e502a462c0eb099d227e1d493ca903f16e42de87218c8a107235ec595092a02340c987bd06c20a2ca5f95188c6b1cfc0a3834a897f1f0439494cc88d318e43038d72879753b4a8043c99f5241742199058878706dc10e423380b65202116c7d10e3d072e3e587208393072c0208ed10d7a43540e482cd1df20b4c77d913301c2343c68986c109ae003c006800b0966145c1198f010842108c2a5855f0aba167425f88a110860f0c19183331de601bc1168ef5288e096477883c585da0a8415443c3854a0db417882ef071a0e3c0c684690f7108ce0208ed1059a3be41698efb226603843608029001e002c1d080710466228444d87e5108622041e28f090c0a18e43ef83c3036206cc7788ef305da449415243c388a600241e185d8878b091c77981b327d6239477a832304b20a941768ef08467010476882d31df644cc07086c1001e0e841198fe91de2179c30c81b105560c8c1998f071de617fc73343c38c320f24896423380823b4407084d7097a3fa4290862b1dfd072e35e82d50d7a010489986bd0082072c1658eda839701040e483c30d7a183436090d509ae0cb4014800f0016072c90788231052209441d889711921f8425e851f0a423b841ea85e70c3208cc7758eed0c661ba434a8d92839707bc1e28fc103950f162f382a905da072e0e58ed28787010401480e10786208c76b88ad1dd50f0e0068041039203840718ed90d7a18340d786c121aa003c00583a110764d1444b82d11dba0f2c77683c50bce18d42118ee30c721f7c461845307a60f0c77046358d82135c020800b0a9612e428f83d521dd0f2e07080410d7a43540e482cb05a23b74071800709660f2c3bd85168797010476d883b1db218341968029001e002c33a824707961a5476a8ed70bce3bac4568207104a1f8431985d50c3a08bc769825705da07b21e5c24705560aa476a8ed706460bb411682591da508ce16883c51db9072635e80410052003c31a85ed0392038c0708ed91da208cc411883b05a20aac76e832306664fdc76a42338c1a17b416582a91db60bb4769920f039707c476b41c9a1aa1af47e285ed0c6a1b0426b80410052003c00583a10396)))) (q (q (ReplayFast.packedGroup 6 0x597e9cd8870a07739ec8204ff99ff240eab2ec3ad0b2203f4850565b8b3615ba8a0cf0322820fdc8ae56598a7a33bab2bc53f19f959569a78126aca7120464a565189425152b27c0f103194dd69ba8866a6434c847fb8fed08623fba3a2c745118d59360a3813f09a5592e1f492b0ac930fa49725647824a0bfab14d62910454ce699c80c2a5bf0fa496f5645a5ea40b421992d2aadb03c4ab65643832a5752ab0c0d12ac2034ab20c6f50e2d22a64548866ac7f561c26947f38066583c3f9920eac7b3bb415e8f4eac77493415e90cea56704eca9c955a9f134acc7c483db1ef94ace1fa83e9256558ce07d8132a26744cc77782bd1ea1058eb198eea82bf057c0b18160ac6f00dc9075633857a3d329ddc58d120e4eec0b0480d8f7e2032b18d40f278e09bab12c3d3015e09bab00d5e900b61a44954515180ae07aa81dd15120760b0488955f797f2151c58854ef828e0d328abd4ef22ae451c2179166abd3016c0f455d79de207ec78355c1992e11fc65855afa2663c2aacaccb1169a14f465355899f163e8c1ee8f7eaadb0cd41555569aad21a8434e90ceaad342f434d90baaac3069c253554f8f421ebc38f4eff87ce3bfaaa4c2c121b14d0647e8108839f4d040e75529aa921a74a945549a2d61a848af553ba6ee0c8289ed13d1dfa0f6c77f513d87d20fd489e553588c2016c1e955298d364572a8cc02d1df954460c280d0aa1b167c3be5501834a4eaaa7bc7a10f5e1c5a7dcc45d0cc91fd63fa8fb8a9df53bc8a18435227d53be218844722a53f1601a8fc5073553b6053826ea9cb22ec46e86a29ffb09a43494ffb9ffa10c47fd50038866400aa70c17302fe0342a6fc45d27594cc60bf933080d700bc0354e178936385a733c39f1ccd5336ae79534a97f4fe4ae048558b662152a5ec1bb2a19397e0cf8e5e89c318142704469886211a2a5bc2072bd1529e2bb9588908b19f442242f780ae0bdaa52c4892a21528e24a94e4a9371f14a4d54a1833e5282406c3591019394e0788e529c1306847044dc18af23702a40c033241d3aae01a8eaa83970dec0e54d7986ee35e2a2cc0a129ed513609e94b6a85b1204a2c540d8342529a485c3771215502e3ec93aa9adb00bc6b644158b221052a03c03b281950061ad95aea7df0654a704907832e537a47ec7cd120d0e6e1cd88fc91cb06cc47248718f8e21c29e6c0a927994f5e8d98259231d4f4e9e9836106a627b29e9c9d706b62832108d5910406084478353c180de18ec117537b8aae108a9bbc7112a914d5611a8634a677104caa78458a64b1f0c32d94072ab94c5e16482cd1e154ab602c83d0a553188c1e952958f6e1ebc2dd81230a624a1602a818ca5074c5c9418ad3090632f2941c49908fe2b2a8c5d18b0932125c2458ad4a317462c57b848d15a5462e24d848f19b1453e10782152b2944b62a0854716bd44967388cf70a8a2e02738c5410a8e2dc272fc27f07064f0447b4e5da24a397473883eb1cbd39768928e5d1eea0f8c7bd5125a25a39c48928e5ea25b39747b851259ce20ff49564e5f9cbe4b02738c3f11ce1438630e81cea15b42b415e82d5248142b685f82bf20e53fe67fc82bf057a42b27fcd06f05aa48b273dce7b249e0b5483a4e7b857e0af48684e7187ee0f7c96f4e5f87fa0f949584e5d9cba3e541ee8f809cbb0fbc1ec8f868fdf0fdc1ef918a80d707d43f7806a9a2f346c0fa81f11a2d394e0c181811c9353cc1554e458b7a02a40c6497b836e0e9431593b692f325e44bd85f89c7322c444d4e239c46111c21892949c474a2421a92849c43040c07d8b449c330a4c16c4e178cf6027c436886b1002224c46e94a5019138561b595069c1b1a242fc4e098506027424e956d27b524263e389089bdf027c244867b08b137ae0d495609bcf020c2af84229ba31e843d4877c9b9f1f2438b4dcd834e129406a4dc78cf643ba355c13502fe1aaa6e0c13b1b37065c0ae4d938d9e13526c8c6d12c69363e1f388c49b13185428583bc9b0b08d4ad64bdd88f62f726b1d3d727d5348e30a93129a2b2fe423f8bde918b0ffc2dd85bd1a46503c68a45d785da0a9a2d2c61326b916860d0933a89c31d2c374440b909e216a015c02b103e00ac7458045810e0942015c4e50b6e16e402285d7005606bc30180330b42138468985a30a1a0fcc71f840b1cad138602285d70056168401984e50c0606bc6fd8e09081636146f78d6309c23832205c4390c7223142d284d70a1a143c2054d8582f61e8c1a783970066180c90781ef041607dc15b8deb1b8e364c6f34d7f81d20412689c0331159230e2538e44805700ac46145a18f461ec42d08716805700ac68948c39186370402285d71d6238a46d14d77894e39b2461c5d7008a1394270810909ae14342878e811c1a397421c869b08d1102e1cf8823105621e47558e491cba102c36088c29ae74d143ef45a58b6e16e441388d50cc61d0c2d24d718c3a012410081ce9adb180c9bd4d698c06483a6b1c5b70b72143c73d48c58a06231250ac50b2505175e2eb8044910716ec2de8e1707a121d62ed83ce8baf1e8c2db87b10b7238a46bb96010b4513863d187b1096f1b7c38b44b5aa76115a205c5bb0b7a187430d8dcd281e38e21e3c5510a9e4fa2022c0451c4106fe6e8940f1cc901160df8875077613844418e4d086600d427286011ae6) (q (ReplayFast.packedGroup 6 0x4aa4bc7801709a547c636d973e8fe718343f948db8c7601bc46d808ea3c7478c8fa83db23d5478e1f383f323c50f8e1f18f3907ea47aa1f1c3ff07e63cba1ecd1f107c647ac1ec91f4a3e3479c8f883dd23f95b7e0ca96deaf0f5e1c246849719153bde3e28ef728e55e5e2bc8cc2af2b04e46d356df832e5b7abc9c7b70f6a5e46ac384ceaf1f1ebc31196932dd15e363e2838aaf171f1435343e387c60fbc8f157899d9640341ef9016af0f32342458cb0af0b04b483d578391d251c2bc0c72b02722412bbfc23506d2093abbec0870499154e394813b0b06154abbdc7a9027e593c1a64905920a1d62bbcc3a900260e8c0129777820a1452430c90710c25352bbac0b90b4d5dce3ba85caa6eb0d7c9ba96aaaa6f0d5c9ca95372ae95dc64278e18aedf162420957698c92117420e575786c65ceebab828b2e754bce2ce877ca0570684bb448ffa0564bcc47f844d08924af2bb6c8a928995dae49a847912615da6046858b28b94dd62ca9374aecf06dc10f485180ca2016089872b052604cc4288804aecb044cb4f576383720932bb0c363159151e62c99478aa13215ca8456b786c20d6c559525d8cb6572a5ffd6b729a92a5e5ff8a96a4ab494c92e843124a9594e07d9652ad6b5ad46474cf38b2a16042c88cf2aebf0894179821eaebb01ec1274161832203ec1b1859502c255fabadc2cf217d5d661418c32aeab167c3c15617ac2e5d5464f5757ae7609fc621575584fe30d2ba9c1912ea303ecb8e574f8b2a2b4aba6cabf15ce0a0454f574b8c8219d2ba4cc1f06b2301aba3d6ef049d5cb6b968ac8ae8b162cae357438ce617e2b98c8cb0ea52ffe5ff828b2e615caeb958ac6a8631edc3da96f5286207b2ab5c13b2ad5597e3e3965ea6734ce420957419b4a4dfab9fc0f509a55cf62cd877c97ff2ffc625573b996a0a0c60f5739893a124c6464a9795562a5c5584bff85062ffa99dc7bf26755cde1b58832ae6b05cc2e65733928e0a04495573184fe301254bc281152d5cbe613827f19195cb6554828115f55ca6609865b183d30e661c972f15412bdeb948af6987330e4141827f194d5cae2488abaae535cac145972c9873305c1458c3895ef5ca457b572f95820a04577572b996209fc61f5621ae565884536828114cd5cb61418c1aae572d3453d827f16415ca6552828115895c9e0758512ae4b004400f8094ae474eac0ba82feabf3002cafc57219b4a0aaab8fc0a104c95c761499696ae3710bc224901cae330a4c2c696e0ae2f184433a564f8f6e1ed4076964eae2b43248b282bd248d5c4e1a78254ae23069c05484a101a95c3e3e28386ae1b1a74984570b98d20d6c65957098af23222b83c11305c95c161408c32ae07188c1eb529ba5361a6c94c570188664292b7fc28118815bf632d94a6a087196ca144fbb9f76410a7cbd6fd0d421a6c7cb56fd9f2a1a747d056fb8da20aa2236c0a908d95be61ae835718d541de15f9076adef1ea412283492ddd5bd602b96c2aa9b0d74aa656f3ade20fcc1ff8f60ade34a2c1fa8f6aaddf192c12156ed9c8a129ab75d457094d5ba631183ceaa2305d4a88405d814a048402e56db8bb65b6aaa6ccb506b631aa5becb31167e55345be56e786c62d3ab72cb7f16960a0458f558fad22563ab71c9f708ee27cab50c1752d4132061a8836319015b8607d9696adbf06445a556bf8da25afab6ec1b904a1594e1ae96ab02c354540b055c1ab82594c242849119054eee0cb93baadb7177434956d98b2a5b5e2c18cd2adab06541ae96ab2a2a055ab69c19506ba545cb5556c38f6e1ea43da87a12d855b461a6836cad9f192421056cd8152129ab65c07900ee0632b64c0f1066a0a92b63c05507a55b16149953ead8750240f65673832e59caa91c1732a455b060758104ad7f22fc28c56bd940e27cc23c89f6ad7705fc1a656b9837206ec50094ef13ad5ade99595caad6b160c64456b38b3e37aaab2c1b9036e06ecab256b186ba55d2b57c7770ded54d63119534ad5b00641e943e5a15a44cc1f28ff8ad5706541ae8386ad53179c2f68692ad4f16749ce56a582b6055c221843729e95a8e17e82fb024207a2b50c18501ad5a7e1ab80b6ad3b05cc1cb56858b265a129f2c13906ae4f92b4dc1b703760beab4cd38d26bd5a5ea00835b0272555a706c68d1c19400e94b90032519431686284db21495a560d4959c8987130cb49c52f0a56048c1e9569187520e942955531824a0c049af88bf83760ea436d85f886330c64a9881d3117d5a3e9af8320ad1b06e40db94ec842308441079590ad17002c0f6565f83460d74b2f56898a822c22b35c5312cd614aab43c72902765a163ab8905920a056a14ec72b0539163e2c786e50eb95a0e42982e8ad031fbc8c4567f840e07c478d567d842607e410290e6acf7163c1d68450ac831e843d79640a7371f1c0cd8589273655fab3cc0fd02bd214642896788167007400b80b2acf3215c1728259053959de0928300aceb0814820567386c64eeaad7d03b1ff20fac899541da83a104a5d0c113022a2e8281dce7b207659c48b650ada15a458481e82c1222d44ce89995aeace30b0416a911cacdf3c1c15f8f4cacdb05cc2b65009885e4022b35c11f09a559a68a282051ef5598eb318213040e3c0ab33c17d0601599600583d2acc745741028f94acbf162cb2f56618f8e) (ReplayFast.packedGroup 6 0x16d42d884109b7f140c6df45978b6216bcc1844b98b6216cc36084b889c716c42d986c109c6165c71c84b88b2f16c42d7874b09c6165aa1ec5b10b66139c360943d11d560c63a58596a87b50f425c440f8b6a16c431c840e882301c4208582f8b6216cc07084bab05b1f5c2e3582b8c260ee2c14c50d2f75609e3e78392b04b005c0ec82a4b04716341b0940cb0431f0c209566183465982c0fc6eb0de23832c0ec37d0e0e1ee2c0dc6f90f5e0bac0e08274a95b19a4a5658198d0e5eb2c0bc2850f8a5f4a7e7c0851f9d605625180a726ae603602d980cb0271c1438c531581521e8423845cd8fae1a142e6817708e141b698a81eca07340e416a82bf20d946b68d691af07d63c822fbc399063e17dac08c0652fff066407d808d02be203c4088807266e04cc0b680c28bef1f64343839927c650bc12382710cde19a4bff95cf0bed603ea7985d6b01b18ac1e945f7863617dcbf987169f0f0f6c7c3580b8e1a14c281cd03905824442c04d4f3054d601e0f582f50f7160167a183db1e81555e09c955729a9600e86590a5085e42d236bd20523ee10e47ef46d38dae1b4c3dc58018e121ee436b8532afff0de43ec85b70d0e1b2c9f18399285e1ddc30886f70e2637ac3dc85990c8653643a040ab815609cabfec4ff291154de1499536aff706440c98a6eaff300d42a284688d971b3436587b8afef0dac9f155258e6a0d32a22c0a128893736a3287d7094a54946e657f58cfe070c47b57f38e061c042fc57f18d0e5fbe33895ccae8719acba146a78cf6122435355b1833e56c2bf6c59f0b8d5fae3828716ab6356c406457e9852a0ba2bf3c28b2f195f9624f86850fae1ae2bf1c7d52a01411e0e19046afc31bcc6e757df8f521f3c33886b28837106c23957dd8e665f6e3e4877cafb3007c21157d78dd6373abeac7050a6137360538dccafa719f404e9442afa3176c2ef96932cd6134c00b83d2ae9b29fc5ca8a9304fe2f1ab0bd6172e995f3e1e796e92f9b189c3dc4a7faf9a0a2c1408a7eaf9b2e241418a84af9708cc13a86912dd15f263e985caaf8f06dc13b57c5833e43a26c9c51d1b26145202ac05507a15f0e0cf8388af83067c3e28e1707115ab62f596ac89fb179cb6344f989f247a490384fd20c15efe244949caf7b47a41fb8f36af7701041db57b98c9a1072bdbc2870cf6120435456998f521e743595369ad324da2bdac08704a55ece3ce87a70e2d5ec634c91d8af5f1e9c3b08dce9b1f363c27253538fa64d4aa49c7c529260e12bd6c7d10d715eae10296469fd31f0c0cb8fe8af5305440aa9056a8cf519c7f057a78c2619d2b85cbc906b62eaa640cc812e155e963e187bf196958262c18bfaa89f513cb0457a38c621a9217bc0ed05ed528e14194a29ffb192c7fe46018c1e1802b2dc7332cb552ce33f94b2ac8f1824a4056018e22591aaf4c62b2bd1537e32494de878f16c41e344b58b6a12d2a21c49b2885514e3129600a84b11849545277850e0a045c551cfa39e471c2258fd4a04b4094213c427087a111421590069fe349dc7f8843d088a3fb27f8cff10896499293bd27724d610fc7fb531b834e173295ec44908763fc280fc55b0291403e10b883710d110b6324841c884f109c216843f2579109e8078427203d4b2ebd1931b28a611fc65f50c7a596509427984db218d5966b2c8cf4af474c6ca298cd8af3f12345fc579584f2309aa29d31b091611dc6754d15a8a60e0a678c17d0ad92f762c0858b19e11596041856502912f2ebca91dc89f734545e5849117b913e627c906709ee416227cc4fb09f247babcdc279050e30d2bcad0fb03ee45ca616c27918595bb635680d2a327029c0684201840208340fa9192acff18940f35659acb22dbc5bac53516e959662a19658a89f5e6c13c8287187d435e3e1944f0d4d085610a90d6acfb034ca7095112dd95826bca8bc4abaf2c44581828115f923a6474978ca9cb14e45f753ed8f8653942094ffd8c4a3ff28cacb05177a0c345ce51839e7608348844f1d977a24245e94bcb97a612145e541ff83fe46548b581f51f4107fe0ff8f0903ee3c720ffc20d03fd44ae31184610d2543a647494709d7b3af41fb8feca1cf47348e383f71e5543967608ec307ba3b2a86dc3f707be4b9a474c8e92f153c4603a96089de301449f64201a2ca0804872499b998e33142428cb68c0f06e41274215acfa59fcaeb420b971e2efc1408be8841325444cd853d133d07fe874820122d507f6306920c83e707f40f98f071de207fc77c41f38412082c0f98f1a84133c447ae41fd8c0e08540fe820921cd181e30390db040244aa303c20d03ea460a300c6070c0245aaa19c6030c12183c96953fb8c4a07a2788c1f71e211b0e36086c31e9145e62819432a1af435c79c979f1de9435e8bc93fb21ad45e610681f522f15e8679c820b1de95e7e10681f71e1946168c28f6b1df607dc7895185a30a44e410090dca30b07d41069184af3b09f458b579b996209f460d579597f20a045c951e7af2a3cd48fe83f723cd5e56bca83ef07fa3cbabcacf3907e247aa035c04900d55cfe1a99794a31f1f0c7f44f19a31e3c6294ac3cf25525e3cb9f855b25295e6685183f11dd5463e8c78201041a438a8c7d15d03ea463a943d2871ed63d841f78f66a50f5e641fe83f7250d5e6694583f125314ebe23393aeae7f))) (q (ReplayFast.packedGroup 6 0x13260a084c90ad5032e006934c818b03140b380ca9b2f0dd4089881a9a1f1244b7e4b63993a329429c8b4a92eb13bc276906692e725cc5bf8b5908f62d8a4b9cea11c6507e668d8d0f03f2365a47dc7c10276160c6d3489d813e5efa42cc575080a155237dc09f289637ba2aac4132a36155225bc431113909961a994730272216208cc4b716de099458486fb16da0464539819312e625dc5a9808d0926162c6eb88fb16e216ac3df890711760d8c8ed929f0dfa4cdc109816b018523ee3ea97df0ce24e64a0886f10089099637d8b6d0faa0464539831f072609946eb46fb83521becace8b088df7046425b8b6f035207bc53985f7163609ec03385b70faa0de4a788399274a0d945948b3703860a4c7868f292cfe603a25bc7d50df62db40d48975166e4f8c1cc93a5069e0dac1818b2916e20a4c3de872b2802216c42b885311f654fc5b487050b9615cc25b87569acb1e4419749758df6554c5b646fb823229cc0c9849d0f86375c6b289753042021ca748b1b29b22cdc08c8a73093a0d5c6eb87c30df5375e1b5836516e2203459b4975823229cc24e81931aca608470488b916364ee4a6c8b3702720d5c6cd49718fb20e4a419c73510651bf6249902a8df704e49f18b6d023229cc24e902b16a50b961b5982684cb124c5a9422bb01a4dda0b2c2c122150466702959f16121f541328227034a25d44b88dd706c64f641b293a527562cdc594830302721cac149832f10b6215c42988fb16a6387c5b79465163608a40e1822b05ce0b943c586fb0dfa059408c811726b22084b4b81010011387e3de925c84cb0994708c1a5274909961328e059c2a2dc2132c1a504ca0d3c6f8c7d5072d09961328b6f1be2375c3de87d527b20d9459b95cb0cb62d4a6f8c90311f622f442b94d5166e0d949f18b6d2aba2d4a6ebc59516a536deb3f86b884cb1f64a8083032a162ca41b28b3729aa0a4c42d885d10a6211cacf8b0904ca2c6c2fb8db716da11d4406426583860b94173816d0f2e09926dbc687299d36be2ed85e70ded367e05886d32c7d35962c58b529a83027433e88f72976032269dc31b0e0e1c7a685c9f313e2009a4b5c96b12ce009a683c645084530165a08309188d2e26b2a818c94ff1e9c29948f191e22ef4609827d191923c693b979517a920f641596dc906340e491282bd214d20ae2f885e30ce91fd62f785e10ce91a7e2ed83d48c7b06e4be345d1a6be4cb2274c7d1063a1c7a026c70705f90116a0c86b2800701142748e111be201346db80031caa0dec3db87a506fa0dfc72786b30d36303c1498c04808b01340018044809b367c6f8804d1a8217441bf837b2bce38ec0018e55087218e4478836e8ba337c468d81f11b3d0dbe30496232c8d0a3e3fa882a809b021c12284e91c4a342c6cf40039b3e000c1bd837f009a375c3238243003a342c1bd837d054901366cf834f044e09340438d3a800737c471282471b6e375c68d81c11a0e0dbc72781fb0006092c6a08d9f043a587c0198d130606387c411882700a2013c026883b109638dc47293fd1c761744338863d051a0a3c34f8195027236ba31ec0b5017e589c72045d186f60de41b640d588b61082001ce251c0a37c468d8e4f03f638941238db71bae035471d88e5107a20ec41888231b3e000c45640d5ac3e021c6f88d1b1c9e07ec30e837b03120dbc0bc837f06f2100cb058dd71b6e2e1c5c48d9f1aca00cc45685d110462094028804f009a20ec3f08e37045e18f453f80d508ea116c0ca8139096a2e3253fca7f0c65387e6eb8d1b1b6e07c40e74e05849635026dbcd1b04b2375a6a9d0c509e6137c9644d2d8336067c53c48838682394a0dfc63b0cc506c6bd48fa902a63f5a0d7ccc90b1a3312015c02b1b6d037e0d88ef0805716dc2de802b01be13941fe8d2c81bf129c743402b805638a4726803f310500ae696802b1cea387c2dc85bd083a107c2ee93648057220c753860d1aa600ac1028e04805701c41cf81bf006606bc90788230fba037c0154883910639941f584e49107220c70fce1f1c99220e30a8882837f16ec2de8049009606fa70fc3f709c9037e07080df1c3e227c74a58838f6a1e8c9a686b2b1031244c10587f8c265772c3ec4a90bee12aac3dc03f0129174603781cfb0f6174c2e881cf045d61ee90796291046175441d822eac5358a4907587981f62c42bb8c2932802040cbb8885ab0ef57a4058980cb0df61bc5e6587586ce5012c39c175275561c6382852ab0df1514582586d8dea1bb42fc586b86fe1a3c3dc58699d763b3c15f8eb6b0cf506435c58658a16615ac31c7cd0b36171ac29c14530a561862f686f6aa7354e43ab4391834a0e42c2fd4c90711617639b85f9083215bac2dc1470e7e0d22c2cc7130f71594e1899652b0af18541da5839874e1844c1c585589ea3632c29c141004d60ee276983aa997532c1c35851aa2a0e1abecd7d90bf1613e382852eafdb1f34bf6584d82ea5f52a2ac7d328a9612e24a8a1ca963051ca5857358f9a166cb9a965a8e6f1cdc39d85f8b09302a4238584780820ef26e5c00d1b95611601f807d0129610e2768e4ab08305f4297583f8fa6171ac1ec4f51a1960ee27a8d86b07319142fc55ffabfe12e2c1bc5b50b6201d431f8416b06b0fe41fd8d30b0671f342e358318fa25faa9a1c7d32fd538e637293428823) (q (ReplayFast.packedGroup 6 0x622e18d870705fa05d49d258898bb6179c0225887a65a5502c3bd87704e549e693c916105864a72c0ac7d1302a50d2c42c54717f149b639997e109a545268a4926d0592429ab01d60317a9620e1458bc4a2432f4c2a38b0485730ae41688ea085730ae482282bb20650ae615c82d32241443e89d910f058240da954d541255209d2c30c2352565603e3dc85632f7d5dd6bba85aaafbf1844a844bff86b62ffabe3c45b1fa1487e90f8c1304f62aeabdfc6d309a5588eb118a86ac7f58fc5fc57b989461ad2bd4c1970af25072bcdc54716315e56a5485a6aebb0ce4128572f8b1a065ca1456fd97f62edcb70c29303221654b7056778fa61c7a81cc547289d0ce63278339048526662b1851a8b0b26644c98585133d20c681c8830acab26844c48281131d2e6e1898309173558fe5488283172558be2a18a90ac4f190432187b8ac472ef413f8b8aac3f263c48f827f1311586e57e828314c9487690e8396ac17176cb0d56038d2a48941458a86aa631c44a98534ba6960a241438a6cab6f1844aaec6cf0ded54fe57d82851969546e1438abeaa134fe42fc864704e54e669cc8b10a9f332cc654cb4f0a7a32a2a74c7072b6d51b63e4871ea8971904323946aa4875504b679242a867108c41a53fd850e0a1456a5225957648945de424184821a2ca3553e5a05603d49af52438cca09c2625cc4b0612490a9eec54319f94e6653d828516994d2e5328b0305162c42262c4c52593047cc2752b386da095294dc09504a949de38f87c90ded451e36784d28c0350cc30091470bfa451292ec6eb0de217e2922c49d101934ee3ea8d3aa4870c145a65241a65a09d291dcae717d20a1464f523985120a2c5df4c6d86c631b234cc6992535312e5978313189548de85384ed214148ce27984f121a548c6b978ad4a1c3189c38283d6800b096431d90e1000a08ba917c43d08564aea916c707060148a6bcd8c1504fa327a913c7d130cd486e90d827b04f22afa90dcc15050a2a7a8edc5570a3146262878108811f01c4047511da0820ae488e50dfa312437c0fd9144a313081c0f891888ba317b42e848f391e6486c8ed52258512323290fc28504f22a7290ec17704e9486e13d8279158d476e55382851839470e05480a3084146ee3e586b8a3475d7412a4b4582322d128bec79f0f5e1ae288cc671049d44563ba9716a2271f4c382871ea2231f243bf87a71b9d43b60538274a1ab43541db50c5832e15e420950798922162c86b50718fa65942837d86d2fd540ae38896769e97470c15e9066906320c48a44f458aae47c2720c23d0fcb1cf41a645d184724cba0e8c5d1281d00c6018844b23761f948be81d11c82344c8884e4183a2112c2228031244210e490f8823107639048d195f30ca11f960e88439089600c490f844524420e84328c3e724391766326855d08450e8622d980c865b3f3ca23841e83a3112c018922281c31574bdc4031889a10e401881d1065a0fa4070432d865a41d4286924683a30f9c070c031088a10e422680e103a2012c91d982920e50746837982924510386919982920e1012eb17845b110a002c006960307a500c621c84450062003402580f7110a18548628ff92c5e42b2025c04b05aa0e82025c3a10c0a074402584ff073a00c426b84392232445407086c10a42021425e90ed0fca06cc31d85d90c3644721d0c1d10096142c1f3924e81ab1854442404b889a0f9c923403183a2111421c844d01aa17947a2803109fe48cc91d8651205500c606a85e508720e8401892310096489c328cf4b2695012e1f48f4480633d1406a85dd0bca074421c844d0062221400583e900960f4c22d92330a1648da025d2290a1648b2018cf4501c203540e884d7006210e436082d520f24454889865121da06cc037804aa0f317742f28885222a3d2e005845b07a50e860e88445089a48ec285924105aa445a025c3a10096148400488a109793d160e8844d01aa17747a584ff0a163d240e4888481ab074422680d51e8a3d2c27f8f489e8b03540e8907909fe113421c84451e8a48c4210845b07d2489a83cc44d0872111406a8f452466108422d902a81ab111421c844d01aa48cc91d842108b63d2c815c3e9245103560e8850b01ee111485681d10a1640ac44281c907d210e483c82d5246e03549165079a22a0354889502b888a10e430a902b246e4904927962f20f140ae222843905aa445488b962f2055431688a82d5246d41e61f3922ca05744741f3911283a3074400783b683a341e481581d09e1b185437b41d19e1a03dc32a8087076a615c1db81d107fe490a815d0c520563c3421c8ef107fe48d2862cf0d089a0ffc9235079a05610e422684f509be41e48628ef130ae48da862d857249541e6c2b9244a057177c1da4f45a47648bc9bd92389e1b10e4226832c9de3155c269432d876a0edc2ee8f4b1e8a0034196937b1e913a9e15f82d105aa41aa750cea1057a0b3c90d4ea1a12e0adc83c4e958b0e2422743d46d018939d62ca94911caa19544059509049d39961a994729cab04e41ad815c9ca7160c9594e4f8bba6182726ce4d152a0a2c5e44e4d850e0a245644e4184b24f026b8c2591ae138ee3a1836c9c6f0dac1cb4e338b7653e2714c4d7021213e2712c7bd27b938162c893e49baf177c33a4167880a1cb409e944d0aaa22ac0b3889108ad) (ReplayFast.packedGroup 6 0x11f4c4b880b1022223499b88892966030c1ef845088ff1d0c23687f50caa27cc2ca83a5074e0ea450389010f7e065c9e6892d011a124ca48841313b222e4a5893b9312511b61d2846d0f36240423f93cd1415240650381970f7e27cc2ca82ad13560e9c1d489f72d7a104c45b88b9111a4ee4465945929ea280ca5889d91caa10e4ae5479b88da281c0cb87bf13e616543a180210746004c1d383a9125a025424988ff0826169c45c94b12772625c4ec447f88da281c0cb87bf13e616543a182ad13560e8c1d283a7075219f432d849131024fb445c88cb2b962764a5885a725c60f74967446d93e60ab44d583a5074e0ea423f835b13b252c435189f708d6282ca51846d12591a8e50189f30b2a0ab44d58453080a4e9c45588912dc6516223fc9f300420e8c00983a708fe282c35190252b7e0252351c2ad135611ac4fb80a113e6165401083a300260e941d383a908ea129449680950326023447f9007080a280ca58859913b227f4c4b83ad1022401499b83e9018511ae1d283a70d0a127c235447f855a26ac1d283a7294624b423f89f708db1284236447f855a26ac32d867d0f7a16541d383a928fa11ec50194b113b2387c481890111262374a5983e70d450ab61568929312227dc49a8a0708fe0ab43cd892907520e9c49894b1140604ec5078729126a281c3df8363032e5a144fe8583283a551c07b86df282524d61568dcd055a1e6c49483a9074e24c4a588a03141e0d8cc4889f7004a006c0108013141651f46854931855a1e6c4948a0f06c60db4498879b055a24a450783a3074a37344f987f51416196c94983db251924c6156879b125227645079891140e5af44064929834a37c40d2801b0bd256749d281eb29da09149c44925848a51aa3cdc2ad1c2a27fc15687658f9a069c2e5859f13fa15144b146ab9d4e3a8222ac63901bd0dce17a81ea855b4394355879b0ae662442f98025074a0ea40c9845529b21d9415682ab125224944e389bd0b6a027c1ac80fb06e604e40ad880b0fd6044408a852d139524a6c4589d4855b1d94a6c879b312200942f982dd055a24a451c89ef0b6a5a7a494c113032615cc494836301f60c24498815f011a2772498c80f100e0194099481982260dd440c955e9253064c2b997508ecb1e6cc488765013e25ba3b2d4d90f361d944ac89258be60094155988a8ecb624449294d90eca04e44ad49258b6a25ba3b2d4d906ea064c4c3895b0eca05c442f829328011d962f985e10bde17a41d283a90222046c296897888ab4394010801306d61154338929a88ab0084009809521ca1aac3e7836b072e05cca6c97f70f3615ccc4883a3074a0e9c1d484ad124a28c404690251ffe404c80c86550eca15c422a835713c111560468193013e101422a8a5514a21f0c99c83eb27d924960c980250036008400983a50752288c5098a1f13ba25ac2da809f27b604e429e88c11432365cac689c28f371e6c4a293e3069e17dc4a49891126a53641b58929129a04e44f287bd124a24e4b428191123924962cc893128fa25023cdc5730f3625243ec94d912522794492942f032e1954338958b12992496c48976a8f37065cc4889350ae619ec3e18485082622e445e93b90faa624449a85b5074a0ea4a6c8929123a0dcc09c89e50f361be44f4988d072e24940ba86ff0a6624f24f4c34f2abd27961d383a90e461cac396894d12821f3c1b5969d0ae11aae87286ab1bd6251448e85432ef224e24cbc43125d11aae87280210026025435546b7a2d2446c15a91288d5728d435b989107460e9c4cb86ab0ce20dac9f184ad1462023480c900920411aae32a87f529b21a1c2fb89e5069e1aaa4f2c7d90d0e53641bf85f3003617bc2f494f112e205cc0bb817b2a864d5c3a098068d57064cc488a310d5627bc4f089e9294e289c4f281352a8528c6249847d14611aaec4886ab146228e4395972e8d5704e40468193074e289c5308595312e1cac80d880b080a215c52886ab2a85289e04683a3074a0e9c1d4858b0dfa406c813900b202a1efc202852109b629645268a410e0a56124cbca350caa624450989970fea289ca6c85f713ba287c395835b090e5cba4cbc6b7132e009400d802100260dac4b5810500c6505a51ad89107460e9c47f8a13146a288c24494d9313e2774513880d1bd6287a51ac3a3074e23fc2fb87d92706287c23a94d913ba627c4068a268d6f520c51a8e370d6e091c3fa94492b5305dcace46b7b1220e8c1d388ff14461a1cc3e86b69c6f5364c4883a3074e4f8c71b88ff04a6289c50989dd143e089c24388609c6f1fd452ec31f12e128d6c4883a70f9e0dac71b93e302e6550c12a867114ba295451a95a91445520e1d183a72906627447f8a27313f0dac12a589d8d2a626c3fa569f852600940098987020a044c07d83092d3e414ac4dc31f05c962663e783672d3a5012a41c7430d2a62441d183a729b21fd447f89dd14261224b4a880d143d223ea41888f11c5401e1d183a5074e404480383dd203943964f9892d00420e8c00983a5011a02544b1806521c9625e0468e54b12b00840098094ad0b040c3729684b127280c1b18dc093ff281c29d969113fd572e1ad95ca8b4302342d058918d220e941d380b108e55a463829690b11f49ec1fb8f5aab47568ca5d82608f0f02c43c355a9895a56a2c46c31b0725))))) (q (q (q (ReplayFast.packedGroup 6 0x26a40dc8195094a07144dd87c106c209342738087136a26b44f28e75134d07160e284a5121d139e0dc824f049a19540438e52894b26b44aa80131456071450789b7094a570c3eb85f50376008c2f185f10bd60044338859f0ef2166c9ad89b1021a0ef44da97d909a626bc0818831080a42dc27390ae941f0714509803b13521f1c51a89bb124219c44d396dd0272021c50796d2946b1d0c4aa4a2bae4a28ac4aa4a318caa5b724aac9bb00760db44aa89e5136928ae0e286712db928669dc88670705284e0e285730b1616544db89bb2b8626e633897252db90ba69519137057e485a14ac7331169071614a81c512420ba44d34921837606e41b4941a85d300ec4d4835d032a26e43e28a0f070e21b4409942105d226dc01d89a906ba06544dc87c5141e0e1c4368813284204e4b6a80870046178c00f85f1002226b40468449086e2484b888421110a041484d49a58e661e020e2c9a5007626a44dd8361143221b4432881310ae25544da89e5134e0db4a008a1301ee0b040e24955807626a409d858313962552509c03b13520d840ca813902ae021cbb14a0f807626a41898954934b26e450789bb0dbe00ec4d485f50376178c0db86f706be284c4db87d3143221944338857119628ac4da89e50b32269c2e59401052605d491689a49457160c4964a138dbe284a50cc03b135255fc4aa4a13807626a44dd835f0b1a4c944d64a0f937228641b48777134e04e401d89a9141e1f144aa8a13144f021cb6e4a238922287e2c59462943306ec0dc941b134e04e44dc8a0f007626a43e2824d010e2554509c03b1352065407d81572772219cabe4a0f807626a40dd81b9069e506c1a889a693130dac487c1b9223110260dc83952e4a0932203c31b037606dc17d82f90f3e61ca1cac1b91c2a542c415824e85d3162c4d642979aca0ba201dc02300222554082803b134e06ec0db829706360c7c4d28989052603ec819904903e2414a14bc1bb036e24044d28309052603ec834403b80760a5607d8954838b06ec750913a807706ec0dc836528360d140b9817f03060d1c3ce8395038a26ec50781b702fa1e9c18089a506c627944da8583007507161bc80110d7500ee48781bb003e06dc0089093212e41ac81b904b0bb2362414b8295135a423c18f908d080e10244c4803b0c1e0712507c3630376008c0088955020a03ec753903693cb051c4f24a0b834e23f2503c98f131226844c6835329351d7638383208eb71d743c4875a94071de41b287410b321bda4ffc6ad0d5e1b2a4fec97520c127de381862c870b1f04779838493e7289450e89f10b1a2422361c6c31ea21b1c7cd43e187c20fa41fd92dc87c33e4c1f08f8493df06c4a1349e98d0a5eb24f2c1bb03721cfc1a649e3832a064c49549e1ae4a5d8a479c8f32e9927762b8856b0e6616aa4eccfdd23ca112c8fc49d5a47648e4a8d8a8a938748949fe9602936706541c149ab8f8a43ca4c3d34b2731260e24a847b14e125fe00986ed0dea52fa4bece172fcd25e603295b092ef0fac930421d863e08724b7c7d1285d258e78b8f1b07ba3c523f7d6810fde0fac8c3495787ee46c24a6c70705fd24f639a8369282124e69918ff2923b481425b91f68fff4b34806843725751fd67119297251a10bc95041678aea11e40b3479b8d0a1aca2f9c631092e4e8a26cc28928850ea61ad941e87475cc445c4013ad22004a012d68310b5008686090a109be4b1a00dc2871211004e00d80250746004c1d497770042270a156c4d9213d008600d977912ed006eb4882ad0a76006cb4889630559006e01095bf312a006a010d69100420ab22f7c4a7096217a605484728bc31f04ad8401b8bd2178400d89628bd314ec2f0446b878252ca1d3c25504a20d9412143a58f8a0a04354401b8bc20e941d3802108d656fc4bb8599003614fc4be896f123a0f04202808d202100863e989770b3e16643fa801b0a7e260c4c3897d0cb626cc202896f312259444ab94a31239006e012801b0042004c29f896a8bc35a44156c9c3055a1e6c526834f0ae6178452387d30b32286452189ab027628ac202947d274e292c45795bf102a571c49e45e1855a1e6c526834f0be617842f785e912f21ffca0986df033a1efc2b983a7075203ecb438a432962278c50c81390e562034bc084452a711e6e1d183a90ef225fa156c573129a0ab449c879b149924e62f985e10bde17a41b0897901f655fca8a893893970d84aaf95152afd25364a693e3148d271ea5885a6938728ec2f985e10bde17a42a28978937b19f486b49778a7e14dc4bb49b3874a0e9c1d492ef0a424b6a4d5d8912ca211ac4d9893d2946292a4bfc7ff0a31258e29f897e92b719f4140849121ad2566afa97c2929b17cc2f085ef0bd2151c4bc479b804a0e8c00983a90de61e6a4a4c405274d2516383871a928307d40f88f2892730e9c1d494211262278ca588a42926b08140f88f0e9263065409d815a925b1ca43e087569253060c3dc49018e0e0bea444c60f279520463ea93d88fff009400981048f37041428c47658ffe1274a6d46a38faa0e4a274cd63241d11fe38384e888db1e9c3ce871a88a31e9c3bf42ad93fe0ab4507876521c90ab63a1846d0fea11fc15695bf12590ab61d483a708fe1d0c23687f508d627dc35194b113b20ab44d580a10caa27cc2ca8193011a) (ReplayFast.packedGroup 6 0x243c1ca81f104b61f340dd81b9283600ec12b9763049e021c32a9767131a59544c789a1140e04e43e284751b4e15cc98d42df85c20e540f881bb0372506c0db821f131a0d4c4c74295807609e413e8a0884bf1f34a73425b8812096c0dd81b903e2506c12f835713ad097e1ae825b837207c412d825f052a102488c89bf007627441408a2313810a5612f81bb037207c4a0d89c5052a10244eb4295837606e40f8941b0076243c4f582811446276a12fc25b13a606ec0dc81f1283600ec1bb81b713ce273c09c89bb13c2093c1ca890f0caa281452d949b032a1f1433e8281306a45cc12f82de84b706e401d840704b628144878a5b05021f14bbe8a1d037606e40f8941b13ce5cfc2b985910b0228f414a8a4e864f0e0c181890084b7101c12d89d312b60c9c4dd425b93a600ec0db860704b6097c8b946079392101c4c985af080e06ec0db803b06ee243c303865513e209e40d1946910da05c4088922c93e300ec50489f1032e19f413e9078932700ec12b898f121e59544c9490f921e07c24e9c1f113a6541c4f049939342288c4c949d393a607c401d81b9142628141a9824f233619c41408a5a9427274c0f881b92ec6093c0438671142628244f88139032e162cc4088b927720d5c0ae4a13810e0d4c0f8803b0bc606e4008919b05022884ab9858b14a646a43ba859d235628fc1de84f1234d274e0dd81b903e2506c4f3895b837606e40f8941b13ae065c0dd81b903e2506c01d824f0caa19c44ed89eb0b16256a4e6c58d0b06293a4c2c86d070525562c1955e878f1c8c394872b2d71097643293bf10da0ddc04e819f11ee0b8c0b841f183e209741e1802300220f1c1ae8105130a03ec4aa43c786060d7c4dd81b9049e00ec0dd81b7078e4c7c15f90f104b243721e3d64310ce232c3e0865526ea0f1c3aa4955807606dc0dc905720a2096482543c7837606e4391872b068e276a12ec1f1081206ec0dc8a0d078e27344eb89e5068a25545008135137e16c44e984090076008c0db801112be04140c880fb1032415c12e904a93a715fc4f849c9837606dc4e449cd881206ec0db89c5137e272618e8900938b0a4c4ddc03b037606dc0dc91a1237209648bd44e7b06a38b21e3c40906c628320f8c409078e139c50689d706b610244c781b7137607c486e82051e2507c601d81b904b207c487849bb8812263c0db8bca89cf0f1c204803b036e139c13c93d31795139e1e389a3131a5d8c04387c11326065473a43c7878e268c4aa89d30076070c2048a0d04f206dc1ae9172878f0d8c204803b078e26ec0e184e6878f06ec0dc83470e4625544f2803b137e27344c58279032a160c1e349bb836e255420484e7060e0c848c044e793ca263c4ce87c1032a139a1e3c8fb078e53424dac583143525560dd81b703720d1c1a287a72ccd18f618f86a2894b04e4b4243c78caa5ed208dc087146100ee01d81b7037253b408d43298b162882170c1b70429046e08d803b12aa129451584ac823700ec194811b2d1a26d451684871456251a08dc329142600ec08d81bb036e06e4b4695cf04de247c3d787a9012e05fc0bb81852aca0d34ace892b124e248c4dd81a306ea0c1414981392cc221542c38579127624dc05c893e8237046c1948a13007606ec0db81b92b9e09bc3d087a902fe05dc1a682e1131a263c1cb836b101a268a192c53113910b8601d832902360b842a3895e85c306e40db95a904dd046e19485af007625540db81b90c7a046c1928a352b9e09bc3d78677012e559417089c4864b00ec194863d02360a2c0dd81b9237a0c948ce411b945a28ac1a9809f034206dc0dc95cf04de1ebc33b87a902fe0614ab289d102360c344c0411b8f8e0dc4438966110da15cc449845908ae0efc20185310ade292452986ff02360f1a31ec03b065218f40dd81b70372573c9c8826f0f525aec4f54a2d92aa06dc0dc9391146518f64aa828b0c7a518c51a89df13ca15e45164a3585165f0231ec95503720d3c31e89df2ec6093c043865529490ca6252803b12aa28bc509899f1456296c33d85b5037606dc0dc968d2b9e09bc4a189b50f5e1ea404b817f02ee55941a689cf13ce0b84ace8a0485c30dd40dd81b703720a2c3e2819f237a46748bb832705bf0ca416f82e127d128ae0db81b92721284e01d81b703724e4401d89552d1a28ac50989b5128e121c5194a13837600ecae787a9037206dc137817f069a1ebcab2968d2762284c144892712460a4c49a9116942706ec4a389eb13a2284c4c04a2b80765a3425281b714b6250c14489b52761284e14980631e8d26d6252803b12aa284c4da89429427129401d8955093a12245174a0fa22e449c159903c937724ac1a98926936f5034a3189b5890a24ca4d8c58d28c525f60cf87c512f918f60dd81b9068a0d1c0bf87a90c7926be0468932935b1cac2bf8405291522760468193135a19ec04f889d1c4a28324d6ca370d7a27d24d4c34f135a0da44d7808d032626a451b8a2d11f627d24d7c933129651f449f49ad935a24cc49f892b124e16044f1976d28e126b60468193135228b44fa89df0b021f14b9f49a98cf6027c44e80c7140253fc3fc49a788f61254499495581621a4431e44a580765a34ae781b72a8206e49c8826f02ee1e84ad243cb842a087c4c941c5803e17c4008849f269a10841e5403b8076)) (q (ReplayFast.packedGroup 6 0x224c9df94af0b824f84131804927ee21043f3839d1bde2452028c1f1069e00ec0e2822904ba03e402889e713ca0d944908193149e281452f872904fe0a644e694d10caa1d62028c03b013a07c41a781a10202037c4c4836513be27b433f858d120e4cec45b88b9277e22349dc94f5295e0f1c4c6827b2ae25114044808b00a10f1e0db821c80a3244401d81ad036e01443f3884127d6098413d821d1319037e0d085af007602740f8834f06ee244c4fa89d70cfe27944908a01141a04ec2bc89070f7e0f1c06f94a6820307c41a7803b04fe518c2c6858b0af2276c4f2892114ad037e99d9547116e1554bd48639118e1b8c06f40f984ba07144a18329124d037e3708d65081a040407c861f01bd0ca64f2893f0af204ec0f8834f06ca2484495894b0f8e5984aa382cd2f51097611481c503e20d3c01d837708d609744998943032e04e419485b5014224aca34946310da15cc2c685790b0e224c0b8894b127e24dca7a94b30a4a1ccc201948512750976235822904ba18844c486bf0ff64cdc9dc88bb03e20d3c09c89072e8a289235fc1a100760274063808d101a2892310c32303e20db44dc8228864f289ca50425d88d608a40e281f1069e06ec0db8a2f03261afc502825d14be19c43ac89cf064e00ec0c9809d10da200431080c68eb300ec04e81f1069e0c141c1886d1002289c063425d838a08a42358a2f0d7e281409c803b0cfe16d49f782990f82219412e95d28d7f245c4c48a5f009e18860468a1c88d7071401d81b708d609ec13f8621133e08745024621807611ac13d8229036e18844c4880d043a268a310c03b08d609fc11489b9101a2832235c229038a007c0088943065211ac857894a88d70c8c71d81f086532624406894a853307c41a7803b037606dc5028a2f139e1f0481597c3148a21b4449846a8453071452d81f1069e0a641148a6308aa2824194946288ab0dac0f8422983e20d3c2c6946314120d94114429983e2181c1b5836514c608a640689ea838b00ec0e2894714662604114860704f60e6418f89a08453298c4a3891908aa18844f5804f011a2882027c139032616d401d809d03e20d3c1bb81ad018e54143fc87fb277e215c44693b904c25114a0094f51caa055c114804f0532160c2ca81010fc62204af8462186ca07c222aca63128e064c01d867f0b6a24640f8834f06ee0db450489e50f824fbc52994a110da219443387290b060224045881310c6224c9df88cb118e1d5c3ac94af26b251fca5994450c421afc22a4981838a07c41b586071412251c01d81f1069e260418989b310da200403285c0838b007c00881c5215f19c4501c0952db90f2e01d825704f6587a0e2c5e30bea439437b87d7003217ac1e981c50b8e142c72e41c5836e0f2c2f197250be2007c21085f50dee07142cc96dd0b8a1f5c2db81f10bea178c2f886ad215e0de4a058a0330b142be0f88655069e00ec12b81b7043e08544d190af2c3e26740ca957a838b00442f188852e4a00ec12b81b71bd623fc85b81c4a1cb06ec16f80190bd60f4c7fc80110bc6221486ec83107be44ca85bc215043e587a857c1b7042a263a84fc67d1355424e30896aea11f016494250798f8651d2837c08d275141ae05897ca9b1f07046c79408a0a31244b2f44a58e561292825c7790d9e5934a025049abd211bcc0645558276065c2aa5027893a0684a01428f817600bc14797aa8e1314ac9bb87090551409619d836ca0371ccc3bf50198b26336a809c67f2e3d40469d694b0a0171ef432d955aa0131ebc3d08718a00f16642e581750171042e02080eb0a0e042a7ffc6232f993e16188965e8027004c9134f1b8026542278bc0132fbd3c4e009925c9e1f004cba14ef380266222753c0132a89174600985d09d43004c8374e91802661b2746c01330b91cde0098736808b004c0224e898026614a742c01330cd3a0e00997f29cd7004cc0f4e67802652b2706c0131c19390e00994cc9c6f004ca5f4e2d80264fe2712c0132979388e00994aa9c37004ca0c4dfd80264cba6f8c01327a9377e00993849b9b004c9db4dad80264cca6d3c01326611d6e0099334804f004c01345f9802617e2216c3612c8653243ad429790d221944298857052d02ae332832d085a02aa6c0c74b0cc105960b290f69acb06ec0db82d52a91043e087836c9ac71c141164d4b8f521ae2494c181125134b60dd81b7245927262ef89c892fb0a2c4be49498afe25221d2c67d07490a5614a96549a2f0da4a7142b9869e0ae247dc36111f52f7639992f29797067cc0b4117822e5fa2530c27b2fe901ee03d96f689871c242614a598faa62320fccd1703f129560d18d2c94a3067cbf345cd893e1732526c7012fad292e3e397a4949360d46c04a47b06a37f2521d8351c852906c1a8e88947f60d47424a3db06a386a51dd8351bbd28e6c1a8dac946b60d46a54a31b06a3a32516d8351cd528aec1a8e82942760d47484a078026095c01d942a93e3188c94a49e186b65e024e9c7c126e927460cb941c9393179cb5f49c58b065a1a4e0c19128f126fe0cd96528987179c26149bb8366399a42ac37510a9264e2c88bdc92b71894a18490f832a5ac2480d4472c61181e01d860704fe0a0c5044607ae6600ea204c0a910690e5638297e083e307c44f042df80460044082425b81f6246a0f8c2df05c2) (q (ReplayFast.packedGroup 6 0x17c42f68044873b17742dc85bd2786107c9b2839d1cae11346a2439d888e11246ad43298b6e16e420a899319890c9e38187010f5e399cae64325876e0ed4005937285c7162448442df8d2216f41bf8d9e853315744cc42638dca164c3ab425d8a8215145ac425b9f760b5483b421d8f82165404689be825309fc1428b9281fb57a49bb401f8e12047c2964019aece007c3e880190d0a06dc10a80fc8237267c2a38950820f124c2c4946281f30b5483440df8e52160c1c2404f8276255200fc0df1236251c00f803b004606dc0089767123e09f402781052779037e06f8607003e06dc02782e100ca087c4a8404f8376040200fc03b009e007c30380f9050609ec1e389a081f3181c01d894704fa0f1c48f401f81f2013c00f81f100765d9c48f82791256101c1b289891246246c493894b03225c6207cc04f003e07c401d81a104f65d9c1e5840706ca26244c58951131a5c644d1401f8032007c01d894304f65d9c4cf401f893e007a027d76701f2013c17087d900321a1407ec9510d72127c2a3899e809f0b8400c80f9009e247c4c786df03e20d3c07e89a30f825f0c43388cb020e19543aa87290e5626744f2898c820f00ec0f8834f064d03f60f8834f0eee1dbc9ad849f133e518c379858481f3013cbb380df05c2268448f80f9131d037e22a80de80a3108c239404f88ea013c00c801f03e21f4c2e3877901bd007e0f885f5003e17c434287d726b6424c2e393530b3205dca19404f88ea00644f4804f128e296c2498a20809f013c24e984a809f250c248892e8033013c07e80510032041a080cef52aaa3ca200cc4750032173c4fa4019803e11d40118019002211f42e78d0a80a303f4028804f020203f4027810701fa00ec13f804f00460044b92811b0252087450889af12da041407d8fa8843b1f5c23a80230032007c008847d12d65fb42e38a250ae616644e5813b143504a650b847d1451046e2f8801f084200ec13f81f10bea008c00c85e30022135c081810d077a0f2408d909304ba25aa08dc4750d69041e0838a11090e2872083c47d092628ba080ca3308fa288207ec0fd036e087407e81f102020d9449341018202101c4914101923e00ec0dd81b703860a4c8b8893521b103f64f1892b020e04044a587c1007624cc050804f306a07c41a78377003e17c4210892f08f2250c48d80fd126e166449f8949027622ac4578891102a21bc40d96a502520e1a07ed725125e15cc4a585e30022135c07e83bd0b52109c4f2865513c2249a083c93300a2251c0278475125e11e4c168942820324cc0278475020224dcbf6894308f224ba080c933009e11d40f880230bc6007c2f8801109ae108449783bd08f2250cb9a9725020e24fc48d80fd0b22109c202877b2161014602789a7125e1224508404f83e20d3c01d8051009e096c14181ad0202046a0d6c1a1013a0a0c3e1867d112a223440188df01920ffc354411b80a2046c12d8299009e51846f781ad007602741418263204e0fac6e342638a9e15440d0803b013a0a0c1df87c30b5e00ec33e8377037606dc1f386a92692239c46f86f90a4635e49df811104c60b8c1808324835b096c028811b05325184027803b05061f0c33e81ad1092239c9f095590d5217f40e284350872382214cc29903e106b601d81f1035a0a6651b836b13e906b60d0809d050620040d680c884b7046c0f8894b04b60dac495425b823624cc027803b00a219f40f8834f050226dca3481a321d221b4432886b11264efc46e94f504c20e9421a85fd0af20716af89345119d046e027811b06522034493411b809e01440d0803b02360a0c33e858d21ad06b61f48dee8237195401d858d144e3822080d46910da21ac40088dd0b820ffc1d240dfae4a20f2027c03b00a21a5433e80df009e24cc4a18927014204044a587bd035a181c08d41ad807606a420389230526500442e959d108e242c48f411b827200ec05085b503e20d3c0dd81b713c624ac1c4886d10ca35e49df95d30222098c37c82e30602248a080c139121a00ec33e869503e20d3c0dd81ad0e860dac30389e312560b7c77b87c529360e2412d85fd10da21944098893277e055cb5294f52966098431f861b11b64dc4019829b2065013e0f8804f06d600ec02882830376007c00880f905be04048299031057e3d2c3bb8a02820303ec4af40f980760274141867d03e20d3c07c404f8076014406f8101009e28dca518a10809f013c52f969505c2268a027c5b5032600ec141867d06ee06ec0db87bd0236071409c872b2d2a245c02780872dba195442286a72a06239c37c8d7902220b8c18089ce84bb06ec07d8229a0ce414c15f9030838b5a544f3411b8076528c4ed803b0506101c1708023002204140dd898b12a20a4c07d9052820300ec028828303e20d3c0118019003e004444e8d0b03e201441a7803b0506027433e80f9af8a046ca4e40df80a207c401d89e501be03e41418365124226a451240f983e20da44a540df80a21ef44f28323007619f434a81f1069e0ddc1b2860713c626a406f8933127e24ac2da80a102761ca42c184bf0712223c32c886d10ca218c44993bf118e50eca5982610c3e03e206fc9e5136a0c8c0118019003e004406f8d0a81f31b144dd40df807602743de867d03e20d3c0d697c5293a5f0c32b8089011621b443288131002) (ReplayFast.packedGroup 6 0x2632529d68b043d06262dc934682f305e40c480d0949f1e746a54a4581f6040c5b74a3787fe40ea519c02b07a928be3da81e48b77289c2dd81489453363c2c249cd8ed22732513c0cf019a0632512c70f090928761bf827104e6014c4fa4a1b80a607aa50cc79d0699285607d8b04942344bc88682c120692836190954e94131f242bb4a058d0e095c01d837f0fa2280e7418484940321845d649ff9626151c5fd49f59b1e07aa00fd38b003d27b632189eb8e7217e24f3ce330e1a17e2214c429193232744f1c53d168910a621485430a7232924efc19d14d9276e39e85f885470a8c1a6873f0999275e1bf86d3278d273e29a9346939b1dcc24249bbae0242d24dccfaf1f6e10c47d849b789e613d427792d0936b1b4c1e949af935e428c77583df215526be4d783f707ba3b824d7cedf07d64262387c70f0e1617e24d4c25700761a3c3458e9129ed269e32684849347571438e49a18a2e53024cec7130e2a12124ccd789131f0ffc1f38ec2906320c489983f72075263600e812692db03ec08181188ee31d9c3b884848a5304c44b6405980b214a23dbcf5307ea494a3d2c7a50f6e1aca4c5c75b2559255e8d6898b12ae3c8a4c5c3dd07be3c924c4cebd1fe9260680495cc86e718a41b9496d825e3b724b5d7851ea5257e4ee85a292ab1f243bf494ba282252c77e83fd2289252e1f783f11e0d25263a8903c928f497c16a907a928703a445748b5916a4a7249fc207040a3daa49dd57909f524de7418522926b1f3c90e49338ed616da497c5b70bf124ae2ed81ec924f0bb4afd4923859a44ea490cd8f03d9247e116871d0c223a0a47cc0e9004d059647c816492371854282955c9233040c07d8a72922f0f9c7ed49158cf63bda489c2c9059a442a488c7370ad1243607681268ea30b2416691608e9f1d443a7930492172a9413c8ac491f30b547a548dfa6fa360246dc75b0a59023e019808e919f1c14b4948c58c720dba461c28704fa307a45ac2d5212122be2a882a8884b159c21248ab8a7e33fa212c64d0849227e807838a913b1cdc2b743438686090a448c89105920ac48394891a1060af4908488f828604fc01345298a525482424c50530ad2116069824b250d20f635a881f8b4a034a40dc4a326b5051600e814526c215c240ac31d2a5d1aae355910e9007184c78d47f386664e323f3c59901721e7c2e547e38f9a52e2293c5270ab2156c3dcc485005650923dac05700a6063236dc0f50db658d23d8c33d03191eaea2998772bd11e8e28793108eb302040c64757832a0c4cb1947098842107c326856c8dc71424adb402b8056423a369c02b1ffd1b2e01589fe8d8b00acc0446bf8056589a35dc02b301d1a9e01597be8c4300ac5c4461f805661aa303c02b2f2117d601598008b7b00ac72445bb80565b2a2dcc02b0da516de01586ca8b5b00acbe74585805641b22bbc02b3039072e01581ca8aa300aca7945358056561a292c02b11f1148e0158df089cb00ac9c9448780564d3a242c02b0f710636015818c88d70c0c8a782112f4111560ca835330a2508221dc19506ba28644874429969614d45a34415882a10a45f3853d17c510a62a194e4882b2c245858535161d103601586ba880f00ac84783d28797162c203413d86c25982015c7a31b7a00ac09e43c782765ea20c1c1f5241d04f627283f3030500ae09e8a1500550e76005953c865329a41828a6c83170954128823d06d9060e1ff8d1e82e30f44316413d8ae60e7409e8171081a1eac2dd88b5082905c61a7813d073a15cc3da87ab03161e8c2dc83c7065210341b586f32e121df432a8671048e0f2c139857902e105ee14090e882e33354a4d8c22827b0e742db8171191604f42dc8cd30ae61ed43d5818b0f4616f4194840d02f61bcc3be8671048e33641398c2505021c840c1854d1c01060e6fd817b0b6e0e740b88c8b027a16e466986710eee092c1238cd91d0235242148ddd050e0a2c3f9417b8b6e0e740b88c8b02f631bc1a8813d0b72334c2b987ab0f4616f471787830a9a1c84715417b8b6e0e740b88c8b027a16e46698183081a0da4ad6835d1d1638bc2a68e2a827b16dc1ce813d191605c63d1817b072e0dac206413d8b6e0e7444f843b18de04f466d87b12fc20ca209ec35106e216dc2dc8cd3027a1cb42de8cbd0b7633343da85ad16b204540cd957f10da21940b88d7910ae530c612443b8f56060c1a48369081910a66d5854d1b65109e5eb857717a110569e48b550a863302206c39d0b6e16e420396d719b5101e2bc858d19ad0f2e242857919a90ca61ce85b906520f262c39796878f0e742db85b90b7a32ec2bc8cbc873b0e741e385b70b7a0f2c214842f11860f241ce83cb078e16dc2de84a7086e10a420643c9873a0f1c2db85bd094e0f221cec5b90b7a207c1ce841c87970f1c2db85bd079638fc21d8d7687970f1c2db85bd094e0f2473685a5088635221e3c7b50f461acc3da87a30d720f2c2de85b9078e10742db8415080e38fa20ac3cb0b7a16e41e3841d09ca0fdc69343cb885e10dc21487b50f461acc27284151a8a368c6fa8d1f079609246ed43cb805e22b41f588230796231220ac5b70b7a16942038d4c881b16946a643c7878e17942f885ed1ccd101e8a584a8879720bc6b843c78f460f1a1e4c3c9088210d473643c99cfa10a474743c78bba)))) (q (q (ReplayFast.packedGroup 6 0x57412a815d2a161f4417081f1064e1c5ca88817901a61e9436f95bf033a0c0c334866f2dda1b2c733865503e2093410f980d03ae17d46ab8c810486032cb7947a5894627a20aec2e12b7e06744ad80870122024c122824b28ca5ee4add86b50f4a087c06780cd036e6034ac7840d043e60340db87a52d3256ec1a781ef06061a543e8831f2b9a3bcc38b8a2906da1a043268e910dbe04d40a386012dbe449489e8957195226bc5b18037241e590c413886d11aa204c9b68cf302b9256e06984a32b7e06743e88e3f2b765b74ae68ef30e2e1a043268e910b560944332895a9c7f0b8418f87d12a2256fc0ce83030caa19a433796ed043e06dc6cf83271a165f5436f8db786da355e9c78ca899db1f046ab88ee99532d8c654853f19fe274c6664ca997024cfc2164ca58f0a406c2d142e19f1e0b82636c36317f52d8e5a5853f1949178e29f8ccc85c3178c3e895bf033a2d8cadd942f0d661c5c34086832cfe0b84ae28e91042a04242d58bd3161e59745f34b63a0d2178a506d12506c22d8a2f1c7d10bc65b7477995bf033a56ec3598a0d0e2e1a043268e910b564e1c8e1895b91fe097466248598a7e33b22f1cdb7048e5194adf819d01a605e4a7095112dda128c83682e185c2267a0cec5e3033a1d6e3389767215d1d5633896dd215d1d261ab8c6c83bb1d6c297419d833a07c42f185bf0fa20c9c38b8ca90122077435a95cd285e3bcc34094df1d2216acba3947b043e1d246cf96f52fa91d263e8881b0f4a5a642d681f1064e1c5cae686811de63a4435a94df019e11d4ae2942f032e093c10f82270382256c09a908f0b7e16ac7ff8e71225a1fd43df8413116e4efc8098f890e9221642a08c3083bb32a433485e30606067410f8d9f279a4eb40f8832701260244ac781c11a361954a8581970fa21c5c36f883d08ea1ab4365899d1cce1c8c0ee87551d9a388a41ec83d1cb932a60ce82550bc61f440ce81f1064e1c5c334866f01a605e4a8896ed08ea128c4ce8723195217d4c06821e995306740cb86550fa207c419387170dbe38fa3aac3a30eaa32a271fcffb07463b523aac35d2cc106760ce824528ca178c125834f06060c7c35a95cd043e11d434086832dea53dc0db8d9f1d225f54847966120e506762f197670bc60c7c18183270fa21c5c3aa819d2b9a3bcc3408e91216d067606984752a2205e43e8834f0b7e1954b768485043e1c8c6cf97d5195238fc0ce94290b123ffa3aac7d1064e1c5c0698475069e1f1cb30887110ce232c3aa95cd1de61a04748908e8eab1b7ca8881790fa20d3c32a96ed090a087c3918d9f2faa1d5476ac5471da942de2a38541168942d633890ae8bc73e3c2f150af8f963bcc359868112913e3e70a83209d9b15cc1e584c9211d3b167c78ec508623b327c7c44b08663e3a847c5bf0b16423a84cc33f0499364e28a85351b2541ce29d8541193125461b696ef04a521161ae970a8bc7211425190730022178cb5688850046004408281b7042a2544849c0fb135d41ce3e89073285e1accb3f86812b763bcc38b8e91042a151cb4450918a6a1a9a506c7d1141941ce8399465014e09249c38320a11f161c0d75073a0e636da83bc20522c941ce42286ad0946092c0bc94e12a2241b61909387034a0d940528a2f02e319a43378e830fa2121438b85b72126399c3a080b902e13b5629d8b76941b283435943a38f7e0e8c20948459daa1f444225069849636dea858320908b034c41e9523286a1ad45278db70492092c10a950b06965c2c4224fff8a76151c5aa4ffb8a8e560a4c0c70528d914961e187cb0f4a56ec77989810a4a3c4a115c22b2c013fe6c47926693cf279c2424ff58fa23bca7edc1c11a36548c3da416581ee05927ddd64f05493ede74197e09f6344f44d782cf2de53ebe7418dce9f533a0c685875f09093d2e19b82a69e4b020c20f4f238f6a07a278dc3370b793b561c083209d7b06541c54e8f8f521e0a745cf6b07ce3d8a744d5b909a229a2740c1c103ce363e68d8d8e8d774ab4af495ab079d193674898568533121435d85b90532193207ec0fd205539f63e08755299255fa736d7eb0a0a613a72bce890ad5395689b8f69041a4a7a724c34b027e22bc1a34e3f968e2d2a3aec75d0e2d38ee3e8917d0026184438c4e3387fe3cc22bec1c328890f261e48cd30afa33121e4c58b079138be2c08bf288d711acac845f58bea602c2fc4e2b8e1a18b221fd2bd24ea10fc7f94e0986f60632700c1f11e261dfa6fdc4870a6a14626fac42b2039193632687409bb7376c7fd4dc78fa21c5c3d98dc69be300540f24ddd88da604c2d64dc78fa21c5cc188dc69bb710e490a4dc78f4e16b26dec22b205536ce0f38ed503c936ae8ee8f2d07ee474a6d1d0fb23ba08347964d9fb02a57ea6c0d1dd1e5a0fac8ea4d77ab7608b24a4cf1329ed07f630481fc825f04bc0988ed68ea325243a882cb217d35c638782fc96172c3c29d8b0a9acb558c9ab4d5b8e1e0c026a6cdad0641352e0d283792cf9276e1a6873913b535264db90cc80fb01f42394d45a1ba3fe2693c5b70b7214624f5c7d328ad13961bd848509ca27aa0c3c7b3030e14c268fc7390699342e7418716968f14ec5a34cbd81f62dfa5c4c17d2f2929a639f94ee94c7184436586f694bf04fc0c680ed0699296eb178a6494af5fac1ea498d802a) (q (ReplayFast.packedGroup 6 0x46b6ade824ca3571d8cbd951a98aee27d28d3c88306d94686379871ca33b293471689fca33704ec40c4db78faa1c1c6db519591060aaa8c3c64f0c9626728c0c88316cd45f61888315168945ee07d89c4a2ef418c8bac2d52415412e5378b5b093a2d621bec37d0e0e1afa114c715209505960b282288beb51dc2fa5173a6463fb28a9d15324d20f6c937515387ce0fcc930514f8f2653427f1c7d30e2d28961be8a248e771ceca7d8fe2a297616cc4c85a6a28729347874fd98ce627f239dc4311fb11086b678421083e1cec4ce5141b10e55e289fd347218d3f6621c8fd8a21b08e488645e39ffe178c5ac425d84ba43725bad13f16ea2dfa89fc53927b944ee24290ed06713ea61448fa8841748a41055137894e11cc896cfcf30b6579a892cbc905022e5a88dc6472e2d032e0659194852b41cc14a4fa9850e2b124fec7c91f5125d64ba89fd09ea481a887d10f23d52e161418b8495f72bec13e828915512bee57d827b188544667168274a22f09ec1448c26a21f45d40fb90fca1b3078486c510d83c217e2879d35f23e203f26ebc5ed1bad43661338f16920357a43158900a16f42dc16782b720e942de90c82bd2129424e1af8cec9f97418c88382bd238118b617685510c593f268aa9235057a42ca7e3cfc91f96450c21b8fc69f9710bc2198fca9f933f2489f844922a5412e38986bf1d2136de18d9722900741cc40145558af21552252c3590949098e1b1826292ff41cc4bf472f8e5e36da78bd0731e2d35de3728d7693175ab44c541bf8c1206fa805c501209515fe2bf900a835b12740d64ea7ab9e3a9a2e8c5dd0ba135263e28d48939317b44e44e37a0e638da6fed0731bf93d2e36c8f4aa1171224a305073ad1a0062824c55709fe1774211801d0bbe134a766c66d0cce004c00c85f89b1f07046c74e898c5212124acc19312b120660c888189b6f1e9c9364d81ab76373a6bbc35b2ee135c600995609a9318c4bdb4a0185125f4a4dbc35b2aad25465de8313160918b633780130032399c70d862c913b423c4ad483d848e511a40dd21f2c451d5616782d1211515be275856e8ea326dc91b456f89e23522185d21b0615128e8f790fd05aa4162185c30b177d0c3e3a895c886172a2c13f8b8e823728045e94013ab7e004a065c30f061501ee1848b9c802701ec33880cb0e0e004c44e84a30126024408d81b7215d046e1808215023636b2251c75500f505c609c955e80f701ec0658e1106fa15bc35684a30126024412585a503e236b451381712de60d7464085472dcd05c6065870700260244049824b03e236b4180866f0cd204fc0b88d768947032c38380132a220c042b784a3301a013418187d100f61ab42bb872308ea1954708889d0e2e5f5436f883d12a2206c5fd8bd313a62f124a8c0cb0e0e1f4438b86df00f6195470880132a220134181856f08ea128c35685770e460c04c0697d51b6e20f6b6f8655107a3fec1d1835d29f120f6b6f8ffb28525984a7c481ba0e6360215dc2d10576446a2b7c07b0cd2032c38380130fa2227435c80d32d421a149d68301209220f20aed0f116960c545e2407b8196384400987d1113a206c35a9699285e1acc341868102ba05f4090811d2a2201ec6b88e2282bb1c1cb51830308ea38441be8d2d060260349fd8015073a15bc51381350e2e5f54ae28e9102ba5bcc839854120d905762d58087069e09141b68e89082a254486c909302ba478a4a8cecd216d15beb67830312a253841a4834f0e2e193474885ab0ade23fc8798ecd21b143c61898311161d4376662854716a536066c090cd927e3bec109913885fb0bf4b4d8dac9ae35b440f842f99ae206dc17c4013a1ba43c400987d101960df406680910376024c6d680cf031a4334078910ca127424c5a5510d8e0e2d9c38b50d9a1b22f4a879d093168143c600980cb0376384412a8883215e0db2872c2511106090a86ec0130d6943666458c2504f20f8a866c335217f0cf41274f599eb208148935069802a07a2441c251066609523d2c66504a105c60f18e228027032c1be86690fa205c404881bb012636b4337870f00261ab45138883090905c63d281bb0cd205c448f472183c24d5a0b8c17101961f4417694230cd219c41be96ed0aa215dc390909920d141ce1b1835d196541b61ae8363194141a69c68741028a58720b8c0cb0fa20bbc176867103760df4b768577066e3c6c00b817080271f4433781bb00261ae436894f699ef017471147219fa21c8400e9360913b11fc06545718ae213fc44e4443887e33dc2218fec8a4b08ec1a642098ce21492065c0cb0412404e1e18f8f864e08b2596c313060a2cb2779c43124e13b56078818c940328045eb430b96820c2c5934ecd87965982738c48b2cbd38fe09f8a269b3f1f4438c4d778fa23a0c2724d578cd2247a67bc43f24cd082606582091aed32a6add871e841319a4065822d123e1c140db81f3041128361ae835718d1256e2c8859519ed05760ae9643032a1654a8b475b827e388a170c31f06d906760cd835f0f82532a0aec2791881032e170875b02ba0b840ce80cb12b61f440f883270e2e57343408ef31d22571404980912a1656fc10f8d9f2b1e2834b79495b833a0b840ae950b01961f440f883270e2e1b7c04980912b7e0c0c32a8249043e367cac785a52de6320431a8ca88197) (ReplayFast.packedGroup 6 0x509e1348e42a6c3509c8304e559caa505c4f7821326c150ee10982071e0950d627e95e8a86702345c54b85970a2e9a8fdd1fb204202ec7c95431a7f20dec1b6542b8426081c77e54279dd202ec7d9542396de29cc1458b44a83f0a2c642541dae2e506e323824ca8335d5c7fb53d3834e070468d93d2a8271f4c68553d3a9c24f4a8c9c1a723254d4ea23946b04e612ac0bb9352a823511c7e78786a28707c48a1821ea81706e40eb8269126d502610f831d2bf547ae87e91eb041a3cbaa01cdd72c161844c1c974b08e54ff617695fca7f3582c11491bca7ef4dfc91ad74101ca039c51351438382346c3358673246a450a9fac23326be57ea9f6c35718c54fae612828119b14abe95783eb1ef13416b7f8d049bfb55344228e4d05125ada27ed447301a37f427e826ea7d3074c10f53dd83da0c740f453db8382346a2c2c21f063a161219ac17d066a0c029eac9a904e14f4eb058584a79b5ecc1a65103acc6440c8fe820d1e694f2e4d493c9940e09ca9e3d1052406083479b536b8c6a4dac21143ed87da4f1c1f98f7587fe3dd29e3c3ed25820fd47ca53bd85de0bc41a08929031907de0fb82d11f4607d48cb41f785a208340fb8f1e8e930d743a44053abd20794b3f805308e54ede1b18bc8a7630d8c1ab8c728d271a4c24253a786ae317a9ccc4912df138be2c58e2ea7275bac2554e2b879a38aa9c2c67d0cf62e329becd8f1e1d34be6978002a6471e6c168913c9bcf379c99153758cfa524a9b9c7b30a5d0fb61fd83ed07f23dea853c2cf05a2429a349cd8f0d254dc6246848f15254db630e9628868306341a090c0a6cb36b41805361a192053c8145359854a1b141538ed508ca5aa2944cf6925120fdc94f49938b2616445eb43c993260f222fac1c1265a346c298879f0be9227633e88e885d34b34814843325e106be44e81ae85770aec174456581e615929abc6bf22294af604680c4a497492c95ac2a72d521b12925c34b1c9205fcb54931ea2d31c4c90d42bb857645a415b924a8f671e9c3d787b313cd382670482a8a2c34bbc9968786a07b1b4c2fc48b5916a4af48b082d32079436e219844b25e912a600984a90d69062600b81888f37562486d92b507d64b52254c79b09514d3e0468a84a0332a1c779849917a51d66847901880ff01fc3ac534b802600647c75349a6923b2c1f98ec0a6930fd41ff900ca68f1124c47481b8026206a99fd5e704a54cee5d28309161d4bce38192f2a647117c0c65273978a0d7c5fd526b867e4c8a931c649273d01f603b807c9fef0d74bb04fed950a0d8454a4ef3891e122c548490d9fda2434224844b24f924367fb84471fe51ec648687b096c72d8c93184471de52d8e935927d085e49ca5a3c19314f12cb65b18547168d2cae59685470a760c14595526797a62ef45e885791211498e933843524c53fb69359267089a3fb2107c20f14c94ce64a68306a66723f49994f5f9ebe0b5476d44cd8b7213324eecbad17ae20345e9420f960609fc57e42038406083c78149bb94d2169a46fc60911be483a183c307137506262d1818913b94cd6c3294568293005c0a453338b324f9a96dc61325b54cc630a92db1bd54cbe5ad932594de12245a8412f825e4fd28e6d1cd07fe3caa8fcc42f23f14c8e32787408c4f6034313531f9daa0aa27b8c3ff1ee14c6e02c8472a60b004c25452ad88da5f6a313d601079e4ab431382fea5df1a4497752f38e0a0f52977c0b104ed2c2e58585470a7e2fba80fc015002e407c0154149802a05243da52e9890e4c4292fc19b2f19495e1689256937726ec92f4fe9892e3fa2971c49728c54b6e28583b4a5a301a47955265a6be4cb4295852d0c524542891c5471789251e4a39122a1833b54155444385524e2c964443f888610fc93242ad993a0d4c63b4021a182008427782aca53b1c542db929c8ea356e41b6456f8ade1d42650c1531f6931ee63d8ca106b6318a967d23d057a4572963cfb5057a3f9a95ec2d12eb522d645a913498f70d841a98c7aa07f137427a903ea547044c62c52a188f6337a94ec74113393f66177833503191aae3358fd885730ae4355529b86ba0d8c6475297a16e44e294ac6912e054a4e7e7846ea51b4804245979ea50f40e493044d58a3a135428c52858e3a1c14c38946d123549d639b856ca373415c8f082c123714986aeb9261164209e45a64ed581da3b52938c9a921d949b619087d30e0e1c5a930c2872f392e6e5cd8b0ea4bf2bfc1828b02a2e703ec4e84fefa30e3a4249cd323127245cc2178fee97372c044068b1293770c545cd49b9937226ec21c844b213549765ce8bd71aee2eb25bacb752cb1494e0f089f6a4776184128521b8d7e486a91cc649083948de38396769de34dec2f68ef0939704ec4e5517badf61b44704c0f101da38241534913922643e482a82d523a113562ad84d4964b192421149d9832245ea39dc73b13b10c1e18a8311060e2c9291ac62513f948b627584f320c148a673594f68e331f2438c5227857e48f2912d61b1621487e18a8311168146de87c9055057a46da8edd1db0a39486e3799716a42f1bdc4d3d6a90b6d192632489a6a4032f5424b8bd289f3480427c44cb8996613a900c5572401485607d90609227244c81882cb20cd48467489008a3df48042688164a3ab45dc88351bd9c9e5c5a8d8ca090641))) (q (ReplayFast.packedGroup 6 0x59fc9f38e88836332840d851638b162fea71fcf3f04264862060d1fb018238fa89ac20704263b42897c66b126d31961ab8c6499b72d7c5b7848914e51bbe377875f0ed64df20fdd2dd1f260fac97d400583f60012157c2af05850f2e1e58cdaa2331a3c9294ff5a0e6446273ec79d1cf903ce26880f28be71f0c2f94e2b8d1a38aa265c11f099517ae2f58ff48ba341cc2e844258106109247cc1bb11f1288600c801314411d963e187648b77033c2dd4f1b832650fa2b8c7370ae13776aef8ddc9c7738ec35a419d8626067273ec7a91e3538063e48e0085470d7c73e40f381e60a8a52dca5b1515449e2a18a64a0034caca004ca1a82e084ca218ca1200141ee822815502a63eb2822d07b24b205447f540c1818202fc7645037a5264bba4d2d7392e55251e3e6859b13491c2e2f3870b2d45248e71682728eab0a0c55942c38eaa0b0c4a38923206d251e16382c520891d564a38755225e0b4c81a47b38f3e1eca833d06724f20b1c1659134a12f264c0d745a18b161682833d27924ae449a82bd05722c50b0e16482c30596425a80ad01520520fac7645057a0ae419c16291e0a0af0b1c1669056a2c747148e882d320a940fe76a82a499b75b6466d498393064c92720d03f22c6137c8224a5387f20fec7b5484b80a2212c5298e410fa6184cbd3960b110a0df4005832103da087a529c05110963904529913ca3fb3b5c8f9c2d51de944f6258918b2119294e479831d0c26582c52988849c8344f4425824700a2184cba586751bae22141388273001e05fcb1a8e409097006402886130cd6504c8c584b10ef7014430983b5227a1dec1b4884b0a2e4e3485651ad95ae323c1458cdc9d9f3adc75a82d51d9d271e4e3836ca33b1694a0d97a6a2870c7410f82692d8544f602885a500a2184c8d68613003219ac7d7508da3fa0ffc79a4053a65a1e1c0294f179e965b245144caf8b0216546574e4d9c9a54fc5fe4e419c820db2721d48900a138fe79b80bd1fbd346e4ab920295c30754a134a0783aa390a4b1c2bf2381255e79b83eb23e5212ec1580508ee31dc4b0548459682151c64547b9891a11dc2478ae08f370bc419b84848f03423416a928e8ecf0dec152460f846e281a2c2d0a3057a488a028c05107c50a361bd8e3e80a301441f641f98f9a515a028c781016a01441bc83811c2a0694408831f0636092c123951129c24e249c38e45145e0854b0596c7227a255c307828c80a31e040fc824b02f253843b38051034e464c415960b2862161493640518ece07e43c0879b00a2091c1259359250d0146028821e8c1f44f430786032c963dea028c31d0496538412393592c16375c25381ed0152005400b82a905c20d345348e410f5201423cdc24709fa502494347678f0207e41258179048e1f243bb876706d24d643dc81a7094223f468d85ad021244f43cd82d5135d1ee6943821f063a363c9fe81ed073a20c20fcc7810f72092406780cd108a582c6eb884b12c65bcc0fc8f1703e249842a2820b045249b278bd46b1e2e53da68dc7d30e0a34bc2e593570e2d258e6eb81f1043e0c740e08d1b2de64c7c9fc87492f660d1a425c7b9108a375c3c080cd049207c4253944710964b64af496f328064c8a425c4a7288e0334067821f063a50240e096f31a361d2498f935126d60d1c3d49460908b1e043dc80cf03e219cc33588450f925dcc68548458cd619cc3dc824903e2129ca239143289e15047db820a8fdf4fac64547b98f021ee43f781a709425074068960b2d8e4c8cb7947ef8f7221143f792868f73211412686470f0253840bc81f10ce61f24741884b034e464c06880a304861cd43dc96f326464454a2b484b8f0205e494386730c8e4672422c781043e0c748a1884523264f4a422d143049a1e043f796f328120c7410f94e12c16375c25381ed0152005c3a482a906921ea489b47ef8f025384422884c851b501c907882710960a3412c87ef12c54d6605394471ae14b6610a92b9ade6295e1ae93b6933313f4afd43dda5724bc41ee92d892670fd495d4845a93208d4a6b478187da1e0412588451266295c1f18999283223cc1bc8365071a0e3c18d935907c623cc18d8379227a0064b0593f903ce1e6c10a82bf244a5facc02853f01762a32a0cc93314ae1e0489e8845043e0c7418f9418a90761342e554198032582ca1881ed0f360b541ce89ae94af24cc422878128320de41b2838d071e0c6c9ac83790032582c9fc8831073a295aa0cd409283151e61ee8f4295f72bec5cb8bfd05062a5235dd02b0d7524ceab38780908b1e0400c86730cd61ddca0984b08f030fb43c0884527c624cca0cc8f307c524ce3c0884527c624cca0c5477ae765cb2499c8450f021f3433586730032087c49996f326461d7c6c78f12926744acafd897b144913f6a2384fc8f030fb4422878127c624cc00c837f27f249b2057d7cb015e02c41e8493386fe0064339866b23391e06422878109564f8ca238235109b1d24b79478186fe0064339866b0f9a12acaa086910162075c71b8dcd12661e044f3859b109951d684e90bb07ee3b92a32d7bd240513f627e980d0bb65892a0cc3e328325bca422c4b107d907e61bd81f91089336e66d85811a05518606695809f775c9c28e426dabfa1b141368fbaa8b35bf45d2545386c63cb2a21c15102aa4252503ca0704dd) (q (ReplayFast.packedGroup 6 0x1dc665796b48d773efc75c820d1fc105660c9808d02b115b69968a2f02fa5f521ebc3d707ce0ffc7c541899dfe062478343d7a5ce0fa47d142bbabd21aea052c2bb0c520f5c15d80a527ee004c0288623049a191c3b88674814b0f5c15d93f7063a091ca70821f1e2e029215dc92107da2484069892107ae0424a2a850d2f665f6c0858041020a039c2b683cb1afe567c15d824520d54046bd997da9e8f13041e5492187ae4fdc12a83d727ee087cacf83d702121ac418e92492bf6396499542f5890a0bd449048b5a52e3d1c91e83f72441200eb2b8b7e8f7742ec98182d522b90f5e02d83d701a51a7e34f88848f031e0489843d787ae087c0db87bb2f661f24526937d12a91eee10f83d706d21eec52685d68f770f5c122821f00b6004ca8e831d29ee51acafd9849259642b21ebd59f226e087c02d83d700265154a7b87bb124e612496588b48f77087c89b805b28aa5b7ca7b86db2d42613c1eb8291010e0c0c0098803293251ac3dd874904921a64a138b75070e145c432857310ae26fca144803843e004c05381d72022093c0288dd71005404610f81d505da450c11a86c487af44dc02d94b5043e1b6c1eb836d28aa53dca4c892730920fb444283b70bba145c80885a687af0bb40d293b507ad44de15c805b2a460914acf906ba79a0db281dc1ed28f518a6009881f00a1188e309805083db188c9d7405b83da016c00980510c521dc6335861303e23eba314c013233a01420f6c05b048e087c12594e11e2e0c74052c1b7002601443098247049607b400b80a5270e53dc35586751bae0db4b1a87e483db5b0c0f686290ee13c5ea7b946a9c670bb47044a37946e44ca02dd59f00b5157e122899887af0e3c78b418987d2453202dc18900b6033418e80cf0fa61c5c3808e09043e1284c0695ae867b47d41f38e3280b7157c0c480cf019a087c0498091063a0cf402d862b004e502429a92c920d60f5a19ed7b312aa53dc127821f00260cf489b82350f631d24745433d867a40fc00f87b50f6135163d489248abf062406780cd043e004c0498091048a129ca23855f004e14d49fa455f8312091400984a7288e024406780cd043e06dc18e97b329ee51842af836d14be388c3da96c9028e108c2ee935d1a89157e1b487c92fb62484514855f0291062612a8189043e0944441836d304a175c3e491430aa124de81d869b04b506260c4893724930944053823506da1f245ee97eb27d635c249bd4092b5d24ae2c592488313094449b892b031208d41b695af015e34163828dce9257450c00583b683130594a04831d126e538410f8189034e1ed4495418984a25444a7084750606004c0c483690b565f545ba8d0521a506261b695e70f925eccbea97db0312248249bc61704a2087c0db831d2862075c11c823504d224dc1b65431abf63512350c6a12e1950ae34d8f9ca853004c5c194011679509e00995949a0b004c682858d0b2a1fba682c01329f23414ac1853d2cbe334294fd29f07fe3da2935c55124d612129e9d3d320b15076494812d13713aee75d80311e9d49469288cf48eff1e843d4877e88f3338423c8cf4a837185c68546998d325ec2a0cc7350f9a1dfa93bd2770e394fe6716899c925f185438a9187125d47ae36983d49d8b0fd41f98f069d83028cbae49299d8a3b023ffd0b123d50ba6174971b0ffd020e22e80828c9f11cc041c08327f224a21a1c73512a9020604089290c9e0d0aa03c2ed2c2258d2495c3b51256087a928d7051939434e8b3869b2e29096e12d925122de0af48694027836e016c01354058cf652529fcc5670845161e2c389d0a7d702bca08433d867a40fa9e9d06307ee3b5a900d20113b94aee2238888a52f4a5c7a683ef1e814a5e1fe83f1244544767cc8f03057e3d1a507cd2f144e0fb2448c891141d3fa633e8fe8a16f42dc88e92969e4b157c79250dba1b610e495d53b78e92376a77ecefd07fe4512801c05104a109de119827725de5ba26edcddb200506060c0817f276d4c8e009932301a54ede76a96fa821f56e408746e98bfe1ba283bd43b20ed4dae1029154a6a3180c2ff85fd22dd47d679c83e923e94cae995935707d24d429acc455176d493698682bf24994d5eb378fa2a6a3453497382bf24554cae1f383ff1dfe3d0c15f8f8aa48f459498582bf248d4c961bc94e1271228ba6a5c0131a9539664418e5921c94c8eb6680d09f07388ca884eff87fe3bfa761c3e707fe3e0c0e48ec29d173a2c1ff929187d24a42924c5811a01459e8b390cb057a492252ac58b2e111d1634b8744915f295445752d994aa4b640cc8ac497f32fe45e9865b17f539562c1858d17e52d1e0c88b46836306c472a4b8797722e1c1418a8283970bc40e5531f847a093a96cca55115e2d2a8f9d0cf08963ed2858d42b2cd13dce223843121613b067be8f7308723b0200fd377003d40f60e9954093bf3b5c8f98f3c915f06844ef47678ece22ba160d1bf0582481a384c7090ad53d6635f903c93af275c13a49bb93760db2673c5af0b6616d4673420384063d62949c59513c14a3e13f9432a4b319c492c5287a7e20db283bd0771f3949e62c6858b15ad49661b587771095495e7898e830c3d494e0be9404a433363c0f651fb96822d6c1458a6e8187066406151638b2a458a8f0d4292cc22f22744c205042602ec7e64ca183ce) (ReplayFast.packedGroup 6 0x434b1c457b805e15ec907410d807e043252fc933086a10ac97d843920523a749fb8933086a10e48148431259a297cae2930a94bf24cc21a90c914670b5434fc69f126610d48b2469f926610c434f9144941f05f40ba81851daa0bbc9ff82a48d3f24cc215915d1e0e24cc21c8fcd007e1a7c086c50d1a5e48d4086469f9266410421c8fcd2bde283c2ed85df22da0fa48a69671298213fc6dc95ef22da00fc16991392ada1fb434f8a33019e57e23f6d2c90fd9283e21c935d1f9924ce499901d089a4bc432a90db30521954499901d21b6113497890b322aa619452f49339f1a24cc50792eb1bea42cc73b93f69beb4554ae28a5f85aa4bda507d22f08ea283ca60842b245e110497895ef25ee143485982d522a9283e50784451be9283e9de9022928758ac4a149978372487a3d6c19b141d0dee1bd8a5e887b10f44cb46ef836e1bba1a0c7ad0681236e3e6946090671f5c46d470d8f5e4c12292c7af23e90d9e1b3883288371c347c340ad815a106a0a1c1430a4906060b98180915f4b642df88ae968f065c5a34e7d8f5a39f2311c66f0c4505e60098178924707ac2f381b70bb6248c0f2462d85e218b24ecc36313b11d960d08764a21f450c11245f5836e17d21bfc37f281520ae4159402a1bf50241124e4986f6392236cd0df221d09b6b06826c86831b641a054a19a5e4fda8a5d3e3229544360dc910c8d9b1b3400980190f5a1e743d3896f0d7e18442fc81d72799524e21c9576a9233c4cbed548b8de65f6aa42c1a70b325f22a30c7332e79510e009825502f20932a1fc1a7002601448e387d325b6172a950c16b0df94a0e34284a691c7027c09d840502b2202c44688a708ae1e4c471512b8b2a5c7288dc013250541ee0098247288e61f235dcecb0d7608147e6447988f2124495050458322064c0ca8a6c9feb04240214ff3814a0c820bcc1790c8e3fcc33a86230e393fce33981790c8e06e47d74e578c4619d20a7d07b208a3fcc0a790849bbf06e4adc95e71cad05e612386110c8e06e412480d302f23fd488d875f0ed60ed46ef8109090a3ec4230912b2326129a7fac6110c8e1bcc33a4f23814e3fd2132d447044e09921bcc1a506f208549c494e11e4550ee7068408a1c3029c71b452d8a5e438429654338d6223e268ac19b06ba34543ab54318b4a0142530c0c9297629821f7ceeb07de3b7a1fcc3fb07f23ce298dd31b0f8a1f0466e531b991a1ef4647513f89ae44fa868c2d525a91fc678887f126353bbe77783ff21a150a61588f50a84f116cb0a53db91fa06a442553cd8d0627da9dec43925d54ebe1e69870924324844f352efa5b653dcbd64277985209fc647405584664bbc02a8276837f1d2c0df51f9888e47e29d3d75919e9194e3458652970b2e145405231ac0a581c918539985263cfa697cd2f2bb14df6aed95e496572cac5964d2f877634ba268d3650602024ca88401f803e1342786c50b1e1915d65729463157d109eb048575084d039e0738104a6b7029411250f7a7324afa2a8c55121ed4c6e019960e931b553c4fe407f931a01fa982c79f05e21d9a4a2c7d50636251247ad50f11e9403e034819b0f8a18c48078a0ea5871f2465252bf86ba4e9a95bd3f32a9e46a2955c013003219bc334941325b60fb294bd5310641493ea5b8d129ea3493c7a845d58c0600c42ea524f87fe493a924c5571f9d1756b23836f104a1754b0c52218e560d6cb9746a7964a00743534e8788b6454a398c28b1d0e294238cc4510e31194e3988652a43f38b4b7744518f3e1142853cacd093233123c0d0a70f01426e0328a869ee7600c7b990a1086a426a665c5b30b62332a236c46d0ef948063ec942ea3eb061498d51d1ab4e12ba8e3c0a523834f6c10f519d86f208fc206475dabb202943ae5171828e29a417b818ca1ef4ef47045091a71656e4aa84941a1ee25048b841878a56061c8488484a27761949a150059f1224a41f483f5255610e480250918ab24242760c7052f5e12122e4c5c90b961f5c25544a7a60a129a6d3c4050ff222348454a0f850e0c5c1c548db893e4d6a1d3cd452649008e4088013074e014411f81a506f20e3c206817f030a283c08280eb00460de40d2840d0d620e746bf80a9014e0de476089b511b62c2c99591891bd50e9e70a8109047e06941bc850d1bd620441b2840d2646041401180a9073a143400993f7077248046d385db1c5e0f4c1f0423f834a1f541cb959f007a0c6c992913b06f25384a888e45271200340058251074e396411f918721c24caa89dc013008201424a8d21f12a1192e31d8230874b0a04bc183a4847f192c11f913aa26f004c965513184a2468c11d836ca1f3471c44490f889ef471c87c91cb23a213dc4445127968214fc6434e8fa5864adc21a92be932f111c4cb4e558f423a3a49ac36b1269102e1498e19081650025f7d12717f62fbc2608e54a24f16342bc8bf109822fda835c01322622a448358a8d00321f442f586b30d023a848938a8aa263004c8358a8d00321f5c35986830d023a84545854514c941ae00987d10d661a042f595bb003214dc38b8e911515401e2cc84c1200e172c3d3966c9f7f121417886c48f0f02bc3c34f8b8ce201427c3c3cd0a6129fe1f983f51f0d28a63c3847302fe05dc0c28a7f14513c5e8e08f29041a43da6f8d4111be2108a490ce2b0e6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc1cc831b060606a49f18365069e03ec40d8c011812308cba9481b833209ec5ce885117592016077827d0c6e0e6418d830304ee4f8c1b2834f00262a1c54e8a6f155a2ad452f97fb01f6201231bc27700262b4c5e9827b18490dbe13b8013163209ec537427d84ee1a5451080ef063e3e3a13bc0ef04ee09f456a911717aa0dbc66e969519b2064c2c6959d0c7a0c7c5ad817506ca03ec63896972ea60a440268c5486df09f413b8ad5222e2f54c4d80ee84fb09dc077827d153a0a245c5836f313630a21b7c27d04ee2a741448b8b01de0dbc604842d86ca18f21b7d2452d2a309213ec27701de0a0c13e8a8706de0d3c1b2836b156a2b5c18f87bd02721cac1cc8ad3032e20342c6869d120a03ec537436f84ee0a0c13e8a870c7a03ba13bc0ef06de10b470a82770c6e23c440d8bd30b1a2044708836519432e74ba98bac903709f440d48f1984a16344088e1106ca3004ba98c08903733642c688111c220d9462a975318e118de31b8c2884ef39ec1b780ef04ee1f6caa98e1510362e2c70894851942085240dce7b06de10b407d80ef04ee1f6caa981911c2a18dc7089485194237ac2b98215175a5c745ce463799ba09f45eb436fab3e03ba13bc0ef04ee0dbc408442d96b62c6413e8b0486df03bc1b282db06de3084663827d2b3e2f321b7c10901de06941b78eef2b3a5f8c70883030dca497466e827d18510dbe07781a51b5e5674bf18e110606079c10a925c85b703ec0818b5284ef3854077c81b03de09dc07786950026288419388f104fe0d7485a8a6f15ae0c4c3e0957f10d2219c42788cb203a2b342c986e504c626fc21682db0c6e0dba80ec0fb0d2a28843e8801308fe1c5c55686df0dda1bd470c89d91c362ad49c78ad091e303bc0098abb032609dc04e881b0d2a288419387d106ee407464597e51682320c07d80650b6a151429f822d08fe32146438303188e401c089956b19111fbe34295cc81df09dc478828116b603bc29f8cce81df03bc478923104ee0a045ad819b10360e5466380ff02120d742a18ead0fde0da40d39071045631c43f18c552a6e3352077d23104ee23c41408b5b19ba55fc43688932052333c07787ef0a8e2d6a077ca21034e51548388475197e52cc1df98712faa03bc0c281231c460342814c8f104ee0a0429f8b5a91e323c43f7901d8a8e2d02478d23120e248c45a0912711e2282c80b48f1a4621c1413b8c83014216d45a0881b263623c480bc5451909271673d921684570c7411548f1991e1f4ca2b85731682521494d8c8901f6064409d89c510321b7c623831d2b6509de609881b04ee48c458c819b184e1f14189835d070e21b440985470fde1f4c4784c238ae65f22478cb190a8a515c61085730b32308c07d89309037206c478427780760c9c13b8303045909de0098a9d033e00ec1c090b5163209dc032847f1802044caea8869100e1d5a806c6872ddd3e36009866f0cd21f4400c8d0a8d771ffc7c684330d75280e73d81b714053e369b58f8c9f9b59d47754fb589e213cc7774f8783ae27b221ec43d25da10bc97e4f079cf64a72778c233098a009a76ec83b105e0012765c7bd28bd35ce6b988229d7b5da422e859b094d3ab676e83ff212938960208d7e8eb7029c11a826f1c4a024ca70434b846a09cc13781d50f5253f43ad834a91eb0da4a0c4345846a0d140bf88f49337000c8b5447988f2266a74ed283096139ee8e0937c9cef070410f4e4586ae2aca275c4eb111137d63e28ebc814b0294425445183e2373c52687031e1e11426dccf9f07fe4c226c5d0f7141934be39c87351e19297e033806914dd240693289009467004c58849339506004c5dc46a788724dba08ac11525450ff62ab97690d4d0fbea3a979928ea0ff41f747a3a192084c77446d98f8604e48b9469f80260a94b6492b501da39122bdc13908aa1134b6a42db81f60d7416d44e9a0c613a481844bd897a418a274c20d1dad12f61ff8ed68967036c22684b3097a619497044bd821a036c22284b3089a012cc3292fa8967036c086844d088a13a425e84b30af660a4970457b809660a497d44e9a606012c97344bd888a043416a915d00964532259d0bb009642aa06dc0db1f9910ae82484ff077a00340078ef081b710ac81184412052036c25982d51f6912ce2159023088260a4814442b821a012c0fad01707d23b2a086c933086210e4001900d14be1a7c08698291f69043616a80dbb0ca40ba001c933086210ac06d92c10006297c34f8609021a4b540fa90a3006e0b3c15e82c92516488c93482450da246bc25980cf019a43047ec8e0889671b446d28b672c6a0c8c36c84e883eb48d43d1410d926610c434f80db021a0b54851410d926610c421580db2582000c9fb40db926610ac52f95ef01b64c0c34f94c10a1a0b5485d40db94be1a7c30480db2bde60a4a608eef09fe04349834145a46a4c42086d5ef1f4604b4164928126ba177c07b95ef1f46043405a80cf019a01ac73d8e33232d04362ef84b301ee57bc756803f059e39ec9538da5012a0aa41558077028a3f641b485c50b4d036e519869f0c12297c0868d2f26ba53042ef84d709fe430c77581f50a3e4d7c2bd86c11046225caf184bd20ea036c15441f59dd64d742ed8d8b007e57bc11983d5079e413400a81f5012a4d6c8388b0a9a5f297c0868eeb14be) (ReplayFast.packedGroup 6 0x3bc83996430516219c465818123f61c8c3d48263053a1e8c272873d03ae3a44bd946cd927e0cb48fd893f065a206c18191ad1576590c434884f12922ab494d931b01f60604bd986df13b23864568873f15691396077823504e21ea40c043e58cd219bc3439073046a525c9c8817f03ae17e427286d513b50cb6077811b07ca41cc19387d1014a0cb438f43e59cf625bc3379073064e1a1c3e88485046a27b40eb9390865b39ec077811b12de19a43379073064e1a1c3e8848530320cb4a2384fd094e1b34a09432d9cf603bc08d97f1127e0c0c94d904520e60c9c34387d1090a1c8c4b786690cde1954c0c8475044e0cb436f85b714c61b3494e8ced1c6e02bc4028177030a1f9a196c0ef1f1a25ba0c0ce7b01de41cc0c086870fa20c9c2424181814a0d8c3a1893f103647ec0c080fb065a0f941b68ead0a335d0412a43e5927e1d0c40d8181129203bc11a944704a23694ba08eef0dca1e8c25584fd07ca4e2c15485df26ba1462196ce7b127e47ec07d80a50e86206c0c0931b12920d8c07786df133a27644d487a30212164c756836d046a09440438da5137e5bec5348c88830339ec311884b2e962672052ce7b014a24fc08d80ef20e60cb40c0929b18e608d438d91ad0d0e1f444b78327272212143378f868e3703bc11a893f191e0c140ca8013293253b466e931b16ba1ea40e0970f01f621a4429970705220d3409a94e1010e5b520c0c949127e046c07787c92fe20604329871b06d20d2a38dce7b01de029c95f8c5f18e22cd40ca83052e1e044c434885330361a3e7f9871a8ca71bc437590e0830303bcbf88949127e206c329818118be0a2c6384181846a0da468b87351b0a0d1c347868b0302212c7004653927e03bcbf891fb01f62ad455d836906ba281a196c949127e046c0778c4518ae0da4bf8834b11222ab2052c9c3014a25245938949127e03bcbf88891155a311c62a87c501f623c422a857303f2314c2a1853d189a0e54627432b832a2d02173c01305cd0296052881a85cf0a4c1ab813901de2d045ad8195060a5c3c434886510a6215c195832f044e1e44a7681c105cd029673d82dd127e03bc052832d14421a1c3294a219cf60cb449f97ef0ca73fcc8fd432d927e046c07790730de21bac71690e12fde47ea052ce7b06060a4c16e8357027224fc08d80ef20e603ec0898297140e0cb405286530ec61bc437593f88ca739ec077896f06063fcc0c8865300ca343405b465395765c3c56a40a58eee0292196c11b127e0424379832d014b39ec33880a4865b03bc3588a0702121bcc3e48bdd065a194c8398a2123565f6a510c6f33052185c7db4a079d5a0424379845093870d5c09c8323127e0db4647894918ae0c141498b5d01f6044c75682972a965aac98d80131c1e02dc56b494982360c7440d493f82360c7c40d434b814e41cc1a54905860a2c9a478c31318092246623828b18a90a760778c8d18aa31c4aea829310d2219442988572e0e54cc14e4851852229a240dc2250235201662f8c8b10c2323a307c01d0c1d1e8e663941f159918de24d848115950c465038ea6861f0c3c6e98890827b163409e427d8a7e2f3a13bcffb1915046e13b827d02360c4431b8805021216ac07d87a30eb31d640d74805802603bc5ad8b5d16b20a1c5a093b52712536423a82db2762021c9dd43119cf609dc13e811b042a03bc05381a720e20c448c9980d25d2530416d89ae8c6f09f408d80ef014e26a4a358179292e18dc13e80ef014e4e1c959463781de029ca4b946b048a204495f90cc862309dc08d821504fa03bc05381a70fa652144d4946b042239eca4b823902924a741b98716823709f407780a717ae046c8c9907130de26a4938946b292e60341228bad06b63a2a08dc27d160a2f4c08d83110a862f3208dcbd701de029c5e9858d00262f543de946b292e089c5d6811b0d3a2ffa188c9a901dd09f613e8bd7062203bc34397ad08ea18dc5de8a87033e25bc334866f140a1c8c83986550fa20d84b978bd31d06504c38f86df060633b231bc0ef0bee53644ee4311950e03bc4e18bd529b22c145d6924517a60e6418d8deb173a15ccba9427d81de09f44e194d906220a2466e8b5b18e2066431b85730b1a37ac66c463796b603ecb8e969706de3152188cad714de2ad4bfd80fb06225c74b4b8aad06df0a44c4543118ae616346f58ad284fb03bc4b7836f15ae297c537827d15760c441af8abb033619a4077866f140a1c8c32a8ced0dbe3e321b7ce7b01de25bc033827d20e61a1c3e8821506de0c840f08e670b6e3e321b7c96f0cd241cc48f427d81de25bc34397ad29b241ec9d8893f1df509de13b97ef1cf609dc07787c904fa270c68b836b2fee0b9452c83030d8a0dbc5438b05175a2f4c50a8b9d0b5e5d921b7c36f051231c45ad8c5500c60d5c9cc436f956a2ab41ab82931c7d09f6077946b044e1f2468b8e1512a24afc1b7827d17aa2c145d687c5032204e41c3886510ae0cc419587230aee0a4c5ce427d81de3854876827d28d50dbe0778e1521da51ac5de827d88d609f437586f1221a0c8213ec46b1c2a1f243ae427781de1a2c3479073129103be07782770fb209f4338836b0bd61accb4c86811c0109f613e836f04ee004c56b8c2904f62f5a1b7c27d0c6e151c1b7463784fa18dc1b7c36f160918de40280ef04fa)) (q (ReplayFast.packedGroup 6 0x58466341d3870241b4143830516e22d4c32d81d2860b1f143d6886b11ba0c146a48ce30b2a32da182c7c5137d075602b838120da07540a242af81f62db20eac013055e0754143947110d62374345854706091a2e5b6868b25c50c1618b8287201e35240e0954119bd0516079805700262e3c5f48b090f8a0c145f39193179a021c0a28beb0b2a26fa0a2d3d123260514043835d00262fa43e28b0901f63ab418996d506d204e45d84305979a0d74584819b00262fa43e284910b166084460886f2af90abe5b781fb8a8e33d20eac1a303362db20e9d40516bd06be1898305165104fe7cf942b1e6d03ce1fe8057070203cc1a7834b18f604fc0d781d503a60aba0eac0a721da09bc0bc877e835f0e041a7834b0ca631ea09fc653238d03ce10f83fd00ae0e0401d8c550ca603cca70944306da08d49f88d5f04a103ce62a8653044a393c38981d50026024c711971729a60e0407982452de503ce0498091014e511c13984fd049e4eb4ac7836d2ef604fc07981a7019e257c0d7829d03f5274e47f80a48d1716345b843fd944230cc0d389d900ae0e04009868b186a1f1458d831318420ff408480fb1d5a274c74c83691816308c22a49d38626274c36f93430229288602b8013163630d4189905118411a2e34589d986ba015a345c057002630d43458c3314463082345c0571636066c0098c3528e221ac46e8c21091a0ff4bc5867b18561284b8891ff23b10ff602b8013186a1f1458d865b186e042418980fb1d5a15ec1b48c0a830f121439989d8823f151c61941158a7e30ba068c29320a5015e02b811f0faa06949d283971806015c5a280fb0322047c70a8365186e302c8958c2080af047c0d28b45014e567c3ea97e3274a4ecc1cb830301a20d3c122944729da248c996805712da04520afc7bd2b35045604384a72faa0454be485730322057c4078807026601a429f8be2823f00ec60a8b45023e151c64e417186ae05c2091c5471689047ea2a8c850fa6069c0538b450026128429f939319321c1489d81091c42048c0c3811f0d164454a7b4123814e603427e90ed255208d4510978e823f1c14bea9871023e048c1fe8e23137133c6512876698e70ffc8674a1198e63ada07cca1101f23bbc66ec2bd1ea103e615f80f898e70544782432f82720cba638c2ed1e950ff673d83fc98af39ec7f94a0f9cf6283a34fce7b0d3d248673d892080ff39ec03f4c559cf64d6a4c6ce7b1319314673d8ec0989f39ec95b4c459cf645c202dce7b00b5300673d8fbe979f39ec8f545519cf615425b9ce7b1fb115b673d856c945339ec51442f59cf60bd2592ce7b24d524be73d892e95af39ec7f74ad39cf640fa3cdce7b0f352b2e73d8f58956b39ec89746939cf61a4a556ce7b2495298e73d8de68d5739ec3554a599cf645a2266ce7b099928be73d9262944f39ec86041499cf60522510ce7b203d281e73d8b2493fb39ec6fd49f59cf63b524f6ce7b230d273e73d89ce8c9339ec32449e79cf6486a4ecce7b2471269e73d89a6884339ec21049cd9cf646a24e1ce7b1b2518b673d862c845339ec11449c19cf6298a4dace7b13cd267673d89fc853339ec14c49499cf6273249fce7b1a4d16ee73d85ba918739ec51348919cf626d242cce7b13e9214673d899c903739ec51745279cf6149a3dace7b0f69101e73d8406805739ec01546d39cf61b4a365ce7b0d951b1673d86c48d7f39ec35f46219cf61882303ce7b0c0d16f673d85bc8b7339ec2dc45b79cf616da2d6ce7b0b5914d673d85348a4739ec291440d9cf61032243ce7b090d121673d8484831b39ec0c645378a6e151442c453796e614dc5b6480587fe4b7a3f3c0b9098233c23d1cc1b0f23151c58b46e58a8e2c0a347c2cb1ddd183e82d906307d63b5a1d9c199298908ae838822a865b38b4a35431191864492173c3b30c650b665a0806317790a7688d92ca828b39ec0a24277801a00741884181801a183a08dc60326d903be11a824e814b24fc05282771292311c62b811b2c86219442b80ee82372524173893f11e103be1738277129206440528c57127e311c14e8181023603bc434886d109e204c3c88c45046a52643d787a1062603ec347832d189a1b94aba82d910a23142347c277129224fc1738181023603bc62785390d1e31323c8c813014a09dc4a48c5703020b9c14e80ef023604e4a6a89c1044e3134a3587a1065a14fc62742e784ee25245934277853a0604009893f014a4c6c08d80ef04ee2d045ae832b060a5aac173886910da2cd44278853102608d4a4c94ed0f420704ad08b55065a0b6c5a986e52aea0b644288b56865b029c4bf97ea84ef24fc19680a505ba0a740c0811b01de09dca4c87af0f42405c347ce7b014e25fc3474277991e317c1b697530e361dc4a428276865b39ec16e829d0302004c49f80a5263603bc053811b03360c341c3886910a60cb41b6871b12fe3fcc157471b85b61b360848eac89cb03ec756432da0e608d4a4c94ed0f5207040ea970705220d3409f8e2329c10a760c0893f023603bc1a7834b257d06060c080a58e8602920c0ce7b053a0cb449f89490d9a224494d881b060647ec07d811303021e743d484e506da317c36282931c1e02da272c7a9127e03bc39f94970ee2322404b85b123350a76196893f12921b340c9929b263646b440d83030236) (q (ReplayFast.packedGroup 6 0x1ece2d985af15da02ec69083e71a61174e32280131f5e577227fc62d1a12012c6a383eb1aa901c6207800700fa60ac0388d3905a70b5469e4071881e001cc158071039335f416a8da880e3103c003829929124d34052843700e2072469484ff1a5501c605284373056522426b807105a613fc6c382d51b690b4e6c182d51b6101c603885b50b6212e4450889b105a2204c1b84170ba60b4c6b0820529010b4e16982d51b3a091c6ca462d8c260ee4219ca4905aa28e2208c433082221fc755440f881e1c722dcc7b32b09103e207829900fa001c3118051014a19a431689150d5a1abc2dc85ff915a350a2dcc01300321a544908e510bfe368401982071ad2208c41288970fc212e472385b90bf218643194921814a11241f98e9e922b28d451f8449148518b63168a4307e62902316c07d0c5a350c03e88ad87e635523a9c9b51242157439b85590ea518b614c840f0c46014433486ad0d5e18b43fdc08d01491fc61f98e788c5b004c00c85b50b6616bc31687f115ca2bb456f84c1136a24842ae87370ea718ac3a947f180265f942cc8ad88c5b004c2da85b10b5e2bccbf28adc881f0a6403e800709e2290c6a1840f0e3a014400980191ca21fc41238da11bb200cc4568823268a60dc71e82d5057e35d43168e128fe3001c2788e2705a236823d6c4dd1c8d103e00384f130850a662078299000d18d67a28a3c8533006414c8d988c5b1abc35686230c8a03a44a1862d19e2116c0704299948e0a6416a8d6b05a237b416582bf1bd23794311805101d239f433486ad0d5e33c214cc61307720a62299c6db0429103e03e800702f2004c05a8d3f1baa36642078df90a6601441658de88a67291c0258d191bee0fac703440f8b6a1fc421984371be6380c758829985aa12f203ec07d0532001a03ec24b00fa0924c1a85b3081e169402890670b4a014412584b109564f8ca238c3909771f4cc09440f80fa09242d7840f18aa12ec12585a5094e0144a238391289d12ee2078c55014a092c03e8249010e16d42d881690f1e12842d2805104222f6c31a8947175e39d45f0407d800e01f414cc24b1b320b446f6407d8492103c25d84a7288e169405286af0d5a021c0b4878f0b6616bc125866f0cd219c43d6863500fa31f473a8cfe80fb004c00c89b50f66248439b862b00fa3204b79407d80fa004ca78817502ee3694a4f8533053211ca3d6c0130b6216bc5798c3b04fe09ec655863d17e512ee20785b50b6216cc24f84bb2686339225dc6710496103c24f80a50492021c2da81690f1e16cc31a934318ea39d4674440f800e092c51c82d109cd04a60948bc504f6306a003c0071d66103c6ae82491bc6371450980071d66103c6ae8e0b0b4a396c69b820507be4d8c7348823284e4d14c1b8e7e881f103c25d87ad1cfd12ee0038eb3122a396cc1594891dde135c6e287fb086e3a94bfe8e9b305e0b3c44d8e351102091c25d491588661fea25dd8371bc5001e6e28007081f396c1fa8d36800f34dc0178609122a3574757820d1f86284c75785b50b6216cc9a2889707d639a40258e7f298218e4207841709ae10d40038ea5097613fc74d49159a6e24541f48e68922b34dc509804b1cfe0a3c70547fb814a382a3d6ca131d5e012c1f38e688ea75634514468b8b5e322c2d98c870b6232245a0866d8fa6401c80b4607809a0c1a267c5470a762da2232c607099a11942558687099d199e2b5845f0e11133ebc980b3099d11a63eb86b287fb02941f1430594fe0c141f483e71ef50c167b892b0841700ac1e840578416275412b805683f72704685411f956e2abc5748ae50b1a5c7208ac0fb17625d945cf40c5953e2c6c0628115171e018c08480fb1dd6081c7684115818a051401d81152c2e42d40a28115182a2a7c58d8c37043a308208ac145153e2c6c0cc831f2d2a18f41728c3306ca03ec61b858d18165c7469d8c02818b2c6c06281150626305208ac115018a2c6c18a989b171d045606281fb022a45f45c74115986e0454b4a8c32822b2c6c2c68907117218f49dc836502e2302a062c11f018a305408a94871636051454f80651bd615cc2e78453035230842558b1b028a2a7ca78834f2ffd04566158c21028a2a7c0628c15091e2c6c03281a929ba30d41fe8c37060a04521fecdeb0ae606a458d8145153e1f8c61880fb257a04ec3fd93b902b10c160628c151bd615cc0a28a9f091e2c6c03287bd0cb64af440088e728de1ef448187530dbe4d0a062c145153e2c6c0cc835d070621b4400806503f603140468c2083f7051454f848f1841047e08f8b1a83f3014412a41d3abd208520b0c66d0cce26720a2c05707f903ce201947a80af0584079814500ae004c01d81d30d2241c4aa09447038207ec0fc8317060a33d41d7c287201d0c1605381f9062e08e40bc949700260c142b983c90e661f246c79490860b0e044849661050e5be20fdc691288e11d423791411f9e1ccc50441d382c2051402b81d308ea4f4414e41d38212004c0e984a703f20c1414381fa860b417c0968f3483f32db47c28b5283a7029c6b8808727a2074c14381f916be18c41ae891483f31f144df81d58ae607e20e9d4c1014e04240098b6f01f6331c18b806906ba3b6c76f8ead1f160ebc1228eed04e611a4a6f8ee282c3051402b801303aa4f44838919308ea021c0e98b6f19f2) (ReplayFast.packedGroup 6 0x10ce82c905d0862419220cc8f905f902aea2380aa8823503c4eb440fad3215da1edd27f22520afc90943b1a14e122c2478ae485a70c7c11242998a5a0f420a8c151039316941f641698fa21c4c35f8611002600643758e1b133905462d28f8d02d21ab4428875f049605440e482152572072410a8f8d02d218443e887130d7e092c3658013003217e40a893e3094e38ac58541c99f1a004c0b486110fa21c4c35f86cb003217e40c1c62b060905a600980191aad054623f85a50492087c4cc8304800f001c0a88d30800f0fcc003415187ea001e00381c8806b00bc0c14007800e18549ae81690069043e149832e81c3401c3cf829880fb3c9407085c50b8600ac44840358392001c30a8885002200341da850b109200d42d885af021e004c0a8871300fa0ec41698cd3011a2bca1d8c013006a16cc2d78aed011a33320a8c7d10026001c30a83b50de62214008800b0a1621242da85b327e608b43828e83179e054499885cd16c2324c65c8ce9043a2b6a0a8c5b10b6616bc67d8ce7083215a2087c1c9006a05440e480070c2a0ed437986ed110a0044006850b10920eec01a85b10b5e1c4c38a8a5900fa043c16987ed1a06334c68083cb0cb6459a169d84f02fa1f9c39b93af0e11043e2d985af199a33fc67e865b1d520ffc69a407d800e18541da86f30a162124c1f93312f92069c0b981750a5e01f42b595b9021e012c3d84151800e18541da86f30dda2214008850b109205442f282d3307e444cbe481a70fa64e4c0b98e8d00f90b4e2f282d3122210644678ce685a7001c36f87950b6216cc2d78d0319a6340467d8b790cb61c14151871f0faa32aa0a8c0070c2a0ed437988850022142c42483bb0dbe1e542d885af1d061c7c3e987d502a2340c6698d0119562de432d82a282a316bcadc875119020b4c0a88eac85a736d46c382cf1c610a663ce87e6811f02b4b0e407d8b6216cc32f8cca80e311340524035800e00d469c88ad0776350a01ac5ff006a135c00385b30b5e14146a7982f1132228c684812d0a9100d62ff9857000f00d403e80711a720b4c0034071806a01c403e8d59011e001c14c8d4f0d820ec426b850d0972354444b874b11da1ba46aa43b1af76023a03ec07d000e0ec41ff8d8d05aa36ea1d8c00700fa343416a8d108533042c04741c99a3a0ffc728408f811e05a40e48d7500fb528403e41c982d2001c16a8da082df004c0a2825724a105a61fa83f31a61023e01a85fe80fb001c01a8a3514720b5452482bf270228f201ac08f000e01c4518807d147e28e401a8a2b09da13fc45988d705a24c3c15f84e714761fcc51e407d811e001c0388a31147205a4043807d145a00d451582d514920afc281863482d328e401a8a2b05aa042c5244035806a290c0b48a3f02de1434219416f94720b540848a4882d311342714035806a1eca047c0070b2e023c01a844b287a18b4278808f000e165c225816902de072430284110fe107262d88557081e330c22d850307b635ea0b7c0350c0a112c1d88877116613fc439883b1b6a0b4415f8e311c3a4e343f983231b9237820b4c0070b2e13c404780350c0a112c1d88877116613fc16a8db5000e165c278808f03921d34302844b082205a40528df882d31e642d8816902de1e3c2d78557081e334c2e2849f0942335456884d917a20fcc05298350f323bdcace868a839300d4302844b07620b5443b88b309fe16c42d781c91b6a155c6618cd70b3e334a0e4c60505aa10446d4408f8ba60a6404784f10b2e001c305810b039235846c384ff1166235c168930f057e3ab46b387f31add0726003808f0532174c305810b0392130402587ac898313c42cb8071000e16cc2d7874b089a13fc45988d705aa4c3c6ca8fcf0982236c2dc460b885639e41ff8d248ba70a6404784f10b2e001c2e98e6f0972226c45884ff1ce660a40e445d38532165c2d985af009618e430587a530e2333422685d30f5b1f7c73145d38b6616bc2ce85d28f4b012c3d687a48c17435474b860b1a511eb6ac2879f200d1e9603888db09e2165c04380070f5a1e923efc3e71d3d1eb62d9849f09421eb45678af10cb62bba3d6c79902d205bc3c785b3011a33446608ccf0e96166426c8e931b6a57fcb2346398b6a16c42d985af0c72332c67d8ce50942197e0468aea8c73012cc3845d399fe196c0468cfd00262bb2260ccc9098233422dcc5b919890a660038da10b2e13c40478e3d0532174c723844d1c96021c924807104a1174e25c88a1113220b445196470b6616bc2a480691a39023e003808f0b2d16e62d885b30b5e33342608cd2811f16d43ef934511a6221c41687f7087218e4302879902d205bc3c785b9011e591c26c865e8b7336ec1ff8d1089e3001c26b85b90ba613c4c1d97bb1c95174e26b8597000e174c27887ad30521f8471e8dbf0bda372c9bd47e18b6a181471c47ad89e213d42da8d7508563584c2a8d7d307a35cc6b645d38ba613c43d647b3889650f22e9c4d7305213d42e9462d814a37fa305c3eb1cc1174e86a8d828b7313b4003459780e234d403883ff1d5113fe2268596881f16d42d885b3197232ec2608cb6853302946f9407d946a290c30584f1082101c6003807d0532103c31680710c8a012c9a6800d1fa2341c008948909fe184c2d985d30b721ecc24f85992bba37ac4a3883d1871)))) (q (q (ReplayFast.packedGroup 6 0x3862cc80e08c3f297c84d8b048beb2c9439f85bc8b730234a4e45678f922f722b1cb770a762e022b0d5110a5d157e48b8fe08533118c14c45278ad20852275c0a524cd109e2138bd10d1e2fda12cc10d261107fe24283370b79046e0ff8fa522de4c3490691b5233200bc0248259023511c616782d11ddd117e176855e88930b2ca14411d823a3e0a217c24b29c110960098a33162649845829397161d025601f80950b4a468a1f2d32f13062d9423e8a7a82c34c0c1ff8f9881071f44029c687285e0e9c00980190fa250bc6ab80530fa250bc009801904523e32029c6872f5a1f44a1780130032176c2f287030c3e342c48f808300a6109425385c526660f9411a832103c24e42029c6872f5a004c00c81611a7617dcc3e831f0b4e55042ae805281071f4400980190bca176ca17891f0d0e5eb42178d3b0bee61f418f907b29e255040ba862b0bea0cf40418b0a885f1f44a178013003217942ed8d0b123e1a1cbd68425094e17240bb897f0e420c82212c5e708490b9e103860305cd1096aa0944721b2075c19043a78cd207ee009801902c25eb43e8866f03f50e5e0d4913b2f910de6589959916210b7e9bb935f0a4e47c407e82df1b790cee1b089b085d71c7419d907d30ca0bac7d69085206a4154843820706f241f422484ea86f30bac7d69055210e4214052843721023b6c1bc908300960fac83f42eb934641f4842837921060bac76d9055014a10bc840942707be41fa175d085134641f4844844705d50de61fd8eda86770fcc84342eb814a41520e5c1cb313105860b090ae8387070c47b879705d507a638984c10dd61bc471641b182fe193a0a4c1b1042a05240f787d500a60cec6c7837906d60d949f3856708d60e343da881b074e1c240a481ef042a014c22f833b01060de41b587d51b1e0d949f3960b014a159c2b1855d1e964cb4235838d0f6a248c12298710c42080cbe481e91d760af4508437982920cec346821503de4cb43ea808327c60e5c9ec8177096211c219dc08303de08540a481e722821f5419d93e327b212c219dc7d503de052410a81e7288e11ac11c914129b21a440f5839d22a2286c9968053071a298c3da82030c9e15944b687130a2d020e10a81b702921f540f786850d6619bc3348e830362014c9968751010602b42e641b186360842041c1490d0a1f543598669042a06dc3378e83090a07bc029862b0d721d44056855d0e7e020c31c846b067641ec0d8982b06090cee40d838d2c3907a610282131d1216e48b2414986761f540f781490bd6085435986b5285e079c0f486810c72622c00a90e484db09b42da8f5e84db3be498b8ed0829305241bc4203a26a3f320a4c425042a6034101831b0faa07bc40881a51c2a4c941b2826d014a15847ed8149094e5214a6090b1075a051412b81e71b5e56ba2b0c8591a8a0792212c21504060c6c0f7839d03ca0de40d280a723390de610184250faa0de4257838d2b4d080e3ea950107321dbc1014379a7c60e5c0d284ae86770de419d87d50ac254041cc8203a632080a2b0c0510b4a034c212c5cf2632598a1bcc33b03de19bc33494cf0d0e0854b3f831b0e150cee05281ef0faa129c0d493e3274a0de42fb8151042a206c6d981e51d020cec21286bb0292081c2b08fc686f307bc25393e309565fdc125960b06f11dbea808399095d1d466f880528e171c1c6cf80130032293c71d8a050da21c2a3a6d2fd0e9a4bfa3a2c7610eda1212279c0691dad12de8f684b723c904a6094890b1521136e0bc946a817702ec26f84f31eed02ee76f84db1dcd01ae05d806a8e1345040f246e992460852347c58917e518e60a887d10d661a04add85eb0c72004c00c87171d225304182468ba45a13bc82c465f8fea0292254c7d1095118e63e88639284a05443594639802657e231ac63507ea0fcc7d04635a5a60ffc7be462d9d8a3bf2305c7a70e0a2f3a0fac98f03e917fe766877c8ba70ffc49445cd890a1cdc50342b1a0aa0ac482945c38ece1e6c2de45b9a4f25d3c57c45b585921a3a21ec43d1d1d16ce22588888b63243405290f88b2f1bc43758e2d141110a68f8900a85130d3c15581c92df20a241438e44855703bc47941c986ba0d5c5d541bb8de2007c0e481bb0da21cd42eb8f2305560074a75824e83771f240dd43d981f60d7475641bb8392007c3c181bb01a657bc1f641bb837605cc0ba88c3085107260dd817502e6007c0e441bb803e004c36881bb0b62165c3b5875f02f20f645568a0f05e22b2c2d981c98b6a072406945b59186510a2d9c2ed037603c467b94e08b2f007c3688597144e45ec17790bf0319165e2cb8429019a0fb22d8cf23014e38ca2cbd5c50853007ca2143d9837638340548550853f1f34baa40f5803a0a7c121401f8da255b43bc876f0eee1d8c0dd948b0de216c42bb8e1b1c1a38b42d9801f26be5e3c1b4836b1f7a0aac00780ed077a008412885971186515c0a28b7508520a041ec401f81ea4e3400f903b09a516ce36883331a6600744cb45b186d2374a2d7cf2b07d247222cbc3690da25c822b4cd8f03d1155e00980191c3500ee12b803b1c59045610a8414800f001c08a452d800e1d1227fc007103113c60038d96816f001c05b44ed800e205a273c0071039138e00387ea89b3001c46344c18ede1d8c24244b990a2089223fce6b10a1) (q (ReplayFast.packedGroup 6 0x101e257931921190a8e295935f045b437c1904211808200a41f140a7a1fa3bd41fb9106807b2a0c5d5828b177100a60538029008200440078211080e103c7c586230d5a19a4357870f0a0600f42428d650bea4e4201ec029014e0844203840f0a06085410f86ad002219a4311870f0d5e12143918041014a3e2c32a8013045a00f4107871726921b7c9a782a3251e2a52281c0a70052010418e85030106101a207c407014e002c20785eb01064f72207c40f007a09541168029234e48ec815803d04aa09440068339080e010400587d1179e0c12207c03d04a209542038029001a1f2c1b4900d081d101e11680a7008200f402881f9080e00a4383803d2476029c00881e91b9d140eaf48304880f029c014800d002200f4116804100a2003c2e6840704220424351830526be0e8428189d28d4708cc1824407880e1c1c26845cda32a17b48724407863a23ca137c7d90d664804b77422d814e0c6c01440a7845a00a46db80a6845b029c112802904de57a411994d926d1029e053821180820fb2053c0a7021200a4383803d04aa010410889d32312140cad994e9138d0846053803d04a20104af98304814f00a491b80290e0e08b405381790961029e11280a7095e511c47940a780521c1c1128041007a54444a6946d0e3a1b8c48083048053029c0148041043e084402880830a110846014821f014e08443e99695008200f4008825504a2042428481d72476101c8d5950c8a1357ec18242e999ea0a2c64e42118052084410f899904df0104182421180520104108823fa1be0c12108c0290016443c10f80a7008200f411a81d704ce04244bf821100a207e430b868d05c10846008800d064e573433797ad0fa2129cbf585cd0f0d029e1128029807a03dc053802907320844172823f04aa09441a78365044e4d2cbf1918b17360ba4113826f0226151c54880b7176d09be1378ba485d32e6c99d830904df2ea44308b98847f002c053802904220e6435197e32b26091c0bb8923269609bc91285472c7d00a60538041047e014408480a50cd21f6434a8623007a00a4008800d0016020c68581e50a1e3a443768619279a3a14be382e905ce3f1a11fc03d04aa029c084838f04a208fc0208011001a002c18283ed0c16509438b84850d662b5c284833909564ebc05740a78642029a3d6c7c90ec61aee3789256814f0c1c02080a7007a1aea053c32126960104053932d0609029e05388f300821eb427e83048f5b029c479804100a207cc11a824703925bca053c7ad06420c1c02080a7265a454a053c0a70082002c95491528f5b0c841838041007a1aec020915324c2042401e80d30016151ca278dc3034e176c2f288fd0ce91c2e1d083048d1b08e41bf4689a466429427a92d6868f08f41a34687a9ee1a243468e908c6f176c2f3870324ed0f6e34386830d0a41a4b6742c7858e0f6a2e1c5c3215915fe3bf94988adb1f5c95585c689e718dc65f848315a902ce34386850165092626b94d312e9055632380a509e609241238fd5238a15b43858155239515b605297a721cd13ce3238019123d101e4f68f1282331f04c2f892c81cf2bf4a598b0681af039c23a81a501ae02a42e7829c81cf15b408c84f32b3e0c6c408836501ce15fc70a945913b9039e18d87d5034a20441b2869f09e6385400980e720e21eb43d9869b0f6a096cb05842f080e56ba3dac7d50e264cc435f86348f6705943d8d33107c51eb6acf907101ce0c6c3ea81a510220d9434f834f0f5a13cc08c87b102923f2a3d8c7b1173a029450a80d117591ec62a2819101f61ec45d78bb128fa52145da47b18f7a196c94947ad89e6046470a881106ca1f540d2831b0d3e567c07d857f00462ea45dd82931db20ffc83a469f8d3e029c569457f829218c40348f3889e7046470a80130afe03ecacf80e709e62ff22bfc1192b3e0c6c408836501ce15fc0a4806909e63bd48fe82bd1e7a374c794457f802602d45d389332dc22f52279c14909e5039eacf831b034a08fc8ce80e70046029c40d8214823315b470a80130afe2dfc5c18b5b2aa62cf439593e3069e004c181831b20e22cbc5b28d77021e046442f948510c626b45bd457f8ada385418183812b3e0c6c408834f06ca1e940a4857f17021eb45be948502122d1408184e88f5b3854598881106ca2cfc0a4885b10a65b145bb839707c515fe31881490afe2c9c5ac8b35052641c4a008b5110ba19ec765457f8292196cbd188e1119615fc32d87bd0b1e04643d685951c3d1eb659d948516711e965828b1315fe2c042ca82932002387a3cdc0a506791afe35f8e568adb20441b28e15034a15b42a385bf00262e0c59e880d08ea523c4b9456d90220d943ea831b2b3e16fc70a81a5092e151c5cd81490a8204642b69389135224922b6c631092e1a7c3cd880d0ada2cc23cdcb3f162a16347f4456d8b7e203414985630ada25023ccc4471e751e5615e8ed68f1f11d4a2a91368efb02948ee4775814a42323a8d54f13ed1a9635293cf25791c860848e2105d51c2e3ba871c8d6f24dc0b2444993720292163c30308921ada162c2c7058a3bba384c70916de0a045a24709828a508a35dc251014a4c847f895f322a51ae648c8e2105162912347c03b04e5193e67a8493198d000e00190ce807300e401b95188c433b7441140df814a2d045ae80df16ad) (ReplayFast.packedGroup 6 0xc0c0aa81cb16b6029437c87971dee18c438b8b050dbe0c7406f8b27200e1bfc5aa400985822d040688b5d06060d8408c8a6f03962d6c4be8b5114a221941b887bd12ce0294004852d0d2e1a1c06f84d90b321c8c3a38851240d00261608b4101a22d741818361023229bc0e58b5b14a2219442b8869106e25f45a8819f02aa029477b83a50f262c640308b050c3e08640de800880c30c74a968b27021e2cd2004c2c11682046453781cb16b625f45a880d116ba0d840cf8155074a2c6405880a51dee19e433b87930cb2195c3de80610fa62944432885710da204c434885310fa21bc26b85bf12ca25a4ad887310132002443d88a510420e6c3708401070a037c2a483bf0a4215cc05684730d925f24148829b02e62cd411a84ae801303445ae896512d2210c00493c1022e52bca6a8b270b062cd4383938f16ad0186030809b2b610b060d4811903962d6c052959d160a187c3188f388233072c1c184a102322d043ed80d70edd046616083710702072c5ad838309422d4433d80d116ba1ef4052832b27de21943e9948528ae2d5c2b987290232136436f83cd8df21c5a1c1c1550ee90b06068835f16b909763ed80d72a01055623a81cb16b6126ca2a8a6e81a303441c189670f9225440aa86730cd611fc1ca8e832b6905561c180d112a21f245a082c106ba0e54379981302aa2d541b48b3529d209721cac1090ae10b060688b0503962d6c31882c10de6615c08482db21460fd477542c1870603444a88b0503962d6c3188b410f8a02940aa834f06d23f0459a886b11ba0b0433b8dd10d5215cc24b845516b20d462cf82da85830e0c5a081cb16b62c140528951069e3f0443588dd1a922d44432885706560c8438386310f921f142bb89490e461ccc1978b57052210ec5a982c10af22d64c1f84a111fa187c0ba9451113d0b06160845482ab0e0c0688951160a072c5ad86310f922d043e280a512aa1e143bf901b0e6a15cc5ab8b3506a23f04436886510d6218c42b88dd2aee52346a4840300ea3c4431f8b51110e210c1178bcb274629bc23a840881a30e0c5a081cb16b602941fc835d28e60344537832b0f8a259c1008e1716a20ac458c903d288e5504281815504721a348e287ad0c2d0ac643293bf0cfa549c47b40d1856203445ac854116a60e542f142b187062d0405283f90f920d7410083cd16b2282c1158b530e36042416d91ef2062007c15843cd8b7e0f3223fc05b1f150fe61fc87cd0706072c18e80d108fe167c379884b0933505438b447f87062d0418181cb16b629bc4be8b51014a37d4436881312ce2d4c721890f16ae1ccc23f88da81a30e0c5a0835d164e1f340528a0b034e1c6c08482db06d22cd434f80d087f3072c5ad8b59092e2d641c18b410606029474a8b53072a3ffa1c1c36b03960294a8393e3209612c4846425d964e2d040e58b5b014a140cb6295d11f81072e12e838306d60e0c12e8671313e0974a78817307060fe41ab8b3527fe089ca6c8b19127a62649f18b5912e2004c53780a5010e3694ad196fb16a21a140e543f984ba0e0c3a180130d2a029433891df0cc2236443c989f21f65d0404a8f2d005e3ab48e9810311d50e0e12e83830026297430f80a528a62d721c1c25d002629bc052838316b217dc0d48b19013a0fe4ace8b050c3e173ca6e894508ea2d4459397fb14c10fe612e838316b202943d8438396ba09740098a6f06ca2cd424c880c84bb0e0c5ac8b41002629bc052849907f224247ff825d0e0a5f84ac143f987062d641818d631ffd0e0e0098a6f07f2127c5a884750b5e2d041c183fd00b6182c4b78b5d16320d7c33f8e771cbd0e0e537861f0705182e4b390b48707067c05293a1266e21ac1ae83828b5f0c0c9a5457185b60baa2b0c3c125b910be3b395ae84031c741dd98570a16080421787d5079910be38e86f30dbe4fcc1e6879f085e08944a8442f85d6178c3f383cb25363d6c09680de879b1c7c38285e284031c7430a888500164fcc05287d3222648dc9988bcf0a0616ba02dc0a50c26016c1dc8885001e1f4c100871d2a9e48dc99887670a0646da100c05b0fa6184c442800f00160ee410093310e2e1e1c1d1c70d2b5d080602d8613076a1f4c442801100160fe40528201093e19a40418f8d1d06212415183d1067908060528a590f0e0cf202dc3f90c264d74442800b00b62124100879f0f421dac357960b30fe12c42f7856107a9080602d884907f2184c442800b094e0ed41d182010962020c86f98710bc50e8e052833d07f2184c9ae83b507722214005805b10920f34258808330ca1ddc36586df002211d432a93f50c162b2c10a8723150e2f4c5eb81a10b1a0e8a1e6c4a70403004c05486f313ce182c415405b8bc65fac1fc84a70f36178c1e68613110a002ca12804b0f6612c400883b9076a11d4052871d0faa0c0c02d84db2bd2080421782150ae2499a100c3f90f6612c4309888500161e6ca12879f09b60ee438e805b2bd20c0c3ea87c90f3a178c02583b526ba11d410097fd171214ba100c0a50fce505c93383cb04011ece052833d0c260fe4442800b0d5e1e1e30587168eef02943bb89ee8e1f02944f743f9814a0fe4846407d88b601f4253415f8cb6057a371c19f03322d322facc8d09362aea2e6ca0711fd140e60288f1120912be3f28a690845103e79788891de9))) (q (ReplayFast.packedGroup 6 0x136624493a089872f3426180690011130e05282db02123b5a25bc4b700d2019c53944b79516019458443e187c21ad43378669149e12dc50295e8896f08549a586b50cde19a43388a4f0026006434a87d113d23a1436985ad1122130c9bc807f252d0f8625b86b50cde19a45278a0507c112de0a886b487c3136435a866f096e13c402d81d507c24bbc35a44f18422010a26cc6b50cde0854af48a4f0fa215a400584b7910a3972214c79d1cfa42642de441b9d0612121fbcf6707fe4a621efc7d508510f4e916868b23d10e5e1cb94791e990e5e1ef83f724550b2e98c82ca82ab055448e426f9fca00c491f4155a3f212da03fc96d013601fc0aa90970b5642e41fd8ee882ab425c00986390b564d8452d407f813637ac2b9831b27c605541b5836500fe2f5c650800880ff4f8c6f5857300fd05562e78639035253749a481f52662371a03fc09b00260dac1b28155011a026c0098a9515025d4c4994015883606a418d93e32fca0d94123826f0bd6005403f83d3072e0c1220dd0b50fa21364337824729e205d427885e71d0a129c20d8b0a89e33e343238e670c9a1b2c1f644d988aa1f442f586b320d653dc14d896d0212425c2d5936086df2f4c6368a91161e0754c08409b8a2657dc26c84f106de026c28b436f8b3e0dba28bc4f117aa2a4c0468ec92e8261e4774436f97fa2f542788a9306de2f1c10e8b108a272fa42a28b1086df4f8c588836b01f60d945dc8bfd035213c454981932f9215ccba9969706de2e9a278c4f117d2151451944f1879a2f1c27887d31466282ca42945717fa2fd42b989ca8a070b7c19044f1b10a28ca26cc1d517a9071e0ca8579038d131e28193ee887b1c0436e43cfa63a303c13f8ab8872300a4a8f42cba11a10f405241a5802603ec930417b8a5225aa073c0e704ba0e440d2824b2645039e23a801302f213f41df80e716222f1c5ca819b02f612840d3862717be2e9c05094b3112a13c409a9113041505ee00995f701cf05e427e83bf0caa039c0bd83cf224505ee32a83bf02f213f407384750336131c2a382cb069e43a40bd938509422e4a263c655077e05e427e80e7002640e41e7c0130942444c3e983cf1bba16b43af960a85970efc1c880e7033611d416584a1270a189c18388e8859711d4073854703362e4c33e90f111d1039e23a801315fa4984581867d2f16239c45e889301ce12840048b0f03aa068cc4042658026375cb05861330fe2214a1d966482f719f40bd40db81b640b2131c36309b103e607c82630596099223fd08f12b61d62214ce830e3d057e0c9808d02bd0c3608180c483ab0c3406185950b0207545fb430d8186264c2ca8bea83ab030c8b185951626152c29f85128187162c2c880c31c5e2f9c4cf83a50ce619ac7db40c383aa15cc6f585730b221604061830d151602342478bbf17d22c2403283130e610c362c88581061a006437983a508525f8426387031e1d030e186847f1516023424787cd0fc6171c584817302ee127c032945b17b2100c332809f01861fe444694f52892031223fc30d0e661f343f181732d4e1bcc23f97e0861b2f94547848f011a5fb45478517093e2fd418696b317850c3658680650e620c0c18694e91745145e58684ab0a7e2fb437998308a272fdc0708bf08a0722a4a3f44d98f7e4a84ab744af83de1ba2252d447192911fe38185fe88e7460c10982071e1111560a886390d6910a62cf85130a2e60ac80844098f921aea087c357021d013e1b1804e8803140421443f98ce2390a196d07306590b3623e82cc875f0c5c1d743cd81ae5f8a1a3c73d068d0e9637985668657064419540b3802602ca062c14501890e6e3e48c50870b00fc7614383814a3c721b8c0a513e50c965f79096850b0a1494742cd8b02238a160c3131a290ad61409374837306e449742b18ce62ad214dc1b915ad099615a82cd2065098e7778f51056603e2118c01904e2511c0f08e67095508663d5821483973bcc80c41bdaaf24cb481b4155811a299208cd14f21d1045e09d86fc81bf162482140d18f7e5dba056c39d042250ca04dcb1100ca2a4a004c1cb16b600245ac80a501a2560c04d8b4116ba0d84971409b815a00245ac80d116ba026c4068365166902b60048b590396125c5ad409b9022026c0048b5914de072c82580d116ba2d6c4b2896929b20d9458c8765120d026e59a80d116ba00245ac81cb20962032030c6df0f7a0f3429640098396026c0528b5b14de126c84684ab00c22d040048b53014a03445ae83610b26072c5ad849b27de21b49d4808910ce232c3de8263014a03445ae93ef10ca4efc1b081cb16b6126c4b289690f261cac3938725292a3bdc59a86590c5e54b44108b19108608c49f0409b8012029404d84a12e2253048f3409b8012029404cc3e3064a0cf2030c39901ae00245a981cb16b603445ae87bd27c60d94bfd84a516690026004811914de0b045a0819f02aa072c5ad80d116ba1ef405293ef06c2385c5a88061163202c404c8ef70f26072c5ad80a52a5a099459a409983962d6c318871d12fe2c12030c2c1168203445ae80a527de002408c8a6f03962d6c5e582b1160900261608b41023229bc0aa80d116ba072c5ad80a5060629444be886510d62d4442b88dd06c20264004949529365e8c3c98b1900c22c1204cc2c1168203445ae83610fa6) (q (ReplayFast.packedGroup 6 0x14fc67a8cef28aa41c4115847519c23174a59811307d258ca126c133045233e411883cd193e015c1268cf5034e026c5b7819b0f820e2c29f8cef10ca4efc0a287d328aa41c467094570afa0b7c62e424d89160b8a118cb6f062645f464f959f013508a65b78e15193e0c4c70a8c9f02660424522835d1d5a39c467a87cd16de14fca2b8cef0ef24d0a0fac109148a0baa0d8c08d0265009609c8313032a0d740898293052e0e1c3c4878b004a043a0c6c14900ad0546260836c82531ea423395ed1121049e00a871c81d7131c2a9854d097d03968ea83f3094502ce1238ea1015d016e5968ced00a3158c2a388aa802b01443118013002a0ee4108805b025206ac082840d01665eb425384630609016e02886230cd2005410897e50fae004c1dc8019073a041407280eb26e60f44182401580a2188c00a805b149e049c442821f001660643e8831d2431049e1f6805b849a016c11f801480b708c4028801300323e341148619002a0c7c18e832702a2093435686af0cd219c434a934d25b6246c86f8fa70016003400782a32df6049c02d97e5036206ac0c686670796346c132971480b701447c68015063a4d3400796fb00260064126800d21be4b6c02d8231045218640a886951fa20cf47d381f504ca5c5421b8fc884cb0b9c0c4424d81060142123c1d72a8108c602882310d5a0e9a118d48907d901ae12396d080a301ac028985700d61c5452c41fb8542347a035c06b109604a618f801480d701ac00a81790c52129c054944702520144c2b8849043e1bbc9fa882a8253471c00a40c1891e13ca035c623002a01aca188051288652249f1824d043e212c37795bc80d700540288885002201aca1f8051002a087c442800b048e12ac92c94472c164f72035c0512912173c40f884b24b2030200ac265002a01ac09483f927b604a41fc806b002a1f3452c4129802a1f4c035862300a204a472b86bf2e960ee44428a590c860df4382800b179e003c21741299c8601ae00a81291bd601ac3568671025200540d494f106ca19a47c681fb0b323c1a094c129002a1f5c13280190606188c334824707c21ab420d82b5286a0c8439187a707c21ab412582470cd219c41a787d70caa0db49c7873904620a1413c8fe31a5e0c1213cc01928261b7c13c4285814a016c1f14279a08a0aec2078caf067a07d413c828519da2aa215dc1d51a364054107934f050a130a15ac129048e4e4413280190c460f8435680150fae19a420d97e50ce20c840fd926d04520db49e68337057504a61f08265002a127c09481510ce2603415a8ff7067a1fec0fa42b5825200541f0849f301a3a2a094c3e1042a19c452b801524da5bcc365805b1e1a075494f406b8ada0056132806b002a0144a18862300325224442800b06e604a442582b5049a373cade42b5a4b20e3c35f41298dde0306b05822880d7005413284b102520ad400a8f1904ca4234052943100a2075496d915b25f646348108f930182180c0358547152104a600a82b504ca1dec00a82b504ca014472b86130b4a22141dc884b0c82191c007824d071e170a047ca910b1a2a5200ac3e10d5e099474e86690c46006404785a5110a003c00a8321144a10a4094808301fa2c2a094c2650c46023c1f08e9d0d5e006433480150642289439188af076a19c41818655042a0bcc73682331f1a1b7c0418b2d21260cf42b185470251005604780150636020c6d94015842a099433882b506060052047c26507c21abc2538e9d0cd2188c00c836f042a280c3d383b106420544240840f09ca4e3c39b842503c218ac04744e58ce2169a240c671079609941f08e9d0c461abc334836f042a280c00c81830e6d0ec61d8836e881f41dc9e343b182920f8a1b7c2650ce20ad418183b1002b00541b2836e802b099400c8151002a09321d8c2650ce20f8420783b10d5e129c74e86690c460ad400c8303064222bc5128723090249cca3280830a8e083a261ca95033a2a12240c6550902511c1239288881f425c0ea84d7014a187c2074481a3c204a4a32436f9736151c1b7442584ca00641f086231d3a19a4357841b0ab2157433889c6876309941f086af094e3a7433486710c4600642d3875316150ad614e8265231611d44f442658c46004c028888500220ec4a18826501a6522400984a70d0e17a4355987e84cb188c0098051110a00440059489076250c406b81790606195427e95e925e65f841328475049a0d3c10a809b084a151c5e282b517250feea88984e8763069cbe480d70026014496d926c8397072c009928c85b70d8c27242c19e063e6416a911d26523b920b4c10912320baa099c169198e04cc566849b0a2e32143e280a50012019416d83032b6205b416042db8012437429f83b08267145c6428009033605a466387c5014a1204181838b10d2201c0a2867d09860b6c18e8c4d022604cc1fd83ff135512060b48cc70a42120465b907121b914860a290dd014a42342508cb70a52028429045298a2e0d746424521a1ba029484684a1196e145c6428009033605a4663947110da224ca1683b1a22633020b4c013159a05a41d884832fca32da0b4c517190a00241898013159a145c6428009014a019450b90dd2fca32dc04f853f0bc233046649113306205a485745178986145cb4a8cc48a2f151c00445138c62427a278c36b107d) (ReplayFast.packedGroup 6 0xcc25380750606005406b80bb2b8a212430a9857110a004434388510e461bcc36f803326465444b89818f309e00cc028805a817701d406b8015060600cc8e394f72f660c848d887070176085404c82f302fa01462f18b2d02c201420bed35f2eea05f420740bb8066129c03a80d7238e0c84585937708b64d7c092851f0026026c38397b329ee46c400a80bb2eea0c940528db90d3609620becf4708fd02ee03a830301ae00cc8e3847516163414382851f0026026cbd994f7002a129c0d3817d0a5617a421580ba82fb05f4253847508b652a44ff85a709d60f2c32d8db8834f1c1428f984f2eea02ee1928db901760e0a0b0c03308ea004c32d813d100502ee04d865b17f224245e4409988e6565a03ac22500665f8c100871d30ca21241dd98570dda11ac58581d526be1fb4183921305d60af4894403380ea00cc112407580ea00cc12e84a101320c143138306813300cc3e993350e3901d6019807504ba004c0b0809b0176026493082810a7e444c5c84161806612840d383ff07d2058493741a79eba0f9c7ab8161b01a07ca05dcb030a7e444c5e04099a39a00ce05d91c70066069c250816113d6619404c830482c302ec8e380750066069c25080130fa61c4cbe48161090a082c280978f30e1082eb6d89a713e208ac4e24161a38e004c3e981a72f921c4cbd783fb0a021564be889c48177069cbe480bb0fa609749a1968f0a02140a05dc1a72f92097405d986524d902ee1828033034e128404cd4e10415020649483ff021a591203ad193006700cc03a816104ba5714936403382c2026404980910026097414a80750582528406681a7006602ec04087d3268624fc4fe84d4810300cc05d816100ea282c06681a704ba02021a0d10d21d902060be80150fa61c4c37686f510a240941a08321049e0c0488680808177069c25094f72f921404bc783048067024403a84a1017617b41c8842100650e46009809904ba058402b80cd034e431c9a189ce817712849d683910067004c04c825d02c2015c0528075002a03340d380330a6a451c2ad97c88067354c05d803302190e4612e816124da01d2160cd4d1185026604c833c839f196c08c40998942024c048898b0fa602641f1935d1cda21d204cc4a1013101d625087d322264fcc38e85ad00e900ce109803282c3058410f41cd814a3e24679810d07ba10c4957416189420894c0691c700eb5714182404980020e3c88183bb0e3a01d4024821e80eb01d400a83bb2f662554bdd850d07ee27fc3a7874c80eb60a4c1f404980925eec286983f0a0e01d2024c023002a0eec8e3851880030e3c881800100820eec0119829021660fc0248075a4ca2c2a024c31d2f6635fc21e932905820ffc8ae9227260500068818001071d00d684686b5006900ce34d809a800300041dd919121c6010415f8d7f22fd008e1dd871c80030124085800122b21b0426e982b22be008c1dd93510c3a4234a948633305223448ad88c909c100060118049077660ac9a88041211a000434d8d7f057e48fa000c61d0c660b9c4668001006620bc76982bf1afe46941228fe480930eec0b040358d36087c04d40238776049c1dd8023048a45749819301211a408cb2388291192042c97c84dd0d820afc270923d25f614341c84023a11a457412891b327ae087c981860d0e3a3e54024802f006a073c4118075105e4bac0e6984505ba008c62b438f9eea4b021c5c25721bd0df623e951286bf0d7c5894283813a0a0c81343738b2a0462010c02102650dbe47f870e866f004cb724327945e3eca18cd5eb25920a92174c3cf180e1d541e78c6a85c70b8c9a3898885c724e421f82e926960b8a174c90d1272191421f91c31d0e35c2171cf5524d212ac22d897685bf005411242cb846a29a215dd17d16120c4c5df42b59f6a4b1427a909c855b005412a42a39cd6148a150c5410a6d01ee004831500f50a5e375803b0a450a16818906520c24aec82c4279a0de2612132c2110819093676f82bd1e8108c6052859528ed08ae3f1966a84531514004418d8cca055e25682ca823f05145728063023e31dc15682e903623274732886d102604e4572819f055e055a08fc14500c6327457282e9023e031404e849b0f8a2db41898978823f2b9403182e92a5a101a031c00707022d1408f818d0a6e042407d8381168a08a418f853d00c62f8a114c2eb07022d1469d853d061231620c6c109023e001c1c08b45168e05140c680fb04520bac8be830917ce316cb008319038203149d3806509363502114c0fb063e018c5f3418d8702048a08fc007168e2b940c68ae9021224641b18ead04522b8c1b2811f06364da2114c38113c5063611487350faa042448c989b29b22a2c062818d22fa05a418d8aaf1d02411a114cab7021224641ab836b1d59001e4b6839927c60c7c08497f7028a001c5748a8b031a08a2003c31b063e0c0c08497f707022d140a2806317d608a41b2800684530054832865b0265018e0c68062828b08a404d814515ce06345b78a450212018e0318ed6845308a464f822b31365a5431e8cf919ea0d944068c78845308a41188cf903ea2dbc18e8109148a31741ae80251d5a0da463c423196de0514573821d026508aea4381450c9e2b9a114c31316dd05161268b6f079a327c0cd8231045233e40a2957f10d221b440388930a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d240a385a7273e05547b981a50eb60d1206bc09303e202441e68c571b5a230c18180cd019e099400d80e7002200cc23a8ead0152035c2b983cb0a36051c9c685650cbe46e206bc0cd019e0994756809303e202441e68c571b5a230c09a830300665b7c043801b08ea004c06b812114965172090c0fb1695035e06680cf04ca3ab41e680332dbe021c23a80132cc232f4a8b970e815311fc0904059819a033c132801b079a039c019847500b202a406b824f047a27b43a4918502f62e6a06bc01b0bda03341e680cf0022035c18e8e09068e213206bc059044502a62f680cd019e099407380a880b317b406680cf04ca039c02c80a9a63e289c15c40598bda17940488093019e0334073824f263e27b411c8a27044a0bf40f3401b80b2006c1e686f10dd602a400d86f30212035c097877901ee04bc00d80590e261304008801303da0c12097c05900361c4c3e480e7025e05843c187330e6a28bc99f41619d7a1d12097c01b0de6042402c80d703760c0c1e6803308ea04bc2b9816105823ab42d1985b257d058611589091c4104be00d86f30212035c07bc0e700220f4c0aa813281af01641e6801101ae0c1407b822c824308acb308e2081ef0f3402c801b0022035c18287130376004c18e82952bd2047418040d780361bac3788059079a02a6329832d00760d04190405980361bcc11283cd002200cc009946d0e0e1c1418381f50e42105414390e68037006c18180a929d20162054c01b079a0c0c3e4981300662caa02cc0e7015201643b4801b06060f340199009141225243828b2a80b31f2400d830301ce11b200dc3cd01ce0044019847500b2035c00d8109025e0d3c1b4812118ae1c1c3e481612fb61ccc1e4966101ee388486590a11ee6112c1934161869e04241e6801108ea15cc4a4966108c238844d7412f8036039c054c0332585006e073817100360f3402c80e708ea004c0978009257e02a42b997dd14a904be00d8059079a039c008812f02de05847d283f525ad05be00d83cd00b2039c0978547079a00ccb6f80e708ea004c5a68b33074a1f0cc40835702722d2445c872d2772155421c8d9a82c30f3401996df01ce11d40098547169a2ccc1d287c331020d5c09c8b49116e27443969438825f0e9452a401b825e039c00d834f0e31006e073834f0f0a15cc02c83cd08ea004c8e38171003504be02c801108ea59842b9851d1f76084408241218e4259842b992ac8037072400d96f881ef0f3423a8013001202a60528909191a1b6462f4073825e002202cc07300b20f3401980e7002602940048c8b19b201d492f835d05d621b4358839d10260abc3c2941506d231bc0128c5304221062039d1c700b20f3401996df08ea004c0528009191633645e98161094d01661e680e7002200cc009807302de03dc65e824100b2471c0b88a0d0152129c2308f89021a18c407d8b0e823b048408e40a9879a471c8d887c918ae004405487690a3902a601984a70152004c2f7870701ce00440f88ddb019e024c04885511de24d9202cc24100e60f3407380110066004c5b19321094e0ac42f7805924aa05c45064059819e03342ce801106d2252402c89fd0b750ac6008846122a5097601983cd025a0cda120c16f01ee01cc00891db02de03dc03983cd01ce00447e797690482471c8d8851d0ed2093a120c01104823a1c9e1424180660f34073801104ba107420f8241239e03ec19b425d80223a1a0b7c07301ce00440b782eb0d625284990890d0b3a3a1c20f416f80e60f3407380110066315c38387c9074a05bc0b88a0d04ba0ac42bb97690582528439d42c181ce004421942b1874a1f243b4851d29421ac42e6425d81ce00443c289551d5a528435885d91bb505c61b4834282df039c03983cd074a471c0198013289e05bc1b4857e82df0f340198013289e28340b78b4b18d232ac09c85812abe202c42b88a7291a513411384a482df0ac463f892b1a0250844058857114e5234a268227288e33aa039c3cd01ce0044019810904ba05bc34480330456042477783cd04ba05bc37380e704961f246528369069e471c0398203178901ce1e680330026513c12b874308ea0ac45bf8c7f0b2215ec0b881390f121e344058857111a0cc4113863b288e197467588d3107608bc472807308ad0ac63e2828701864d6212ec0e700660f343e48ca506d208ac0848011002609748328c9d028a31dc3e2857a855f15cc004839501f624c42ce8cd284bb38a411585a309f210ca125c10905d608ae08182ae84330c4c828417980fa0c120aecf370f323cba021c0110422010a073c15d0126092c00a822508d60334067840d0022039c7d8415d82ba0054008951105be086411583070c0e4ce41f18d2d015a05e44d781a509b6512c88c921082f305e43d5422b8066352a10cc2df02f2005400891530432005400880e722a5057600a801302ba0f0c115871d0c6e0ac48de422b802a553a0aec0152fc605e432a803308ea004c253944702125b7c0ae82eb03ea1c8418681a511390576019815d0a820aea105c6912931010e0498042834f1634188418f80262e0c09e8b4c82fb0d841b94161875e144c0e09541184903d632d800881af00cc25340bbaa2209548d3804c814754441288f231ab603d48ca407581f6002202dc09101464e1c8984051a4f6472c34d927c8023) (ReplayFast.packedGroup 6 0x44ecb7941a5804606dc00a8f6d034e18e4103869b013618f418e8f6903763dbc0d28ead006e13bc17381450c320a6a0ddcf691eda069c00886df0e961e14a3b82bf046a3cfc16a954b1d5906de38e95c52de5069e5298f66834b0eecb79418f8d2a060c084807e83171d140c388fe83071154051989e82f7028cb4c852682f30e5c328922282df028c6c04161814656ea0aac0110961053e0ca88fb098e0d8421c84be825f11d42cc983e824306bc5a2830918910476096800881f3012c7454023804603e4b788f6b00964a42011c02324b60054952810d0ef9008e0118ead059244e2011c30300465bc207cca53253103de34c814481cf0eacb7940dd8a6e0a8426740218a2a008206bc4a70199034e05184a8808f011c06e87dc819f028c3eb9382819b028c35a40c1a0460ffc76340bb811a0df205ac0b5018102a64028f8107ce3e52051c013003200546ab40938e261c5428586150e8a16dc7278daf0bf1024696790ba810b3964128823b2c5901ce00880d300e600ac0088013014a12342458085288e082c122881127a25e1c63f835314a502163c7802a80e7004406980130056029424680730136089400891c72b8a0fb2039c01303de00ac052848b08ee12341e6944f20e230b464b405d853a00aa02dc17712fd016607d8357016d014626f84dd1ddd010e7da8f7f09ea3b7a015c01101a600ac0088043009b00441f640438756571402483ff0f7500ae00d801100560e3c02495c51dca3c0c16a8f988067603472e402b80220eac1f640278022515200dc0d3002300443d787a7003612e462a401b802200cc00d871308d61c14585401b80220f343838c570e390046015801102f2010c00d80510022009c0738448803701440218033004e039c008801300ba016465e805b01ce009ca88801b079a11d4009818f17060c0c625880d009a220c59e405d879a009c019802b2a22006cbba8b2c80b75074052405980a2016c02c8043004e544407380110502017405c80a51252507412e853b1639017600d802b0066169a02dc0e7004e006c1e6923a80b300ac00d80330b550146019801b004e544401580e700221cecbba85e2808700ac021801102f1010e015821122f20f3401980e7004e006c00880430b4e271c05294b1276d010e108802b0212135c8bc802700360f340738011006602d439d929b138e474c8ef8fd71f8a475a015c0270036039c0088033016a00ac4e980430422042408284d709920f2c8fb91e9240a3f147ef40438022039c47f801b0012274c019805d28f60162015c0850056039c0088616805700ac013801b079a039c009944304a248ec02d836d06723f3c0218225043e1c54039938e8087009c07382511f9e0f3400d944306da56e48d3805b24760ce4b6e801300860c8442884d108ba3ff2021c0e700360f34a2191a7247654440088033002611ac021860701365784486805105d6425c0d284d721f10216015802700360f3404885e7012602147e780a90dee033405180bb060e135c073801108d616c205dc01b004e0f3407380ba8147179c7e7808501ce009cb6e83cd0e2a0c84051862503c24e3c12140cd8bce00ac87082430e7e089410f862510a102a662a80910022060c07383cd0122024c0428fcf0152315c2f3802b004e5b7405140a98bce009c00d83cd01ce0044019801301524244183890d019a3c8c235809b09ee513c0d382c6819b039c1e6801b247607941ce80f8815300ac0139511079a0be417f80ad03c2090c1999057034a053c1628eac8127009c0738250812300ac07380272dba538400d83cd0bf2024436792751f9e4a1c12940918056039c01396dd0bf2538400d83cd002202449ce8fcf04a60db44ed88bf015a146a048c02700360f34073801100260424a2191a701f2471c2b7805702c901ce22e869280bb006c1e680e700220db41b7405987964852015c02700360f34073818a804f006c1e68033019a033c132805906da091403985dd0bda17c439e868f06f6388c01580d70796009c02e8091060e0bac0d291ca8123089402ec02700360f3402c836d048a033406780730bda177434785f10e7a0dec711802b069e09940548c570e2a1922013c01b079a01641b68245019a033c03985f10e7a0dec0488093002236b44618335004e0c12015c3cd00360db401985a71376051c6228e0900560172039c059048a0f3400d836d019a033c1328011006601cc2d385ab1376051c4f288c3023a2724704407380b209141e6801b06da0d3c06680cf04ca039c008803308ea004c06b939f00e60c0c0548b7301ee06dc1b8830102aa5d7c14a40a98606006c1e680e7002200cc23a8c570642087c1f180a50a123dcc4bf80a881ef006c1e6805906da091406b80cd019e0994048809301ce00446d68b7311860a349b2888f004e077c0ec80fd1386073407b40d7828e279453488c3023a4242039d39f019a033c13280e70022035c0aa807281af039c00880a51ee6455c1648b6280b3016406b8033003604842d383cd07961d24097840f14ad04be008834b047d04861e6801b0e92033c0668121028e616c46182ef22f5035e00896f280b3016406680cf04ca035c1614121879a006c3a4814726aa616c46182f7043607cc52b40d783e2033406782650122024c00d83cd01ce004401991c718ae36b446180d72536)) (q (ReplayFast.packedGroup 6 0x4d0c2848d91288e29a49e180211ee6172c02d842480431c142d4850112fe06142974003800a0c7c1938005087e000c9938277048a1ebc01f93cb1a461c5a001c455087e01e401f8347014a00141cb8245064e0cdc00a833301f6000c0108545067200b411891ab291500b686f8ee907d642a2010cd8929ee5ecc10f80210ee60bd2010c36d028607ecb1a4005802a00b40528021072e00141828347007e36241eb80351dfe0ffc1f382d51dc100d608696491f41001600a802d014a011c1608021072e001401a800300fa42ea01ac245072e00b427e95e9000a0054052804705820ffc01a8eec800b091400a802d008e00140104035802a1a6c01a86390135001627e95e9014a01b430080390c5a0fb431a920f00fa043441183ff07e620ec4178f21000a3c52036c0a5068e00fc6c4935d0bf601b416a899b07fe3c2434d844880db046c08683ff1e4e3c2c78f86212c6d011e0168021072e091410a82030f5606241828205040e00fc6c48fa3042a005404c80a5066e0d1c21f810d00ee084c10384af05da447a016c3e3005a00841cb803f1b1212f402382d51e79011e1ff9174805b3bd41ff910680430e5c1228327069e04fc08e8021068e10fc01f806d049200b40238d230a0a08544808d910c1e0af478b404793be08348ea402d802a44248828ef521d640c488090f5036600b41cf8435026605340a580a7221618143a581c50cc6153c469883b268a011c325822f1e2235e442f9436814f141410a910712020fac87f4021814e1ffc00a83f502ba3b5c01082bd0a663ca208ec13f072e0474a32801507a60a140ea8a14823b04fc1cb8245002a0d1c21f803f00f2092420781d5179a0474282856b17a2160c3798bd6823b06fc77a811d206106fe4ef81fd005e483c41388d5023a419477781bf209d103e1cb813f087e01b41228327002a4184882919f240a182415e9637237e208c41d864b06462d9c9c689a0827f0054052841b088e0d1c2078259027e112622a809a827f0ffc09f4447888e02941cb851d0ade11240a4844a889314742b78449053a2fac2258deb06ca2f9c5d884931019112e185808300ad112622a836b00ad111e20d95c5088e0ffc1fa92cc888f3e741f98f788837029400a81d50132111c21a90b1068e043410982071e010ebe0ef944706850b0620d83af08ee123c41982c0808b1adc04d401380260112008c0112279024e0098092852f004c14b432980220ca2151c01305450ba600882e8887f0044c3d4231802208c221ec0132451001e00880068167004c05943df80260f7a219c0110be910c600887b8823f004408f418d80220632047c011011d05a6008816880c7004403144078022101a01ec011007910be009941a885700448e8409580220252214c01119b5109600886b883d3004c0f4428980220a22155c011055510860098596883f004423243e580220f9220ec011096d106e0088ef288330044822440d802642d2204c013111d0fee0088b8487f3004472643f7802215d21f0c01313190f7600885c887a300445a343cf80222e1a1e6c01308110f2e00889a487930044a3b43c3802248921dcc01115f50ec6008963e875f00449b843a7802237f21cbc0112e810e56008934e841f0044107439180223fb21c1c0111fed0df6008861e86f700447d441dd80260772185c01106150dce009864c86e3004448c436f80263c4a1a9c011130d0d2e0098e90868f0044c22434580263a0a1a1c01111e50d060088a9686730044b0b4337802257e219ac01118710cce00896208663004457b432d80263832193c0111b490c9600895a6862f004c6e641ab802206aa188c01114e50c360088a7a85ff004454c42fd80222a3217cc01115090bde0088ab885e7004455942ef802229aa173c01115450b260088aa8858f004454e42c580222a6a161c01115490b060088a888573004453842b180222af2157c01114f90a860088ad8853b0044545429580222aba146c011157d0a1e0088ab685030044571425d80222b1a121c011152109060088a64847f0044550423b8022299a116c01114f108a60088a748447004454a420b80222aaa100c011156107d60088aa683e3004453641ed80222b020f0c0111589077e00884aa839b0044256417980222aea0abc011159101ce0088af480bb0044547404d802229da015c0111585009e0088ad0803726bc15e8178803300440ab40138032004603980110036471a008c1ed003601cc1e6832103be009c0158013042a0bb400883451b160732008c1df042a0f3401380112bd2078498a805c8037013400d41ed803607b4026d5c5009907b600d82450022548c03983cd0642077c0f6836d042a07841768a1883db0f343e481e18eba01ca0efc013004e4a3401541d992f612120e6ca53005501ce0ec801300560734246802709162dfc039822525a2072a0ecc01300565f8c0e6848d004e122c5bf9787062e089494641cd840201320e4d729183906ee0518ca8808b1f4402241b7814611a20d3c2290265069605195cc81f3108c1b7403781ce3d8401b8f6d002a184c7a98efb07720b247564037804617f40738f61006e3afc0d38f2d0d363bec689882711aa1a9c07c8f64806f3bec01181b7002a3db40d3863900223cb4103869b0136468c127821f034a527c756803705ce186c7b182330962) (q (ReplayFast.packedGroup 6 0xe641dc836507621ef41e7858d13c21a744064005803a00041a18149078603ec181831b07f6001436f8021069e0dac1b283b908160f3a010c021000a0074000834302920f0c9f182db07620ee42a186f300c500860028015003a00041a18149078603ec04d802907765784084839d004207e4127850f0de64f8c0438ddf07720ec4b3984270d41001600e8001068605241e1800500424f8c2a383b0804300740008343021200a408284c502920f0c18d83fb02260c0c0c8838d06ca09941e780970526016409c885505f9001600e8001068605241e1831b07f6044c00a8303000a0dac1b283b9079e0164ba985731bd6023a002c01d00020d0c0a483c301f60b6c75683b906ae05c41e74001800a000403e8021007a015c0248713002a29340f486f10076094c4288745046e08e439980f880af000403e80152f6653dc02b87c91412287411c842e80af00f4002807d0093005491d403d800a01f400a801d051201f400180388043012403e8001060a008401e862b12020a6c084403d803a001403e801500420a243898001060a00a40c081dd007a26a49bc9294807b09c411a8151007100860008305000a0074a7b8057007a07443e4802104e1015ea7b97b300020c14002801d2a82511c99682351412020a024c0292d81001603e831b0faa53640008305265a1744aa0803d0e26012400284850b6e09d4138921d126a1d040c28245099602e47fa8ea6800b01f43ea8001060a0c6c9969541007a174400e8149013600543d489a9079a25b40849569039a042400a8305265a0604a6c93e324860d3c05287a5000a5072024c001015e0c1201ec7172f6653dc3828410804308d4041400180fa000418d8015003a1c1c01e80572fc248ec0108094807b00f403e8001063600741a984d701fe0424101403d807a01f4000831b002a48ec022c003012900f600e809b00fa000418d8353002a0c0cbbf8289083200f405281390186557c9dc88672e1e0be402c849502565ffa000c099003a052404d94d9009201f400a800100ee01fcaa0869100f202940ea80450126434a03fc01d0292029c03f4077803a01240a4800101361f54a6c807d002a0c0c0d493e32fee37ac001834f04a21e9403b80450a16246c03198710a722e8417e80591765029e00e81cc80ff173c03f80a880031f541d5810907760e74c1489a92f6627346f5921d2a8201fc0e68000809301f41d58015003a4cb4aa08215013602640ef85cf1f2e13ec05380492ad1029ea6c896d025a26a449a8b9a81330c8403ec01d0e3a4fcc04c80fd00fa1bd4288811b265a029caa093d50fa607349658235061d046e03e80fd0e3a141404c935f015d01f69f9871d01fa1bd403e87d51a76029a03ec01d06a601f418a8307062648dc891407d803a0d4c03e82eb025a3d541f98f5c80fb007438e80fd0de60fe49f986ed0dea00ec014807d08d600f41ac836d0f6d03f600e80fd06a6015c07f811b02120baa08dc01d01fa015c1a98315060e0c4c2a19237178903f604c87d5275605dcaa78d3b2481029eaa7871f143a08e41a240998e3a0c1430a954f0132007494280a72342142c07e8239046a0f7c04140fda88e09cc0bb842b2f924b2c05440a788d618541de8637001607ac91b841481331c742e882152a9e1d4413a834b030a5f5404c8615060902661a2871f0fa61052041c3a706da00e203fc475127501f611a839d27921024074834c80f30a9415380171fa501de569826b0d89016ec418242803b1f4405186b329ee1f4405186b30d0217ac1a58109003a028c4b787d10d661a042f5834b00ee083c0c7934a803b028c066863912de1f44359868100b6439400e918080b71f440dd80a30bd61f44359868106de0d2c03b906b00b625bc34a807f06420c2c07e8539178101de06686390fa2028c052896f0d6608540bd83db2a6a002c80283b72c82221202dc0cd010609fc036805b171901b605187ee80b709fc1ae809f08ea067c2068b970fa2028c1c081bb0d660c0c33b88ef10da224c22c83bf078254ec5c8403980460ffc01b4033ab8a0cdc019825f273e4f0c2f28038806713c4ae283e3048a1de4c1f876308aa537c25c83ae8033016c00c803280b7000c88840398de20a8c979830480671db43b08337179e57bc182401980321cd422a8003002a025419b83272efe093c02d821f00660d24896817f00da0bd43b687cd00720632036c21f2efe3954b61900b26bd016e00a801900065dfc39a845500b60aac19080150022097c14f90f280b7005400c977f066e016c9fd80031caa0c9c8a58db72df5016e19380190006005402d836722961d1417896fa80b71cd48d840198006005400c91a3049e53acb778850808f38849f68eac8033011c22a801500b60c843e486f30e261bc43758d23052e38dc01d824702ee0e6c1ee81870031016e19380030f9e4f7c0ba8705309e1cbc37885310da60a5a023c327024a613c39784208073055441a4003848a0014001833d09fa437a019c3c527f9000e010836908aa000c0028397048a0cdc10f80331cba252c1f7845f057a22d2019c21f02aa077c3e6944727fa20c43b18d8f27b90086010831f00090086001800500421a8c10f402d83be10c41c74021800600141cb824506da008410f8455063a1424a2381cd0065008610f80a5064e005422a831d0fa6) (ReplayFast.packedGroup 6 0xe94099401f88a2004e019802100261ccc01e40138066008400993f30079004e37986eb003e534c00784d300660c7c0008713004237ac00986f3080e02549d780dc803f00cc0109367003e00ec18f8024807700cc0108deb0de6260406e4033a6ce004c010801f0dd61bc437987c9076a0f4c0008033060a089410f803b0e260762019c5450665009600083d2804300843bc98652de5008637586f10042155c01d832d0cee1ebc00f803308320d740818357008e166c031853901320094162802b056207b417983770276101405084010a5e044412e847b0969009600f810306ba1bc43758021065a1ebc3bc8025015210040358c92813300843d787790dd64afc04c8c868153007c081835d0de21bac010832d0f5e1de4166802519460266200806b8a5e1fb49294063968607c400482cd1691011e1ab835d0066106437586f10042155c01d832d0ef215ccae08063008e2d32031c545003d011e5a581f1162e25744b08b330f8602ea019c77927c60d5c0108d3b0dd61bc401d87af0de649dc18f967f003e00cc2218063042a011a031d00b308261d2023cb010a862eda019c0211a761bac378803b0f5e1bcc93b831f2cfe0452010c7790ec22144c13835d0ec21f2424287050ef2007c37880b900423192012c35718ce0b34630402186ae14e4599401f8de21bcc3e48063008e00940108779003e0d7405c93ec803f00842b9801f008e1f2401286f300c621442bb81210e42092c0b49661281a11d48dd81448043011c3e480250de6018c2bb81210de6018c023802500421f243c1801f090a1c144288577069e0424390824b05d621c407d80df10d22da442996c506d2030a00fc6f300c6011c01280210f9221442bb86f100d600cc3c19833003e06bc08482eb0266026431c8425236d02661da82e2806701ac3798063008e009401086f10f9221442bb877906ba06bc0998099262600cc92a409982d202347f5406b808e1f2401288510aee1bcc03181210e41009637980630dd61bc43e4832d0076155c0a28339015215cc0638025051a32445a2848901321fe4446806b077e14fca418c988133018c1468099026500963798063015215cc06384190de21bac1968049008e1f243c1801f069e00ec2ab8339028a03143d787c5071221949df80ed05420c44a2282610382089c2e5817302ea54941808287004a0a52076c6f3015215cc37886eb0092011c3e48783069e155c0a2803b018a027409984950b71031e37886eb065a012402387c9015215cc3c186f300c600ec2ab8339028a031433b874308f2047c063834f0af2162ca398ef7293621b443285fd11264efc07682a129ea071413040eda8e621b44008ef707fe1702063c6f30dd61bc42ab8123023d02a637980630dd61bc401d855706720514062832d0cee02a40638479023e518c1fb81ad050643bc64883eb1bdd031e05486f300c61bac378803b0aae0ce40a280c5065a03b41468c910326027424480f1018e3c6c3fc8139027622346318c9b2116166c07940f18de6018c07681b1051903b605486f300c61bac378803b0aae0ce40a280c5065a0654a39886d10ca204c9df80ed05420984113810906e23ab40ad9421003e04d4a92828681db02a437986eb0de2155c0a2806300760ce4a39886d0f8a0cb40d893a9137e10a205dc765082502a61a786f300c61bac378803b0aae0ce40a280c5065a01241ae89f927da27ec1468c91091202ec054811e81770a3412f81331936369c04c40b98aee1214724823d068902a63b2907880271bac3788012808f1cd43798063008e0d749f640478de61d8c36686f300c602e4054885710ca1cd43b1822b008e21c4a3483030576082421240b98152215c43287350ec61bcc03180b902121064023814506ba1f147568425071102a639a87630e461bcc03180bb01520424023835d1d5a030c087832f056602e406f81091d5a10948e2831d083a00da05cc6f10de61f2405c40638306018a05dc6f30e6a1d8c023835d01761d7c3d491bb01ed011e0848046817711d43798109032e1bc418b87330e6a1d8c39187a70f921f1c1ae80bb06060e1c43688bd038e0f645b540bb82123ab4061832f021e02ec06fc0fb1651030e07d8b3681770a4417d81db03c6313a05cc4550ebe1ea43d397e502660ed40c540a9993a04241ec8b6c80b70dec02d40138146004a053c581029d02660c980ba812b1bc415140938f4204a201ec03d2e6d023e13d81c2810743346d1407f8922037a03ec1912c6501ee16c817880ef000c011406b818a52cc6484059818253041c7405783be3972024c127004200f601e8004804300843358611002a0f82010c015044a028c00286112e9656f48de93530fa6279c33a86432bba582c0248021002a079c000821514ae015c0b9817500d64ce48e2405781460054192852526724732010c04900420aa436a96fb002a56cc0024021804203c400b804901460b7c03c81eb03ca3614b05402180420014024938b00ae0164007934d000a03b400b801522a60a6411081f313ea07542e28ff880b300f4024801504360c1a02bc00f269a0fb2010c04900ae008403d4057802a02948e64049802a48dc002403d802a0e62002c0a305be0012010c0150435007619483130612082a002c0110003007400083430faa052404d83c301f6064400282e50726)))) (q (q (ReplayFast.packedGroup 6 0x6a41be97c90176173c03a8ed704ca60a423191e2800f009c02385c52682011c024859b00e61f34003835100320ed41db98570bba177c005800d001e108c2698787070a00d200cc007008e0d440248033003200940248080804b011c2cd8fcf01a9001e0128047004e012401980190b36171403987cd00264d0c20f8007218647cc86a90a2800f011c01385c50f9a01cc2cd80132686107c1ff800700a23b9a003c073000e0044140853f0621009601380470126166c2e2807308ea1f340998013087a4d0c526841f004a435477383ff2185011e024804680e701242cf8046804f5fb41f698572fda0424c1998630b9e01cc052803d02660d440048027017a007a013c0a5004e0c4c21d40bda11a0d3c2b98ed7017a04c4b3c9515136501ce01983ed007e5fb408485cf01b63bbc000831d020603fcc19801f0ed21064c3180490f9a3414a7b9569099a390447a82bf180201cc13780bf1f55040ebf681090b9e0124078810301b655a2081c03f07d903fe00f8003006503f6081858681f3434485140ab807e0f8a02cc65b00b100be7e780aa804b00bc012402d805e00b207bc02f039103ce0178230800f00bc00340f1805e051204dc02f013503b601786e281bf00bc0fc40dd805e0de206dc02f0849035e01783e481ab00bc80140d3805e0fe2067c02f17f1033601783ca819700bc1e440c7805e0d4a061c02f149503060178332817700bc19240b9805e0c3205bc02f183902d60178b20816700bc12e40af805e32c2054c02f1919028e0178cac814300bc0fa409f805e303a04cc02f187d025e0178b4c812b00bc6534093805e077a047c02f184d01f60178cb480f700bc6214079805e30f203bc02f02a901ce017807305ee54dc100404b872e042400a85110a1e012c1f183ed13a60e8410f800080971444182403f80ee00fc03d804b00f201ec1ff8eb8809700fc03d807907fe1114846843900fa3ccc0258f3080fb00fc03d83e700f101eeaf7804480f312cc1f48f38807f01e401f80d5008901e603c8fdf0882423421a8fdd0096157a03cc65500f10116022871c80f3016422684450dae480c846804b12ad01de024805880db220c176807880d70adc7a840599e760ffc904404780264042017c06d00b2115401780a300d6058406987d7036e1a0c340804680db0024052805908aa00bc051869506fa3cec7998eb900da5fe4797406d814a028c017837d1e76016479984551d72002434a8ef5118a03ec2748e2507760402035c0010e750166036805880c70be403481f080b3199422a80a304a100be0668639034a1a1406b8161036e1f5c3418681005e011e1b98716805f06dc340802f01460f8c05283050126174a017c06b014a3ce402c9107005e011c34a901303de01dc90180630776237c905407780b201ac0529107305261948bb406b80b2033402380a3021a0d1c1288fb90349018e831815300ee519a02cc3fd008e0434066870b043d011e0518047014a4822023c0a31f42011c31a80a307d2033402592e4808f028c7d090130c6a018c02c8c73305201140234063b0ca57140234059814645ac16a930c80af0b54175405386d6007a010c5430041011e08680db04b210dc97a403da24e211401e8047063a444a023c1790656011c2198bbd00ce3234052803d26ee0efc37d8c8300224c6c5008c1301621a44318800904ea070402983b302da254410b8839101201f2029c6310ffa20dc18a8216808f00240bc8bbd00ce00f43888845014a1f5c9bb8011077e5f94641980d1b7a027c24193e507664a6c3fc8037111a531c0ff403d834e05e4008884501c2322409d877102f200f4609809d00ad00f642287d300b200f4422804708663224052908d03be014ca084059801219b44224057988e4a6c27f800880a705e40088c8f0656160ca96944718be089c11c89b701663882023c7d700a500f6623884502f22ef40d380e1191200240658199022600f402b8c1300b21fe442b8c8f1912011c113823529aa317a02cc059101e21140d380e11912002401e804f191d01660048bbd019605e46238113106e21140d380e100f6066464480571826029402c84752742032464180970d22127c64686312a5609d202cc84502f202940de8c8309b2033c646405786ea027409d84e709da211c429808e808f04ec623837502f2229c271947f013e100c8b08c82807b00440bc403b80020f8a008c0110012123c00f8033000600ec02380568077106401980150022004c3e4803b0026042401e83b71b9e002c00792f3074500f600f803d0012000c2478057811a030201ec109002a004c46d83030f9200f42b790c70b8a4d0c20f403d88ea007c1a78b4500ae00f40044057881a1c22023c40d02a900f613c85910b022daa019c0130e39009600987c9218e44fc15a9613099a0504b2d81548023004c38e804900261f2424c8025081a004418185730b3e00cc23a8065003e0d3c2a297ff026500ce0198545026500ee2cf84988067123c8468025802605bc2a3801f069e004c1b4802505d20cc407d8033097614fc19a403380020c0c18e80b702260d02012c0650026009401992cb039a03ec77280ad223900ce0099343015e015c1d580a5016a077c04697ed00b1009600f804906d2000400987c901621a4481e86c5004a06ac1329132804b236c68293ea8043) (q (ReplayFast.packedGroup 6 0x14fc17e400f8396002400e819b000a026c89081d5001e033c5fd927300b60462007c01d062624249cd80d2800b002400380050396014c00e8313001e2f4c01084ea801f007404d87c503aa26fc10c808d04850026004809b001e0044587849d12a6253c0298b13120e203458094d906ca1d94006400980120d3c00f80128013031c00e809b001e0044587849d28c60754004401180224f8c0038013818e00741af80128023001c1a78011003a031c009c00f033e2c4c04d80dd0012075424a81188023001c589800f01360d94580815f00110036009800d2aa600d2006c00d00222c5a006c027002200f4009800701ee02dc60f87bd058a06642a280c50b3200cc006402780222c5c013853f182d009e00882c500262c5c0cc87d3007a001c07b80b7183e1ef4c1f85cb012600cc0ba815f2faa00fc22d947b001b003460c401380221e8c013802f005a18f400980110f21009e1b28034802700bc0168011183610b401a4011804e16fc00280110026011c02680493046162c614404d8b1a0b22023c0270b7e001400880130092125c0d19821118221bc02382c92afe003a023c02700920d74a064013802605c2008c049004e125c2df80050f8a0e0401f8047003e1f240098011069e04e407e80c517ba0b9c1e390c50af222dcb30885705664e52013c04900a20a2c0cf8381009a0d74a38886d100221a4403849b00aa009c024405580ca0ecc0b6875680a30b1c0288381009a0154161805901e6003c024865b0a8a0674062853f0e5208fc07082e680b30124246865b032a05f202ac0510d7a0122028c381009a01241ae82c9019630a40cf9471093621b4591880100ca4af2026c00700220b0a024c0a1009201ec003800501321f1c02680c5003e0e941a78079022e023a026c0b5009201ec00385430131012605a80a1043a023a023c0470a8e2c8a023c03f0e5600d402380a1058a065c1aa807f058d011e01a81a1008e02dc047849301a22304437957f0169011e0d0803f0e5616fc01a8047108a5d2403f404786aa0a2c083979a806b00fc01a8053164602d4007800b248a2c7a01ac0350a8e00bc016800b3136310201ac00b07a200fc0058035008e0b0c0af8c24808f0d6c395807f101a127416340358142026401a880c807f00fc00580071822301c04f82ff0d7a302201fcc0d0a8e2c5201ac493093a023a017c1ef005a0004017808f007e00d2017c02d008e019c0174035800200d2013c0271645011e00082c7007e00b401ac1d323c500b600080ab171500ae0338069001d00967d28eed05aa3c2200ec001004a00b4015801d007a030c7fd8263011a011a015c035004b00b40128005003e00441b482f30272012401580cd01661f0c00f834f078e03ec007404981661f0c00f834f074a033407e828c808f4cf45a74035807a055c0598001004a001402c402d8002009400e81e1015e18c40088067196600b401e4033811a0b12012c025003a019c0314025804a0074017c63100023ce2016c48d0cb61a92012c02d004a03c2016c02d0146038404a853f012d00b6059801d00ce03b4000813b000e01f42c180b30152123c0468363288100962a28096803b007458186e5178a14fc2a28bc101c22efa00ecbc3177a00745e282f91606066404d81d5310222e49dc8001027616840968158803b0be404d8bbd160606640038bc9072a1ef432d800c801f007415780b9006608b43e180050012003c026802d004a00bc23782b90cf6059cbbf82ee804b011c01a8024808f007402982ae804b02e40048033045a12441e88025047603044de4035803a0abc01983d10012009405c822d310222e49dc88b7114e0014007804d003e004c0b8834f05de524c6e0402d806601da00ec0b9001200cc116849107a20014012800f009a1d0c32d802d1a1e169c910834f1d460bbca6c8035003900ce00382af001600b600480b90cb60094007804d03e20d84053947d0182011c15c4025801e01342bc8583045a001c157401d801e01340cb80b90f86431445b80250faa463c86b80612a8d003e05c802d0066003c157836301721ef400e80490622002c0f880c100124fbc32d88671196163a024c12f005900ce019822c805b003c1578363005a08b405c801d0476002c0f880f5293500b605c800f055e007411d89071176237401685f3048100b600782af003a00b4406842d05dd00b60f880c10675003e02980b9000e08b40048491003a07c4060800f143d0076004801d055e0124177800707a208b405c858b310200b445c831127723812024c1471b0900b600380050749007605c8743003a08b402880090cb6165401682ef0596536411a8383009207c420c8119018e511c0568815012642f4848859906e100b600485950172196c028801d045a1ef412b854b17fe089c01680e10b3208a402a94470572024c2b0402d86b6165405c8e1f1206222c3de865b17fe089c18883ad2cf6113c043806f0c7e239442087e9082e114c016948904a1014605c800901ae196c2ca80478d2202c405c87bd288e525c1138bff05dd007605c8033003a0cec02381f0803b011c0f880c7003a04f2023d4d9101a0bba01ac67d047500769f4801c8067124400440278d7a0022012c63d0001006603b908c801f0d3c00f400b83521f6c9d5831f0016000401f803a801b0d8c729400b8002) (ReplayFast.packedGroup 5 0x12c10f8603002a002400b82bf07fe3cf4c3486c31f4a3e6c689869b01c6208c4138251000e036446a86a71f22579c19181b505ba57ec9954017802a003c02583ff00120404c348f4f1d76493a003c01504a2099c57084872476001c0d5400f800607bc007821f002a094400b81d704d206e200bc1ef1f4e35a441388d5104603640078849043e180c00a802d057a0ffc0108ed71d6a009434d86a70d8e038c77195e7064606d416e95fb07ce005a016c1ef1f4e35a400483ff00423ca475d94b6801f00540018009001e096c0b28eef0d360afc2ea8faa804f0024126401b8012006a012c0091dce0af47a44021801258f200ec00902c500660048037059e0adc76c401780123b8415e8f4280170024168806a8013008400e80210032002c022801d0006005c004400b8042002c00440218042089410f80252702009c00bcd91002e0bb46e98015049e03bc19f96c310a1009e2388038804b00841568224804308940018225043e0bb400a808504a2220c11c85d70bbe0dfc17040198032007c012804b004207bc10a8083278a0b3c101860e8043001400f8025002a008400c93e901de374a012c01f00320094074937f01bd0086010801f003200bc074804b280e00b4013402f8042000400c8dab059e4f4a016c1f70009009e8c280048043007c01080e9002a00649bf8254804b11c407387808043007c00c821f124e3ec200cc0ad0076006400f821f18e2087c6c8801705da1b6c368871510a21fb490c92950609007e112801d88d6001200cc019000609b41fa801c8033007c00c801501ca00040f783f5008600942d98ece803f007c1ff80f8803f3b7c16a8f7e803b16d402b9148803300640f780011225006611280048027258c905401180620292007c2d519b9002e00a806c80130854002c005001600040e58018800b00440008009003a066c002809b004251c4436800f00262f5a007c09b0022126c00e8009033600040088021004e26544c8809b28e221b44098869109e007c3e2802f001e4ea4044808b005a017c07d895912620ea409b8bd1175a1f7411a8a6910462544148964705ad00b600e8009033600040088027013651c443688010f8a03240b58a1512b1003e00e8009033600040088021004e003c00289930b0604cc0168bd0805f0074004819b000200440108027013651c44368863001e0014075811917a2264c099802d81c209f2013c09b03aa12540e74021800a295a00fc00514ae026c00480010022003404e801d033651c4436880109360eca009c09b03aa1254837401180120074007800504460e4404d819b000251c44368813009e151402e829d01c2))) (q (ReplayFast.packedGroup 3 0x81c00e400b8012006478b820d0f29001e0158004800708940038003001242dc011804b0015000e00380110006012c004935707ea002491182bf25a9000e0088003000e006400a8009043e00742c28017001e0fc4147809100360e847e4401980123f2a008c003002a001c00c804b0022002492640118032012cc1480070012491c0098011057e01c48174011802600240088fe6802700240094019800600540038017001200747e583e90966029200bc0092c75003e00492c6800f0b4c0078397000e0ffc00c400f855a001e0018017001e0f8c0148305043e001c86f4017801e0ffc1f98026801f000c007810b0082) (q (ReplayFast.packedGroup 2 0xc7410f838b133208cc3158009001e0c640dc8a368007000c0c44011800618b2006c2370019003e134800c8017000c77a4009846a0032002cdcb26f2611c020810b25e6176c0ee83d48007007c0018005001e002410282070016012c9ab400f801e0024005804b02020834009400f80060012005c00b040a) (ReplayFast.packedGroup 1 0x60004003800a8007000c112800900220014108831d043e0e2c4cc800d1de100260018011044a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36208 : (runProg 6 (evenMask 217) (s36208,get4 s36208 0) p36208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h26 h36 h44 h68 h76 h78 h82 h86 h88 h90 h100 h102 h108 h116 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36208 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,(R Z6989 u116 116),(R u1 Z3 1)⟩,⟨Z980,Z4534,(R Z7556 u88 88),Z980⟩,⟨(R u36 Z1841 36),(R Z5434 u102 102),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u49 Z2544 49),(R Z6380 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3665,Z7110,(R u65 Z237 65)⟩,⟨Z1191,Z4771,(R Z7686 u116 116),Z1191⟩,⟨(R u36 Z2036 36),Z5704,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2834 127),Z6628,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u26 (R u14 Z476 14) 26),Z3877,(R (R Z7207 u82 82) u88 88),(R u26 (R u14 Z476 14) 26)⟩,⟨Z1393,(R Z4925 u76 76),(R Z7830 u116 116),Z1393⟩,⟨Z2168,Z5863,Z2168,Z2168⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z6756 u68 68) u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4110 u76 76),Z7332,(R u79 Z749 79)⟩,⟨Z1606,(R Z5053 u76 76),Z1606,Z1606⟩,⟨(R u14 Z2357 14),Z6143,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3226,(R Z6849 u68 68),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,Z7018,(R u65 Z30 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R Z4610 u102 102),Z7590,(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨(R Z1920 u102 102),(R Z5474 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2609 49),(R Z6440 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3706,Z7133,(R u15 Z320 15)⟩,⟨Z1274,Z4807,Z7728,Z1274⟩,⟨Z2065,Z5737,Z2065,Z2065⟩,⟨Z2878,(R Z6692 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z555 79),Z3990,(R Z7226 u82 82),(R u79 Z555 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4963 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 Z2191 44),(R Z5995 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 (R (R Z3123 u108 108) u116 116) 124),(R Z6783 u68 68),(R u124 (R (R Z3123 u108 108) u116 116) 124),(R u124 (R (R Z3123 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u15 Z767 15),Z4242,Z7412,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5241,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2395 u102 102),(R Z6195 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3250 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R (R Z7050 u82 82) u116 116),(R u65 Z70 65)⟩,⟨Z1065,Z4672,Z7617,Z1065⟩,⟨Z1938,Z5505,Z1938,Z1938⟩,⟨(R u113 Z2727 113),Z6542,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z372,Z3764,Z7159,Z372⟩,⟨(R u26 Z1298 26),Z4853,(R Z7751 u116 116),(R u26 Z1298 26)⟩,⟨Z2110,(R Z5796 u102 102),Z2110,Z2110⟩,⟨(R u49 Z2920 49),(R Z6721 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z657 79),Z4032,(R Z7250 u82 82),(R u79 Z657 79)⟩,⟨Z1492,(R (R Z5003 u76 76) u102 102),Z1492,Z1492⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6062,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3175,(R Z6808 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z917,(R Z4434 u102 102),(R (R Z7498 u88 88) u116 116),Z917⟩,⟨(R u36 Z1770 36),Z5262,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2478,(R Z6228 u82 82),Z2478,Z2478⟩,⟨(R u63 Z3268 63),(R Z6904 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3596,(R Z7091 u88 88),(R u36 Z148 36)⟩,⟨Z1153,Z4720,Z7643,Z1153⟩,⟨Z2009,Z5655,Z2009,Z2009⟩,⟨(R Z2777 u22 22),Z6579,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3827,(R Z7179 u82 82),(R u1 Z415 1)⟩,⟨Z1356,Z4880,(R Z7791 u116 116),Z1356⟩,⟨Z2141,Z5820,Z2141,Z2141⟩,⟨(R u26 Z2972 26),(R Z6739 u68 68),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u14 Z697 14),(R Z4079 u76 76),(R Z7277 u82 82),(R u14 Z697 14)⟩,⟨(R u14 Z1516 14),(R Z5030 u76 76),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2331,(R Z6103 u82 82),Z2331,Z2331⟩,⟨Z3209,(R Z6829 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z961,Z4484,(R Z7521 u88 88),Z961⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5291,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2528 113),Z6335,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R (R Z6956 u88 88) u116 116),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,Z6994,(R u1 Z18 1)⟩,⟨Z984,Z4542,(R (R Z7564 u88 88) u116 116),Z984⟩,⟨Z1880,(R Z5445 u102 102),Z1880,Z1880⟩,⟨(R u49 Z2548 49),(R Z6396 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3675,Z7116,(R u14 Z249 14)⟩,⟨Z1201,Z4776,Z7693,Z1201⟩,⟨Z2040,(R Z5720 u102 102),Z2040,Z2040⟩,⟨(R u127 Z2846 127),(R Z6643 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z3881,(R (R Z7213 u82 82) u88 88),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u26 Z1397 26),(R Z4930 u76 76),(R Z7849 u116 116),(R u26 Z1397 26)⟩,⟨Z2172,(R Z5955 u68 68),Z2172,Z2172⟩,⟨(R u127 Z3056 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4194,(R Z7359 u116 116),(R u79 Z754 79)⟩,⟨Z1630,Z5211,Z1630,Z1630⟩,⟨Z2362,Z6156,Z2362,Z2362⟩,⟨(R u63 Z3232 63),(R Z6854 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z35,Z3493,(R Z7031 u116 116),Z35⟩,⟨Z1037,Z4622,Z7601,Z1037⟩,⟨Z1926,(R Z5480 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2635 113),Z6496,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3735,Z7141,(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),Z4812,Z7732,(R Z1285 u90 90)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5742,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2884,(R Z6703 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z568,Z4004,(R Z7234 u82 82),Z568⟩,⟨Z1465,(R Z4984 u76 76),Z1465,Z1465⟩,⟨Z2235,(R Z6007 u68 68),Z2235,Z2235⟩,⟨(R u63 Z3127 63),(R (R Z6793 u68 68) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4326,Z7440,(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5246,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6203 u82 82),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3254 127),(R Z6887 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,Z7055,(R u1 Z91 1)⟩,⟨(R u86 Z1112 86),Z4682,Z7628,(R u86 Z1112 86)⟩,⟨Z1942,Z5601,Z1942,Z1942⟩,⟨(R u113 Z2738 113),Z6548,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z378,Z3773,(R Z7167 u116 116),Z378⟩,⟨(R u26 Z1302 26),Z4858,Z7757,(R u26 Z1302 26)⟩,⟨Z2116,(R Z5801 u102 102),Z2116,Z2116⟩,⟨Z2935,(R Z6727 u68 68),Z2935,Z2935⟩⟩,⟨⟨(R Z669 u78 78),Z4040,(R Z7256 u82 82),(R Z669 u78 78)⟩,⟨Z1496,(R Z5007 u76 76),Z1496,Z1496⟩,⟨(R (R u44 Z2265 44) u60 60),Z6072,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3186,(R Z6812 u68 68),Z3186,Z3186⟩⟩,⟨⟨Z927,Z4446,(R Z7503 u88 88),Z927⟩,⟨Z1784,Z5267,Z1784,Z1784⟩,⟨(R Z2502 u108 108),Z6242,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6909 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3616,Z7095,(R u36 Z161 36)⟩,⟨Z1168,(R Z4738 u76 76),(R Z7649 u116 116),Z1168⟩,⟨Z2019,Z5659,Z2019,Z2019⟩,⟨(R u86 Z2783 86),Z6599,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z440 65),Z3832,(R Z7186 u82 82),(R u65 Z440 65)⟩,⟨Z1364,Z4888,Z7799,Z1364⟩,⟨Z2145,Z5827,Z2145,Z2145⟩,⟨(R Z2986 u60 60),(R Z6744 u68 68),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4087 u76 76) u102 102),(R Z7289 u82 82),(R u15 Z730 15)⟩,⟨(R u86 Z1535 86),(R Z5036 u76 76),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2342,Z6112,Z2342,Z2342⟩,⟨Z3213,(R Z6835 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z966,Z4500,(R Z7527 u88 88),Z966⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5295,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2532 113),(R Z6355 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,Z6970,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z7001,(R u65 Z22 65)⟩,⟨Z988,(R Z4590 u102 102),Z7571,Z988⟩,⟨Z1893,Z5453,Z1893,Z1893⟩,⟨(R u113 Z2572 113),Z6410,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3684,Z7121,(R u86 Z276 86)⟩,⟨Z1235,Z4780,(R Z7702 u116 116),Z1235⟩,⟨Z2044,Z5725,Z2044,Z2044⟩,⟨(R u127 Z2852 127),Z6651,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z512,Z3927,(R Z7217 u82 82),Z512⟩,⟨(R u26 Z1405 26),(R Z4934 u76 76),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2182,(R (R Z5963 u68 68) u82 82),Z2182,Z2182⟩,⟨(R u127 Z3063 127),(R Z6767 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z4217 u102 102),Z7382,(R u15 (R u14 Z759 14) 15)⟩,⟨(R Z1653 u88 88),Z5216,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u14 Z2366 14),Z6164,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u63 Z3237 63),(R Z6862 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R (R Z7039 u82 82) u88 88),(R u1 Z40 1)⟩,⟨(R Z1048 u22 22),Z4636,Z7606,(R Z1048 u22 22)⟩,⟨Z1930,Z5489,Z1930,Z1930⟩,⟨(R u36 Z2666 36),Z6519,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z346 79),Z3745,Z7148,(R u79 Z346 79)⟩,⟨(R u26 Z1290 26),Z4835,(R Z7738 u116 116),(R u26 Z1290 26)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5747,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z2906 u116 116),(R Z6708 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4016 u102 102),(R Z7238 u82 82),(R u44 Z585 44)⟩,⟨Z1471,(R Z4990 u76 76),Z1471,Z1471⟩,⟨(R Z2240 u108 108),(R (R Z6019 u68 68) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z6797 u68 68) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4342,(R Z7458 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1737,Z5251,Z1737,Z1737⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),Z6893,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7071,(R u1 Z104 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4696,Z7632,(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z1950,(R Z5620 u102 102),Z1950,Z1950⟩,⟨(R u113 Z2745 113),(R Z6559 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3797,(R Z7171 u116 116),(R (R Z400 u68 68) u88 88)⟩,⟨(R u26 Z1306 26),(R Z4871 u102 102),Z7765,(R u26 Z1306 26)⟩,⟨Z2133,(R Z5806 u102 102),Z2133,Z2133⟩,⟨(R u113 Z2947 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u14 Z689 14),(R Z4054 u76 76),(R Z7264 u82 82),(R u14 Z689 14)⟩,⟨(R u26 Z1501 26),(R (R Z5021 u76 76) u102 102),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2304,Z6087,Z2304,Z2304⟩,⟨Z3197,(R Z6817 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z941,Z4458,(R Z7511 u88 88),Z941⟩,⟨(R Z1813 u100 100),(R Z5280 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2509 49),Z6280,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6916 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3620,Z7099,(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),(R Z4743 u76 76),Z7663,(R Z1177 u88 88)⟩,⟨Z2028,(R Z5677 u102 102),Z2028,Z2028⟩,⟨(R u86 Z2794 86),Z6608,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R Z7191 u82 82),(R u65 Z449 65)⟩,⟨Z1371,Z4893,(R Z7812 u116 116),Z1371⟩,⟨(R u44 Z2150 44),Z5843,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3002 124),(R (R Z6748 u68 68) u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4093 u76 76),(R Z7307 u88 88),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5041 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2347,Z6128,Z2347,Z2347⟩,⟨Z3218,(R Z6839 u68 68),Z3218,Z3218⟩⟩,⟨⟨Z971,(R Z4518 u102 102),(R Z7532 u88 88),Z971⟩,⟨(R u36 Z1831 36),Z5302,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2536 113),(R Z6362 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,Z6975,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,Z7009,(R u65 Z26 65)⟩,⟨Z996,(R Z4600 u102 102),(R Z7585 u116 116),Z996⟩,⟨Z1911,Z5459,Z1911,Z1911⟩,⟨Z2594,Z6420,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z302 15),Z3699,Z7128,(R u15 Z302 15)⟩,⟨(R u26 Z1241 26),Z4801,(R Z7715 u116 116),(R u26 Z1241 26)⟩,⟨(R u36 Z2048 36),Z5732,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2871,(R Z6664 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z529 15),Z3963,(R Z7221 u82 82),(R u15 Z529 15)⟩,⟨Z1425,(R (R Z4957 u76 76) u102 102),Z1425,Z1425⟩,⟨(R Z2186 u108 108),(R (R Z5975 u68 68) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z6772 u68 68),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u15 Z763 15),Z4226,Z7397,(R u15 Z763 15)⟩,⟨(R Z1657 u88 88),Z5235,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2375,(R (R Z6179 u82 82) u88 88),Z2375,Z2375⟩,⟨(R u63 Z3244 63),(R Z6868 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3514,(R Z7043 u82 82),(R u1 Z44 1)⟩,⟨(R u86 Z1053 86),Z4648,Z7612,(R u86 Z1053 86)⟩,⟨Z1934,Z5496,Z1934,Z1934⟩,⟨(R u49 Z2706 49),Z6536,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z359,Z3759,Z7154,Z359⟩,⟨(R u26 Z1294 26),Z4846,Z7744,(R u26 Z1294 26)⟩,⟨Z2104,(R Z5790 u102 102),Z2104,Z2104⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6717 u68 68) u88 88),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z4024,(R (R Z7245 u82 82) u116 116),(R u15 (R u14 Z621 14) 15)⟩,⟨Z1482,(R Z4997 u76 76),Z1482,Z1482⟩,⟨(R u44 Z2246 44),Z6031,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3163 127),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4358,(R Z7490 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5255,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6222 u82 82) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z6900,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R Z7085 u88 88),(R u65 Z129 65)⟩,⟨Z1130,Z4708,Z7639,Z1130⟩,⟨Z2002,Z5632,Z2002,Z2002⟩,⟨Z2764,Z6566,Z2764,Z2764⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3816,(R Z7175 u82 82),(R (R Z405 u68 68) u88 88)⟩,⟨(R u26 Z1311 26),Z4876,Z7772,(R u26 Z1311 26)⟩,⟨(R u44 Z2137 44),(R Z5811 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2956 113),(R Z6735 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u14 Z693 14),(R Z4072 u76 76),(R Z7272 u82 82),(R u14 Z693 14)⟩,⟨(R u26 Z1507 26),(R (R Z5025 u76 76) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2327,Z6095,Z2327,Z2327⟩,⟨Z3201,(R Z6822 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z951,Z4472,(R Z7515 u88 88),Z951⟩,⟨(R u36 Z1819 36),Z5285,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2524 49),Z6311,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),(R Z6949 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3639,Z7106,(R u65 Z225 65)⟩,⟨Z1187,(R Z4747 u76 76),Z7672,Z1187⟩,⟨Z2032,Z5690,Z2032,Z2032⟩,⟨(R u63 Z2811 63),(R Z6619 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u26 (R u14 Z465 14) 26),Z3868,(R (R Z7203 u82 82) u88 88),(R u26 (R u14 Z465 14) 26)⟩,⟨Z1388,Z4900,(R Z7820 u116 116),Z1388⟩,⟨Z2154,Z5851,Z2154,Z2154⟩,⟨Z3018,(R (R Z6752 u68 68) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z745 79),(R Z4098 u76 76),(R (R Z7317 u88 88) u116 116),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5047 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u14 Z2352 14),Z6134,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3222,(R Z6844 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z976,Z4525,(R Z7544 u88 88),Z976⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5307,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2540 113),(R Z6371 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,Z6981,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3399,Z6990,(R u1 Z6 1)⟩,⟨Z981,Z4536,(R (R Z7561 u88 88) u116 116),Z981⟩,⟨Z1871,Z5436,Z1871,Z1871⟩,⟨(R u49 Z2545 49),(R Z6387 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3666,Z7111,(R u65 Z238 65)⟩,⟨Z1192,Z4772,Z7687,Z1192⟩,⟨(R u36 Z2037 36),(R Z5717 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2837 127),Z6631,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u26 (R u14 Z478 14) 26),Z3878,(R (R Z7208 u82 82) u88 88),(R u26 (R u14 Z478 14) 26)⟩,⟨Z1394,(R Z4926 u76 76),(R Z7831 u116 116),Z1394⟩,⟨Z2169,Z5865,Z2169,Z2169⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z6757 u68 68) u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4112 u76 76),(R Z7340 u116 116),(R u79 Z750 79)⟩,⟨Z1627,(R Z5055 u76 76),Z1627,Z1627⟩,⟨(R u14 Z2358 14),Z6147,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3227,(R Z6850 u68 68),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R Z7019 u116 116),(R u65 Z31 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z4612 u102 102),(R Z7594 u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R Z1922 u102 102),(R Z5476 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2632 113),Z6464,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3726,(R Z7134 u116 116),(R u79 Z328 79)⟩,⟨Z1280,Z4808,Z7729,Z1280⟩,⟨Z2066,Z5738,Z2066,Z2066⟩,⟨Z2880,Z6693,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z556 79),Z3998,(R Z7227 u82 82),(R u79 Z556 79)⟩,⟨Z1447,(R Z4965 u76 76),Z1447,Z1447⟩,⟨(R u44 Z2197 44),(R Z5996 u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3124,(R Z6784 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z768 15),Z4250,Z7413,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5242,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6196 u82 82),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3251 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3525,(R Z7051 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1075,Z4676,(R Z7620 u116 116),Z1075⟩,⟨Z1939,Z5507,Z1939,Z1939⟩,⟨(R u113 Z2731 113),Z6543,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z375,Z3765,(R Z7160 u116 116),Z375⟩,⟨(R u26 Z1299 26),Z4854,Z7752,(R u26 Z1299 26)⟩,⟨Z2112,(R Z5797 u102 102),Z2112,Z2112⟩,⟨(R u49 Z2921 49),(R Z6722 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z658 79),Z4034,(R Z7253 u82 82),(R u79 Z658 79)⟩,⟨Z1493,(R Z5004 u76 76),Z1493,Z1493⟩,⟨(R u44 Z2255 44),Z6063,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3177,(R Z6809 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z922,(R Z4436 u102 102),(R Z7500 u88 88),Z922⟩,⟨(R u36 Z1771 36),Z5263,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2494,(R Z6230 u82 82),Z2494,Z2494⟩,⟨(R u63 Z3272 63),(R Z6905 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z158,Z3613,(R (R Z7092 u88 88) u116 116),Z158⟩,⟨Z1154,Z4726,Z7644,Z1154⟩,⟨Z2010,Z5656,Z2010,Z2010⟩,⟨(R Z2778 u22 22),Z6587,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z426 1),Z3829,(R Z7181 u82 82),(R u1 Z426 1)⟩,⟨Z1361,Z4883,Z7792,Z1361⟩,⟨Z2142,Z5822,Z2142,Z2142⟩,⟨(R u26 Z2983 26),(R Z6740 u68 68),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4080 u76 76),(R Z7282 u82 82),(R u15 Z726 15)⟩,⟨(R u26 (R u14 Z1519 14) 26),(R Z5032 u76 76),(R u26 (R u14 Z1519 14) 26),(R u26 (R u14 Z1519 14) 26)⟩,⟨Z2338,(R Z6104 u82 82),Z2338,Z2338⟩,⟨Z3210,(R Z6830 u68 68),Z3210,Z3210⟩⟩,⟨⟨Z963,Z4492,(R Z7522 u88 88),Z963⟩,⟨(R u36 Z1824 36),Z5292,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2529 113),Z6347,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3321,(R Z6957 u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z6997,(R u65 Z19 65)⟩,⟨Z985,Z4544,(R (R Z7565 u88 88) u116 116),Z985⟩,⟨Z1885,Z5447,Z1885,Z1885⟩,⟨(R u49 Z2549 49),(R Z6399 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3677,Z7117,(R u14 Z258 14)⟩,⟨Z1202,Z4777,(R Z7694 u116 116),Z1202⟩,⟨(R u36 Z2041 36),(R Z5721 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z2847 127),(R Z6644 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3885,(R (R Z7214 u82 82) u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1399,(R Z4931 u76 76),(R Z7850 u116 116),Z1399⟩,⟨Z2179,(R Z5958 u68 68),Z2179,Z2179⟩,⟨(R u127 Z3057 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4202,(R Z7367 u116 116),(R u79 Z755 79)⟩,⟨Z1631,(R Z5213 u102 102),Z1631,Z1631⟩,⟨(R u14 Z2363 14),(R Z6158 u116 116),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u63 Z3233 63),(R Z6855 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,Z7032,(R u1 Z36 1)⟩,⟨Z1038,Z4628,(R Z7602 u116 116),Z1038⟩,⟨Z1927,Z5481,Z1927,Z1927⟩,⟨(R u113 Z2636 113),Z6504,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3738,(R Z7142 u116 116),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),Z4827,Z7733,(R Z1286 u90 90)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5743,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2885,(R Z6704 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u44 Z574 44),Z4006,(R (R Z7235 u82 82) u116 116),(R u44 Z574 44)⟩,⟨Z1468,(R Z4985 u76 76),Z1468,Z1468⟩,⟨(R Z2236 u108 108),(R Z6015 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),(R (R Z6794 u68 68) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4328,Z7443,(R (R Z810 u76 76) u78 78)⟩,⟨Z1712,Z5247,Z1712,Z1712⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z6204 u82 82),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3255 127),Z6888,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3547,Z7057,(R u1 Z92 1)⟩,⟨(R u86 Z1122 86),Z4684,Z7629,(R u86 Z1122 86)⟩,⟨Z1943,Z5605,Z1943,Z1943⟩,⟨(R u113 Z2739 113),Z6555,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z379,Z3774,Z7168,Z379⟩,⟨(R u26 Z1303 26),(R Z4868 u102 102),Z7758,(R u26 Z1303 26)⟩,⟨Z2122,(R Z5802 u102 102),Z2122,Z2122⟩,⟨(R u113 Z2940 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u14 Z678 14),Z4046,(R Z7257 u82 82),(R u14 Z678 14)⟩,⟨Z1497,(R Z5008 u76 76),Z1497,Z1497⟩,⟨Z2295,Z6075,Z2295,Z2295⟩,⟨Z3194,(R Z6814 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z936,Z4448,(R Z7508 u88 88),Z936⟩,⟨Z1785,(R Z5277 u102 102),Z1785,Z1785⟩,⟨(R Z2503 u108 108),Z6250,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3292 127),(R Z6913 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z162,Z3617,Z7096,Z162⟩,⟨Z1171,(R Z4739 u76 76),Z7650,Z1171⟩,⟨Z2024,Z5660,Z2024,Z2024⟩,⟨(R u86 Z2788 86),Z6603,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z441 65),Z3841,(R (R Z7188 u82 82) u88 88),(R u65 Z441 65)⟩,⟨Z1366,Z4889,(R Z7800 u116 116),Z1366⟩,⟨(R u44 Z2147 44),Z5832,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u124 Z2992 124),(R (R Z6745 u68 68) u116 116),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4088 u76 76) u102 102),(R (R Z7290 u82 82) u116 116),(R u15 Z732 15)⟩,⟨(R u86 Z1541 86),(R Z5037 u76 76),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2343,(R Z6115 u88 88),Z2343,Z2343⟩,⟨Z3214,(R (R Z6836 u68 68) u116 116),Z3214,Z3214⟩⟩,⟨⟨Z967,Z4502,(R (R Z7528 u88 88) u116 116),Z967⟩,⟨(R u36 Z1828 36),Z5297,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2533 113),(R Z6356 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,Z6971,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7002,(R u65 Z23 65)⟩,⟨Z989,(R Z4592 u102 102),Z7574,Z989⟩,⟨Z1894,(R Z5455 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2573 113),Z6411,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3686,Z7124,(R u86 Z285 86)⟩,⟨(R u26 Z1236 26),Z4781,Z7703,(R u26 Z1236 26)⟩,⟨Z2045,Z5726,Z2045,Z2045⟩,⟨Z2855,Z6659,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z518 15),Z3931,(R Z7218 u82 82),(R u15 Z518 15)⟩,⟨(R u26 Z1406 26),(R Z4936 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2183 u108 108),(R (R Z5964 u68 68) u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3101 124),(R Z6768 u68 68),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4218 u102 102),(R Z7392 u116 116),(R u15 (R u14 Z760 14) 15)⟩,⟨(R Z1654 u88 88),Z5218,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u14 Z2367 14),(R Z6170 u82 82),(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u63 Z3238 63),(R Z6865 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R Z7040 u82 82),(R u1 Z41 1)⟩,⟨Z1049,Z4638,Z7608,Z1049⟩,⟨Z1931,Z5490,Z1931,Z1931⟩,⟨(R Z2669 u60 60),(R Z6524 u116 116),(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨Z349,Z3746,(R Z7149 u116 116),Z349⟩,⟨(R u26 Z1291 26),Z4838,Z7739,(R u26 Z1291 26)⟩,⟨Z2083,Z5749,Z2083,Z2083⟩,⟨(R (R Z2907 u88 88) u116 116),Z6711,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z586,Z4018,(R Z7239 u82 82),Z586⟩,⟨Z1478,(R Z4991 u76 76),Z1478,Z1478⟩,⟨Z2241,(R (R Z6020 u68 68) u116 116),Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R (R Z6798 u68 68) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4348,(R Z7471 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1758,Z5252,Z1758,Z1758⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z6897,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R Z7082 u88 88),(R u65 Z126 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4698,Z7633,(R (R u86 Z1126 86) u88 88)⟩,⟨Z1977,(R Z5621 u102 102),Z1977,Z1977⟩,⟨Z2750,(R Z6560 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3810,Z7172,(R (R Z402 u68 68) u88 88)⟩,⟨(R u26 Z1307 26),(R Z4872 u102 102),(R Z7766 u116 116),(R u26 Z1307 26)⟩,⟨Z2134,(R Z5807 u102 102),Z2134,Z2134⟩,⟨(R u113 Z2952 113),(R Z6732 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u14 Z690 14),(R Z4055 u76 76),(R Z7268 u82 82),(R u14 Z690 14)⟩,⟨(R u14 Z1503 14),(R (R Z5022 u76 76) u102 102),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2318,Z6088,Z2318,Z2318⟩,⟨Z3198,(R Z6818 u68 68),Z3198,Z3198⟩⟩,⟨⟨Z948,Z4466,(R Z7512 u88 88),Z948⟩,⟨(R Z1814 u100 100),(R Z5281 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2510 49),Z6290,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6931,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3632,Z7100,(R u1 Z206 1)⟩,⟨(R Z1179 u88 88),(R Z4744 u76 76),Z7665,(R Z1179 u88 88)⟩,⟨Z2029,(R Z5679 u102 102),Z2029,Z2029⟩,⟨(R u86 Z2797 86),Z6615,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R Z7193 u82 82),(R u65 Z450 65)⟩,⟨Z1375,Z4894,Z7813,Z1375⟩,⟨(R u44 Z2151 44),Z5846,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3003 124),(R (R Z6749 u68 68) u82 82),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4094 u76 76),(R Z7309 u88 88),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5043 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2348,Z6130,Z2348,Z2348⟩,⟨Z3219,(R Z6840 u68 68),Z3219,Z3219⟩⟩,⟨⟨Z972,(R Z4520 u102 102),(R Z7535 u88 88),Z972⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5303,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2537 113),(R Z6363 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,Z6978,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,Z7012,(R u65 Z27 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4602 u102 102),Z7587,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1912,Z5460,Z1912,Z1912⟩,⟨(R u49 Z2597 49),Z6423,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3701,Z7129,(R u15 Z305 15)⟩,⟨(R u26 Z1242 26),Z4802,Z7716,(R u26 Z1242 26)⟩,⟨(R u36 Z2049 36),Z5733,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2872,Z6671,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z531 15),(R Z3974 u76 76),(R Z7223 u82 82),(R u15 Z531 15)⟩,⟨(R u124 Z1427 124),(R Z4959 u76 76),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2187,(R Z5978 u68 68),Z2187,Z2187⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R Z6776 u68 68) u116 116),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u15 Z764 15),Z4230,(R Z7400 u88 88),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5236,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2377,(R Z6190 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3247 63),(R Z6873 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R Z7044 u82 82),(R u1 Z45 1)⟩,⟨(R u86 Z1057 86),Z4652,Z7614,(R u86 Z1057 86)⟩,⟨Z1935,Z5499,Z1935,Z1935⟩,⟨(R u49 Z2707 49),Z6538,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z365,Z3761,(R Z7155 u116 116),Z365⟩,⟨(R u26 Z1295 26),(R Z4850 u102 102),(R Z7745 u116 116),(R u26 Z1295 26)⟩,⟨Z2105,(R Z5791 u102 102),Z2105,Z2105⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6718 u68 68),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z4026,(R Z7247 u82 82),(R u15 (R u14 Z622 14) 15)⟩,⟨Z1483,(R Z4998 u76 76),Z1483,Z1483⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6034 u82 82),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3164 127),(R (R Z6804 u68 68) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4366,(R Z7491 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1762 u100 100),Z5257,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6223 u82 82) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,(R Z6901 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R Z7086 u88 88),(R u65 Z130 65)⟩,⟨Z1132,Z4710,(R Z7640 u116 116),Z1132⟩,⟨Z2004,Z5634,Z2004,Z2004⟩,⟨Z2767,Z6567,Z2767,Z2767⟩⟩,⟨⟨Z406,Z3817,(R Z7176 u82 82),Z406⟩,⟨(R u26 Z1314 26),Z4877,Z7774,(R u26 Z1314 26)⟩,⟨(R u44 Z2138 44),(R Z5813 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2958 113),(R Z6736 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u14 Z694 14),(R Z4076 u76 76),(R Z7274 u82 82),(R u14 Z694 14)⟩,⟨(R u14 Z1510 14),(R (R Z5026 u76 76) u102 102),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2328,Z6096,Z2328,Z2328⟩,⟨Z3202,(R Z6825 u68 68),Z3202,Z3202⟩⟩,⟨⟨Z952,(R Z4478 u102 102),(R Z7518 u88 88),Z952⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5287,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2525 113),Z6312,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3300 127),(R Z6950 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3641,Z7107,(R u65 Z226 65)⟩,⟨Z1188,(R Z4748 u76 76),(R Z7682 u116 116),Z1188⟩,⟨Z2033,Z5692,Z2033,Z2033⟩,⟨(R u63 Z2814 63),(R Z6620 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u26 (R u14 Z471 14) 26),Z3873,(R (R Z7204 u82 82) u88 88),(R u26 (R u14 Z471 14) 26)⟩,⟨Z1389,Z4902,(R Z7827 u116 116),Z1389⟩,⟨Z2155,Z5853,Z2155,Z2155⟩,⟨(R u63 Z3031 63),(R (R Z6753 u68 68) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4100 u76 76),Z7321,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5048 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2354,Z6135,Z2354,Z2354⟩,⟨Z3223,(R (R Z6845 u68 68) u116 116),Z3223,Z3223⟩⟩,⟨⟨Z977,Z4527,(R Z7548 u88 88),Z977⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5309,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2541,(R Z6372 u88 88),Z2541,Z2541⟩,⟨Z3393,Z6982,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,Z6992,(R u1 Z8 1)⟩,⟨Z982,Z4538,(R Z7562 u88 88),Z982⟩,⟨Z1873,Z5440,Z1873,Z1873⟩,⟨(R u49 Z2546 49),(R Z6388 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3668,Z7114,(R u65 Z239 65)⟩,⟨Z1199,Z4773,Z7689,Z1199⟩,⟨Z2038,(R Z5718 u102 102),Z2038,Z2038⟩,⟨(R u127 Z2840 127),Z6639,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z3879,(R (R Z7211 u82 82) u88 88),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u26 Z1395 26),(R (R Z4928 u76 76) u102 102),Z7832,(R u26 Z1395 26)⟩,⟨Z2170,Z5870,Z2170,Z2170⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6760 u68 68) u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4118 u76 76),(R Z7350 u116 116),(R u79 Z751 79)⟩,⟨Z1628,Z5209,Z1628,Z1628⟩,⟨Z2359,Z6148,Z2359,Z2359⟩,⟨Z3228,(R Z6852 u68 68),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z7020,(R u65 Z32 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z4618 u102 102),Z7596,(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z1923,(R Z5477 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2633 113),Z6494,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3732,Z7135,(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),Z4809,(R Z7730 u116 116),(R Z1282 u90 90)⟩,⟨Z2076,Z5739,Z2076,Z2076⟩,⟨Z2882,Z6699,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z557 79),Z4000,(R Z7229 u82 82),(R u79 Z557 79)⟩,⟨Z1452,(R Z4980 u76 76),Z1452,Z1452⟩,⟨(R u44 Z2198 44),(R Z5999 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3125 63),(R (R Z6790 u68 68) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4318,Z7416,(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5243,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2397 u78 78),(R Z6198 u82 82),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u127 Z3252 127),(R Z6883 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z88,Z3536,(R Z7052 u82 82),Z88⟩,⟨(R u86 Z1110 86),Z4678,Z7622,(R u86 Z1110 86)⟩,⟨Z1940,(R Z5589 u102 102),Z1940,Z1940⟩,⟨(R u113 Z2732 113),Z6544,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z376,Z3769,Z7161,Z376⟩,⟨(R u26 Z1300 26),Z4855,Z7753,(R u26 Z1300 26)⟩,⟨Z2113,(R Z5798 u102 102),Z2113,Z2113⟩,⟨(R u49 Z2926 49),(R Z6723 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z659 79),Z4036,(R (R Z7254 u82 82) u116 116),(R u79 Z659 79)⟩,⟨Z1494,(R Z5005 u76 76),Z1494,Z1494⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6064,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3182,(R Z6810 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z925,Z4438,(R Z7501 u88 88),Z925⟩,⟨(R u36 Z1774 36),Z5264,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2495,(R Z6231 u82 82),Z2495,Z2495⟩,⟨(R u63 Z3273 63),(R Z6906 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3614,(R Z7093 u88 88),(R u36 Z159 36)⟩,⟨Z1155,(R Z4734 u76 76),Z7645,Z1155⟩,⟨Z2013,Z5657,Z2013,Z2013⟩,⟨(R Z2779 u22 22),Z6588,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R Z7184 u82 82),(R u65 Z434 65)⟩,⟨Z1362,Z4885,(R Z7794 u116 116),Z1362⟩,⟨Z2143,Z5823,Z2143,Z2143⟩,⟨(R u26 Z2984 26),(R Z6741 u68 68),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4085 u76 76) u102 102),(R (R Z7287 u82 82) u116 116),(R u15 Z727 15)⟩,⟨(R u86 Z1528 86),(R Z5033 u76 76),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2339,Z6106,Z2339,Z2339⟩,⟨Z3211,(R Z6831 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z964,Z4496,(R Z7523 u88 88),Z964⟩,⟨(R u36 Z1825 36),Z5293,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2530 113),(R Z6351 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z6964,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R Z6998 u116 116),(R u65 Z20 65)⟩,⟨Z986,Z4550,(R Z7566 u88 88),Z986⟩,⟨Z1886,Z5450,Z1886,Z1886⟩,⟨(R u49 Z2550 49),(R Z6400 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3680,Z7118,(R u14 Z262 14)⟩,⟨(R Z1203 u22 22),Z4778,Z7695,(R Z1203 u22 22)⟩,⟨(R u36 Z2042 36),(R Z5722 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z2849 127),Z6647,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3895,(R Z7215 u82 82),(R (R Z510 u78 78) u90 90)⟩,⟨Z1400,(R Z4932 u76 76),(R Z7852 u116 116),Z1400⟩,⟨Z2180,(R Z5959 u68 68),Z2180,Z2180⟩,⟨(R u127 Z3061 127),(R (R Z6765 u68 68) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4206,Z7379,(R u79 Z757 79)⟩,⟨Z1644,Z5214,Z1644,Z1644⟩,⟨(R u14 Z2364 14),(R Z6159 u116 116),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u63 Z3234 63),(R (R Z6860 u68 68) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R Z7034 u116 116),(R u1 Z37 1)⟩,⟨(R Z1044 u22 22),Z4630,Z7604,(R Z1044 u22 22)⟩,⟨Z1928,Z5485,Z1928,Z1928⟩,⟨(R Z2645 u116 116),Z6507,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z341 79),Z3739,Z7144,(R u79 Z341 79)⟩,⟨Z1287,(R Z4829 u102 102),Z7734,Z1287⟩,⟨(R Z2080 u102 102),Z5744,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2888,(R Z6706 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u44 Z580 44),Z4008,(R Z7236 u82 82),(R u44 Z580 44)⟩,⟨Z1469,(R Z4987 u76 76),Z1469,Z1469⟩,⟨(R Z2237 u108 108),(R Z6016 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z6795 u68 68) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z811,(R Z4334 u102 102),Z7444,Z811⟩,⟨(R u36 Z1723 36),(R Z5249 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2401,(R Z6207 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z6889,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,(R Z7065 u116 116),(R u1 Z100 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4692,(R Z7630 u116 116),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z1944,(R Z5618 u102 102),Z1944,Z1944⟩,⟨(R u113 Z2743 113),Z6556,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z383,Z3793,Z7169,Z383⟩,⟨(R u26 Z1304 26),(R Z4869 u102 102),(R Z7763 u116 116),(R u26 Z1304 26)⟩,⟨Z2130,(R Z5803 u102 102),Z2130,Z2130⟩,⟨(R u113 Z2943 113),(R Z6729 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u14 Z684 14),Z4048,(R (R Z7262 u82 82) u116 116),(R u14 Z684 14)⟩,⟨Z1499,(R Z5009 u76 76),Z1499,Z1499⟩,⟨Z2300,Z6076,Z2300,Z2300⟩,⟨Z3195,(R (R Z6815 u68 68) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z938,Z4450,(R (R Z7509 u88 88) u116 116),Z938⟩,⟨Z1808,(R Z5278 u102 102),Z1808,Z1808⟩,⟨Z2504,Z6256,Z2504,Z2504⟩,⟨(R u127 Z3293 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z194,Z3618,Z7097,Z194⟩,⟨Z1174,(R Z4740 u76 76),Z7651,Z1174⟩,⟨Z2025,Z5662,Z2025,Z2025⟩,⟨Z2790,Z6604,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R Z7189 u82 82),(R u65 Z446 65)⟩,⟨Z1369,Z4890,Z7801,Z1369⟩,⟨(R u44 Z2148 44),Z5839,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u124 Z2994 124),(R Z6746 u68 68),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4090 u76 76),(R (R Z7291 u82 82) u116 116),(R u15 Z735 15)⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5038 u76 76),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨Z2344,(R Z6116 u88 88),Z2344,Z2344⟩,⟨Z3215,(R Z6837 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z969,Z4510,(R Z7529 u88 88),Z969⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5298,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2534 113),(R Z6359 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,Z6972,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7005,(R u65 Z24 65)⟩,⟨Z990,(R Z4593 u102 102),Z7577,Z990⟩,⟨Z1896,Z5457,Z1896,Z1896⟩,⟨(R u113 Z2575 113),Z6412,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3688,(R Z7125 u116 116),(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1238 26),Z4783,Z7708,(R u26 Z1238 26)⟩,⟨Z2046,Z5728,Z2046,Z2046⟩,⟨Z2859,Z6660,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z519 15),Z3943,(R Z7219 u82 82),(R u15 Z519 15)⟩,⟨(R u26 Z1408 26),(R Z4954 u76 76),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2184 u108 108),(R Z5968 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3110 124),(R Z6769 u68 68),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 (R u14 Z761 14) 15),(R Z4219 u102 102),(R Z7395 u116 116),(R u15 (R u14 Z761 14) 15)⟩,⟨Z1655,Z5219,Z1655,Z1655⟩,⟨(R u14 Z2368 14),(R Z6175 u82 82),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u63 Z3239 63),(R (R Z6866 u68 68) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R Z7041 u82 82),(R u1 Z42 1)⟩,⟨(R u86 Z1051 86),Z4640,(R Z7609 u116 116),(R u86 Z1051 86)⟩,⟨Z1932,Z5491,Z1932,Z1932⟩,⟨Z2700,Z6531,Z2700,Z2700⟩⟩,⟨⟨Z353,Z3756,Z7150,Z353⟩,⟨(R u26 Z1292 26),(R Z4840 u102 102),Z7740,(R u26 Z1292 26)⟩,⟨Z2095,Z5751,Z2095,Z2095⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6713 u68 68),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z618,Z4020,(R Z7241 u82 82),Z618⟩,⟨Z1479,(R (R Z4993 u76 76) u102 102),Z1479,Z1479⟩,⟨(R u44 Z2243 44),(R Z6023 u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3154 127),(R (R Z6799 u68 68) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4350,Z7488,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5253,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6219 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6898 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R Z7083 u88 88),(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4700,Z7635,(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z1989,(R Z5622 u102 102),Z1989,Z1989⟩,⟨Z2753,Z6562,Z2753,Z2753⟩⟩,⟨⟨(R Z403 u88 88),Z3813,(R Z7173 u82 82),(R Z403 u88 88)⟩,⟨(R u26 Z1308 26),(R Z4873 u102 102),(R Z7767 u116 116),(R u26 Z1308 26)⟩,⟨Z2135,(R Z5808 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R Z6733 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u14 Z691 14),(R Z4062 u76 76),(R (R Z7269 u82 82) u116 116),(R u14 Z691 14)⟩,⟨Z1504,(R (R Z5023 u76 76) u102 102),Z1504,Z1504⟩,⟨Z2319,(R Z6091 u116 116),Z2319,Z2319⟩,⟨Z3199,(R Z6819 u68 68),Z3199,Z3199⟩⟩,⟨⟨Z949,Z4468,(R Z7513 u88 88),Z949⟩,⟨(R Z1815 u100 100),(R Z5282 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2514 49),(R Z6295 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6947 u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3635,(R Z7104 u116 116),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),(R Z4745 u76 76),Z7669,(R Z1180 u88 88)⟩,⟨Z2030,Z5681,Z2030,Z2030⟩,⟨(R Z2800 u102 102),Z6616,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R Z7194 u82 82),(R u65 Z452 65)⟩,⟨Z1376,Z4895,(R Z7815 u116 116),Z1376⟩,⟨(R u44 Z2152 44),Z5847,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3005 124),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4095 u76 76),(R Z7310 u88 88),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5044 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2350,Z6131,Z2350,Z2350⟩,⟨Z3220,(R Z6841 u68 68),Z3220,Z3220⟩⟩,⟨⟨Z973,Z4522,(R (R Z7536 u88 88) u116 116),Z973⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5304,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2538 113),(R Z6364 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R Z6979 u116 116),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,(R Z7013 u116 116),(R u65 Z28 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4606 u102 102),Z7588,(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z1918 u102 102),Z5461,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2598 49),Z6435,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3703,Z7130,(R u15 Z308 15)⟩,⟨Z1261,(R Z4804 u102 102),Z7717,Z1261⟩,⟨Z2050,Z5734,Z2050,Z2050⟩,⟨Z2875,(R Z6690 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z550 79),(R Z3976 u76 76),(R (R Z7224 u82 82) u116 116),(R u79 Z550 79)⟩,⟨(R u124 Z1429 124),(R Z4960 u76 76),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2188 u108 108),(R Z5991 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R (R Z3121 u108 108) u116 116) 124),(R Z6777 u68 68),(R u124 (R (R Z3121 u108 108) u116 116) 124),(R u124 (R (R Z3121 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u15 Z765 15),Z4234,(R Z7404 u88 88),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5238 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2380,(R Z6191 u82 82),Z2380,Z2380⟩,⟨(R u127 Z3248 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R Z7046 u82 82),(R u65 Z66 65)⟩,⟨(R u86 Z1058 86),Z4658,(R Z7615 u116 116),(R u86 Z1058 86)⟩,⟨Z1936,Z5500,Z1936,Z1936⟩,⟨(R u49 Z2713 49),Z6539,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z366,Z3762,Z7156,Z366⟩,⟨(R u26 Z1296 26),Z4851,Z7746,(R u26 Z1296 26)⟩,⟨Z2107,(R Z5792 u102 102),Z2107,Z2107⟩,⟨Z2912,(R Z6719 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z634 15),Z4028,(R Z7248 u82 82),(R u15 Z634 15)⟩,⟨Z1490,(R Z4999 u76 76),Z1490,Z1490⟩,⟨(R u44 Z2249 44),(R Z6035 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3165 127),(R (R Z6805 u68 68) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z878 26),Z4424,(R Z7494 u88 88),(R u26 Z878 26)⟩,⟨(R Z1763 u102 102),(R Z5259 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6224 u82 82) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6902 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3594,(R Z7087 u88 88),(R Z139 u68 68)⟩,⟨Z1135,Z4712,Z7641,Z1135⟩,⟨Z2006,Z5635,Z2006,Z2006⟩,⟨(R Z2775 u22 22),Z6568,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,(R Z7177 u82 82),(R u1 Z408 1)⟩,⟨Z1341,Z4878,Z7778,Z1341⟩,⟨(R u44 Z2139 44),(R Z5815 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2961,(R Z6737 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u14 Z695 14),(R Z4077 u76 76),(R (R Z7275 u82 82) u116 116),(R u14 Z695 14)⟩,⟨(R u26 (R u14 Z1512 14) 26),(R (R Z5028 u76 76) u102 102),(R u26 (R u14 Z1512 14) 26),(R u26 (R u14 Z1512 14) 26)⟩,⟨Z2329,Z6099,Z2329,Z2329⟩,⟨Z3203,(R (R Z6826 u68 68) u116 116),Z3203,Z3203⟩⟩,⟨⟨Z953,(R Z4480 u102 102),(R (R Z7519 u88 88) u116 116),Z953⟩,⟨(R u36 Z1821 36),Z5288,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2526 113),Z6320,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z6951 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3654,Z7108,(R u65 Z227 65)⟩,⟨Z1189,(R Z4750 u76 76),Z7683,Z1189⟩,⟨Z2034,Z5694,Z2034,Z2034⟩,⟨(R u63 Z2815 63),Z6624,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u14 Z472 14),Z3874,(R (R Z7205 u82 82) u88 88),(R u14 Z472 14)⟩,⟨Z1390,(R Z4922 u76 76),Z7828,Z1390⟩,⟨Z2156,Z5857,Z2156,Z2156⟩,⟨(R u63 Z3036 63),(R (R Z6754 u68 68) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4104 u76 76),Z7322,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5050 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u14 Z2355 14),Z6139,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨Z3224,(R Z6846 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z978,Z4528,(R (R Z7549 u88 88) u116 116),Z978⟩,⟨(R u36 Z1837 36),Z5311,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2542 49),(R Z6375 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3394,Z6984,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3434,Z6993,(R u1 Z12 1)⟩,⟨Z983,Z4540,(R Z7563 u88 88),Z983⟩,⟨Z1879,Z5443,Z1879,Z1879⟩,⟨(R u49 Z2547 49),(R (R Z6391 u88 88) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z247,Z3670,(R Z7115 u116 116),Z247⟩,⟨Z1200,(R Z4775 u102 102),Z7690,Z1200⟩,⟨Z2039,(R Z5719 u102 102),Z2039,Z2039⟩,⟨(R u127 Z2841 127),Z6640,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3880,(R (R (R Z7212 u82 82) u88 88) u116 116),(R (R Z507 u76 76) u78 78)⟩,⟨(R u26 Z1396 26),(R Z4929 u76 76),(R Z7841 u116 116),(R u26 Z1396 26)⟩,⟨Z2171,Z5915,Z2171,Z2171⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4120 u76 76),Z7353,(R u79 Z752 79)⟩,⟨Z1629,Z5210,Z1629,Z1629⟩,⟨(R u14 Z2361 14),Z6155,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3229,(R (R Z6853 u68 68) u116 116),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,Z7023,(R u65 Z34 65)⟩,⟨Z1023,(R Z4620 u102 102),Z7599,Z1023⟩,⟨Z1925,(R Z5478 u102 102),Z1925,Z1925⟩,⟨(R u113 Z2634 113),Z6495,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3733,Z7136,(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),Z4810,(R Z7731 u116 116),(R Z1283 u90 90)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5740,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2883,Z6700,Z2883,Z2883⟩⟩,⟨⟨(R Z562 u76 76),Z4002,(R Z7231 u82 82),(R Z562 u76 76)⟩,⟨Z1464,(R (R Z4982 u76 76) u102 102),Z1464,Z1464⟩,⟨Z2229,(R Z6000 u68 68),Z2229,Z2229⟩,⟨(R u63 Z3126 63),(R Z6792 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4322,Z7434,(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5244,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6202 u82 82),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3253 127),(R Z6884 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,(R Z7054 u88 88),(R u1 Z90 1)⟩,⟨(R u86 Z1111 86),Z4680,(R Z7627 u116 116),(R u86 Z1111 86)⟩,⟨Z1941,(R Z5599 u102 102),Z1941,Z1941⟩,⟨(R u113 Z2733 113),Z6547,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z377,Z3771,Z7162,Z377⟩,⟨(R u26 Z1301 26),Z4856,Z7755,(R u26 Z1301 26)⟩,⟨Z2115,(R Z5799 u102 102),Z2115,Z2115⟩,⟨(R u49 Z2932 49),(R Z6724 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z660 79),Z4038,(R Z7255 u82 82),(R u79 Z660 79)⟩,⟨Z1495,(R Z5006 u76 76),Z1495,Z1495⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6067,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3185,(R Z6811 u68 68),Z3185,Z3185⟩⟩,⟨⟨Z926,Z4440,(R Z7502 u88 88),Z926⟩,⟨Z1783,Z5265,Z1783,Z1783⟩,⟨(R Z2501 u108 108),(R Z6240 u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3274 63),(R Z6907 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3615,(R Z7094 u88 88),(R u36 Z160 36)⟩,⟨Z1167,(R Z4736 u76 76),Z7648,Z1167⟩,⟨Z2015,Z5658,Z2015,Z2015⟩,⟨Z2781,(R Z6590 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z437 65),Z3831,(R (R Z7185 u82 82) u116 116),(R u65 Z437 65)⟩,⟨Z1363,Z4886,(R Z7795 u116 116),Z1363⟩,⟨Z2144,Z5824,Z2144,Z2144⟩,⟨(R u26 Z2985 26),(R Z6742 u68 68),(R u26 Z2985 26),(R u26 Z2985 26)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4086 u76 76) u102 102),(R Z7288 u82 82),(R u15 Z728 15)⟩,⟨Z1530,(R Z5035 u76 76),Z1530,Z1530⟩,⟨Z2341,Z6111,Z2341,Z2341⟩,⟨Z3212,(R Z6832 u68 68),Z3212,Z3212⟩⟩,⟨⟨Z965,Z4498,(R Z7524 u88 88),Z965⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5294,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2531 113),(R Z6352 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z6968 u116 116),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z6999,(R u65 Z21 65)⟩,⟨Z987,Z4552,Z7567,Z987⟩,⟨Z1892,Z5451,Z1892,Z1892⟩,⟨(R u49 Z2551 49),Z6407,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3682,Z7120,(R Z270 u22 22)⟩,⟨(R Z1205 u22 22),Z4779,Z7696,(R Z1205 u22 22)⟩,⟨(R u36 Z2043 36),(R Z5724 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z2850 127),Z6648,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z3915,(R Z7216 u82 82),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1402,(R Z4933 u76 76),Z1402,Z1402⟩,⟨Z2181,(R (R Z5962 u68 68) u82 82),Z2181,Z2181⟩,⟨(R u127 Z3062 127),(R Z6766 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z758,Z4210,(R Z7380 u116 116),Z758⟩,⟨Z1645,Z5215,Z1645,Z1645⟩,⟨Z2365,(R Z6160 u116 116),Z2365,Z2365⟩,⟨(R u63 Z3235 63),(R Z6861 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R Z7035 u116 116),(R u1 Z38 1)⟩,⟨(R Z1046 u22 22),Z4634,Z7605,(R Z1046 u22 22)⟩,⟨Z1929,Z5488,Z1929,Z1929⟩,⟨(R u36 Z2653 36),Z6512,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u79 Z343 79),Z3741,Z7146,(R u79 Z343 79)⟩,⟨(R u26 Z1289 26),Z4831,Z7737,(R u26 Z1289 26)⟩,⟨(R Z2081 u100 100),Z5746,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2899,(R Z6707 u116 116),Z2899,Z2899⟩⟩,⟨⟨(R u44 Z581 44),(R Z4014 u102 102),(R Z7237 u82 82),(R u44 Z581 44)⟩,⟨Z1470,(R Z4988 u76 76),Z1470,Z1470⟩,⟨(R Z2238 u108 108),(R (R Z6018 u68 68) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z6796 u68 68) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4338,(R Z7450 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1725 36),Z5250,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z6891,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,(R Z7068 u88 88),(R u1 Z102 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4694,(R Z7631 u116 116),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z1945,(R Z5619 u102 102),Z1945,Z1945⟩,⟨(R u113 Z2744 113),(R Z6558 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z394,Z3794,(R Z7170 u116 116),Z394⟩,⟨(R u26 Z1305 26),(R Z4870 u102 102),Z7764,(R u26 Z1305 26)⟩,⟨Z2131,(R Z5804 u102 102),Z2131,Z2131⟩,⟨(R u113 Z2946 113),(R Z6730 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u14 Z688 14),(R Z4053 u76 76),(R Z7263 u82 82),(R u14 Z688 14)⟩,⟨Z1500,(R Z5011 u76 76),Z1500,Z1500⟩,⟨Z2303,Z6079,Z2303,Z2303⟩,⟨Z3196,(R Z6816 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z940,Z4454,(R Z7510 u88 88),Z940⟩,⟨(R Z1812 u100 100),(R Z5279 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2505 u108 108),Z6264,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3294 127),(R Z6915 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3619,Z7098,(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),(R (R Z4742 u76 76) u102 102),(R Z7657 u116 116),(R Z1176 u88 88)⟩,⟨Z2027,(R Z5676 u102 102),Z2027,Z2027⟩,⟨(R u86 Z2792 86),Z6607,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z447 65),Z3847,(R Z7190 u82 82),(R u65 Z447 65)⟩,⟨Z1370,Z4891,Z7806,Z1370⟩,⟨(R u44 Z2149 44),Z5840,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2997,(R Z6747 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z739 15),(R Z4092 u76 76),(R Z7292 u82 82),(R u15 Z739 15)⟩,⟨Z1553,(R Z5039 u76 76),Z1553,Z1553⟩,⟨Z2345,Z6119,Z2345,Z2345⟩,⟨Z3216,(R Z6838 u68 68),Z3216,Z3216⟩⟩,⟨⟨Z970,Z4512,(R Z7530 u88 88),Z970⟩,⟨(R u36 Z1830 36),Z5299,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2535 113),(R Z6360 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,Z6974,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R Z7006 u116 116),(R u65 Z25 65)⟩,⟨Z995,(R Z4594 u102 102),Z7584,Z995⟩,⟨Z1897,Z5458,Z1897,Z1897⟩,⟨(R (R Z2593 u82 82) u116 116),Z6414,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z300,Z3697,Z7127,Z300⟩,⟨(R u26 Z1239 26),Z4800,Z7710,(R u26 Z1239 26)⟩,⟨(R u36 Z2047 36),Z5729,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2860,(R Z6663 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z524 15),Z3959,(R Z7220 u82 82),(R u15 Z524 15)⟩,⟨Z1411,(R Z4955 u76 76),Z1411,Z1411⟩,⟨(R Z2185 u108 108),(R (R Z5974 u68 68) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R (R Z3118 u108 108) u116 116) 124),(R Z6770 u68 68),(R u124 (R (R Z3118 u108 108) u116 116) 124),(R u124 (R (R Z3118 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4220 u102 102),(R Z7396 u116 116),(R u15 (R u14 Z762 14) 15)⟩,⟨(R Z1656 u88 88),Z5221,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2369,(R (R Z6178 u82 82) u88 88),Z2369,Z2369⟩,⟨(R u63 Z3241 63),(R Z6867 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R Z7042 u82 82),(R u1 Z43 1)⟩,⟨(R u86 Z1052 86),Z4646,Z7611,(R u86 Z1052 86)⟩,⟨Z1933,Z5493,Z1933,Z1933⟩,⟨(R u49 Z2705 49),Z6534,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z356,Z3758,Z7151,Z356⟩,⟨(R u26 Z1293 26),Z4842,Z7741,(R u26 Z1293 26)⟩,⟨Z2096,(R Z5789 u102 102),Z2096,Z2096⟩,⟨(R Z2909 u88 88),(R (R Z6714 u68 68) u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 (R u14 Z619 14) 15),Z4022,(R Z7244 u82 82),(R u15 (R u14 Z619 14) 15)⟩,⟨Z1480,(R Z4995 u76 76),Z1480,Z1480⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6027 u68 68),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3162 127),(R (R Z6802 u68 68) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4354,(R Z7489 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5254,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6220 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),Z6899,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R Z7084 u88 88),(R u65 Z128 65)⟩,⟨Z1129,Z4706,Z7636,Z1129⟩,⟨Z2001,(R Z5624 u102 102),Z2001,Z2001⟩,⟨Z2755,Z6564,Z2755,Z2755⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3814,(R (R Z7174 u82 82) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u26 Z1309 26),(R Z4875 u102 102),Z7768,(R u26 Z1309 26)⟩,⟨Z2136,(R Z5810 u102 102),Z2136,Z2136⟩,⟨(R u113 Z2955 113),(R (R Z6734 u68 68) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u14 Z692 14),(R Z4064 u76 76),(R Z7270 u82 82),(R u14 Z692 14)⟩,⟨(R u26 (R u14 Z1506 14) 26),(R (R Z5024 u76 76) u102 102),(R u26 (R u14 Z1506 14) 26),(R u26 (R u14 Z1506 14) 26)⟩,⟨Z2326,(R Z6092 u116 116),Z2326,Z2326⟩,⟨Z3200,(R Z6820 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z950,Z4470,(R Z7514 u88 88),Z950⟩,⟨Z1817,(R Z5284 u102 102),Z1817,Z1817⟩,⟨(R u49 Z2518 49),Z6310,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3298 127),(R Z6948 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3637,Z7105,(R u65 Z221 65)⟩,⟨Z1181,(R Z4746 u76 76),Z7671,Z1181⟩,⟨(R u36 Z2031 36),Z5689,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2806,(R Z6618 u116 116),Z2806,Z2806⟩⟩,⟨⟨Z459,Z3866,(R (R Z7202 u82 82) u88 88),Z459⟩,⟨Z1381,Z4898,(R Z7816 u116 116),Z1381⟩,⟨Z2153,Z5849,Z2153,Z2153⟩,⟨(R Z3016 u90 90),(R (R Z6751 u68 68) u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4096 u76 76),(R Z7313 u88 88),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5046 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2351,Z6132,Z2351,Z2351⟩,⟨Z3221,(R Z6842 u68 68),Z3221,Z3221⟩⟩,⟨⟨Z974,Z4524,(R Z7542 u88 88),Z974⟩,⟨(R u36 Z1834 36),Z5306,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2539 113),(R Z6367 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3380,Z6980,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3465,Z7014,(R u65 Z29 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z4608 u102 102),Z7589,(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R Z1919 u102 102),Z5463,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2608 49),Z6436,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3704,Z7131,(R u15 Z309 15)⟩,⟨Z1273,Z4806,(R Z7727 u116 116),Z1273⟩,⟨Z2064,Z5735,Z2064,Z2064⟩,⟨Z2877,(R Z6691 u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u79 Z551 79),Z3982,(R Z7225 u82 82),(R u79 Z551 79)⟩,⟨(R u124 Z1438 124),(R Z4962 u76 76),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2189,(R Z5992 u68 68),Z2189,Z2189⟩,⟨(R u124 (R (R Z3122 u108 108) u116 116) 124),(R Z6778 u68 68),(R u124 (R (R Z3122 u108 108) u116 116) 124),(R u124 (R (R Z3122 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u15 Z766 15),Z4238,(R Z7407 u88 88),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5240,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2386,(R Z6194 u82 82),Z2386,Z2386⟩,⟨(R u127 Z3249 127),(R Z6879 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R Z7047 u82 82),(R u65 Z68 65)⟩,⟨(R u86 Z1059 86),Z4662,Z7616,(R u86 Z1059 86)⟩,⟨Z1937,Z5503,Z1937,Z1937⟩,⟨(R u49 Z2719 49),Z6540,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z369,Z3763,Z7157,Z369⟩,⟨(R u26 Z1297 26),Z4852,Z7750,(R u26 Z1297 26)⟩,⟨Z2108,(R Z5793 u102 102),Z2108,Z2108⟩,⟨(R u49 Z2914 49),(R Z6720 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z656 79),Z4030,(R Z7249 u82 82),(R u79 Z656 79)⟩,⟨Z1491,(R Z5001 u76 76),Z1491,Z1491⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6047 u88 88),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3166 127),(R Z6807 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4426,(R Z7497 u88 88),(R Z887 u22 22)⟩,⟨Z1765,Z5261,Z1765,Z1765⟩,⟨Z2454,(R Z6226 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z146,Z3595,(R Z7088 u88 88),Z146⟩,⟨Z1141,Z4718,Z7642,Z1141⟩,⟨Z2007,(R Z5654 u102 102),Z2007,Z2007⟩,⟨(R Z2776 u22 22),Z6572,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3826,(R Z7178 u82 82),(R u1 Z414 1)⟩,⟨Z1355,Z4879,(R Z7779 u116 116),Z1355⟩,⟨(R u44 Z2140 44),Z5819,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2965,(R Z6738 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u14 Z696 14),(R Z4078 u76 76),(R Z7276 u82 82),(R u14 Z696 14)⟩,⟨(R u26 Z1513 26),(R Z5029 u76 76),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2330,(R Z6102 u82 82),Z2330,Z2330⟩,⟨Z3208,(R Z6828 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z960,Z4482,(R Z7520 u88 88),Z960⟩,⟨(R u36 Z1822 36),Z5289,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2527 113),Z6323,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,(R Z6955 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3661,Z7109,(R u65 Z232 65)⟩,⟨Z1190,Z4769,Z7684,Z1190⟩,⟨(R u36 Z2035 36),Z5702,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2826 63),Z6627,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u26 Z475 26),Z3875,(R (R Z7206 u82 82) u88 88),(R u26 Z475 26)⟩,⟨Z1392,(R Z4924 u76 76),Z7829,Z1392⟩,⟨Z2167,Z5859,Z2167,Z2167⟩,⟨(R u63 Z3037 63),(R (R Z6755 u68 68) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4108 u76 76),Z7325,(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5051 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2356,Z6140,Z2356,Z2356⟩,⟨Z3225,(R Z6847 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z979,Z4532,(R Z7550 u88 88),Z979⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5432,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u49 Z2543 49),(R Z6379 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,Z6985,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36208 ok36208)
