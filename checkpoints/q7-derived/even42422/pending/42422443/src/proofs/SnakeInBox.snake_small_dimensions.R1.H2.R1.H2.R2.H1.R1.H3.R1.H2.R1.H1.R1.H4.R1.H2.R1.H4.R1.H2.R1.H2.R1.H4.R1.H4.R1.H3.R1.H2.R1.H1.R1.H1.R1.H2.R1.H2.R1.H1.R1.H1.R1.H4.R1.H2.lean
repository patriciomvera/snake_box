import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s26939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 7046897705) (lf 9298113862040845713436) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125297862) (lf 882803389875388466) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731804368) (lf 936852081955274800) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5033517067) (lf 1597536) (lf 5033517067) (lf 5033517067)) (node (lf 3825623061) (lf 963865985822670894) (lf 3825623061) (lf 3825623061)) (node (lf 134704470319301) (lf 1098992666073096272) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658288700) (lf 9002857885863061717048) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5704491029) (lf 927820696129224720) (lf 5704491029) (lf 5704491029)) (node (lf 32439015923739) (lf 14362083414) (lf 32439015923739) (lf 32439015923739)) (node (lf 105181121531399715726983196) (lf 6567806583544469602324) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3457297) (lf 8117504250012521594950) (lf 3457297) (lf 3457297))) (node (node (lf 778267) (lf 786456) (lf 778267) (lf 778267)) (node (lf 614467) (lf 1044940126038065160) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 9003001981259928535060) (lf 15638257863) (lf 15638257863)) (lf 3162443))) (node (node (node (lf 1335435) (lf 954852740864573456) (lf 1335435) (lf 1335435)) (node (lf 1342130966965346314) (lf 837761896110571560) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 12396716473473078771788) (lf 1044936275599810616) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16577880243) (lf 936859778536783920) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286277) (lf 1080983768276009050) (lf 1286277) (lf 1286277)) (node (lf 11363716799950966112276) (lf 100063611813942) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 135804116164807) (lf 134153237332076) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056891) (lf 936849884811231288) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 963856087935844376) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 117654187327564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 6789203541226405904404) (lf 1827031) (lf 1827031)) (node (lf 3490079) (lf 9003056058540317540434) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 1080981565829988376) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 882786897200971796) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789388457) (lf 828753598149492774) (lf 132506789388457) (lf 132506789388457)) (lf 3178841))) (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 92365419806760) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410953392339) (lf 990899676537126980) (lf 120410953392339) (lf 120410953392339)) (node (lf 138554908639444) (lf 6936804531906789441586) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 1187857) (lf 756683907336044560) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 12885524544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967193) (lf 882780298319101960) (lf 8120967193) (lf 8120967193)) (node (lf 2056383) (lf 7674755365147364638780) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 864786790262095896) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 117655798022230) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 828743702544842772) (lf 1925351) (lf 1925351)) (lf 3244337)) (node (node (lf 1400995) (lf 7084333436405832597532) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385855918146) (lf 882796792805621798) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930667) (lf 945849385739485226) (lf 68727060930667) (lf 68727060930667)) (lf 3309923))) (node (node (node (lf 1122313) (lf 864793393975787578) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333628944) (lf 8855301942174068244526) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 64327135158341) (lf 936859779543466058) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 9002920932959310135346) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570256915) (lf 864770298393133072) (lf 5570256915) (lf 5570256915)) (node (lf 4362543129) (lf 1080969471739166784) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 9002857859474782650376) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 8560199085085080240196) (lf 8657838145) (lf 8657838145))) (node (node (lf 12684861595) (lf 12482723864) (lf 12684861595) (lf 12684861595)) (node (lf 1564847) (lf 74773166424072) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 882786898073387028) (lf 7315693637) (lf 7315693637)) (lf 3440961)) (node (node (lf 8486285992611741450374) (lf 9298023790048298139676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162629) (lf 108858027065392) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 990889780730806320) (lf 16040943791) (lf 16040943791)) (lf 3539313)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 101716168335497) (lf 1080949679992864796) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092016033906830) (lf 990896933328093234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731804368) (lf 103361341259824) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1663115) (lf 16912769148) (lf 1663115) (lf 1663115)) (node (lf 7852236851) (lf 1080959576134516782) (lf 7852236851) (lf 7852236851)) (node (lf 121510330671253) (lf 115455969452114) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067245757) (lf 8117450199120411656248) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85771907383428) (lf 981863891657768976) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665770) (lf 131956025983066) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053717661) (lf 801722100888240148) (lf 139103053717661) (lf 139103053717661)) (node (lf 3227925) (lf 8560226109981379395658) (lf 3227925) (lf 3227925))) (node (node (lf 1319067) (lf 113254932774936) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 1098983321566609416) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 801731996492890150) (lf 16577781959) (lf 16577781959)) (lf 3359055))) (node (node (node (lf 1409359877) (lf 1080953530431176720) (lf 1409359877) (lf 1409359877)) (node (lf 12550758539) (lf 9298023796645367906344) (lf 12550758539) (lf 12550758539)) (node (lf 16107839694) (lf 1098979471933562936) (lf 16107839694) (lf 16107839694)) (node (lf 9224480056519836713138) (lf 111057922768944) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 819734300642705424) (lf 5301739535) (lf 5301739535)) (node (lf 65424633258023) (lf 1080963974181027894) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951382) (lf 6567707497755597504520) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007727) (lf 8560280143281303289912) (lf 1007727) (lf 1007727))) (node (node (lf 3825410069) (lf 1134992876326060056) (lf 3825410069) (lf 3825410069)) (node (lf 4362575931) (lf 131948912312396) (lf 4362575931) (lf 4362575931)) (node (lf 843877) (lf 7674647256766074994708) (lf 843877) (lf 843877)) (lf 3309861)) (node (node (lf 6509830173) (lf 138546787385368) (lf 6509830173) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 936830092729516052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957033582760) (lf 8560172046994641551398) (lf 131957033582760) (lf 131957033582760)) (lf 3178845))) (node (node (node (lf 4765048839) (lf 864783498371137576) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622121) (lf 954855486422417448) (lf 35737416622121) (lf 35737416622121)) (node (lf 120410819158163) (lf 1098986074036666436) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880247) (lf 8117396152626348228658) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389090458612408334) (lf 756683910288834576) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 9076653868811560468630) (lf 131954281152576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978123) (lf 74774038839304) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958079) (lf 7748569363040101335100) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 954858784151683096) (lf 14698111115) (lf 14698111115)) (node (lf 16980123837) (lf 131949449314400) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 7453331363877431509012) (lf 1990891) (lf 1990891)) (lf 3408183)) (node (node (lf 30239724216359) (lf 7084369465202851627036) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439435) (lf 1098969576328912934) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408012) (lf 9002812842170206535722) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3228009))) (node (node (node (lf 9740061028098481635332) (lf 1080966176089964602) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7718002739) (lf 116559910174766) (lf 7718002739) (lf 7718002739)) (node (lf 7852499029) (lf 1044946177043005514) (lf 7852499029) (lf 7852499029)) (node (lf 16846315739) (lf 9002956961756329164850) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 9298023783451228373008) (lf 12013707411) (lf 12013707411)) (node (lf 8120639513) (lf 14362001484) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605853) (lf 8560226073697495678984) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 936856481880997956) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638229) (lf 105558217064472) (lf 103914654638229) (lf 103914654638229)) (node (lf 96718788228421268288241696) (lf 828737104602660872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 827461) (lf 8117477200926966628372) (lf 827461) (lf 827461)) (lf 3178821)) (node (node (lf 3288670247) (lf 117658213859356) (lf 3288670247) (lf 3288670247)) (node (lf 44535523139655) (lf 115461539381296) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 846777889042399280) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173)))) (node (node (node (node (lf 1138821) (lf 734172510832263184) (lf 1138821) (lf 1138821)) (node (lf 101166412513416) (lf 7084333443002902364200) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535523155985) (lf 105015306715186) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 990899676335603760) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 138549404860492) (lf 13624369291) (lf 13624369291)) (node (lf 499769) (lf 864791189114060854) (lf 499769) (lf 499769)) (node (lf 990909030104334484) (lf 1044956066809110620) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304224522429) (lf 7453376419664914595896) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 954848892909928580) (lf 9298239956233342550032) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 16912449632) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135028616763703452) (lf 891794094777827348) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375389) (lf 9003056054142271029322) (lf 3375389) (lf 3375389))) (node (node (lf 1269911) (lf 131948912148504) (lf 1269911) (lf 1269911)) (node (lf 11953868503918561476612) (lf 105013292957716) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66528037642281) (lf 936839987327270950) (lf 66528037642281) (lf 66528037642281)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 95668450738200) (lf 4630683653) (lf 4630683653)) (node (lf 1548459) (lf 117659019165736) (lf 1548459) (lf 1548459)) (node (lf 131955422773392) (lf 1044938474623066172) (lf 131955422773392) (lf 131955422773392)) (node (lf 112434676557187077582389332) (lf 114356457701424) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745239183) (lf 79171279847440) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 8855301948771138011194) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120885333) (lf 8559955857719852957704) (lf 8120885333) (lf 8120885333)) (node (lf 909407) (lf 9003056044246666379320) (lf 909407) (lf 909407))) (node (node (lf 3959660571) (lf 11274616856) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 954876377143345230) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 6936804515414115024916) (lf 942183) (lf 942183)) (lf 3309863)) (node (node (lf 4362346513) (lf 7084306414808068325404) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 990873288258060308) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 8117504232420335550502) (lf 7315742763) (lf 7315742763)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446959) (lf 1134999473396580392) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929188018558074372242) (lf 945864779774967878) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1112522164304265398) (lf 8117414167024857743410) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10805715081) (lf 783705506442493968) (lf 10805715081) (lf 10805715081)) (node (lf 3825655833) (lf 1080969471202000960) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139083) (lf 9002812823478508863496) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067569) (lf 9002947960054632546364) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478020867438799962132) (lf 95665565057048) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564735) (lf 105013293342740) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 8560136008302017871892) (lf 1990819) (lf 1990819)) (lf 3522871)) (node (node (lf 100617059377319) (lf 837755297698627612) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 1044940128319766570) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 909820590465564714) (lf 7584211023) (lf 7584211023)) (lf 3178861))) (node (node (node (lf 92918464454789) (lf 105564055797824) (lf 92918464454789) (lf 92918464454789)) (node (lf 133602945163411) (lf 131953073193006) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852433429) (lf 1098989372571549770) (lf 7852433429) (lf 7852433429)) (node (lf 16846119099) (lf 9003056040948131495986) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 117657408552976) (lf 12013756563) (lf 12013756563)) (node (lf 105565532897448) (lf 117661569302606) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725987057741) (lf 9003056017858387312648) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326211) (lf 8560280149878373056580) (lf 3326211) (lf 3326211))) (node (node (lf 14832345237) (lf 105559559241752) (lf 14832345237) (lf 14832345237)) (node (lf 141300197728441) (lf 891787499385962504) (lf 141300197728441) (lf 141300197728441)) (node (lf 134155989721284) (lf 8560226080294565445652) (lf 134155989721284) (lf 134155989721284)) (lf 3293509)) (node (node (lf 31339370061863) (lf 10469965852) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405666967755) (lf 127550328922160) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695729) (lf 936849882931986480) (lf 62129722695729) (lf 62129722695729)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (node (lf 127555698237576) (lf 100066832859176) (lf 127555698237576) (lf 127555698237576)) (node (lf 62128917192781) (lf 891813887665029176) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846332147) (lf 909835981346619440) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286283) (lf 1135020366734786638) (lf 1286283) (lf 1286283)) (node (lf 499733) (lf 12214435894) (lf 499733) (lf 499733)) (node (lf 1098999269653250196) (lf 127556167499880) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445872513900345000124) (lf 8560199078488010473528) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838921751) (lf 819740897712504856) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 113257751363660) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 990873288056373268) (lf 778331) (lf 778331)) (node (lf 3522845) (lf 9003002014245277368400) (lf 3522845) (lf 3522845))) (node (node (lf 1237135) (lf 1080977167783411736) (lf 1237135) (lf 1237135)) (node (lf 125358554259650) (lf 860288693830090772) (lf 125358554259650) (lf 125358554259650)) (node (lf 13282196222757368004648) (lf 6936804525309719674918) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162451))) (node (node (node (lf 13221568645) (lf 1335320) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169894) (lf 138549740404776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102157552558725185994768402) (lf 891820484734795844) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138554908754148) (lf 1098999263142838320) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222791) (lf 702640714760290320) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 138550948364346) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885273) (lf 7674593206973476683784) (lf 8120885273) (lf 8120885273)) (node (lf 2105583) (lf 8117450201319434911804) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 1080956277062172696) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 963886874932985940) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 7674674278363839266836) (lf 1925349) (lf 1925349)) (lf 3195179)) (node (node (lf 12953329821) (lf 756690505747988508) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575395639430) (lf 81371108990996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 9003056034351061729318) (lf 16846250187) (lf 16846250187)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 100066497495094) (lf 11208417415) (lf 11208417415)) (node (lf 62125695639569) (lf 837765194645454894) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241820755) (lf 108864469827654) (lf 6241820755) (lf 6241820755)) (node (lf 113643749955258445950943288) (lf 882803390747803698) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1204243) (lf 100065222246416) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 963875881427320896) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 8560117987306438590472) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 1044938474891575356) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164998020038606868) (lf 100060658843672) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516143) (lf 666607518017028104) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 7674728321559367811092) (lf 7852597349) (lf 7852597349)) (lf 3522875)) (node (node (lf 127005875314855) (lf 7822284264148849655836) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458688581) (lf 105015306240048) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194343) (lf 882803388063301680) (lf 16175194343) (lf 16175194343)) (lf 3408241))) (node (node (node (lf 92368171745412) (lf 1135012670153392192) (lf 92368171745412) (lf 92368171745412)) (node (lf 1089971177395601554) (lf 95663954690094) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 990906273606893648) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366077) (lf 7674692312553558081592) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1220629) (lf 9664659472) (lf 1220629) (lf 1220629)) (node (lf 105565532897448) (lf 131955623329876) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718556701) (lf 6936723450620822208532) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211529) (lf 1098986069003436100) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 622616) (lf 270363) (lf 270363)) (node (lf 1153027620231151776) (lf 945860934235734024) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 8560235087493820203028) (lf 7047274535) (lf 7047274535)) (lf 3227975)) (node (node (lf 3825606697) (lf 85769960652828) (lf 3825606697) (lf 3825606697)) (node (lf 131405532717255) (lf 134148203995184) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991998988336) (lf 101162317971504) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 7046766601) (lf 963856088607408156) (lf 7046766601) (lf 7046766601)) (node (lf 8191291231262545068174) (lf 891817741525762098) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663541480) (lf 945859281344233520) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171595) (lf 16107462768) (lf 1171595) (lf 1171595)) (node (lf 7852204083) (lf 1080959575597514798) (lf 7852204083) (lf 7852204083)) (node (lf 117112149942421) (lf 990907373118521426) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672121417788) (lf 7453367412465659838520) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 83418980732527781374738436) (lf 954842293893496848) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 67623924949035) (lf 131955757547606) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766869) (lf 6936741465019331723284) (lf 139103053766869) (lf 139103053766869)) (node (lf 3490065) (lf 936857581392625734) (lf 3490065) (lf 3490065))) (node (node (lf 188431) (lf 16107044888) (lf 188431) (lf 188431)) (node (lf 680003) (lf 1044909887320743944) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1044916484659019796) (lf 15638257831) (lf 15638257831)) (lf 3195211))) (node (node (node (lf 1335443) (lf 963859940119330832) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 105564391079976) (lf 12550791339) (lf 12550791339)) (node (lf 12396644407632502292496) (lf 105015709368376) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16846315731) (lf 945866977925742640) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771571773572) (lf 131952334995552) (lf 85771571773572) (lf 85771571773572)) (node (lf 1499191) (lf 963870382258569270) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 134148204101727) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056887) (lf 9002947957855609290808) (lf 1056887) (lf 1056887))) (node (node (lf 14429905047) (lf 85768349646872) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 117655797940300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 6936777493816350752788) (lf 1827023) (lf 1827023)) (node (lf 3178789) (lf 9003056064037875679324) (lf 3178789) (lf 3178789))) (node (node (lf 2214830105) (lf 117655797940248) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 891794096455729172) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 7674692302657953431590) (lf 131957033582820) (lf 131957033582820)) (lf 3211609))) (node (node (node (lf 1543577607) (lf 927831143905607708) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260750) (lf 92367030419496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092925651) (lf 1044942878508122180) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 7231952437086679138354) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175854089) (lf 7600815242275805528080) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925158) (lf 116561118134336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248956272724) (lf 936823494652854280) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2023663) (lf 8117477222917199183932) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 11677319192) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 1135024762163822678) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 9002839851673342902292) (lf 1990887) (lf 1990887)) (lf 3375413)) (node (node (lf 1466531) (lf 783712103512260636) (lf 1466531) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 990883183862710310) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727060930637) (lf 990885382684278826) (lf 68727060930637) (lf 68727060930637)) (lf 3342691))) (node (node (node (lf 22541666230281) (lf 12483584058) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 864786794020339758) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 945866978798223434) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 8117504239017405317170) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 864770299735310352) (lf 5570453523) (lf 5570453523)) (node (lf 8120705081) (lf 9298239982621621616704) (lf 8120705081) (lf 8120705081)) (node (lf 53332555817037) (lf 7674728314962298044424) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249050865) (lf 909834884116725828) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832345243) (lf 102261024309272) (lf 14832345243) (lf 14832345243)) (node (lf 1581121) (lf 860285394489851912) (lf 1581121) (lf 1581121)) (node (lf 893029) (lf 9002893894868871446548) (lf 893029) (lf 893029)) (lf 3506497)) (node (node (lf 8486322021408760414342) (lf 10469605404) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625501773) (lf 111063492804656) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911055) (lf 1044932977064558640) (lf 16040911055) (lf 16040911055)) (lf 3539315)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 128105521160359) (lf 85769960816668) (lf 128105521160359) (lf 128105521160359)) (node (lf 1712209) (lf 990889780932476978) (lf 1712209) (lf 1712209)) (node (lf 140753663492304) (lf 1098981670956531760) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 11476787339) (lf 113260637044812) (lf 11476787339) (lf 11476787339)) (node (lf 417813) (lf 9298239972726016966702) (lf 417813) (lf 417813)) (node (lf 134705007206549) (lf 1098993770618060882) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067049149) (lf 8560172056890246201400) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 954848892909928580) (lf 1080943082923098128) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665754) (lf 14630715482) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944788) (lf 828743699055116308) (lf 138553297944788) (lf 138553297944788)) (node (lf 3293461) (lf 936859780415881290) (lf 3293461) (lf 3293461))) (node (node (lf 1319063) (lf 116553870311448) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 1098953083654496264) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 828753594659766310) (lf 16577781927) (lf 16577781927)) (lf 3457359))) (node (node (node (lf 73733) (lf 89619862323216) (lf 73733) (lf 73733)) (node (lf 15772115115) (lf 11274911784) (lf 15772115115) (lf 15772115115)) (node (lf 14027440272) (lf 882808887433527356) (lf 14027440272) (lf 14027440272)) (node (lf 2007157) (lf 945870276460675120) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 864770297587499024) (lf 5301985295) (lf 5301985295)) (node (lf 93694038668630720082395158) (lf 1135007169977974838) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 6789068426640514777096) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007711) (lf 990893080339775544) (lf 1007711) (lf 1007711))) (node (node (lf 3825410057) (lf 783718697226534936) (lf 3825410057) (lf 3825410057)) (node (lf 35738222026781) (lf 8053850188) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 8560090972305744085012) (lf 876645) (lf 876645)) (lf 3326245)) (node (node (lf 2214797329) (lf 131949449314328) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504384708614) (lf 945860935041040404) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957033566376) (lf 7674737338654227218470) (lf 131957033566376) (lf 131957033566376)) (lf 3244381))) (node (node (node (lf 79187223900077411688054791) (lf 11275624488) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 26941189333009) (lf 1080956277062631464) (lf 26941189333009) (lf 26941189333009)) (node (lf 133604958691475) (lf 1098986069003329604) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577781975) (lf 828760195219259442) (lf 16577781975) (lf 16577781975))) (node (node (lf 82209907429036952849072136) (lf 7084333429808762830864) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1515577) (lf 12885884992) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 1098953083654111240) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445859000902036996286) (lf 8117504244514963456060) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 963865983540641816) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472861) (lf 1135039055815114848) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925315) (lf 7674692292762348781588) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 10846928735012546469894) (lf 819740902141902876) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1053962173398212802) (lf 860288695306485802) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788191944845590604) (lf 7674674290458467172394) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3260777))) (node (node (node (lf 9740061028098951421958) (lf 12886237248) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 63225878470707) (lf 117659421818926) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241820693) (lf 1044946171204460618) (lf 6241820693) (lf 6241820693)) (node (lf 16846315707) (lf 8560280139982768406578) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 9664299024) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 786508) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555767885) (lf 936823496532164616) (lf 53332555767885) (lf 53332555767885)) (node (lf 3187075) (lf 9002947964452679057476) (lf 3187075) (lf 3187075))) (node (node (lf 12684894365) (lf 927847081589604376) (lf 12684894365) (lf 12684894365)) (node (lf 96718788228421268288176160) (lf 882810539452432392) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16443580645) (lf 8560199058696801173524) (lf 16443580645) (lf 16443580645)) (lf 3195205)) (node (node (lf 3825541159) (lf 119857237147676) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 120959097602096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 882806686598234160) (lf 1974385) (lf 1974385)) (lf 3342709)))) (node (node (node (node (lf 1204357) (lf 819744752043212816) (lf 1204357) (lf 1204357)) (node (lf 127555698237606) (lf 95668786282536) (lf 127555698237606) (lf 127555698237606)) (node (lf 62128917192783) (lf 1098983324385181746) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 1044942872669356080) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 981897979403911246) (lf 13624500363) (lf 13624500363)) (node (lf 466965) (lf 864791190456238134) (lf 466965) (lf 466965)) (node (lf 1098999269653364884) (lf 120959097733212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664395965) (lf 7674737348549831868472) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 116558702747780) (lf 1134986279257047056) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393267) (lf 16107110512) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553297895580) (lf 909808493555744788) (lf 138553297895580) (lf 138553297895580)) (node (lf 3391773) (lf 1098989367538319434) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 8053686296) (lf 1269903) (lf 1269903)) (node (lf 11953940561512599404548) (lf 81370236190740) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044900) (lf 1044926379994775590) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244369))) (node (node (node (lf 565253) (lf 100060054863896) (lf 565253) (lf 565253)) (node (lf 1540266) (lf 11275075624) (lf 1540266) (lf 1540266)) (node (lf 16107839632) (lf 103361341546556) (lf 16107839632) (lf 16107839632)) (node (lf 139104664576213) (lf 1098992666072973360) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892722831) (lf 1080943082922508304) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 12483035194) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167513) (lf 9002677715489687502856) (lf 5839167513) (lf 5839167513)) (node (lf 115457138689183988937637950) (lf 1098979471933669432) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 92364077334552) (lf 6107144219) (lf 6107144219)) (node (lf 4362575901) (lf 963883576398102606) (lf 4362575901) (lf 4362575901)) (node (lf 942187) (lf 7231952420594004721684) (lf 942187) (lf 942187)) (lf 3326247)) (node (node (lf 6509830161) (lf 92369446043676) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575865442498) (lf 1044940126843371540) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 8560226090190170095654) (lf 7181262891) (lf 7181262891)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 95668451344430) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688721) (lf 100067235512366) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206032956583854226) (lf 990900776048754758) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121131113) (lf 9002857882564526833714) (lf 8121131113) (lf 8121131113))) (node (node (lf 14026940553) (lf 8855220860888101011472) (lf 14026940553) (lf 14026940553)) (node (lf 8120639543) (lf 105561169952832) (lf 8120639543) (lf 8120639543)) (node (lf 121510733373595) (lf 6936804508817045258248) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067553) (lf 8560280145480326545468) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164982626875818004) (lf 1135002771930857496) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 532543) (lf 107764958093380) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 846758101054357524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035)) (node (node (lf 96218610196615) (lf 9297996768450533867548) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 105014769844266) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 8560226092389193351210) (lf 7584210991) (lf 7584210991)) (lf 3195245))) (node (node (node (lf 756683911430455428) (lf 105559559266368) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133603213598867) (lf 11677925422) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045637) (lf 1098989367538212938) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298289549712696230074) (lf 1098976173398786098) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 119856431841296) (lf 14161240211) (lf 14161240211)) (node (lf 105565532897448) (lf 13825212494) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555702301) (lf 747678905225494548) (lf 53332555702301) (lf 53332555702301)) (node (lf 3350935) (lf 9003002007648207601732) (lf 3350935) (lf 3350935))) (node (node (lf 121508719730837) (lf 1080969471201902616) (lf 121508719730837) (lf 121508719730837)) (node (lf 869299194305118368) (lf 909832137216704520) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 936830093601931284) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 26940786663433) (lf 138548935098396) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858300559) (lf 12818677808) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722499121) (lf 945857082320945200) (lf 62129722499121) (lf 62129722499121)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 819747497601056808) (lf 1400875) (lf 1400875)) (node (lf 53331750395921) (lf 990896933730746424) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662547) (lf 936857579513495600) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537279621) (lf 116559172075604) (lf 10537279621) (lf 10537279621)) (node (lf 958525) (lf 12214599734) (lf 958525) (lf 958525)) (node (lf 1761367) (lf 127550597431391) (lf 1761367) (lf 1761367)) (node (lf 1153060609606779068) (lf 909828287046959160) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12282159251) (lf 864776894657298456) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 116554675683404) (lf 138001260044443) (lf 138001260044443)) (node (lf 778327) (lf 1044916484390125588) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 1044949470007853136) (lf 3359007) (lf 3359007))) (node (node (lf 1564823) (lf 116554675683352) (lf 1564823) (lf 1564823)) (node (lf 116561454579844) (lf 828743701672427540) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282196226605860044840) (lf 7231952430489609371686) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3195219))) (node (node (node (lf 1220741) (lf 1597464) (lf 1220741) (lf 1220741)) (node (lf 96218744414351) (lf 927833887450169384) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 909834883244310596) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554908754132) (lf 127550597431344) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 13892706439) (lf 6420223621556246741008) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 963872581281824826) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967253) (lf 8560036922513145774088) (lf 8120967253) (lf 8120967253)) (node (lf 2105535) (lf 8560172059089269456956) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 1134999473395925016) (lf 10537361555) (lf 10537361555)) (node (lf 12953559227) (lf 963886876543598676) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 7748461254658811691028) (lf 1990885) (lf 1990885)) (lf 3326251)) (node (node (lf 12953329809) (lf 8855193845887406506012) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 1098983322371915796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 801734195516145706) (lf 16846250155) (lf 16846250155)) (lf 3539297))) (node (node (node (lf 13355901063) (lf 927841589735833654) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446929) (lf 105564793733166) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704933445) (lf 108858899685446) (lf 5704933445) (lf 5704933445)) (node (lf 8389615707) (lf 9002893911361545863218) (lf 8389615707) (lf 8389615707))) (node (node (lf 1543675923) (lf 819734305072136208) (lf 1543675923) (lf 1543675923)) (node (lf 31339772715033) (lf 1080969471202164800) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675162) (lf 828737105475076104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034753) (lf 9003056046445689634876) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164998020239958036) (lf 100062001020952) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1581247) (lf 747672311309844488) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 7748515297854340235284) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 100617059360903) (lf 864776896805077020) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 105015708942384) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194319) (lf 909824986230177840) (lf 16175194319) (lf 16175194319)) (lf 3457393))) (node (node (node (lf 92368641532038) (lf 1335372) (lf 92368641532038) (lf 92368641532038)) (node (lf 1089973376418857106) (lf 1080959575597350958) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330785989) (lf 1044949475577888848) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329235005) (lf 7748479288848530505784) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1946361877) (lf 138548129792016) (lf 1946361877) (lf 1946361877)) (node (lf 12886417576) (lf 14228062292) (lf 12886417576) (lf 12886417576)) (node (lf 68725718491165) (lf 8560036929110215540756) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293449) (lf 7674755370644922777670) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 13825064984) (lf 270359) (lf 270359)) (node (lf 1153027620231119008) (lf 945830694914506760) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 9002956945263654748180) (lf 6912794663) (lf 6912794663)) (lf 3260743)) (node (node (lf 3288670217) (lf 1134992876326453276) (lf 3288670217) (lf 3288670217)) (node (lf 113813078204559) (lf 860288695843356722) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991730552880) (lf 1098979471933243440) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 57727649128457) (lf 963856090218020892) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297806) (lf 909832140035276850) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507124957392) (lf 990895278289027120) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1269899) (lf 1335416) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 95665565466670) (lf 499763) (lf 499763)) (node (lf 134704470319253) (lf 1044950575089516626) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792886373586534460) (lf 7674728341350577111096) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 117108525670547) (lf 963849491537641488) (lf 117108525670547) (lf 117108525670547)) (node (lf 67623924883483) (lf 14362280022) (lf 67623924883483) (lf 67623924883483)) (node (lf 121510733455517) (lf 8560054943508725055508) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178773) (lf 1098987168515063878) (lf 3178773) (lf 3178773))) (node (node (lf 778263) (lf 983064) (lf 778263) (lf 778263)) (node (lf 1614019) (lf 105012488142856) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 9003056024455457079316) (lf 16040911047) (lf 16040911047)) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 981874338628845584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 8855301938875533361192) (lf 11745452171) (lf 11745452171)) (node (lf 12396716473473078771728) (lf 101162318291000) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315699) (lf 990902974870536240) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 10939727968) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 1080963973644025910) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 6124985639985762959368) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056863) (lf 8560235107285029503032) (lf 1056863) (lf 1056863))) (node (node (lf 963870385950048390) (lf 1080949679992307736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 119853210615884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321745) (lf 7231925398996240449556) (lf 6510321745) (lf 6510321745)) (node (lf 3195173) (lf 1098999263142969436) (lf 3195173) (lf 3195173))) (node (node (lf 2214830097) (lf 131948912312344) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 909832138022010900) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1080992019110461608) (lf 9002857875967457067046) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227993))) (node (node (node (lf 2617319431) (lf 85768349966364) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 927833888658145320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211795902611) (lf 1044942872669577284) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 7305739413381651562546) (lf 7986667575) (lf 7986667575))) (node (node (lf 44533509398537) (lf 756683908678221840) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925142) (lf 117660629778496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054145634328) (lf 990866690986606600) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2023615) (lf 8560199080687033729084) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 95662612267032) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021021) (lf 1080981566367072342) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 7231970434992514236436) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 160535408869380) (lf 8855220867485170778140) (lf 160535408869380) (lf 160535408869380)) (node (lf 99740291233317385788735498) (lf 1044926379995160614) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408036) (lf 93465736511530) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178857))) (node (node (node (lf 79790579942186610048679940) (lf 927843788759089210) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3959873587) (lf 9298023799943902789678) (lf 3959873587) (lf 3959873587)) (node (lf 64327135158293) (lf 990902981514461258) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 936846586276347954) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 8855301925681393827856) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 13825065036) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057755) (lf 8560199052099731406856) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050817) (lf 8117504248913009967172) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730843) (lf 1080966172666970136) (lf 121508719730843) (lf 121508719730843)) (node (lf 96716463925156082222497824) (lf 801715506838388744) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564549) (lf 8560181044298291658772) (lf 7852564549) (lf 7852564549)) (lf 3522881)) (node (node (lf 8486322024707295297670) (lf 113260167282716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468997) (lf 111057050353712) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911023) (lf 97863783039024) (lf 16040911023) (lf 16040911023)) (lf 3178869)))) (node (node (node (node (lf 9518817189505810874372) (lf 3539327) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 128104447402121) (lf 9298239962830412316700) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412365) (lf 1044940128856637490) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990771) (lf 909834881834975280) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 10939531340) (lf 13624270987) (lf 13624270987)) (node (lf 958515) (lf 837769591349788726) (lf 958515) (lf 958515)) (node (lf 134704470204565) (lf 1098993765584724050) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224719069) (lf 882806689282687032) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 116558702747794) (lf 79172891050000) (lf 116558702747794) (lf 116558702747794)) (node (lf 94905178124558541550600218) (lf 16107044960) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510666338460) (lf 846758097833033748) (lf 121510666338460) (lf 121510666338460)) (node (lf 3326229) (lf 8560280153176907939914) (lf 3326229) (lf 3326229))) (node (node (lf 1319055) (lf 117653516156952) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 747678908379611156) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 882796790993518630) (lf 15503777959) (lf 15503777959)) (lf 3490127))) (node (node (node (lf 4630585349) (lf 107212048367632) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 113260972589096) (lf 102816082649227) (lf 102816082649227)) (node (lf 131955422773392) (lf 936852082962071612) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389599349) (lf 990906273405468720) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956875) (lf 9663873040) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 105565599039546) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 6936642379230459625480) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974959) (lf 9003002001051137835064) (lf 974959) (lf 974959))) (node (node (lf 84626873552489231146975240) (lf 837761893560287256) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094124061) (lf 131949449314380) (lf 4094124061) (lf 4094124061)) (node (lf 942181) (lf 801722104780570644) (lf 942181) (lf 942181)) (lf 3162407)) (node (node (lf 4362346521) (lf 1135039055815114776) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821735768159698950) (lf 945837291984273428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 909818391442309158) (lf 1925227) (lf 1925227)) (lf 3277149))) (node (node (node (lf 9597689991) (lf 11274838056) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688745) (lf 92367030583336) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410953375891) (lf 909835982755938374) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 9002839868166017318962) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956873) (lf 95667175669776) (lf 9731956873) (lf 9731956873)) (node (lf 4362543159) (lf 138551351017536) (lf 4362543159) (lf 4362543159)) (node (lf 121510733439179) (lf 6789203534629336137736) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 8560226102284798001212) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 95663954444312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 138546787582048) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 7748479269057321205780) (lf 1925283) (lf 1925283)) (lf 3473719)) (node (node (lf 10847144907794660253702) (lf 9297978754052024352796) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 981897982089117834) (lf 882798991828877354) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788193594314358860) (lf 7674728333653995716650) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3309929))) (node (node (node (lf 9740061028098951421956) (lf 105564055633984) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 102816619585683) (lf 119858445107246) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852433477) (lf 111063493083210) (lf 7852433477) (lf 7852433477)) (node (lf 16846250203) (lf 990889781804892210) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 113259361976336) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 16107044940) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057749) (lf 9002947931467330224136) (lf 68725987057749) (lf 68725987057749)) (node (lf 3219847) (lf 8117513256112264724548) (lf 3219847) (lf 3219847))) (node (node (lf 14832378013) (lf 954868679756480536) (lf 14832378013) (lf 14832378013)) (node (lf 96718788228421268019740704) (lf 882780300131205128) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638241477) (lf 909808495837659156) (lf 15638241477) (lf 15638241477)) (lf 3227973)) (node (node (lf 2751782921) (lf 10469769244) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929432590) (lf 120952655151152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 891813885987192880) (lf 62129856946281) (lf 62129856946281)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 837759150552727568) (lf 1335429) (lf 1335429)) (node (lf 127554691580040) (lf 8855220874082240544808) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750412305) (lf 882810542673657912) (lf 53331750412305) (lf 53331750412305)) (node (lf 111830139851395719213236274) (lf 107759387836464) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10537279627) (lf 113260637192270) (lf 10537279627) (lf 10537279627)) (node (lf 958521) (lf 8855301946572114755638) (lf 958521) (lf 958521)) (node (lf 1098995421161226388) (lf 120953527591004) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153060609606975708) (lf 7674755362948341383224) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3691192343) (lf 756690501989793816) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 138554572243056) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 936830091722620948) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 8560280156475442823248) (lf 3440925) (lf 3440925))) (node (node (lf 1564827) (lf 138546787221528) (lf 1564827) (lf 1564827)) (node (lf 11953940565910645915652) (lf 860285395295158292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 1098969576328527910) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293521))) (node (node (node (lf 1122437) (lf 102259078152216) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 131952670539816) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1098981670956818492) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 1098993765584617520) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745222795) (lf 79172890460176) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 131953878499386) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967255) (lf 747672308155727880) (lf 8120967255) (lf 8120967255)) (node (lf 2105595) (lf 7453367414664683094076) (lf 2105595) (lf 2105595))) (node (node (lf 3959644179) (lf 954855485616750616) (lf 3959644179) (lf 3959644179)) (node (lf 8389140541) (lf 113257751511118) (lf 8389140541) (lf 8389140541)) (node (lf 13060808272824844976194) (lf 7305739396888977145876) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3424553)) (node (node (lf 6510092321) (lf 756690504405811228) (lf 6510092321) (lf 6510092321)) (node (lf 963883583311200390) (lf 1044916484390510612) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 936839989206581286) (lf 16040943819) (lf 16040943819)) (lf 3473761))) (node (node (node (lf 11208351879) (lf 864791194952532022) (lf 11208351879) (lf 11208351879)) (node (lf 35737416572945) (lf 819750797746552878) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206034056095482002) (lf 1044943978019749958) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131065) (lf 7674728338052042227762) (lf 8121131065) (lf 8121131065))) (node (node (lf 14027071633) (lf 783705508053106704) (lf 14027071633) (lf 14027071633)) (node (lf 35737953558569) (lf 954868680561950784) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407855819) (lf 7231952413996934955016) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 990895279363031100) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280084) (lf 864791188308672536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 12818677855) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 9002857866071852417044) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 127005338443943) (lf 105563585773596) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921925) (lf 93465736896554) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449731119) (lf 828760191729549360) (lf 7449731119) (lf 7449731119)) (lf 3244397))) (node (node (node (lf 79174032212100) (lf 1080969474624847936) (lf 79174032212100) (lf 79174032212100)) (node (lf 837769598262853778) (lf 138550143057966) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995510293) (lf 945870277333106768) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 7231970454783723536440) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 9664462864) (lf 14161436819) (lf 14161436819)) (node (lf 12886417590) (lf 131955220676686) (lf 12886417590) (lf 12886417590)) (node (lf 68725987057693) (lf 6567788569145960087572) (lf 68725987057693) (lf 68725987057693)) (node (lf 3457287) (lf 1044942872938086468) (lf 3457287) (lf 3457287))) (node (node (lf 14832607389) (lf 105561169854488) (lf 14832607389) (lf 14832607389)) (node (lf 1153027620231151800) (lf 909801897895477256) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 9002947938064399990804) (lf 7449944167) (lf 7449944167)) (lf 3162439)) (node (node (lf 57727649128487) (lf 954848888547278876) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405666967751) (lf 7248535600) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 990893079265738800) (lf 62129454063665) (lf 62129454063665)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 89619861962768) (lf 1597575) (lf 1597575)) (node (lf 32438747488267) (lf 7084387486198430908456) (lf 32438747488267) (lf 32438747488267)) (node (lf 62127843418129) (lf 990893079467360312) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662515) (lf 108858899480624) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187973) (lf 1080981569252753494) (lf 1187973) (lf 1187973)) (node (lf 7852236821) (lf 131953610063926) (lf 7852236821) (lf 7852236821)) (node (lf 5839151175) (lf 1099005865245966440) (lf 5839151175) (lf 5839151175)) (node (lf 1139548161054572732) (lf 8117504242315940200504) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14429642899) (lf 10469212184) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 116556286296140) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 81371108605972) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 9003056057440805912656) (lf 3440927) (lf 3440927))) (node (node (lf 1564815) (lf 1080980466318344216) (lf 1564815) (lf 1564815)) (node (lf 125357547602052) (lf 860290892853379092) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196226605860028456) (lf 7674674288259443916838) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3277139))) (node (node (node (lf 1613957) (lf 10939531288) (lf 1613957) (lf 1613957)) (node (lf 131403384971431) (lf 954855485617045544) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 936856481008582724) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 134706416615636) (lf 1099005860212703280) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 13892968591) (lf 7084306408210998558736) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 1080966172667281466) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510256153) (lf 801715503818473480) (lf 6510256153) (lf 6510256153)) (node (lf 2056439) (lf 882808888305942588) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 819750793317302296) (lf 10537361547) (lf 10537361547)) (node (lf 106115557187741) (lf 981902372954128470) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 8117396136133673811988) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 105563922071696) (lf 756690507358601244) (lf 105563922071696) (lf 105563922071696)) (node (lf 1663051) (lf 1098959680724262932) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 891806189405732906) (lf 15772246187) (lf 15772246187)) (lf 3162467))) (node (node (node (lf 13356032135) (lf 100066497658934) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333678120) (lf 864786791067549742) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7852433491) (lf 1098987173548294214) (lf 7852433491) (lf 7852433491)) (node (lf 8389615675) (lf 9002902918560800620594) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 102264245534736) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 105561170116672) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029609626) (lf 9002839845076273135624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969249) (lf 7674737355146901635140) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361557) (lf 1080963973643681816) (lf 10537361557) (lf 10537361557)) (node (lf 1564859) (lf 860280996443275272) (lf 1564859) (lf 1564859)) (node (lf 860261) (lf 8117450179329202356244) (lf 860261) (lf 860261)) (lf 3375425)) (node (node (lf 6715398561535624495238) (lf 8855301932278463594524) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59929625469003) (lf 107758515421232) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194287) (lf 936846584397054000) (lf 16175194287) (lf 16175194287)) (lf 3482023))) (node (node (node (lf 92368641532036) (lf 14362632278) (lf 92368641532036) (lf 92368641532036)) (node (lf 8929061901273685835922) (lf 927837188803641390) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206611) (lf 1044949469739343952) (lf 134705007206611) (lf 134705007206611)) (node (lf 68726792364093) (lf 8560136028093227171896) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 46731190542357) (lf 1080943082922934288) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 138552693194836) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726983244) (lf 9002758786880050085908) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3326217) (lf 909835983628353606) (lf 3326217) (lf 3326217))) (node (node (lf 221207) (lf 14227767320) (lf 221207) (lf 221207)) (node (lf 565315) (lf 990896930509520904) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 8560280123490093989908) (lf 16040927463) (lf 16040927463)) (lf 3293511)) (node (node (lf 7046832169) (lf 954848889352650780) (lf 7046832169) (lf 7046832169)) (node (lf 131405532717199) (lf 860290894866645042) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074449) (lf 882808885621522480) (lf 132507192074449) (lf 132507192074449)) (lf 3375485))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 89464347826477860678582280) (lf 9298140883638609985564) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8781650092566125265038) (lf 936846585403932722) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663541456) (lf 1044938474622779440) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1400971) (lf 1597560) (lf 1400971) (lf 1400971)) (node (lf 4094058517) (lf 1135002771931267118) (lf 4094058517) (lf 4094058517)) (node (lf 134705007206597) (lf 1044950569250971730) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067245789) (lf 7748515317645549535288) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 117108525670533) (lf 963849493148254224) (lf 117108525670533) (lf 117108525670533)) (node (lf 94902964506261946789871642) (lf 14630518874) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053766813) (lf 9002776801278559600660) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195157) (lf 8117504252211544850506) (lf 3195157) (lf 3195157))) (node (node (lf 86441664369572614215221262) (lf 16912449560) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 74774039224328) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1098959680724369428) (lf 16040911015) (lf 16040911015)) (lf 3342667))) (node (node (node (lf 1089541) (lf 89619862126608) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 864783495485456424) (lf 15772016811) (lf 15772016811)) (node (lf 132505178595473) (lf 1098983324787834936) (lf 132505178595473) (lf 132505178595473)) (node (lf 16309182643) (lf 1044946171204288560) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 138549404860512) (lf 3154255887) (lf 3154255887)) (node (lf 30239992635415) (lf 100063611977782) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 666607514862911496) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007735) (lf 9002956965054864048184) (lf 1007735) (lf 1007735))) (node (node (lf 1677893641) (lf 85769960259608) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 1135026961187029068) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 7305712375291212873748) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227941) (lf 1099005860212736104) (lf 3227941) (lf 3227941))) (node (node (lf 4362346525) (lf 8053850136) (lf 4362346525) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 909808494965243924) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108541542568) (lf 7674728331454972461094) (lf 128108541542568) (lf 128108541542568)) (lf 3277145))) (node (node (node (lf 4764803079) (lf 783718705078321192) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 7896161319033439420456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361361107) (lf 107759388057668) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880279) (lf 7674674294856513683506) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389081661512728584) (lf 8855193839290336739344) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651826838) (lf 12885688384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1044909887320358920) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 909830486070214716) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 927837185984806936) (lf 12550627467) (lf 12550627467)) (node (lf 12953559197) (lf 1135024762164019286) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 7305757411287486660628) (lf 1892515) (lf 1892515)) (lf 3359031)) (node (node (lf 1368103) (lf 9297942725255005323292) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 91266713640998) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429734148749317144652) (lf 7674647268860702900266) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3211625))) (node (node (node (lf 9740061023700435124228) (lf 102265520914490) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7717969971) (lf 11677564974) (lf 7717969971) (lf 7717969971)) (node (lf 6241820741) (lf 990902975072010314) (lf 6241820741) (lf 6241820741)) (node (lf 16980598971) (lf 9002947954557074407474) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 864770301345923088) (lf 10403094675) (lf 10403094675)) (node (lf 8120639529) (lf 14227767372) (lf 8120639529) (lf 8120639529)) (node (lf 53332555816989) (lf 8117504215927661133832) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248952513) (lf 8560226106682844512324) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805813397) (lf 12885426200) (lf 10805813397) (lf 10805813397)) (node (lf 96718788228421268288241712) (lf 860288693024784392) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 958565) (lf 9002902902068126203924) (lf 958565) (lf 958565)) (lf 3547567)) (node (node (lf 1384489) (lf 116558702215196) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 114355585286192) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 1098976173398310960) (lf 16040714415) (lf 16040714415)) (lf 3195253)))) (node (node (node (node (lf 1106053) (lf 89619861536784) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 1134992876326813724) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434573) (lf 1044932977064927282) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852679251) (lf 936856480001851440) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 131952334995532) (lf 11476885643) (lf 11476885643)) (node (lf 7852154901) (lf 105565330604086) (lf 7852154901) (lf 7852154901)) (node (lf 1098999269653364932) (lf 1044956072647655516) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304224719037) (lf 9002893914660080746552) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 116558232961156) (lf 1080943083460100112) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 983136) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553297944732) (lf 882786895388868628) (lf 138553297944732) (lf 138553297944732)) (node (lf 3424537) (lf 1044946171472969802) (lf 3424537) (lf 3424537))) (node (node (lf 1564833) (lf 6443073560) (lf 1564833) (lf 1564833)) (node (lf 11953940565911115702338) (lf 860280997248581652) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1908841) (lf 909818389160394790) (lf 1908841) (lf 1908841)) (lf 3178833))) (node (node (node (lf 172037) (lf 1134996725959720976) (lf 172037) (lf 172037)) (node (lf 8633913991695749628042) (lf 116559507521576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131955422773392) (lf 990895278490615868) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389566549) (lf 1044949469739221040) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731956871) (lf 963849490866044944) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 864793388137316410) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272597) (lf 7674512142180183867400) (lf 6510272597) (lf 6510272597)) (node (lf 974943) (lf 1044936275868319800) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 864783491727163416) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 138546787582028) (lf 8389107771) (lf 8389107771)) (node (lf 876647) (lf 9002812830075578630164) (lf 876647) (lf 876647)) (lf 3211559)) (node (node (lf 6509830169) (lf 6420223628153316507676) (lf 6509830169) (lf 6509830169)) (node (lf 127008023109831) (lf 990896931314827284) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 7748569350945473429542) (lf 7315742795) (lf 7315742795)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 1080956280485314600) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622097) (lf 1134999473396383784) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605092909203) (lf 936857580520210502) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 7674692309255023198258) (lf 16577650871) (lf 16577650871))) (node (node (lf 14026940559) (lf 783705505100316688) (lf 14026940559) (lf 14026940559)) (node (lf 3825655849) (lf 927847081589702720) (lf 3825655849) (lf 3825655849)) (node (lf 121510733439131) (lf 7674647250169005228040) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067577) (lf 936852083834486844) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 1080959575597105176) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730652) (lf 1135039055815180400) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 8117414150532183326740) (lf 1990851) (lf 1990851)) (lf 3506487)) (node (node (lf 10847144912192706764806) (lf 102265050841116) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1053955576127045770) (lf 909832139498405930) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 8560172049193664806954) (lf 1957999) (lf 1957999)) (lf 3342697))) (node (node (node (lf 92918464454791) (lf 963875884313002048) (lf 92918464454791) (lf 92918464454791)) (node (lf 133603213631667) (lf 11677728814) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704818709) (lf 111057922941002) (lf 5704818709) (lf 5704818709)) (node (lf 16846250171) (lf 9003001997752602951730) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 116557896908816) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719529) (lf 983116) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555767837) (lf 1044909887589253128) (lf 53332555767837) (lf 53332555767837)) (node (lf 3285391) (lf 9002956971651933814852) (lf 3285391) (lf 3285391))) (node (node (lf 12684861589) (lf 963875879145439256) (lf 12684861589) (lf 12684861589)) (node (lf 106115557171361) (lf 891817738707189768) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547845) (lf 9002920916466635718676) (lf 16443547845) (lf 16443547845)) (lf 3260741)) (node (node (lf 7046766631) (lf 131951865233436) (lf 7046766631) (lf 7046766631)) (node (lf 114912858300615) (lf 127556167467056) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 909828284765110320) (lf 62129722695761) (lf 62129722695761)) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 864780748316999696) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468488) (lf 783718702192640040) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843434513) (lf 882806688410271800) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 1098986069003108400) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187979) (lf 1080977171206242382) (lf 1187979) (lf 1187979)) (node (lf 7852204053) (lf 864791192066850870) (lf 7852204053) (lf 7852204053)) (node (lf 9003002017000365523092) (lf 1098999263142862940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153060609606975676) (lf 8117477220718175928376) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3691175955) (lf 783712100156669976) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109995) (lf 16912449656) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 945837291111579668) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 990906274479308880) (lf 3490077) (lf 3490077))) (node (node (lf 1826971) (lf 113256140750872) (lf 1826971) (lf 1826971)) (node (lf 97926681115943859833552900) (lf 801722103908155412) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040680) (lf 9002812839971183280166) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 105564055535640) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349415) (lf 11275272232) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020456222141603906) (lf 891820491177246788) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135041812513980628) (lf 120953527566384) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13892706443) (lf 85771570872336) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 12483231802) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510272537) (lf 6789149491433807593480) (lf 6510272537) (lf 6510272537)) (node (lf 2105591) (lf 7674728343549600366652) (lf 2105591) (lf 2105591))) (node (node (lf 3959644171) (lf 92365419511832) (lf 3959644171) (lf 3959644171)) (node (lf 68723839311901) (lf 1080977168320561230) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 7453313349478921994260) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 10805813393) (lf 7822176177757792567324) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 105013293449236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 9002947947960004640806) (lf 16040943787) (lf 16040943787)) (lf 3490145))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446953) (lf 102266258800686) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 1044943972181205062) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 8560172053591711318066) (lf 8121032761) (lf 8121032761))) (node (node (lf 936836693155233928) (lf 9297942718657935556624) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558553) (lf 963875879816708160) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675210) (lf 7674674271766769500168) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 9003002003250161090620) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164998020239958042) (lf 12214255640) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516151) (lf 860268901815189512) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 7453367392674450538516) (lf 7315726437) (lf 7315726437)) (lf 3440955)) (node (node (lf 100616656707719) (lf 864776895462899740) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162635) (lf 1098983323848310826) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194347) (lf 846774590507466800) (lf 16175194347) (lf 16175194347)) (lf 3285391))) (node (node (node (lf 756683911430455428) (lf 105564055994432) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1089973376620322978) (lf 927837185985052718) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045589) (lf 990906280049344592) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366109) (lf 7305757431078695960632) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7748434236364146507923) (lf 131951059927056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630952) (lf 14227865684) (lf 12416630952) (lf 12416630952)) (node (lf 51132995575837) (lf 6789149498030877360148) (lf 51132995575837) (lf 51132995575837)) (node (lf 3178761) (lf 9003056050843736145988) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939732) (lf 1135012667535654936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545760) (lf 936823495659749384) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274567) (lf 8117513229723985657876) (lf 7047274567) (lf 7047274567)) (lf 3211591)) (node (node (lf 57727112241161) (lf 981870486714155036) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858267791) (lf 134153237332016) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991999184976) (lf 1044936275599491120) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3473785)))) (node (node (node (node (lf 1204363) (lf 927831143100301328) (lf 1204363) (lf 1204363)) (node (lf 1342130966160039946) (lf 102265856147496) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 62128917192721) (lf 1044940129259290680) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 1098987168514752560) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286289) (lf 117660831383638) (lf 1286289) (lf 1286289)) (node (lf 958485) (lf 12214796342) (lf 958485) (lf 958485)) (node (lf 7986667591) (lf 1099005860212703327) (lf 7986667591) (lf 7986667591)) (node (lf 1153060609204125884) (lf 8560226100085774745656) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12282159239) (lf 85767007469592) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 1135023662652096588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 1098959680723877908) (lf 1827035) (lf 1827035)) (node (lf 3473695) (lf 1098992666073202768) (lf 3473695) (lf 3473695))) (node (node (lf 8191210140627507527822) (lf 117654187327512) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1026937276495052932) (lf 882810540257738772) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789404841) (lf 8560118003799113007142) (lf 132506789404841) (lf 132506789404841)) (lf 3342675))) (node (node (node (lf 13221666949) (lf 131952334995480) (lf 13221666949) (lf 13221666949)) (node (lf 855780147877691534) (lf 981877083783921704) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020456222074355730) (lf 945863680263340100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135041812513980628) (lf 134148204101680) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7600842263877932630150) (lf 92368640737296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 1135009369001230394) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120868889) (lf 828737101985349640) (lf 8120868889) (lf 8120868889)) (node (lf 2056431) (lf 7674737350748855124028) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 837765192095219736) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472891) (lf 1080981565830070358) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 8560117993903508357140) (lf 1876131) (lf 1876131)) (lf 3211569)) (node (node (lf 1368227) (lf 9297915703657241051164) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 860288695038050342) (lf 50033081294923) (lf 50033081294923)) (node (lf 1126030764498567338) (lf 936842186350526506) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 1080963977066709046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11216124826914795094032) (lf 864786792409727022) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933397) (lf 1098987168514957382) (lf 5704933397) (lf 5704933397)) (node (lf 8255135803) (lf 8560199075189475590194) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 105562780467216) (lf 5570207763) (lf 5570207763)) (node (lf 4362543145) (lf 1135012667535917120) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956382669815962) (lf 7674692286165279014920) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 7674755369545411149892) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386186389) (lf 100063611633688) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 105012487651336) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 8560172037099036901396) (lf 7852630117) (lf 7852630117)) (lf 3408193)) (node (node (lf 8486322024707362447522) (lf 864776898415689756) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132727140421) (lf 108864469516336) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943823) (lf 945853783786012720) (lf 16040943823) (lf 16040943823)) (lf 3506545))) (node (node (node (lf 1138699) (lf 1335392) (lf 1138699) (lf 1138699)) (node (lf 466995) (lf 963865984212058158) (lf 466995) (lf 466995)) (node (lf 121510330785941) (lf 114362027966544) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658419772) (lf 846777892263657528) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5704458261) (lf 79172890886160) (lf 5704458261) (lf 5704458261)) (node (lf 33539064487979) (lf 119861129461846) (lf 33539064487979) (lf 33539064487979)) (node (lf 105180088500219139439820828) (lf 765693303735009300) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3375377) (lf 7748569368537659473990) (lf 3375377) (lf 3375377))) (node (node (lf 221199) (lf 14362001432) (lf 221199) (lf 221199)) (node (lf 581699) (lf 990866691188293640) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 990873289130475540) (lf 16577798375) (lf 16577798375)) (lf 3342663)) (node (node (lf 3825541129) (lf 8855392004271011168284) (lf 3825541129) (lf 3825541129)) (node (lf 131405532684431) (lf 882810542271004722) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419314385) (lf 891816085010481200) (lf 141303419314385) (lf 141303419314385)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p26939 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe141cc43d387120f4a1e6c38907990f2e1c483ca9347070c4d144038a46100a200c5230801101e291840685870d7c16142c786be0b1a164c35f05910c961ae8324863b0d7418e41e3837e078a0efc1bf03bd07960df81e484eb070c13a4279838609e222ac38b08a907760df81dc87730e1c1dc44ad8a4212b2255c521095512a629084a885830d7c16042c586be0b1213ec1c304f909de0e1827684f7070c13d422f838208ba1ddc38707750ede1c383b687670e1c1d943b5870e0ed21e7c389079d0f461c483d088a70e2c22944a58a421292253c521094d0dd61ad837486ef0d6c1bb437386b60dca26fc51f09bd136e28f84da89b3147c26c44dd8a3e13727a5c3891e953fa60dc8fe89ee714847b94fa983863ea27bfc35f1efd40f601e8f5e8b9b06fc2e64f5d807e3d7281dc56b0c711c3e3fa870e848707740f18587048540e60758110a06f00c41ca50358a8618e239ac7f50e691d2e3fa874aa06701540cf50318bba180a817c063197d40b60dc8378a05701540f09029817202d4012439586fa0e527a2c1471e89401e22e847108da356a16dc2db200e24c416b8a18a00f0bac80342db92ce2a3c16d8a22a04f0d84058810ca04b04c40aa47198ece1c621cfc039073d408e2c185a6933f12fc25d84b1133d40862ec85d70aa51fce3fa87f2a03f160c2d24eef9ac6117c777501d8d6e1af434a501b87160e1424a50198dc61a5a71ace171a3e118c71a5017930a018c47c5015871216f42a9432186ba0c8239dc75b0e75404e0758452a0230064039500f8b16161c365431f84460c7a531c25314c511461c580eb08a1403633383209f5b1b8c7d6500b8dca0dda804c38b08a1401e4ab82d512cd40162bb80470b3201a43e686fb8f5e1bea801c1bf0b06077a191c35d064540061ae866706453ffe367862d0d0109161b082449ffb0d6c0dc83729ff7156c2cc4ff9848217962f285e10aa53fde25c84b7161d3fd62ad83949fe729cc565824f11f13fc604082209fdf18ec30d84909fdb15841cb47718f5e1dc2385c7af0e151c363ad870c952f163454b4feb8dca1a6a3ecc7ff10021f627f4c34b1fcf1b941bc4fe58daa0da27f1c1bb06f11a7e04f80990d3e01540124fe186fa0f842b083929fbf1cdc3914fdd8102087a7edc1271a1d232e126825711953be62b385631df13f667ec8ee90aca3c7a7ecc55f0ac23baa157c357055d1be637c876a9faf00b41c94fd581120f327e9c141027a0f327e8c5211eaa009409d819e8e7b202439e4fcf83da33ca0a9c5170a4e054c7e6c7b31f97200438946618cc619842a94fc983763f1e05880d69f8b36440f68cc283c306fc0f04fc381120f3a54bc1bf152d3f0671883db1c410dee1ad837a9f7f15ac2d24fbd82fe03227ddc6650a0e1a6a202c523017a10127dcc08907a13ede283834d0d393ebe28b81b51f5e149c7dac7630f6f1ee43db4fb38376035a7d8c3490d2d3ebe0da836c8cbf00ec7b180248273197c09c830a9f5b175c3654fab8a3e0d7433886ca873b00fc1ce4fa98c4e03d413c4fa78af601241d54fa583da3e8e0e28fa180ce3e7e39286f98ff61be27cec5dd0c0d3e6e01d81089f33034c0514f9781d23e5601d8f9382de04227c8c7d50e4d3e3e10181c49f1b1bac3b44f8b83fa07127c4c5af0b8d3e1e2d885c68fa33d6c3e84f858726172c7c1c76d0fab1fb43ea4f81806a3de27bfc64f02460b123c0c7810ff21da27bec017002201d27bdc01700223de606980749eef153c29d83a09eeb1894338827a9ee7193c09184a89ee300f41ce4f6f8bb6181a089c18d0316091436182c6821b1774122407d8226004c086407b80fa003c03d4f6b87123daa2e6c58304160ae402c81e28b93173429585c88c173d8c08446058c0a1ae43054f6d8b5e0f742e54f6b8b7a024c1e74f6381ce03940cf472d8af23d9c2cc8f630e5910162f384049ed30d841214f318a46179c204469f82ba059c04c819f01ca3cc234ec69d0d6a1a7a798c1bf014600940ae81671e613d3e0e18f4e8e67148c20246f38de61cca3bec7af0ef91dd63fc87808dd71bac3ba4f6780023d962bc81cc9ec71fe43e24f5d870a3d7239bc7f90e6d3d861ee8e108f3b1f143f28f608ddf1bbc3ce47c78aee0ea2376c6ed0f8d3d862cc85310c611dde37687769ebb15bc7ae4f5f870a15b41ce4f5d891a0e7a11fc361047d1ce61c2839c8e5f1cbc3fd87389eb71fe43964f598af216627abc7b50e031f743804f55823a04840124f53823e046c012437986b60de254bc05d03c50dae1a9836a934703a413c464180de01c4012463b8c8214ec31d495593462a5c17482d312a92a5e4d18a9705a225d24d1c2e3059a0b844af44af897a12ec25789a29ea317d42f98eae9e9f03a430e82789e9b264c59584b716453d2e09e814107a100760df801d0a8a07927a4c2b305e93d1e0df854304de079279ecf411e7a0a5413f8e529e8b1aec35a822906453d061488f409e7f0a4479f4f438d761ad409f83209e7b3cf47a0c29b050a393279fc29b1bf53cf6720828d1d013b6676c85f30bde381a76cce090bea3b6279ccf391e6a3cee575841f11d53ce65768f37961a106c47b4f358832103c5794f3380aa3cc602c819e9e5f094412d88d49e5b00f41d04f2b807604426bbc45b08ce35da1c8c37d08de0e42794c1b506d1) (q (ReplayFast.packedGroup 6 0x32fc0fe8cd8a1b73d54255465f810e070432f50d9882627ba793c64305613abe86c8eaf0caa3c9a86cc6530cae3aca7fbc9811fee2c02500ca011309435e09184ac92ff435458284c112fd435625a84b71309434e2608f4c81df03cc077819e940f13c427984e3140d265622084a4925324a427884f5123d24a64ca84f3125143462048428a19f12f457d4a01897625f2275c4f109e613ac50050cd835a0cd436a82e106d12cd659a890d081a240259ac41b08222cd2865c35d027e067a840c13f06453d1e7a39080966f2cdc5a450c98bce02f420350b5823242d27eec1b51fb923b6206841b11d9431e8638b491e6a2caa863cfbd166f2cb42068b369f7b106457745ab8b562434487841911fd1d3e09f900c8b5716ac20d841f165916ae5a4841d165516a62d485370b551c6e0d287030e2e3ef2388c1a5083641947ab80c8827b04fc09e4187823219140c3874f055d1c3e38d80c88de31104254412d82620d540d281510e2a1c4438786f1018604b2505ca0b028a09d2862c045039d42de2f390b6a18708fc0cc82c894173ea4861827693f327e450584fb165527e627a84f113f1430e31284daa18300dc03a42c182360b023c5c78b0f6942fe132830aa17b03a413a50bb824612aa53ec0a9014e29f2341c6d30d0542e68148244a16f02f412250b58c8a0aba859c019021118be31781011b0142c60a2819ea15f064c39950a785de0dec35b86b9214d42b638c81568e2713d438950ab844a3da2854c6ed0a6942960e88241047e1b0c85250a783a20914852c199058d428e2208f72a1170cec84550a184463e1605e8f84a13f1bb43b5509d806e2034012509b8326035a84cc0390735425e2c483b89f6b06d47da4fc19f82383a84ac5390a9218f2843c229210d1bfe37f83eaa12733a40f78cb8a1231c5c3b1508fa0ae0e52846c6e31f39422e831822306f206240c69060a1131afc81f508784da0092842c6e71fc504f61119000827704ec09e8024a10706ec7f35081857a09e238dc7010e3541fe09d810502ed41f635b86bd0d3541ee32386caa0f30efc83bc5d507d541d631086caa0e706e4838c6e706f141be3768724a0db014c03a506b8b7608ba834c1310656055a37fc6ff0191419e053824f0191419627a86d30a4d418e11186b50d720c8c0c9903ea0c340fc82fc6bf064541762b783a08c131b9c304505b8f821d7a82cc03d0735415e3958772a0ab089c2df50539ea60b1a828c0ab07d9413e33884dea09b027404b8024a097137c26e84410a25201640284aca093093c0539044a08f00ec051504586d63fb40645043815e035a820c0b1207f088c7b448059f520c9238cc71910091a0e34185269f7b3ef40ab502b8b0607827fcc58d07713fd636184aa9fdb1c0c3b14fe581623da27eec6e106d53f5e0588f8a9f6b1b841b58faf9f6a149a7d6c1571f9a149a3f0c7650fc11f7e40680768f131edc3ef46ff8f121bfa7d2c0b104463e2e2ee8f689f0b179c7b44f298b02169a71ad0071c693bbe2b6839891971bbc3b746838d061ece3e087b2901b0134027819e8f7b061c3de480b8bb6101a404c5dd0481201e07a862704f52006007801902211a7e01d869e8fff0df47c24243837e090a3fdc3611ff1054e0d481528ff300ac7d2479d8ab21e723fac1bf20551fb68038eee8fd30d4c7d747e3805a3fd23eec6631f590c7e1b0831e8fb7096446547d786a63f923e3c37d1fd91ee61be8fd68f5f16cc7ee418f8dce181a089c18f02251e361bf87c6878b15747c5436d86a60db21c0c3810789149e28b8526874b0dfc1d243ab86fe0eaa158c35705610ab61ab82ac85570d5c155430986aa0c2211cc35904711d9e1a98f2886d30d4c1b4436786a60d9a1b2c35306c90e4e1be8392872300c41c8438f86fa0e3a1cbc37d072d10ee1c1843a874f0dfc1d343a986fe0ea21d6c37f075910de1c18436887f0e0c21f4439870610e21f5c51d07d51d963b387648eb31d9c3ac47518ece1d420c3c7b9030d1c5e3dc87168eb71ee43c647038f721c0a006c75b00191cae3ad872a8dfb1d6c37e47958f5e1e52025c7dd00951f0e3ee87da8f171f743c547458fea1d123e0c8010ffd1d5640087548f6320243d846f190121bc23c4c8090f111d4e40487528e8f20243a347bf8fae1fa23d6c7d70f591e9e3eb87a68f571fb43d547938fda1e4a3c2c7ed0f091d063f687408f471fec3d147918ff61e4239fc7fb0e7d1c863fc87208dd31fe437447998ff21e62359c80d0d651ef640586b28f63201c35946158fc6185229ac7bf0a691c863de85348e3f1f0c29a471d8f8214d20c3c721030d1c6e38f81868deb1c740c346f18e36061a025c6f500950036378800c8dd31ba400647138352145c29387b310021c4c09881550ffe197434087b110121d4c147830a9aef00fc24483a0860f0d54183430b86aa0c2a186c35506190fb628e83ec87870e041e143c187020f0221ec38308790e7e2378d76870b0e141cf500b86b6402a80ac1c1202940361ae900ca0270e2c8094ff18b663fc27e9c3891fa53f561c48fd49f730e247dc4f7583863dd209cc35502713f0e1c48fc29f4f0dfc7d34f77807a3dda1cec38507393dc61c28f70821b0d84086424186c20902123c361048d102629184089e5b0e2479644d78a3e135a1cdc38507350e861c283a08733) (ReplayFast.packedGroup 6 0x2fda5efc37d0e461c842d88ca097a3098c1ae835f217a2dac14f8b9e97973e442e34bbf8aee2e162f7859696fb17d42cb4b6f8aee165a37fc61b2011037614a829f173100765df80dd003a1bfc5be835f06c2160c0f28019001e0a4413f8b6f1f262ff25becb7d0dfd2de606f8b7896fb0a4c5be4b818e521bec134c12b04d12df613f8b6f17292de61ae835f225e09f430e8c8a96e700cc84781c496c700b41ca86f900cd1bfe1af83610b06079400b8041001e400c0f3820b041a30545b385690066071439486fb00ce0304051835f06c2400c105803303ce15a40e287290ee20e5437f817108ce306a37fc35f06c2400c1058b9905162dbc5fd401d81ba00742ae85691885007606e801d177d1bd63a586f484d3011c034426786be0d6c4aa82f5182908762a48638803b00745b78267043a2dbc8a3835f06c20a340198c030dfe3042133c28d17fd007600e8267228e0d7c1b0826916d62dbc60880330dff1bfc0ee81e7038a079c2bb87250dda165c2f88bd88dff00cc0288b6304061bfc0e24b6f86ba0d7c1b0827704ea150c00c81e484d30d741af826896d70d741af8c49224e2ffa5aec22f046509a6601912718b9099e1ae835f193a449c606401d84c6099c621801d04d22e02546c087045d09a68a38c55008e00cc64c835f06c22fbc0fd81c50e461ca437586fb0ee2019c3dc80c107ca0f6c6478c69011242a413481e5001e028c38ec175046509a62a085731f860f9c1d4401d806632641af8361003a06fc0cd8195220a01440f381e50a820714394877107263f841f283db18f6323c63480350112034c7dc8025014613340b880f684cf2f7c1338b6b220a082413f8c1484cf099c5c29105041209fc611426784ce2a3485482690b622d74882820904fe2f2a134c267151a1c74306861304d12a360198a8d16e644140f38bd084d300cc1af836116de079c0ee81df220a09a400b854116f21bac1e88769099a0e4c1f28b7c96df00cc1af836116de2de40e287290ee20e4c1ca83e508ae434c5be4b6f80662a341af836100a207942a081c50e521c943b886ed0b2e17c45f4839307ca44dc5f5471d84ce00cc1be8a8d0a6a1c7c3bb872b04d2079c0e24269a28e0d7c1b081dd03be441402080170a822dbc5b983cf07ce1e32133c03306fa2a341ed85af04ce09a438e4a8da28e0d7c1b085730aee07940288b6e84d31dc41c9426786ba0d7c1348267151930de1ed8f8897bf080c8a3826b186e2f7c62c5057a0ae0e4a5efc033228e071439487250df61dc4376839522a217c45ef515186be0d842cb859d0ae6079402084bf00d1434e266808908a60f4400c854103c91bfe01687290ee21ee47f083db0dfd09ae2bb8047005609aa37fc577008e1c8c39487250dd61bec376878d00d2019c2cb81ab015217c42f686fea1530d741b08c858b7a024c1174bd1838a1c945f186ed0c2317c42cb426b838a1c8c39487250dd61bec37683ab00d212e42cc40dd977e3dc42aa856d0ade0d841af853703be0794028835d0a72005c29d801904fa0104007839b06ba0d8411781e7228e03745c48b8516de2e045ae8b630b620dfc2bb86530c2242a42cc40dda28e1b140cd84ab03ce434c06e826b0aee194c6508bf7005617c41e288e1a0de165a135cc9d043b0a3460640dd86ba0d84117835f160a29cc55b8a9f093a09ac6428bd1181a00ac241821d1766049c06e426b86fe0d741b0822f0aee16643e288e1182632845eb826b200b16c439048e186be0d6c015900502560a3447050d398060a3462e4f4d8ca62bba4c6cf4d1642434c4c6490d9e9a24344c64a5d84b6094c52e514f93262b4e5698aa091c30bd45fd48cf91c2233c12888fc9e9b126c7a684b50972263a7cfc541079d2b4e16b82dd15a524362608b20920f0d741af9126920b1bbc3bd4835897213044824833920e22d425b890c8def3e7c0e240dd81ba0d741af80690dee1ba44198265106945360938068a297049c3298984a2931bac3c64c05974a0a2c60248ed91da2bcc20888f4a28f0d7c1b091458b1a01740f25143a286195c32a8c9ca287307c3298c26873b15b41ce514180ea44fe00b80a2a27b15b46bb513b87de3daa89cc577074944de2668fb8a26b014c1dc51318ade44c2899c61b0c6d44c62438398a25f0d741af912d81ea189c13e512b8ada442a2e2c7d50b8944a62ab85f10b8d449e30e8276a24b122c0b8807ca247115c77751218c36447e2b5863ca23b05c4795511b86b644661af82f4a22f15dc02383aa9ff715dc7fd51158c26038c21d511386be0d6c4aa5111806e443e242910d81d6043a5dfc35f06b60bd44aa8bbea21700e439c43858ada0e12884c61b2025441e1af835b05e144161af8361220701440ee480b884e202a880c3350fad1ec61aa865d0f6143fe19783351559411636f81b104b6411287ec033071e415e82b81c4a1f707040df8240a0eb189483a50f98c86099416982aca1ef34e414f8ea2a157009481490aaa1eb15bc7b850f38c6618d42f241d59ed2091411381d50aa543c60c884dea0ef02ac83b50ef8d6e1b0c30150ed829619c426d50eb815a02bc0124fed9fda0db2874c1310cba0c2a800c3432001439e32682c8a1cb1b4c2728526a1c70d1c1bc415789ea055a870c74b0ead437e2b483948f671ecc34250dda1ba080c0fd8df6a1bb))) (q (q (ReplayFast.packedGroup 6 0x1960158064a15743ec85541d58bca07523ffc5610ffd45062af9140970b155c5c246118aae18427a3c0591e8d055e0d48156a09306c4824462f89f218ba389c32f0e253ae6236918a933f03c475c44af933e12ba867c55b206d41e626090ce815702ac83c50678362419a8cbc569232d45be373837aa1d3047c8b74f8f80563e3a5c8c1f71721419619890e8827b0d0c09e47e3835241921bec37d0fc51d9e3708766a2131214884480b8166202a8cbc033072546566e982371b65464e2ad87b8a32307e486e4a3b94761054520518f8b62087a8c6c46f0729462e2b28394a31313341e850bb8c9e42ea8c3c57d0afe1b2a871c1b921c545fe282917ea30b190c1574c238682088c6115183810e020c7b451818a4e1e2c1f6517f888245ea8bec01f002603540b680a2a2f7050426d51798d861afc3149020a2ef151429e85a2a2eb083c03d51738b0a0eda8b8c057033d45be0eb82c6a2db45b4145829f1ccd45b66ba828d1a51349e693828d0516359a693cd27053e39728b5d16b1ce20a7c695516b851a0a2c6c24ec3803a07bc0f58c1e80cb07b437b806496bf00740f681e916bd3ae60cb8195168341d413d45238a4602cc0cf49d993b20f941ed8ec293b33ae41ee8eb4896712cc08080fb12d912ce48d80ff13b112be25789a7095e12cc5a0516984ca0a828b3c5bd0126141c1e851658692420a8b1c5df0aa5458635f87328fd31b843f444d38122134c1e850b18d721afc34a451f8a3e42c2834c1a720d1457e16c82d7134d457624e9114a2b7186c22a515980a201d28abc61d171145560008394890f15bc24383a0a003088c8004ff18efa1ca27efcfdf1fe1454e2b78398a2a300d40438f988f5f08dc3d7514782de3caa802c2b304ed2df62ae81fd16f917062ab90048b2717042c951418cee18c2897c01f0221441600f81088ff301143fc510181d204221f4c3e920b543662bc804503ee07327c7c55d1f1d435e2ae81c48c7f1a4c31f44cb8ab6080c2cc44c9899613243de50d380a201e2862c61d213f03a413d508f85663d3a5cfc61d173d41be2b7910aa0b701242bd83a89ff3187413d4f93881a104c4c84999931210644cc4ca985920bd264cc9a90c5a269a645c61d0c711e263c4852698f7131462ec7a30ed531661a6869a8f131e242fd4c55836a1b8432d84e5066a440482d8680989308dc0e64c438f7e1f2a613c0530769308e338814b0645306e0df8212982b01747fc49e5a1b22792606d09f0b2d18461028610906b20d44194c0980920732602c5831731300e3aa830a97ff0a3414f8ca897fb16041db4bfb861e0acc13a4bef8ca6130a5f5c98b09822c6a5f4c6310b86164a5e8c5bd07a12efe2ab8bbf176f41bc0e24baf83f6346a5d5c50b0a26050426f4ba58e4607125cfc30f04f52e762bb804707512e6615981e2972b199c34b4b918af243125c7c5770b312e26159827896f3193c86b4b6b8a7214dc1f783b716af005c1e742298452051c18e4b518ad200cc0e24a4983d20712523c4cd202524d601990de920f030c4838a47050a24d2523cb9505322ff2483cb51120e030c5ab8457148e29225abcb6b171d29265c4856900662de41cb87730e5629245ab8b9496f329245d783e5176d241e4838b5181862ffc1458b9e920f241c0618b5108ce2d442378baf148e11b45dd4b5196f22d445c7cb95053e304a5bccb5116d70a341458bba96a315a40198b6b16a22e545238baf07b20e5c3b9872b16ad2d465a88b7896d730145b58b89976e2de61458c1096d715a40198b51172a2d5c39187290f321dc41cb83e5175e05d43498511098e13345d5843d81c610f25abc56900660d7c1ad81c504fe079c1798b9896a3291c524c28b0ad200cc1af835b18120f941cb87730e56071414981e705e62fea523c35d06b605d4349834e887b184c21e49078186241c5fe893585162e72483c0c305320a145ca43c587de022426683cc830f14e42a4863681bb3d6c0e640c384c6030c2b4856716d5030e1e28c0317a224d406180dd053e241c64e40dda25e03742318479120e322a06ec0dd053e061a385c03522810d46009801f0145061e1ae835f0526291a070cbef003903761af835b053e0bcc5248907006600740f3820f1712011409381c506fa0d741af87230e521ba4385807f0206053c13a80130145030e1ae835f176609dc8978bab01ba241c5dd860f08c2098c5c8854917d22e3c29d854317322d44019801d06a207a411b81c50e461c9c39b8f5b0f321d043d78ba51f72168c2d384c70bd6083c21e843717d6097c5ab800901c206c40618187039503761ae835f224e0b2c06e8bba926b444c49a4a4981b22de249acbd118060f146068c1b126a0a7c48380c1225e00746458b8908c6305249acc1b06ba0d7c49a829f148f449c6134935a25e241c49a829f193924d60cd86c5041e12a424a846f148e292425b8934983744bc5d98bab1732241c5dd846118362d5c1078495145d306e8978bab120e2eec23080c1003a30560228b62981b00740f481e706be0d6c1788bda98070d741af90bc97df07a40f58bda97d708dc12e4be986ba0d845464bdf803a071c10843c586ba0d7c85e8bd1225e2f7c5d5845b00660e543b9872b078a2e425efcbd1006600742bc835d06be0d8414f827504ee007c30685490c3a08bc5eb8bdf078a) (ReplayFast.packedGroup 6 0x48fc8bb853f12fe129422684ab02424132281c97f0716129422684ab2176048417a8c1b2099112e94a83f50166459486686c90d7e1b1c35c86c30a06027404b80d5089648fc2b5853b0a7e1a5c86d91b523621252225c6bf0d721b0c225869708fa12944bf444b8d2646d480d821504324a440df82f51e92075c22552998b0a0eca94bc0af023e017a4bac97513554a5686684289c9b006c00b800f03ae3d4c02f4287850e3932720ce811a620a3c720497592ea09444a8529392ce09444a15291842a15c40df9162a51f01748b9528b8d7e1ae43198696a50b26944b882511299433636185db0bb2027404b928b219a3ecc9279284a19b17642ed86c30bfa08548669288a517176c2eb85d92516181492785a112fe4a363619239095648dc8b9805d19520842945c5d90bb617f410a90cd0d86027404b9289837e4a1e4bf90db8716436a138c1c30aa609c482649d386520ccc19a89d2a49f062c9275285a4d63fda941c9710346276a7fbc4ab12ff25fc7fb528192ce2b2c93fc4c1158d49f65008ff6a4c318749304ad99502094456c527ba4de2b1a56bcad714fd49be9378b0ca1231b6c36f8b1294cf2bb41288a6694d712d4535415b86664954848815aa4f329cc1288b12a4ef09445394ad595aa282293ac6c90d7e1b1c35c9187247e14e42f44ad584a2270a317c4fb09d22c92314c6352161153e0d3833324aa42440a8444b8d7e1b0c2a78629089600922a5cad515be18bc4ed45458a8a152a934c6c90d7e1b1c35c9268a4e716d41e7527196922b741288a84a4df09445374ad7967e094456b48c38d921b1c460c0850106067a3f1c7e311861034460526d81e20c4413a526b80ae0eda85ac265216949a680781e4a4cf0404491509b8312426a932c5b51f85498e24884990c3618e2930d2370929497e17a820916f2048c91b82c8a477064c19250d58982435240dc6bf0d720cfc34b90710c3a062480648198bb2176c36184bf0972206c40c88ef247623c292ec4c10bb2176c36184bf1fee48e44408af710fe496e2219020a1c3438418341558cb613a40998154a45b12fc58d50d5897e2b52582d19f140243549168b04934312d44d052599f86137a861c1c1037e070c86152578d8643a47bf812322e648dc2564cb983f632e28ddc585237549560d3833306d1494e0df8210a4a304548b4826505561d0a91dd23b204105560aa87198e323ffa927c19901ad4936196812ca497110c254524983ca08428d2c6d70c5a170c8d286588a97152c2f452478c661a52161c1bf03860b0a922c8071ee5490e3d8865d06621ff434052418afa169291fc57d0b453e860158fa11f1d48f617791b2a2c7178c8b1523b888648e625484a502420eda1c5c38b070e129291bc1c30716189c2a950a785de429c089c1d1022548d601a8078a46713cc2935231838206fc8d3522f8d2618ea916c443094948ae05f819ea453176c21547f1836a0ccc3f849b781fe26da913ca0115ee12fc587522589822c5a911c3bf1d8148864bc840d12f5290e2608a42a43f1d2c157521d83fa07a465d50cda376467c10a4faf8dc206b42788faf2199486e59a88fe947703ec51d42ab8e8e1d4c155823706113f3609182c894770ce47e647e3883628ea3d9c6d90c5a13d43f183390f6527fe07d80ff13fd48660308214a42f014c2015215898223d2909c7311811484625f8af8a41f41e4586520d85ea084a905c3a3217548160fe9204a41304548c2520789ba135c0a29008a40b07ec67447f189e61fc2901c6e10fe33ebc3b347c18f821fc2900c21503a20bd410c51ff824207928fed1e516dd46d601d91b4a3f70c540cf51f989822b2a8fbc0f1033d47d610a81d105e947ce2bd83aca3e30f6c3e351ef81be10ea8f6c02b1f1e011c7d051e58f8a3d6c60451c182460b1a06ec0dd0e45415e01990568b8b17143934f579eae031a604c57b181112c62588fa699eb33d41468cfc99b703c48e0473f8e7e1c940e24bff97fe32cc1458cd08fe73a840698cda82b305640bc815a8d0b18b436887150e2e1fcc4018fff0d0a1a9c8f251eb805e07128f4c2630541479e07a84909f9b13d43f18fcd02b547962f88658a3c71b4c38951e1876e02e411f51dfa38601742f39172a3bb00041c951db969226ac5a2c4b7168947664bc8ac105da2bba8ebc1430c8122a68eb82e905a622a28ebc8db05a222d2554caa905d20b4c4ae4aa995520b444d551d59ea23a842f88e9ea3a701640f151d1a3a233640fa8cb6a3a308140f98d9ea39f201c16451cd807201d28e5c04f0959472649880fb1365471e25b8b02a38b052c19251c380ba07828dbc0b5236d4706188827aa0f313045894a01a0f22802459c4c1116546fe5898b0d0982260a8dec5f11dd1360e4a084c114bd35ce6b985f50be6360a6b9cd730be235c23bec011002e01e2397c3db0f71073639781cc8e631cc43be8fa6a3770fd402e83b6a3731da437583aa96c703145b1417382e601f28dbc087047d46d636486c702de182a8d2d1a50fed46ce0dd837aa36303bc22a51ad805a46b28d7c05317f946b603391ab8df21ee28d4c45716c5469e058823ea34b1f0c2fb51a3847a17a28d0c1b701ad0fc61f88fc2a33f014c1db519d9f5212a2606cc0d07251ffe2d787fea337094c2cb51998a7614dc1598b99003209f234fc1bf0d3d)) (q (ReplayFast.packedGroup 6 0x243c36e88b90d0a03ec35c86c3097a240c389834906f2062c2d588ff09e6242c0a986f102662422389c8b9035e244c2d58a3a8d0b03ec22586bf12ea214c47385d70bb61b842a7812f026612f448489031066110492c44039eae149a0abc8190d72100c871857d08963cbc0ab84031155055e8da86b9080620641bd818b03420dd41a4833b064e438c22586c302ae238c53d82e90d0a2a0c55e8a09169604c407d862d0cba05449288715154a1d148f482c48d0b0ba412989c314b22a1c07d813102a21a1427d8a7882af46d435c840310320dd41a4833b064e438c8f984c10db21c4c4928965135a04c427a865d0e32055a389c253083e245c49f871312a547ce4b191b588963fd647c88f51fd713044564fb186a23e6a570c2e912cd296e07a845291572b844bf485390a6239c17488aa90a70b8417188b49033112c52d85a110a623e440c88ac95c723b44754a6595c6094c5324f2f960a1c2c9244d83809247ca5a4c03500e92b862be85a10bae176c92b48538bb616842be86c315c2489c4bf925d071648e4429925a95b71b4c8c04ad186923faa429c877049e214a02fc3b100bd29ee54282531691258e589825314e5244635f86b91f61100e107857d0d721b0c20180a10132438c48885a10bae176c4b18ae124ba25fc442838b1fe9258e35c90e307660edc090928c92231ae420190e312c62442531ca7b049e2b42488c6b90806438c53148d791ae09444884a89849e259a52dca6312c7296c4b14a638896237c53188f6921720d441988e3096a22ba468c90b11a1100e2be86c308062b6c2d085db12fe48e41c58a8913012b6e2018a5f8896110a485cadb04b6297a468c8d112152b862be844b1166168445685db0d8625fc1c59239151225c4127894c9513280441c925a916725d44598a8912c52b6e56d824f15052a2612d82531b0522ce54488b312152a2646f8a6384a223324bac97514c62b841278a8894c73cbc531497592ea243a4d5c9ab12a2094c45a46f78dee01a252fc25314bd238e4a689a504a622c2221c8ad1306094c4a144038afa1b0c4bf838b080616842ed923924ba489c221888520412346468825111c525d679788e6880725fc225927520364a24907897505de489c4ca834906de177c361843308060ffc8da913f892a1264220850e932b1ae41198379010e44fa201c4ab132a06647dc8402a27f1b0c0c4818b06de12a41198fa921a9296e12d825314b52a0653f8a85096e2a0253fc4c1097229fa64cc0eb091d008600a802101452cfe537824f11e92c16007913e92c729c41278ac88a8b1afc35c92468897027c225854512c61ae491e806f0bb645cc2eb85d901a626a44bf86c324be495a4d4c5a10c09258e95589629233246c16c891892c7151458289850bb61ae42e792af1fc6459419d89630db2488448e89870e2625824b1c92312b6265c4c78c991352258c321851d0d9e2cfa957c545160a26142ed8981123a259c4bc86d924421fc2582c44b0a8a1ae458291b3255b083c906c0d30c092c162258545160a4ab4037926924194ab62d0925c960b112c2a285db0bb21b0c06986050b42221c4428b0f160a40827facf551fe94aae35c92a9859646cc4aa52a7865a2ab28fbc6c90d8e03b48fb529f9afa0a2c73551d7828e475a949ce7f0be239f293bc6df06d125d693b8974a4e30b1410482c892eb25d4938920ea4ef49ec2609292a4e325d4938927723f11516951844b012e034c2a2929f019a034432086c90d8e03bc0c886c3254b12a44bf529fa53e4a8e44288392543130443f529f8d92112c06686c701a2067c03880d30a8a025c7aa897ea50b1b0c16292690425490e0e180f10c81476e091897e968f1b6c1b44545870e15125a2c2851ccd2b66727828d1da1299e5338ac09343476c56c89a113492cfe27d924295b3130425c8b3e940b12dc5028a3b168d2b5e56c8b4515ae26849424b4595b249c45a2897495b32b6456b9285096a25bc128894a95af130425c8ad695b349c44ba84b715b14a7676785f11d994a561288a86a4df49bc26f46838b861a0a677ccef0bea17c46754cef99d217cc67752918c3a09e22a2c3890a8a4a3e05984029a5b0a34696526f89ba112428950d58d7e08c419090d4a47f15dc30851b1808e43360158fa28a970164934444ba19a1b0c22591b1013a493c4bf838b095612a42a5929f042a06fc947805d252241322a5c6c3249e25fc25484ab0716027c91f927525124a7429f80b3252a11140758fb3140249bc2a55291889e111431d9290a53f0e1c39c839b0a7e085402e8c15209a1114254529da47e49d429f83b120994a6e0da81a9035e246a8d8d0cd0d8646c491f92750a7e0fd48bbc09d012e4a1a86ac5b7045d32a6587862d1621112e35c90cd0896493c8b286c90d7e1b1c36190d5230e48fc8bb9275251242c434b83431fee14fc29d92950772305400c821104f632a294ac09f09520ec4826844525294356225924f0d863fdc866844b042a459410c82f503ae06fc92786c3070e305482684a915ab11145009271250a49bc86a49db95aa276a94ac44d0a19112e86686b90d7e112c34a91b1251315ac91f51b1a52a0fd4361809d012e4a2410a501b8ada48fa225d295013e112c1fa86c3013a025c7b8853f250d140e85d897e88974a541fa9165219a1b0c225850d0a06) (ReplayFast.packedGroup 6 0x160c2d14cc78a8649aa52cca591c2238e423c8d189977105c8224a7b94f637da65ac3b900ae1cca359c05300ed05ee01f839a82f305ec0bc86b290631d843ae874b0ea620c41574c598a121a72601c6bf0d6a180a59dd2451efd2cb609190bb1ee61d3c8e74b2b9bd637d41f28df896333b647004adb8d7e1ad43034acf8b3e168433049b18072434a3c4c5af225106a636e81a90f1126be4d789bb04a226c2514ca1f13660cac5114a1d936228a41988a1c957f00a48c64abd81da3d1a3f0c5b70fc125de0b889769563191c9254aab85ba4822553c5d520a12a960168eb89517193c8e0474f8b1a470a1f8c5b507e10d161a2874e899314642644a8780a6472a541c1eb1b2529f62c391de94f707bc6c5444b88962cb253ccf83071d29de1eb8e828897112c59449898caa195c71e4735931211b42378d1e840f081c39a8760879716d41e54a65946a28cc20c8a2a94bf005400d80788fdb1fb4803846f08b635ea147ce391bc20a3c68c4a5b8322136a3d5c7ab0ed9296652c8d1f08e6343a52cc47708ea385a518cdf7197e362c0fb8958940b1e443e985c892db161c0ef492f940a25b2495c939125e094449545f98bf2242a3f0c587234517a665f8df703ee362a2c2c58507ea17a22fcc7e10bf128b60e08232940b07ec90e4a019a66350c2308d3a939707fc65a49c38ace38fa4cac9c3132a08040f58cba932b265466c49c383fe080c0f68d9e935b15742b185691de926ae71f84791a3926560f78cb69323159c2b48e1688cb119423c84631d4d119674784651d0d262670b84711a1d25de01d847f207125b64bb896d198d25de10181ed1b2525be1008cc692db080c0f78cb4928309344a04065808a01924b5ca2b146a103c516491192222baa4b2c87b10fe10644414963946e28cc25a8a3092b7177c7dc928e92a7254c84948e991d22bba4acca37146613044984953840607b46d9454b8386152a4a5c62714b5252602380451b55251e5899211130525162f78aec924f0f5c1f08e0c91c7238c493493f95922b0448cc419158d0b6658982d9153922e648c88b8924324845954927a5364a0a490d22d131d24661768918922f3ef458949138d86161491c929892233cd4586490f93da41a4559489fa2be227c176895a921b2804913898092171b7c1b649098ad2415a481c2d905da2562480c643055917e636f85f891ff049c698430d8d4e0c32474c4c112f1239e260891c91c74a6c0d681a71245235e07a8494827f088c09f83410645230e1118343046522e64e582d7124d22ae378850e913f457c55347b5828a49ba223c4470a251d661a68fba85571d743a9883105551ace3da918486ab0d5432182d304ca1acc3a8875910674614418c17d061506f60de825b14c920b60d984f31f59206e4038b788fe301240e74685866a1a12355c0fb022a0b741328131249a482435587b598061d22386c96311f1112e260899082b71c343e74157806a028a0aac33902a9054e07d815a8157112c0ab815301551e2e10c82b904291c5604382328e030a646ba40ab8156112c2d5c8f511c6483c1298a6e837b29941278a8a818f3a7c3298ea2815702ac3c585db0e2a031c20d841509822622063c157089616ac0de82ef0d721e2c2eb81570d7e031c1a4869b0c0a0de4119917d0312021c54690d5103609e2063c1bd05de1c540d986b921c61e2c2ed85d901561b640ab844b09822c1449481e50a4e08543da80610e02031a2d5c82d043106f60ab878b0bb61c5441987f1015606f405080990b561ed438080c700c208622d5c1b30bb61b6435f86b90982149c25a84e118b220c20dec0ab096a130422581bd02ae1e2c2ed871510661fc40d986d9043216ac03080350146031c461870102461ed44869233124120ce20d841514ee093c56747f18e2a1e2c2ed80ab0d7e1ae43f880a10132130425a84bb10620d3434d85091292093c4b648318366173c3618831049e029c41b897712d225ac4b784f1106520c60d985cf0d8620c44a98945128e252c27880a91067436c1d18ada8fe302ac25a84c105961c540d9878b0bb61b642e782f50fe2246c4b4894112d625bc27980a7241646023f8c24f122e1fc44a240c78366031c26080a9014e251a416c21300a22d2240cc13f06820c823d9c8d711d11e2e52f84c101551c562258feb01551b1e2e187b28d0b0cbc55845ab8432084c02892688a9747dc01240ab82ae112c0558153135502ae0ab844b0d7202ac871815312e9100e36486c70a9640cc0f240ab815606bc0ab86b90d0a1c542ed878b0b56100c165837506f60cec0c582190426014440c92688b57112c01086b906920dd41778911096e12f44ca889f16764a2c2d5440382ae02ac38a85db0f161a140d786b90d86100c17790e906ea0dec19d818b10334a144038f7314091e2e20d84151631100e2ed8a7d035e055c2258b0524d21e2c50786d313f24864201478b835e145c35f86b90d8603ec51d8aab022a493455f8a0506760de40c4818b233a0c8238ac96301551c4e37087f08d0b112c4ba815702a748a430240ab835e112c35f86b911aa054c87188ff12ea239c2ed86e11202486c7d78913069a3eec34d890909c202ac3c5852682a7112c45c868502a6176c45c882b105a06bc35f86b9243628ec25e891312060d2494586970b5718d481041538896)))) (q (q (q (ReplayFast.packedGroup 6 0x15c68d191f687870e4428d85170ae23254234865309860f0c3d0879923ee3224211876b0906483a3b5c3a1007e483a2b8c3c308460e4428d85171aee2ee4329847109861e843cc87cd07310f0e3e58391078611848fb879b0f462fba1e1c5590ae20f0c63745718ab21dac1de8c890ab2325490184cd0a9211fc5dc80310ae12fc68fb879b0f4628122d9c51d0a3202042d983808f970e44146829b053e30046158f9717411e4682891b520d1109628e851707ae414421087910f05108e211856d081618141c884250f9617bc28b8b0c8f9715545fa85f503fa194c5f7859d0f4e1f2a5f7ca0508d211742388c95177b3224594c9771771281628d851717dd1f3622b847b23ee3222212c4230ada326c1c884250f9a326c28b840b17e218142f98b288f9b0f8c64881710f1f0a7c5da4425884600f42b68c9b0a720e4428e85190a36145c2058bf10c0a17cc3e680a3018210943c78799053e2ed450283e307ae32446358489226e321c307843f01b2042a502cbf10be62bb23e6c08918d60f5c57644238a720e4428e851708461f345028c4707ae30ec89b8c3f22ea1e6c3c88c5d177a1092797c29b185528163e684230722147428b8c47140a1e3c5de842098bb030404491e923be028a502c5390eea1e648288c3b226e45d461f47cd88460e446238c4107c619dc5ee851d0a2e17cc50284208f2b147428c85170bea10843c787950eea1f341e0852f16f91dae1ef876a97db0f843b547c787be32522b8c51b0a2e11b4329857107290f0e1ea876a80071de437587850ed20f0c00183928ed7146c28b846d0ca60e3c2b8cc5d098514f62c7857088470e4429d853d1e5e1da45f6877508462e1c1f0905100661f1c5ba8b7b099a11fc14f8b5888471dac3c885550a3a145c01688cb20260f8421185550ede1e9c894806320ad44a6236851b0a2e1312797c5551e5e00b43dc88cb1fc24822797cb8700663f825f6c76f0f5a2fb45c38b7f07c211cc8344bed88da1dbc3d6855522520f848348f2f018a2fb2894c555005a232c809d209225203145fa4c5b8ede1e9c3e9453d872214f41f0853b0aaa147428d920b0082014c236838f0ed21dbc37587750f321eb41d3905123ee41a46288c4d18a6291c62d447f88fe404a905d20b2182316a523c47f148d41a628c851720d1316e29e83e10e7e17cc14f8b928a7b155401988cb2412465c3b487750dd6322462d853d241f0a7c5dc453d8a7e14f428e8519006e03ac012807f078602246374c5b8a3a146c020805318b548261ef9208919711844654c5b874e316a905c46d241548261ea9208a41703042aa8f2f07be0f841ea80332412232e1ca88cb23ed482629c9203992a31bc89b8c88a3ef146428d860f086d3cbe28e851708463cbc1c751f381a2148a8f4c17102ea2e8414e8c2aa3bf00ec8e7c29f174145d630785190a3645d28e5c089004945d622e8436a2b723040688b48a127021c0124bbd8be62f723e3c5190a3611843078bbd0f8d41a633b84fc977b232c21b439187222ef48348c4a977b40f48498bbd22b62e2c8e58c8d1ee245d41c851cb8a36145c093845f098a037c8d1c7990f4145d629c8ca307c60f5c64b913718e5456e8858039193e0e4428b853919460f8c1eb85ef192e31cc0448fb921321414051920d161930a63d3877a87230e44614909305262ef23cbc08301121cca1c8c7970721414628e85190b5e0f023e9c12709890e461c891a3193d1e5e1c88c9f0fa62e2c80387968723424c5de87d3171600a428e85170722079c1058bf917920314022842300ce1bf43cb43918fa62e2c28e851707221de43c9905108450e461c88c4b0ada146c54185a7179216047d38c5e8fa70e4462580390fa63d7c64f47d3a2ea1e3c375915b0f2a1f343c887d30722312c01c8ca30bde155c8e5859703ce01e28e5cca30aae14bc2e351398a3a146c89c51758a3a145c21180c1234645d464f51c38f4e13121c8d093177a147428d851708de0e443b4876f0ed61bac3d38791098a108c09380c11716456c5a451c188ae0e6a06fc5190a36037c21c51b58eea1ea28d1c51d0a2e10842fa8bf8a33b03ac0125093a126463628b8aeaa2bf011c1d35093a2be424c6259181891205ea8afcc9707c6328a894c51d0a2e44a28adc51d0a36010402983a718bd44a68cb8f2f0845424e5fc85690a3a145c83491970e7e1dac3c8842304b2415a834c3e119451cfe28e85170e7d41460628bf8a08b1b941ba4a498ad229227d1c02b014603047d150338e463e3a803c72b1f1d3fb60da920295c72b8c4768aeb082a2b925e8c09317a13ef602e8fbc9e673ccc0f24d25853e0a346924fbd8b1a0eda7ddc64b09553ebe2a085390b4d3eb683a82769eaf35fc6b083d91ad9188e311861f0d953d1e37390308e7f465c797842084bb1cfc12e4f358b06078a797c7930ed93ae630c86170d952a0e1059022942b3ee4463c66f0b7a0c8a036c105020e40a2035c06d000201aa45dc8bb142a231c1278a2494f729ec1008a8295730ecc94c85890d95284666c85a8917b43fc55c48bb917a096c12888ba917b284412988bc9d4f305412285e7253136ae87d8025205201441224d9f83d207e46cf4247837e091a03bc015003601da6bdc49922b612421b5c1b106d52ae65668329157103267f680c88f831f0433f4cd98422) (ReplayFast.packedGroup 6 0x712006c2d304ca190c32e86cf0c5a20c430b81790e861fbc3fe87d722d21964340867f01f200bc235855709c2045c3ab906502720c2c184817f02fa06040978135026e16c48c283550e9a1d442f6857502b6080c0f7800d02061c1438487070faa1e8c2e384f1098a0ab439086e90c2a1274025400d898212e4156800d0ef61ddc37781850a690ab6422887303720d1c0bb400d801a1e7c38f818588721852006c73b001a087c02585d50749056e01788e10389045e316865d0d9e099416986170ffa19fc34086430fde19642ab858f0e8645a4017883102f21f5c3a582ad155646140f78579030a045c1aa85cf0bda056c4b886191349056e23584f50206056c2cb46198dce180a0bcc2d304ca05e230bc7470ea620ca28ac74f017a3ef2212c0a70e1d0ff62c083b2828b05240a243b1806a472a0cec5170a3a06745794391868e41c21c5d0ad0d0106761c8840b071615ac302838b072215ac2b7819d17da44a435a8517161a0ec45758b550f2a1cfc57b917f09160ff21d8c4250717067435b8bed0716102c89483b10d72145c654851510fe154c1e38733016644ba28ac40b033a1adc5f6838b225232a41d886b90d6a0e4428b86170882468c28a46178dc618da27bcf7f12963dca26ac1bb06e50ec628b83b10a322c1a1d8c3910c36067435a86b70a36145c1d890ed09b645ec0c884d50c2e12a459c8a0309ee320c22f845b17623d746204617833a1ad41c8861b0762136c0c886b70a36145c2548b2089ab0e44319861d0d6e146c28b8ab116862c845018abb09f60ce46058c2f04ca0d3c551837105890ec61c8851709aa0ec21fec51707f9145620091750e650ec60ce83910d1a18ea0cec391225206741d8851715ee1356575848b0a0a0ff6878838993da03ec4c0419da2522fb41d885170816067482b844115ed06765f683b10722145428b8389032606741fe83fb1d72135435e84db0882226c8828b1a87130f1c5f683910a2e102c30b87930d7a1afc30c887f07120e4428b85530ade2d4c57547938a2a0e445f687930816185c1e38389167a154c2b787c6967b005429f87390f8d1e4e30d84db032206543c98eb88f8f145c5aa8aea87630ec422b863b07210ec628d85170762146459e84570f8e3cb459085071406040403e90f187222ee41f0913117413cb628c85170a362cf4332869a8f8f146428b851b167a19941c8840b0d261f1c5908b550ade3cb23e3d2070c36415a1ffc14b0ce20c820a9c2e102a50f262c09134876344a41d8819d0a2a0e441ff8eb90a2e102c26a90f108020e2443f87c7079144161c48391081644141e4512f95d623d420e8b0ca1e31af4250917489ab06740cc851508161b2c26a8387075e0fec28b887f0cd243c457544d5895a135420043ff8762066436183ff095544162b78b55a20a2d525a9c515220a2d4c36584d116ab31041f08c9496a72d4c1f08b54a20b0f7c1f18c46928f15ac31b46178bc60ebc20343b1a252115c20583b10e661f1c1cc873f0762102c39987c70c2e0e441f089468c2f102c20383af0e660f1c1c483910a2a145c897887b0aa6441430b819b095144be1c4861b111a154a4a3c457073214545a98eb908ae18f23e3c4570722102c2b7856b0c021cfc3e38c450bde251a3e3c3910ade1cfc1f0918c8e7f311c22d84671912133464a43b18722145c20585db07621cfc2b7856b084a13345868aeb0f2a1f1c623479587c217bc622473f8722102c1d8861b0d860e2c2ef85e323be154a212c3910ade15ac87887950e7e30ec62285ef08491cfe897905118d617bc39f512f8eea1da48cb4795a1e20e442b58c6f19361e545fa50f1872215bc8788c6f07aa311a1d8c6c3225e12a41fc83b0a20b19a436587330c8e0f1c2a950f187ae0f8461d4ca98a86151c1d783c8884711c45da4145828a0092210c01122090e4628e851707222bca1e4d1630802101c1e381991f76154a1c8c97f072244a41e1c44112190e461c8897e876306440cc916109bd0e46894840b225e0e4436186bf07f243c42544391881644bc1d783872252108c28b839110fe19a21c8d129081646d40cc87330792047489783b1070e0f0c21183911952321c21091f70dde1dbc7b883c30722145c622887f0aca0e5401380249953102c89791b5094614540cd86cb075e108c1c885170b461b8c65451df8a2e20f495088a4a36b102c89783af070e44a4211851709521af432391750e66468e1e3887f0aa545d60c983fb09bd44be25384a503321b0c20351298a32145c583442188ae1082857c41d1119415e26b84d90d7e42ba827c14b209d19b64bb8c628cd319a43368552a027176c3994d778166101a62ec03f0741232e2b288ca97db146c28b8b008f9702441e847938d860fe4256476b802a008c0854571802244ba23fc57f0c8e154a230c6e30c0d1086643839908c231121e1c39107861f2c2f7851d0a36145c23f857117da1dac1f1865308d210843c984c28ae3146c28b8c3f0ca611742b884c297db11fc5f64bef807a02240514bed88460e445f6847108ba35dc5d64bed8722108c50287a10f3247dc6bb87cd853e2eb23b5cc8308ba1daa23fd18d078617bc21283910f960f8c3e68c3b1882133489b854908fe473a3e6c4231ee11f2e2ac8bec8007147428c80028f4b11a462047938f261e923b5cbf11905)) (q (ReplayFast.packedGroup 6 0xd564ad8d7686a70d8c45c4153835a054a182c2031f410c0e0d18a3a8603161c20142ff81661cca154c0a90492093443a42a78ec60d920e6c19d185902a642881bf0382469c05441ab893e208a054c0a910a20734728842e815321440d580a92462104c18184151ca220a2054c1ab10a202a49188119901e130441540a990a202a408c886a836716643968bb6823343ec0e081bf047e063435c83790d7215440e180230a7e00548718349021218e48b640a98356145c42881cd037e070418080a902321c7c87d823f0d86173c05290c3054e216a08cc85103560c04054825b038607046ee82ff1b7d02a60e083031ca20aa405481b3037e070487d823f0d86173c35f81930332430c42f811905ae20fa08cc6e106a61d9c7f6876309c21d6c1f683eb07460ef425584dd113a2284322811909910c0642881ab0602070c0df81c121f6202411f86bf247621a2181c1cd037e07044048896860307340e1825b06023ed438f88651176224c27384e510860d1444c430183820aa61938232835721440e688951ca2228c2e8851d038606fc0e0923121f608fc41384130d861ae435f80a503260634861832510ba219c1ab82a710e20de4193883d114a06ac36b835504ca371c18286f4854f0d5c0e181bf0382096c36f81b11bba36fc6c8830106060a9c15487bc9ca306fc0e0880890df21c441bc837096e21ba209c851039a394420988269ca321440e6841f082e2252209c413103d073605e85e70399369676b828d1ca10c2e1a48a2c855f0c2c1574ce19b4a07b467048bb829622ea743ce8708b6117c6994e879a7611bc743412390760d7c091864f24e2148c0429242a2eb179c939517382e245a604490468c5f2c4431789eca2c315e42ae81ef0b3144be39d8d18a25338cc882c29f1a2922ee0e181c10ce20c923edc7db117543f626f84d90cca144a30bc6370c2d3d0e0168f429dab199c1a190189c4b38dc3848e2493b327647638ebd07b23b52878c5db0c05409637291b29a0334041468d069ddb02c43eb4331866240923abd21f0ead1e4e37287929ab70e7c6ae845f1dd9220622c8d5a9077220441d4887885210cc0598408910322042608886832f065c3654f9982ea3e62856c51b0a3210fa849c56921f92f2e0158563179607127efcfdf038941ee24a869309211cbe2b0872ea0cb3e341ca4f43a35601a23f8c57b0fe12aae35e869694f72aac53d47fd867a3d0a3f7c7fd0fdd415e15d81e2a0970a2c737500b83720d2c8054f0787b63c1a200c5db08013cc605e8f309e873d0c8165045952e42da7fec6e705f5145628a8f689fdf0dc417d4fcd9d460a447684f93a16e45cc1224f618de22432796c499121922ae45585129d4b34fc74584631d493ca601a87de919b09344664ed9946a094c5094da9884e18126cfc9b323c6287a427d04b0a1d21260299234908f213c42382511091362e460922a9a4b294452784c112752986530837896e715a45b94cbb857a47ea492c9ff020224925aad0b724e62d5210ec539043932a64e58c0b81ea3dca5f6c3db1d292d567b5824092bb25741688b5497d30d1c7fe4b95972a17d48de4b959dce17cc77a4b55859a25ca52ac2d114a92d4e85b8f6a937b26f4260891496873b6494e4a439482290c4994a958dca2e524aec95d05c22a52531cd6308d2357247eca6311f905e63768178870f07040298387006a424a59ec2370b623d94003821e96730f8459c413981d604e259cc3d71dc12c7e266850e9637144c28788e5899a12523dac7b50a1d234e0fe81e91b51226e2a4889a8fb71f6c47288d294c3063412248e58496092447248d391a609545304a458822291255dc0b3015a0f3a555c1fd1b3d15c604c8570954717740554a0381620912500c0b30bb6109c39949f58dc640c24e5c64f1f9926666f3828b1a3d263e115866f0649226e11387fa90e715dc47044d18b7213441e847e587de3ef23dfd1c30ef5023604683f30799164e2a1853b0b4514d60f1900300aa3da21bfc49d0aee0dfc329845d0c1e1f9400483ab0ef61bac3bb87bf0f8a14d42c98630908b2dac1f78739001e00447cf83b68fcb183c2bb855f093a194c21d879b0f321bb43f28be8906715bc39c483187de0eda416c3e71739206e26684528ffb0a3414d829f1a451fbe3f7828b0532394a3f7cd55050a34ba3ebc1d104891bd608a86f5155506a620c81a88bf30b5c12885f88f8f206c7bf47a3840647b23cfcfef0c711e567ae82668f270d241bc47518a4241ea3a6c5430a76169a3a3c34920e109f683a827c860f04c4183439183720e423a1c4992312125239fc03723391cee23584691a3d103e39d89a5131e103c4cb473b9f26266238fc0a919751c3e17d82c68e130f6c7b0430b8d4e0c2a1bac6e706e91c1e20d882c8e0b0d2482246818dce46ca006c32f001918de0f581ed197d185e4e58d8a88cb119450046159fe2416a2f6c5470a7e168a2e5cd251cb60a2c6b145758ad21574745452b8a8214e42d243098a8e14fc2d242ad8a6e0ee2123c5410a72168a0e6c1c1048d061685d874f151506062b68f2882fb0fbc8d741798af2165a0add20d169104e601b810e826f06b40d888b0826b16c42e5412f93ea2c7c27a8b1a822f127488b4103807a028a06ec0dd0a5614a40e6821e81bb071402587230a5e1cdc10f404b81ba) (ReplayFast.packedGroup 6 0x21bc13c420783921b5416a820706d92d8e1ad86e710e12d0614c829b1a3d1a56365869506ba0d3a593cb27052609fc6944b279a720a2c7234147828e050c0124b2383f630f2579c7e70dda166a251c4a3212d2a86240915285db0b5c1768aa0958b40f43024ab99f82249c71483d51c292a9e2138f6e94fb046c07b4149803e05247ba84de940f11fc86d422d845a051c83049f7861e201a1c7c569071d189e02c8055033d177e0c98fd31e96177c20340f581ea189c5c4497b8ab23d624b7c315033d24162b290368a2b29f428a874e918305740cf48b589164472458c4a9023a043a457c0370c15229e047819e89b70f3c1e685b909b5197e06a865e914b1b0c2c482ff076d14862908c809147148479448958a422dda447c5211f5922362908d8a9117148465d427d8a4209f2444c52122b522162908b4090ff148446046238a42188a43ec5211d7121e62908ab890ef148479947df8a421f7a438c521230d21be290907490d71484865465f8a42197a077c52101dd21962908864901b148440647dd8a421f72433c521201d1a7e290869e8c17148430548638a423d8a365c5210d95067e290819e90c30b2c0ff919112dd215e290815d0c151d6e2908c81076d17ce2f9875a8aa3281c2a84855806a434a420c051041a40aa41ec3371fd920e63298559093a0dfc59148379f223e222d2c5430a761692417cac5096e259a2e0c60f0b8120ae2a1863c90530d1c17d482783da2dca412c1ed0389208e24481728df300ac86f86f9103d1f3e80387ce8a4314844bf482188b62dca40fc02b008a07b4034481d8416301240bc8b1115e12d445a4815801e42ca409c037220120460f98b628f6312742ea890522291d6e0fd8bca8c87190c16fc2e505be259a321c93105c2288a2eac49d1f4d15462a889fb09ca27da2a8c4e709ea2c9a08bc6eb022d105627887e8877b26a41b5c85d0c0d0d2e14f8d2c867b0b2c34082da85571d3c85d414195e62bc425b897a80ef301c08e84a6804315ac645401b9f52413a00ac1bf002a151c03b892f1095005620a885700360bd444288390042008c00a8141067a04241558840867b28b419e834b10c6003444442ab945a0aac1f5833b10c5050600d80210152070c01181c1002a05041b58109102203ec680823710790dae516833d06960ef200dc01b002a0daa20ac1bf0386272c41c8885097221f2206c29f1a41050651682ef102605041a4882e828300840e18023002a003431688150ffa05021dec82f001a2052185cddd051a38ca08ccdfb051a3752010ca2d064e02a42a8853f004218e408c8827114a0c2c43886db209104662a8853f0c72008408c830b10d504663708a2d064e02a4824811886d701d49294021881600841b583bd1052228c20d888e877b0ef420f90ae877b209c20c881c86d7176c2a8853f08c218e2010c36b00420ef4445841511190ef6208841b11290dae40f8021103a103441342cd8882129a155c1c301f606ae68f828d1a1105060848998804300845168347055628b419380a9059a207c41388170a3a17543708fdd1f6a1d8c3ae84e10eb641dc55383bd1b5620bc27684e5104220940a088bb09b2205422081ab0f610b3651682cd06d6190c1a688a68c8702a451683270dc241221b5ca2d069a21e2166c2cd10fe0dac42a81bf0386272c437436b8da628b4193904901510b36516832701520b3443888950daa14742ea836b0eba190c1a088668c871ec432188a4859b02a451683270da64124516882306822182155ca2d01523934155824f10e20d041a6886110f20b3442a8823801a21da166c1c3037e272c41b42ab945a070c0df8827102e0d041a68815105e197415588131396208c25a882a855728b419380a9059a099415587669c9b0d1c5164dab869a28b267ac449020a1242640c05b22e131f676283dd1da531e61e885b90d3531d605d802498c310643894c4f814202644234c3d87c22422616c4852241301e25290bb0c8e09e22a3c5470a7e169a5f3c0e702ba04225d4c6650d2d2dde2a987dd0b452b3e01f80eb0906043a398c7310fe1297e0169117008e1dfc37586fd0f8a01a425f8ffa8b3b17d4062806b0dfa1f3c2cdc59d0a52166a524c029229920ee41d90b8913720ec44d473f90761cfa1d8c83b076119a641d866888ff20ec23f41459076051251dc83b1b5501b641d806c827720ec09d4a3190762b3a4adc83b20a5152e41d854a917320ec84348a19076475a44ec83b1c9909c641d8270913320ec8b14897907645e2449c83b21e521d641d90aa90d320ec87541d59076075232fc83b0cbd179641d85e490cb20ec84e485f907641323fac83b0fe9217641d90208ff720ec3fd469f90761a7a42dc83b1fa1198641d866090a320ec7a9484790763d52320c83b0c81009641d80248aa720ec2a942af8ec21d743a58753055d172633b85c89087079c0df8a5f125d20f60e181bf19e9203e1a08108832f06540cb43578a760d5a3ebc0351f310aa615488468c6f07a431b47bd80662922399c08721a91cb62ee87d68e3f1b9c7ce4137836a04da37ac19d17511b5e0ce8be68d57067461e4645833a2dda2e8c19d18f916660ce8c788b0f067460344dd833a3182264c19d18e9127e0ce8c80882706746274403907608d4054902887db085c51843eb865a1aaa1abc54324c1))) (q (q (ReplayFast.packedGroup 6 0x33c0ea8fbd03ca00640a682cd1219053604b809d108e3f7406a847f0d86027c048814d045629e2227c09d012e45c486d805d228a217c058844f03a913be103833d207a027404b806f01a603440668e5112fe4a8c320907522e10cf61038a1d183636a48778097013a4834427821684fb227c5484207943a1a0416d820704fa0cf404f86e306c23f5c8468fa5204e08c406a8f350b06474c81180190ad62ea40a6433d84fa400c19e8a1d16ed0cf604e827d040e1b8c55380d3235e39442a390f284fb081c3718a1d2062180c4b6920d0bd1081e2778207204e3cd400c85831fae08c47d285dd06c2287419e85ff0b4e09f42b58f3c867b081c8138a972462027404b90ea840f0cf4103486d87b63a5a103c20712b1216673f8e7907c239d2139ca2d04e60c8a1e6ceab1d120f8474e420789de400c50e861701a644ac72881eb144236641f08a1d09de0344030809d012e027c2c78681079a46bc471898d21b602a442c886d112209241034d999b4207a46fc43cd9016014c1e64cd381e2067a5bbc61712b129ee1138fd694432ddc6f544ef89de29ea19bc9b314720cdc51144ef89de3e948818a2089df287434080c1013e48341a782db10c213bc73e8cd30aba1e8c73b8a970ff236622f4c5e912b129ee50e8a4d90c225622f4d1d10bd1288650e8a7b12b1286e50d8a4f149a0034510519d8286217a450c8a1011d461e34e8ba90a191b3e367862d0cb120d641a8b10a30b18d442e4a1d943a459417a4f919f2240f44834273845609cc1905179a28a08528b8c8470951287617b92ad143a0bd41ad86e703762a9c81e809d013e25fc4869171019e17f430590ab227d45c69278e51208612aa7dfc85d1f7d287604e80971b5243bc10a81bf109f3ef4943416582ca213c24c44eb93e22c5c8f18ab6811f023c117412f89d604ba4fdc49101de35ea277c9d3143904be09784ed09de27ea8b1ca310d95456e0e89026a09b3ef42c08a8b0765410e5fe91af208532de4208a8b07911d463a886ca933303e44cc48378dc61a6a31bc3db106d185e30b863703f607e465b4b7783d2366a189c31304ed0f362a380b31402202c21383c91ede1adc35d904c812302441e641eb96ee07e40f5514f8c4e078204dc095013600928a6c87d223d448635f869aa0a739f41018cd286cf1b6c1b34a798d7a414a314c56114f2171a2a2c6290a89219e00e88668a8b151442e4b7993961d3c5bc511d8a823ee2155c2ab139526e627889b8a1bb0d7c4288025033e03c416447cb828a1f2a0b2c499092a0594267850e9e532034794486190c243724dcc4fb137143f617c8a7a83d736440f58df097d70d740cf43bb95160b1c4ad805b011228041dd4b1d97d62c72606c0330af207bc60650f38efa4a1a569c84710a22b4a875ce51250d438e4bf85031f7a272a528c93b05d2294286fc3111fb92b4e2bf86508c5f343414f8e0a8aa3154431748e791ce27c254fcfbb03c9270e2608a9e92d3083490649038ac6270a176d14f05da240c4b442ed85da2b4a857c0d1215d435614982951ae9432e8658283052e34a2865cd750502399a861c1990b9a091285cc649059142ce28182f4a12f06e48b74a558c9e25fa169c2d305d22952169c2d312a13efe2df8552950b425c1084447888e143a53fc8711f7d25364a68a7f150923a64748aeaa15f03344318640a15715ac43e8638a13b19346c050978b0621da843c87d0c46125283bc23d042141d639f890701dd41866058f7ea0af1b140cd84aaa0a716fc23f504f8cd60c9249ec6bd209d0b4e169893ca09f16fc32449a5934a03ec504504d806a02241d8884701de12a2338c6712389412637186029f83050c0cf80ed064927fe00b8fc082ab03ec0aa4835956620d454d499d93fe24944ce43fb89460fec0cf50378a420ee2814c87d0c7a14dc32850218c4e07720a6cfdd10fe0532807c03d1ff714e439c4feb90ce21da7eec0d5019e067a7e9c6bd06260b1251dc05503c526d600b8a3a926724cc07d89b49f431d0c4864ef390ce078a72cc86310c901de7d480769477003c51d4d619622358458b47518ea2192c2a94d618982261a549ce5905163582548ca931f422b7241ac00d161d11de4b0800d12ad0bb617682dd152111d641a847508ee3a3a41ace8908f23ab2239c4731a791936237847108d63bca324c64d0c92154a40bc835102d16e62dc86ca9fa3124c82c4fc1803e0492417c82f158d3eb6518869a9f430b744b84f5982563d62251c05b09453e6604580be9f231aec3648602966f194c59b4f638b16415a7acc129195923fe47f8cd29eab43f42864f53838e00740cf885110ed04ee0f1813b1e9721440cf4a3b803228ea42ac20d10a905de0c9818d02ed125e24b890c9e6705b40b1819e8a971afc516803501a201bc450854b06413ca6092819e9d033a0414f8d309daf03a416a427384e6154a36ac6d51da130362ad8c0c9da73fac47c4e2386ea168a570cae11595386643381e49bb703a4012465b8cee19f4705438b8266196c1c54d8f809a485a3d8ce231c32363c3d88dda9d731a042d44e518d6e1b0c3034e4d80322d226d5c0ed0249362e2a0822e9a5b19f433d8f1e93330a7c4cc4cbb8ac6159c6c34c81908e129a614cc290985301e3d384c2980b3a8c74e86771d412dde6f881e91b391b5614f8d4a85ab) (ReplayFast.packedGroup 6 0x3caa485c1ad1215337614d8e78999b3acc14f828d1a82268c7254acd851a3a8a4afccdd051a0a7c6668ed719550b9e80b806324290b967b98a97094a129c2c591d2830b06140ee874f03be04847dd42cf92fe256456682e5059e0b9c4af85031efe3dcc5458fbd13ee3e12680ccd304f5302e79f8de8959b25fc4ac818513e70b941738c0a910327cc566833913a91936680828b053e37221cfc39f1ab611ac44043cd8c9a0f324f9c335066627ca398c49d0e6136a6727828b1a951c0614d87009123224440b447188e23c8422f8d8488e311742388d78812305140484da19dd636661468e54923f040407f891e92e70ad4188819e929f0b6c5ed477d929e01ec068923500a600d43be897306f61adc2fc4973a46a014c49d494f80f648d4029803521a605342d4850321fa25623b5ca2d02de1daa49ec16b02c2067a160c35f19a60b0249bc6c3127924ae29b9034849324ac49b894f049225ca67ac02519a703b4669494190c6043a49bc257128124b649b892d122924ee28182f6925b24b48f1893a99b707f45b9481ba312152440d4cd79a220a7c70f4beba5221874078c0f101da2fac13b4c278c862f6a2dac5b507a1302e167895e97db0a641458dd697532dcc6fe4b3588ce11bc68c45e98bd216a2596c1fd1469279e4be80fb13cd2c6e685828b1ba9239658d89688b73239424c45b58b6a16e258dc293052a347a57cd161158b15745db45e3984e44d42f182fe91af03a446b4ac39fee140c35b86bd1de5111e22384949333346c14f8e3c835726640d54aa789e627ca548c3ef1f3e467a4e2cb5513b9270682290c8935f27144e08257135d29ee57c8a2f04ae2b0a4eecbd107fe32124e2c9c513b9298e0178bbe93cb27944f642a992da0aa239dc73b225e11c471c4a019402384a4c4c9891bee194c6fd4a219132101a50ec5e5048927164d78249138927064d7824d138128060f78d8c93a7004c80849a98d860b22314c5af0c51267e68d828b1bc5265e72f828b1ad5197e067865e90230114408459d840a16722acc1ad0ab104d62b181349137141467a483ba1f620ea3fdc53911350d5e2a48356862725b43fd422d8c4a0c4a05ac0b5045925b6918801490cf071c43345f9a5464a1a2acc5d30bf10dfe2ac837e9113005c444488b86be222a492c457124906a627981a89173070c45c49699a160a7c6fd48ab8fc62902448c41108362cd44cb84b91665202e14c829b1a8509ce13983e117d909ce74d83d51d41050e0a182728c9b119c40543cd8c9a298a103c207079921e6687828b1bb121760a680151f7d202e236909c8bd3053403d44979c2e0a7c6874271a1aa43da0aac1a302a909be4e98496829b09c40a6889104de42140a6809d012e17a2137c27104de05341188fd7055625fa2f4c27104de39442f4470f87ca38b22f4c2fb05870b141618850892f43fc566442792ce03ec4ea42c7862a08ca138c49704de202c0a685db1b52109c7288a01031e17a4163874f1f0a089453d805d030216040e1885f04e203a42b58fa0858f16041638a8b023e0ee22f4c2b3056a1c3a0eac1d51be113be0fd8cd6840f081c1ef83e31d19125e2f4814d092e13ba2f4c14d012e070c04e8851092e43bc2f4449790ba053404b81c3013a2144137835f092e21e47ee449784de0bec3738fe30676201c42e9165004206ec04f809d220222ac0a6809703862b6c06b818f16c602bc43485d724e609c43da856d092d22ae0a6809703860274428826f06be0344066819f10f31d3417d8cdb21092176906814d05660adc04b81c3013a181406780d521ba4a5c1af8c03204e09bc17d86e71fc621e419d8b2c8bd317a4163468196e63a121ddc1fd1d3d09be0a683bb013a025c3408a2d10a22174213826f1b52394410582c884df109c4d48a0122b636a42cf8233202a09bc642485d829a438c1dd92ad0d0228b40a682ef06be3d2415b885d042a167c2d088951462187480c485d829a027404b8681145a21441af8969046621747ee85fd0bfe0c544cf485d8d020eec4b482331ed60534010859f207a027404f9101056e0bbc7a492ad145a2b6c796809d012e214404f88ab0f6a0ecc42e4969829a0eec1778f49255a0852267c5130a1e133c24a485da52e217a340c14d0776027c9568681084e28046d48aa7249e2b14728820b0dc60b240108f9716363cb2340c14d21c625a41a186e310ba0eec0a6835f056a1a047ee85fd133d25a60a683bb10ba027c177834f21c60d7c15a90de90bb0eec956814d06be26a49278e510c0a167c10582c910ba1f74230923704e2244c057889c90bb05341dd92ad249e3944302820b0592070c2cf8adb135208c404e809f05de0d3c137826d10ba154c42f88690b7e22747ea8f6107f9256e4e5897e913f3dcc4bf4891884e438a427cf4904291a060a68da90dc60d0c30188071226140a2f4cfbd0a050eee0a6809d012e0eec06989691ca2151e161895a877705341dd809d012e494c428835f0c0a085c8778fdd03ae0b14078885e8777053404e809724a621442cf8547084e202c72883bb21d20b1460a8c0b10bd151e0a684efa09a140a23fc343100e41ea227c2e113090cf681e8218840f3a8474283e51d3907566fc83e11bd5053650e820709de494c04b809d12fe211c19e85a10b3e08440e3801d089e1adc7288647154e)) (q (ReplayFast.packedGroup 6 0x424a667cced051a333a2c8ca330b222c3a736d0cd1cda158c7924e6d8ace4332735cf23051a39aa2c8c591161935fe6bf828b1cd903de0cc80f7016d3eb611582329f5705c47d848db82de3ec246acfab056e0ffa0e4c8db03922352464c3df1c2907260e488c89ad30f941ed8d689f4b007c222917080ef42ec03b4d09850a34227cfc1d1216d3e666538ccb853e332a744cbed1a190b5674482d489b7136c26c4b33810602fa597ce0f08de345253bca77069d13be28b851b0a3a2cca0ffc1ff077707e42774201840207e41dd42019c5e08046f84a0f8d863da24fcc9f9141e2cba5a6c03b021d293e43381e4937f380414c8d148287007c0a1822e937326e452789be888f111c2894a0f93f2283c2798b4c949f13cc5274f83820a1a7a7a9c23b1f313cfe65682031aa124a673182851d95248e4948922967b09b479f48579016427c79e4195832a215a54ac1f516790ec658283b0830b19ac0c24a1d92da287219fc33f15291fee4b687fa9bb7070c6ed483f802a053441f4883802a0534441413b837e04ea53cc6b7205113a63618a78871713a41c54e83837e3d4a2a5c0cd0a95215e0c488569d030d7c3054c79811231e21fdc6c507f5355640591011e792aa640589a31e7922a635b902c85a7041c082802484a70b4c55482531151100e201895f8bca3da234fc1c7003a1a7a405cd5510163a02380c6b70e01214e4af88530836476266eccdd052a3f32063ce83018d3dd6430901f0c2d337666e8fcc9d07195432b8f1c9c8345c44238e829aab0a4c14882951aa90a0e1418e409ec3334c13a49e9a096360225bc9ed13d212dc48e4f419d9a194c768422d845a49b47f54f3f9e8a009279dc89f05e921d60e988749e6f3ef42028cb49de721d40f24ed79c0e194c7054ec181d63202753c20f0ef93a8e48886d49d3b02dc2034e97816e10ba709cb731c253a3604b90ae88c73a3468a8e2b08c6383a747c60f087d3a368498e0e9d130d7413a4145828a137a741c6b715b139fe04b884723e539f64a6881704a626821d8c01506a20ec273cc2090ef91ece0298b48876b0c4c8a241bd837a1eca189cf85062502e675380b9017a0ed2189c3131f7a14dc8f04d9588fa44ca540cfdb198128666ca81ed199525460b38a18929b25345408a6b12a1006e00d82769cef033c8684e5f8b0215fc7fb4c99993212626d4ce01053638ca5a9cb53190934a66d48299050a34a26cfca391b3e28ca4c9c35b05de21de43b821489d720d44c984c109d5394e159892e9c9713044f84e43880608fa570cae11e6e107420c88f49a470bbc8bc4ac99a462b2447b825711bd38167c28bd11e6137568fa82fa99eb071c00e81c10476074c1128cf49223244486384c1081d36ae12d8a9c9b4b026405080249a4722fc511825b146934867cd8cc79f6203940738fdc996b30547b9914493d711bc5b944e389c613cc4f54b4ba52a2d2a63ac2bb05e92b2612c825515910c4e7c28fbd0626331c11f4229845229325ccc1d104292dde10e90b905e92d5e0e3801c968b085417d4b1d87ee10ba557c19106220b22425d2051c5e080c66148438ae2043c42880e905910c66421884a832f0ad415b8319032e067a05bc0b718e9275e4eb832d155d273e19489ce95c33cec5764ac195820ccc4f14ad98e0212a24e4c9c915b12b766d381ed19c52b0e2bc804a8c4b42f44d1862521010c660cf83191a01293642882c893e700645cc49df9eea45ea4b7cf7324f910964b78da486b30d6421249c985362d124b7c29b050a39ba380c6bd0d861b143a840f181e209e236ac7010da922360e3801d02da058c313816d02c622322e3c96f0b8d1926324860489bf19a426f49c587c20f5c75a4649a1e210aa14bc3c70c910a0e4e282970506348a4e2cd550502394a4d3c6610d2d1d6e290819f0eb602dc01248a78dc625c2045c08b114d0ece1d983b50a822d5a4b8c14d002a3eb2339cfb910d90c5e18b86729237382c70486771c09017e090805e88eb3adc76083db1d9d113e57082e3089d024e04989c4817705c4823405f8176017a239c4751a6611cc6a143538c0a48a430c42dd86a6272448d82dd13bd25be7c1839292bf25bc4af897092df0ba41708adc853b36ac4b7428985120a74690495f85c6269a436c9f312be0f944364a19820a0574290802493e73a3475583d91d3522ae4f98a188fc71f8c4554137842204da4c9c91d1ac2478c4b04921963a248425e84bb132504de09b8a4c944f18cc31a8552942f028404c854692bf3a241ee8e8285cf21fc05142cf9c860a347474185a09e08c41904137826e190c1678374826f1d340a68b77038e408c2c1801d0ad624344ac897f030a0b942ee8ac3088a088c13d8f411efe2a5c52286b712be285c9408137202e0b9c5a3896112ae1d843a590f8942f25fc7bf8705202e0b9c23b8d60849f289c1278a1694ef19c42874a45a1763752462c56d18b90ff665a83fc8fc71f8c52288c48b8b17140e2427384e63a3453b8e849c8f0f6471446738b7619ca71ec14d0b512b365668e469c3f05342154dfd8b0240da605cf3f18160a5470541ff998607fc6f84dfb90e2154a6ebc56d203d28ae51588bf083628ca50cc93114320b7451b45358b0614d2448c89113192b0e7b48f85033201549358ac2980f1dbc3298c069bab474c2554d5b90c6) (ReplayFast.packedGroup 6 0x7b420b46618bb61b8c3ac834d145a1a7434d856b0cc231e42c081770811175e0b8858b869a1b8c4b8869d0ad6408c2c5839105f604da2c5c3910b16083c17d458b869a162c36485dd0dee17642eb814d02da058c8a788a3026d175e1a68cb90bae1bdc28485db0bba05341198715045e05b40b183450c3a447c10c8213017e222c180458b8dc60d34516895d08c2180c4b88a3102e23e44284858b203125764ae898f8a1224324aed049029a0d3434e856b204601ec09b45c58ac617124adc2f5163525367ab8d691aba0f746ab494985ea227417d47df806a034c3ef47ab8f560e5a475c2130ef9226e0f3877d10c121de0a58671157a067a0cbc19701e1213e29d853713e62e222f6cfa921da282a2e0c3830b81173e92289ca8a8f2d0c7e2440784163d8a1fdce1f08510bb610690b6815b01bc3be4095812a00ec0dd835b02de3e547cb860b01d602c41764095807606ec1ad80ad10c6043c04a860a815b28b401d80ad015e02c44348ddb01d60bb617b8b7912c50b763be80d6820f05c46904105819e06547ee4095945a0bdc082810703760d6c4348195012a3d2a16dc35b06be0b6a110c5b1044109f60a6891083ab424c13341a981a644ac3be820d041e079c0a681a903aa46bc4888df11d4236747428e930ac201242bd8033009608dc6e58f6b04e624220eac1a9225605342f682470efa08340378071041e079c85b80b304fa0f240ea80ab05fe1f2c17682dd06b639fa176c20701a2025c89b83fb22e10b760a68a6684fb079c20380ab03a906a63be820d00e2083c2c7884f216e02cc04f8877251e101c36185cf0d7202ac8d981a90112151a0d4c14d04fa0bb44ae81a905b921de42780b30efa083485b814d0bda091c037820f079232dc4aa835b03760dec42f86b9023a0bfc28f8fb8909f05342f685930efa0834107887711361df403780cd01a2213a44dd165207521de0a689110efa01bc06680d110be025c427835b215e334c865484f90be0b044aa48319dd23b7c1ee8ee48e870f9478341d59bd60754484473387c20f6c77d46f78d7244822c5c5fd2299148e2c0883089b7011c8d444cf9ee612a45079144895b01d4543927c882f00ac37b43af95da23ac20b8ae4817f013405f43159136369215dc3af09550a3e4a18a89115909366f18203197908b64d58e14845305344b1894d049a2682073c16f1a41023e36582bb1c31006e047809f1f3603ac073828f007644041058233012e08b4927909b03ce05340608593048e08a44ad82f503763f24291801b1222410c18a428f811e08b4073803b013e440484d8233095a06ec1bc8fc9051e1ad42a08321151912b684d82f517321ccc4ee82ff21c508b60738a2d011e00ec06780d51a4206540cf8095108e25fa114ccb9201a280c54640e7811e05bc7cd8d2101d6039c07282290376148c116816f1f3603ac0118815084200ec5fe831b990225fa18ac4db0aa2213a116cfc9042a0a3c691858b095a25fa114c16f1f3603ac79d408f8e8608b4105814d0b26091c43b808f03760bbc84183790d72280c00dc09f0466143c54683ff00362aec078408f90ee08b40a682470b2640f43a1820b013e027411982f5011e426c18a90b7151a08a445c805f12fd0c56116903d029a164c1238877011e1d0c7514229a01a0ffc287408f812e1d0c516809d05ea214411682330416033c06a84cf1fba023c18d83150d2e1adc1144877845a1d0c81e869d013e1ed2047c08f1a0226a4501474390ee027c3a191650f691d0e43b809f0e860d0c3da4743812e02740a6822d0bda0bd442882470b2621dc105809f069e25244c7890d0e8611fc4d482fe931f243423f90e29293033c06a8d0112b521de81e822c909f339c4a48e6c8f6b243489f897e864b05344c1841913010ab61568738845b027c116429d85360a646b7428fa13606ec7e48992845b085411691651e9208b48b2829d042a06fc84d82f503ae074442f8a7d029a06ac56a8ad6845b08b414781c3053a027410a909b249e03d419281bb06f23ecc29186b510d208cc7b587b509262432192c84f051d08b6147829d042a3d2415981bb1f9208b2147c7ef053a053404e909b0462025c43b82ef069e263c33883251f721afc17f8a770aa20a3c735916d13d235fc59b4877853a085417a81bb1f9221dc691858b0bf10dc615980f0853b085470181bb053a348c1b883790d723f940dd809d19ea1fba1b8c29d042a380c1778231076908b61b8822c853b380c1778215019e2d2c11981bb053a1fba5a5c0cf1c060bbc0dd80c106763d845a5429d9f763d8403b86270539380e70182151e921fba701c0d5019e08540a6809d012e08c42148f8521663f8c0778cb49a4f17c412f4b4b97fe45ac3d18d2695bf2d2c56f44cf812e027c17a8851099e3f7232dc67b0cb638fa6c5ce370cf238e249bce031c1237fc70388391c150c5e43783170d95194648e8e4b13d916e62dc8bd0839f15e40e74297852e24da250c4a10b12187c3284877a13621da65cc6b90d7e1a5a5a1c1e91971288629c8a2096332d0c58c49cf9f7e0ccc4e744df945a0ffc6c584de9aff35fc2f8929e950b2a1410c434b869639cc1458d869df315a477c4fe3837e01740124fdb8ade3172415c53710553f5e38084ac9f9b27bc4f6841913c53efe95389d49f770c547b04f2587ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc668802b076902fe739872f005e34bc0198e5b0002009c0ca80150726365c0088e710af207bc2ae81731cce304c2f785970f8a1bac7ad8f67046a41b472e83e9075239841f3808917de02fc2ef81671cb11cbe1c98d97002239c42bc81ef02e60ed473341958e5e065472d472f8726365c0088e710af207bc0b98e6700660ed20cac3931b2e0044738857903de05cc73381951a5e00bc1dacde7070b2b145be419582f605340088e7102e6399c2448e6f0a4a2c342fa8de6802300441c280c1032a3d7c72d41958726365c0ca8cd1076715a43fc4011807600421c2c3931b2e0654668804503da00440b98e67076a396c2b48385235a03146f34195832a00440d483931b2e0e148cb87730e561ef46f343a183521aca1c2c1731cce0f7c1ea8e6f22e63982008cd2f0766115c0088cd1070a11bc72d40118766115c69787d11cc21cbc72d856d07420044009846b08be39bc40d8e688e5f0e4c6cb804503da34bc0b98e670e5e0f8473947d18726365c02281ed076634bc0b98e67076a396c1ea872f8ad203fc7a143b5a2460ece6f383b302e6399c1c98d97076a396c2b4881119a210fe0d487b2876b44ac1c98d9719a201140b98e67018a07a4739856321990ece1d985631ce50ece0b98e671cba379c1c98d9703d22dcc72d8049076644ac66843b3818a43320b9cde70726365c0f48e730ac60ed473081730e461f143de8e5b207a21147388e5d0be22dba0b9c3b51cc205cc73985630726365c0f487371eb61e646048e5d108a44ec1f78e5b1b9200cc2d8821f000e002c7ea804b098e0ecc298849b087e39a42668e6f08ce3c921dac1731ce60e4c6cb81e9076a0f6c72d903d007a39c439787230e4e3d6c3a08f6521b2349c0208cd1018201d2397ce73076a0f6c72d83dd1cde158c1c98d9703d247ac8c08d2e876b05cc73985630726365c0f483b50f7a071472d8001207a39c43c487d11ec90ed673983931b2e07a439387d50f1239c481e83b48c6f034c3d941738726365c11b8dc902e63984118809282e739cc0b98e710be20e4c6cb8579046e37242b181e909ee396c4708087038239cc2b183931b2e07a46098f8f23d63344697909922a2003c16944f78ac618dc3de41738726365c11b8dc91ce6158c81e8e5b0f7a1c9c3ea817319a2034c11880931cc230dc2f5843282e70e4c6cb903d1cb61ef43948771046e3724739872f02e613da225c5790f7a1c9437687231eb615a40f490d923361fe21dac9091cb50e4e2258e711bce0e4c2f88e72872739cc1c9844b1ce2248472e867319a200e41da80c122b124861c98de7089639c40fe855d0b1a01744908e610b5e0ee424d898f19a23e3c5e587230e4a0f743cc86ed20b239bc22b8597230211ec2988d2f23de39a24c7c39300ba0ed406091cc924301741da80c11bce211473380c5239a33421c9c3b50182379c2258e7103fa157472d803316a21ca439387250ee21f543768c3716de398472e8cdb072630f41f28e671cde0fbc8b98fd50b8f13343f643b59bce112c73881fd0aba171c6688e730be2248472d8b510e4a1bb45b78e5d076a2122490c5c719a2014401c80791f02112c7388de71ce617c42e38cd103fa06fc6098605076a397430088f71d1a34ba1dac5c719a20824028858d07723dfc1da82311e79171e60980610b8e112c10c801b1ce2379c7c787250dda1ca437d81fd00d639cc2f892150b35171e2258e711bce1e8c72e8f8f0e4e1d040fe874f046a349c739444b8b8e112c4908de682e707ec0158172924307ec0158e7302e7158c0e287290ee240f472d890916e624841f284571a5e05cc737494b84623da2225c44b0fdd24862b48abe8b8f2154668444b9ce6112c81e8e5a8897379c225820d1241112e2e3844b1bcd2486668844b83f6112c48446738aba080c4398f8e8c03157443991ea882f15741018047082d171e3be8cd08a0f30547bf83b489ef024c730444b98260f841f28e67020e39ba222c4cd17a10fb62b083e10b8d06568958e5a801f2054026800f032a059c4064289968218ba143c2871296228c1a6809f014202644bf8289131e28b483e90db22e20fb422684451242425433943ed804a3f8c029813708650a261de897f01320284143894b11460d34516828920fa1bdc10390db22e218044908445089600947f191d500a60fb2144c5090a0e248484a8fb904e50a1e4a5834d18b21a747db842b24fa13dc51680a1013205c48b88fa905060a241438d4292bb2a2c3a787c689ef13dc93e494ba016252c4aa46638cc641524a5d00b11460d34516890d0a1241f432190e9142e028404c8f830586479c0124907813e2b82451d0f50cc30d3433046018dc618023ffccb920910ef61a683bd0cc31a740b6879302e23edc62c87ef1016252c2ebc96f05e90ef61de8099014215ac2d185810afe17e22c5c0930465118e7078ab91c62345471080310ffd10ae35b8aaa87971a34343887d1bf50ef63718759029a0d3451685d70cc210ac571858b03ce25c451885a1077a118428490190732186c1e58aa31572118a2c5c8a30a12162a451c74d223e19841a6814d0856222e56d90188cc3175c33085091dde176c371834d120e222c8a690189117175c33085091dde241c0b681630132176c1a68a2d0cce198c268888b033e10246278dfc911702f45ae469b808a) (q (ReplayFast.packedGroup 6 0x1dac42146bb8d8a29e2201c96d08051a664698a008d2b070445046638186348232dc32717d90ff62c083fc8c6328b44d3441d883a104457a428f84a20a3c4b3814d23f249ea128c28f029a094493c84c124f509464a1825113050a3e940828f167d05fe0bf87068c2b16841ae83431daa25c47d683ca851f3fcc260828e8c2345fc4794609807605bc17345e193a60b522e4c14d15c5171e34e8f5d13b1162600d82f08ae702c450e45598952129c2c483b68a6b49dc3b38b0c89db2604456841f130512fe25f86d90db62b1a25fcb0f0dc22b2a229c55d0ad23b9a125c8f714e2092c51a417d82fa361468f8d87018a358c5dd81fd19b630f448483cd1aea0f6c2518d6e82fb05f42298cb28947115c04687ec88a7347c6c380c51ac62eec59181fb1aea24245b983db08ae1fb41e68d6f011b44dc2668549011a114c8be80ee880f0acc4ee42a581a60ea20adc3ef233d031681e80c519660a940ad80d308650cf601c906c854b35d46c382a51ade0f5c6c285ef02b62bb2152cd851b0e031465980391ee2426429c853f1f863ee404485ef02b62eec57683e31b02141426983b1161a47cc1928847238d031668f82a5018a35d4060815b08650a966c28d870be20814030815b17760a94156ca3500360cf2152c8f702b7056c2038d6e82b70a946b1803d02b632cc68f81fb197600ac0e287250dda1c9c3ea8d87029a00542f58f8907ae0f746ba8d81207a36148778673097e18446b3801d0ae646ec156839b08f63e947b98ef2880f0a946b1815b196617ac81e8d850c0a19cc4228d66854b347c6c3815b19662c8c6ba85eb197607ec01581c50e4e1f5461b8d6f07e202241c687231eb61bac0a68bbb12122dcc1f28d8109a213b46c285ff0d96101c67e8045054a359c29184a300ae3ccc58242a58af6416c62482a4880f2eec2f58d1f1976361c0ad8cb303f600ac0e287270faa30dc6b78089164635d448483e51b0213441f8838d16e613b46c285ff0d961ca437d814d003a148c2038d6704d2350a276c4570b1e180c37185c70a15056e0be815b00a6013c8778ff682b705f40ad44b1806615740fe887321ad09ae101826a854b0f9c152417d82fa1df2152cf6b1a0d05f66c3820d2256358c68f8cfd0f7a1ca43b8803302fa3f846ba417d82fa44ac6b1417d82fa06a42f481e7041a083c68f8cfd1a861ef43918f5b087e359c60487f1046a0a8c129417d835205f4106807a82fb17fc2fe8d1f1b0e44ac6b1817d1ace33f41528d1f03d22d4439186eb146e12c45b942a58af601242f58bbb03ce083c2cf85a11a862d4427b87231ade3d6c3f88c49054a341c008886f202905f66c38d1f0bd621240be820d1ade13dc67e44cb8c2a1ef225fccfd1b0e07dc2bc802b21ae1c9437686111a3d0c1601581f721ae1c94376855d0af22dcc26584bf0d3505e62ae802b03ee011418290d70e4a10740bc44ad84fe0042033c02b00cd112e2c085a2884b109427d84f113d910965538b1087bf2a8c30443a996921c2c026804f1e6500760e3801d160a015402c8f3284873e2c12183a903c90ece33b81348743451454f42db9236196c6c5424f87ca391a0eacc430c61072604c8420837b1784331419b8a6a177480140e1919e297447e40c3849e030c07081d5037a07240cd86c506c20d6c56b8977095106f612780c301c206f40eacbf7051a2f620dec1bd02de038436086c90d761b141ad8694837b03840de824f018610920dec6bb01c21b0434c824f05b6099c0e4836106b606f40ea83a115be027c27d89da8743093c13381d507ca0f7c1ad836103920b6c35d80e10d821a640de835f074213cc04f8923139a271c4f0855914190756127826705b6119c0ea41bd91a206f41d0c4ed09e2424a16dc1e70efa2d7a127c17b03361b1424192a483930d6c16d81c9223200740e3821283930b6c07091071d86053400e835f06c20d6c8a181c9049e253a16dc3a10efa2d7c16d43a183ce0b6e0a680e1207a099c77c8b510e461c9c39b87d507420b6c0a685eb003a0ecc61b8c9317e602ec04387af17a50ece00e8c6d18ca2f8c05d807f010e2f3c11b918e874345a485482f982de08ca16dc26716a21c9c3ea80e11df2030c2f582db19420a3460842db986e0f942e48f8718e242a45eb40e190020b6c256910701c2307c00e8b6717b6112c3ca42db895a0b6a070c4ad06be0d6c17c80e103520304256801d1eba099c1d982db16cd0386256803b220e1f6c1d0905701c2258a400c4ad0ef91f6e2569107003a071c1b0835b026e1f6c61344ad895a12140cd86c5254912b61af835b05ea00740e384ad02e20844085c03b0216204472644ad8076206c5ef80d300ea2004143801d038e1b14109856b0959206e36486bb0c0e206a256d1330959206e7ae881b17be099c4708c7715c2241c408c1a9102123861ef83e518fd206e7ae826703ce2422408c0d1019a356c5ab88ea901f027452647f99692014447540b9817243223e8c57516e633543fc8d9a8ea3006c17d43778dca0dda397c01b0431177e56c819b0ea10dde0dd8376832f21bc0cb459d81d2203c85e441b81f626da18fd089063d0fa64eb8333065227421dac8ef15ce106c57b43a98b3e08621c9c4791209065609586570b3905ce0fd90cc817f16a4811813680230e4c6cb81731cce004473881ef0af2) (ReplayFast.packedGroup 6 0x6546a8804b02f232b46a985f103fa12c45a88d470e4e16340ad87d50fb635220cac04b02f2215465640e187c217bc606404b99f2354c686804b1aa217c42bc80e11a8e1ef427b87230e4a352439b8f5b0dda2a545be8d032276352a0a1c7371eb62a52070cd530be207d4024879d0f5e08dc3e287c91a061bac3ea878d0fb60f9c0a1404b9a1a33e40bc8cad01c2083c4248d470af601246a98561006607a4265804b12120f9c11b83db077d050e7b58d4881c333e40708d530ac2343401987bd0e461bac39487711a8e01242bd83ab072a126c25740e182f232b467c8d0d1a6207c43de87231eb606540ac83c91092160454580e10b42094a070ce231a1a05e465681591aa608cc38a8387028616f46a483db09ee17ac0704143945a154c117866b0285065667c8235216e30248d78d4682f334340fd835b1aa624244108b7307ca0f6c1f08d4d08ae353c6a4808d1a95056668681591a8a354c0bc8cad01a61df46a581e7187905e611981591a8a354c2b080c1164607ec6a591b11a8e44ec6a483db121105660ac903d1aa105661ad8a2d02b232b404b80cd0efa034487a864119a61fba0acc1791a9605646868d53040a17cc015852f070905e60ac80c11aa6034c65687a31f1e351c39388450faa35243c48d0c82b30d6c0a68d5302b235241eb83dd1a96353c06991311a1a32b42f88205055905660608159108a034c6a387a31959056604b809d02b23fec1e741599aa6352c1f180b302f202cc6a791311aa6352c2f78097013e05346868283195a3ecc1028195144a24e44dd8a4b02b23f2c3af812b0ecd06561ad8cad1a1a006c0ca8d3085070d6c8988a2d0efa0344320820919a60a0a0bcc35b012e28b40bc8cad0efa03443208cd30b1505e60bc8cf88f3b47943d7469983f62dca200c65315f10ff601f91008647088c7b4823f03a61afc8ce8322863f176c1fe8400863b088c18e8193063d0b9e1ad803d05cd18fe38a81568c63158c2ae8e3a85e306e41784555820224521b0c79510bd0d6e1b0835b051e444c88d8bda8a7b1a1c3468866899f2a8c30c449d87220bea238c34905f511262ff85fd215507de0fb897a886b011c2bd81f318910efe6a48f6b1a050d7e1af864f0fb90e6645385a1079618c2187ccbf1bd637b46fb9193008e15dc8dc4267936a01e2087c10f0c5614f2087cd1d0ade05f4187810f1a3219dc39d86530a7e14e413383e307ba3454689803d20b202247dc8fc316d6124c22483e71a22009402091490f390c3e0f3820303de329c4d88cf284cf15bc7a6817c821f41642b7817d1a3a163c329810f1a2a087e30285ef1625043e2b7817d08f6345c68e81ab021e344403b8838821f15bc2aa817d08f6345c307865311ca0a240d583831a3a14ec4228d130b5e043c67985790e421f148b0410f9f7a30545c4900507ee047418784ce8187187431f406b81d200fc087406580d60f6c1eb80651dce099c1df856301863bdc0f68d5f005e0a6414582931d76395c74582310c3a373c10f80d5019e34044b980f0843f18740ba83511ff22e2417e86991fbd07b60b88cc71169030e03583db00ca030c14f8d5e818701ac1ed83d700ca3b9c133829b01ce3aea032c06b07ae0efc89880651e3a4164244829f1ae101961df8563018644c48c09059018a11ec0328f208293331c7954065a26207b4678812705263ac47b8853b01f244c40f68cf10292030406a80cf00ca45ac1b88db8829314ec21a80f9226200f414c916b1db605d41a880a304f605241a1850e83db44c464e82a481870a7c06141118e2a028a061c563077e030c5d981111ee2416429d845708f635e41528cb103da126c7b988010c1e1c8c3cc9115087634ac06c827883db32c47b88537176600f48988c15077233ec00b805700b607b479980a30e5e258a088c3bf0186044465880d317660ea2088c563077e030c6b2803d00d6011c1cc821f08ae11ec0888d788733158c00f8d1b03f60e647d1421f877e030c10f839982ea0a6c6a8421f877e0e6429b8f770ac6030c6b2803d226201ac2d78471093642ec5d78047005607147d1872300fe005c04387370dd6341410f8fa7046a079467d4471808e158c03590091af211c4088c60f093a0444391880180562ebc0e240c3807a030a1dfc06b07ba0f5c78a83db1de2323c1df8f5d1e46039c14d8c7c877f01ac1ee83db1de20efc87a8f22877f01ac1ee829f1af904463758799074e0efc21b40c38912030c0b88cc7022101ae4008f0910363b841f28f0d00d6210c1a88ee1020e35ac2378d6b1dc2265c14f8b731e220a4c0f392911d321df4729484390363b844008f0907ca3c340838d6b02ea0a64762406b90023c2471380d319ca206c77083e51e1a041c6b580c10ac22afc09387730dfa07ec035481b90023c2440d8d6b20b212344218f1090e7034c437c00f2181210e63480e705363b1240dd0f5053e3c42400cb3910024162408c47b20b120061eb8b3907c63c348988f1109120a7c6b546bb8d861aea3f8c0c3215d041e0618106801f030c00747db8ac230da3d7c55b16dd0d761ae8fc08e870f843a1479580263e9232fc0c30cbd192e061888884a30d8c12842bb8c960aea0f1c0551ea507760f18543037e14dc4af81dc8e0f059c06188c08db7322c5bb46d983ce3dd2364cd2304311b1601d89508d83))) (q (q (ReplayFast.packedGroup 6 0x1e04633916902de0a6c6174393820e32540e680c500621e0463380891522314c4668c9110aa2f0c47b86eb0ed20e4a1c7c0c5071e2e1c01986b319363a9c14a8c24871f0e3c062466d820e234433688cb039923464688107039a24545d080d5019e00ec04f860a92371e940624915923624523d5c5650f55246e062846d005a0314552891f0d661dbc09587ad1236307442d8c9092370f948344915818a2fd455287730e5607ec5a848cb81a6232c47447ab87ca1eac83448d181f2041c28b83cd09322bda465cb7f07ca2e1a336c1cd01a62db21e2c089010e2342083c3c5120a2e8408381cc88472d645dc8ba707820f6c00143c5922a07341e2810712420314295842316ea11e45d3452b805a00c45ac4423829a0314236851b0a2e1acc465918b0ede1e9c26186550cda11e42118bad173644dc00d852a878b245449083c516ea45cc336cb59018a11b401886b31706073428d85170726232c3b4876f16f61bac3d384cd226e130c7ea85390caa0fbc5b48b7111ee2a0c5ad43c5839a03140168aa508f21da446586eb0782246c3368ba7078a2eb2336d1730cd92486062846d124200b423c878111962ef2490cb8707b623a248fc46d0a36145c63d8aa4923731348b98ba2919f147428d8517098a1e843d386eb0ede233a48ac2a5039911e623c851b0a2e316c55247818f0e1e048f841cd818a0a7c37a828d0536161c7cb81cc871f0f9483487ad0ede0e3a482c29f018913be28e851709de110459848fd8a32146c28b8b2108822c9247bc51d0a36360a475c51b0a2e194c614913891c33a9c61247d3840a2f72211c51b0a2e2ed421187d291a711b406248d1979a16cc61d48cfa2aa0e9a359c51b0a2e1aca466d18b11833e3489c46b3980e462a24fc0f503e1031665180c517f10f0628e851b22bd031624f83c118961acc39187750f0e31cc062856303f6233462f83ef11d23f541f28c97099a2084646478787b64142359c0c50056158c5fc857b83f607121e0c0c50056158c81e8c9f04062e9424f903d193e147428c851b0dd61dd43cc8b9d18be211463990590b5e41441c0845707ba002c64b843908f63232062c0c5171507be2bb851d0a3607bc02481c51fe20eb2062c49f0782312c43980c5053230d42bd8c730d66325c3c1c3dd11d11ace152849e8af7127c06988c107610f0624f80d3078231cc04488e907ca325c3eb80bb186a0a640be43c1806a127c069851d0a32146c2d783db07821e1c3c1872b0eee2d440f386b3246a317c0208051075a15ec5e448cd8066147428d81fb008e07147f883a6896317c425848c1893e40f464f884518be05bc5fc817d0be207f4300440784162e6420348af80ca3c6a064c1b1019122862b68218871706941c548959546181a447c52117f922260298e9c910b047442f487f933603ec4fe40718162074450191b70d8601c2191c3270646273a186c0b114060c3411f407180de01c486e485b829a06a400d85a8881b1b8c42d4399873205f4145801087330a34206435b86b60e620f6c35b03d902361ad808c854b0d6c152458986b61622224c35b089118261ad860890fb0d6c4a0424386b6090a251c35b09451cbe1ad872e8ea30d6c3a843a986b60ea21e5c35b07951f7e1ad87de820b0d6c082487786b621da073c35b01cd006e1ad801a832f0d6c0cb487586b625ca047c35b011d0c5e1ad831690e30d6c542486586b63d82362c35b0d89218e1ad8a7e90b70d6c8a6484386b63cca3adc35b0eb520f61ad8d008b6b0d6c2da483986b6334a416c35b1279206e1ad89fa901b0d6c794480186b6421a3f0c35b21551f761ad8fdc8fb70d6c810462786b6189a09dc35b02751f3e1ad88ae8a430d6c29047c986b622523dec35b111d1ebe1ad91f28f470d6c442478d86b621fa311c35b0c451e261ad887c8a3f0d6c28f476786b621c2077c35b01dd1d7e1ad88648e870d6c40646f186b6216a305c35b0c151b2e1ad88628cd70d6c365419f86b6067a2f9c6f10882296a2e4ce75104239ea135cd111a36329c318826a81170d6c045822e8b8f2edc2ca459b8b9224420a4c35b0291162e1a68c5889ef1574561430d829a179c3f090770352084a158c1310ec21d743a58753061a0ac2191c0b112da0c8a160c0b112da42940e882c1044a280c320907689eb21d441d44cb9f0a0fea257c56d20450f9e27a883c877f053c07d891f13150eae877838586b61b8c8b1860286ff0d6c2cf814d002a1b8c3ee8398855b289c2d685c4842f0d6c4388867042d0a0e66083e51991043e0878d1a8497181479c410f821e05f20fac1e70496096446641f183ce1df4497419586b6059c6428b530476218c34f417981d222d20adc7431e160f6478b4159925234a42e382851caa0f94732404b82b23544025903d1a8905660bc8d4b02b6353c0ac8cad0056163c79f8d530ac6012c6a290d70e461c9c37587d51ee243d429c817d0cee3db46a488451f8620b46a3417982b232b47c7858f02b23cfc6a98cad02b6353c1f185ef0e4a1bb45c2852f1795056e6a9815b0b1e056479f8cad00963514898817d0ca61f3c2cd4159809635146a9910b213215bc0be81591a8e194c0bc847b1a9a0dfc577417982fa354c6a7869d0cee2c5a0adc5f11a1905660258d4502b20cf2025c1951aa2354c0258d4b1a1a07f461e404b9a1a) (ReplayFast.packedGroup 6 0x1b5a023ccdb17c1010606285190a3601045bd845b126a1da43cc843901c603640238b64808300140204047969a43142d992908083156c0168395200e1dca002c0c508b604e2001c51b000a019c0238003072e1bac3b4804116f6321c1be820314bd01060338003072e1bac3b48047018a01042e88645020e0df437a846701d622d42cc4041820e0104039805100ce000c0238bb50ab605e2083c003008e019c237846d020e2e0a028c003008e14ac03383970dd61da4028855b0cda0e52028c00300ce0142039c003008e14ac03383970dd61da4062845708fa0e542ad8051976a2e0c3098c90808301cc062400380ce0014062851d0a3600d40288003190e17445da80d3090a03ac00a814f074e01042b88024829f019c0018051176a001464380470dd61da449a897708ce3242001c051000a031400184c922221bd2001c04722721bac3b48051000a03140018bad126a04e623391251905000e02391390dd61da41c7804722721bac3b48051126a119c09c83ad00062ca464a4051808e11bc08380670ad224d4467876902521bac61088f71cf22f12023c06709fa001461f86ab188a44e43bc8785078a01444bb8ba1008e2db43eb82991855011e27e8067188a44e40028c3f00a225dc5d0877f0dfa011c3e98a4880a313f40628005187e31040288b6d0c262e84039c03b221d014627e86ab00ce311489c87790f0a0f140028c3f01a600540ab805117420e4c39f405189fa001461f8067188a44e43bd87a70ef21e141e280511782157401781ee80a31aac06980350a36145c1d28051174211ac262812900e6082460b406780ce13f4623814f0a36145c1d18b8710aa2f1c47b877b0f4e061c5dc846f098a04a447043a389fa019c623814f030e2ee4237846c830f30b4062414f80ce0014644406789fa0014033814f187e13248c683e5054a320a0a7c06709fa031430d814f0d56000c26e818708fa23f41f28598830f06a41d883bd128e03120a7c0670352053c38581a9018a061c72686fe830f06a47be81a9002a00d4062856b0746281c1de8186875b2e9c0468bb0829f019c42a81a9000a031422b847d029e15848c683e508be2f0c018906511ed053e062847d08ae005401a84fd0a32145c5e08c4111ee1dec3bc87ad0f0a0f140ab814f07f613fc28083dd0cfa30ec61583f3105a05ac0b080ef189e2144406406789fa001406283ad00ce115c1e08c3f16da12142368ba0878315841e083e523190f0622b8005018a108c29583950ed21bac1e08b7b08fa2dfa22fc423018a2eb423e8bb088470314245848519050eb627e8005018a1aac26486450ac2000c30d83c109ba1bac3b487b9157e0f9437a8a470b31019e00280c5231a019c1ed83e50ac20eb41e086eb0ed2108c6418abf03da2eb2211c005075a0f043758769018a2afc0bc8c2d17610eb65bd8b7f011a2dd20bcc08d12ee108a033c0c50ad613f40028c3f16da011c1e0877f0ef21bf43c283c502f2019c1d28ba11492079c81143a581d61a7c8234067818a15ac060814d203e079c033417989fa2db427e8bc107821dfc395856301bf00ac41240038a3a146c2b083db0f0e000c3ba83a70ed24772002c005018a037c22b845908be0e941d680e302f23d740f68c4081bf001406f879b0eee23dc1d684fd0d562e845e0846d16da00d4069915889fb43d406243ad8f361ddc00280c51eba44e427e8c4481bf001428e85190a36037c0718439086e002406c85310c1a0eb43bf877b0de61e9c062851b0a2e130c294867b17422e5c2b7903d176a442c32b8b5917364a445c482a30d672e445c6467b818a12346008f4f0b664312294cb4d074b03148a98ba0800b147428c851b08b60e9421c8437000a19ea1d2c51d0a361e6c37787770ede0e941d3852922a905e6062858702f2166233dc0090a5a41941d3466d88de119c5d845b3818a146428d848b090a16ca309c46b08d916ce8768f7315fd15967ae8c3889fb23dc1e08bc110aa2db223ccf5d01890e5e89c83c11705038e30980e321590e3e22b8934839b156c1ca41079182433a062c107007a4704083803d0736041c1cb847b08f20e3c0e680c511d624145d88bb917461e444228ba688f30e3c083903d0f1e0312236c51b0a2e049c3df83c0872f0e3c083903d018a1e3c1c780c5140a1e843cc91f70f990e3e0e68107207a03141c7829b01ce30c21c7c38f020e03140bd845717e10e3e083838f0dd62b3c1cb43d992ee314a1cbc1cd020e21cc81e80c50a362dec6448c87222e3144422918102f6318c64184570f210e3e08381cd10e640f4391838f16f63e3c643438f959e041e0628107071e1e94469838f871e19b4062846d005a11e427e87ab0aca31bc1ec83968acb03148b4816f053630ca27ec10708da0e3c016866d08f203143598c94872f03142b283970ede1eb43b487750a32145c3d584fd18de19ec2d98c3304622f5223cc10708da0e3c01680c508f203145d887ab177111b60628c47020e31043c88c3b0cda11b48b4816f1e5d11b68e780c4871f19b400a8107018a0e3c6238c4116da19dc236879118760ec438391ce8f230f743c847078a32145c0a7815d02ce14043a187a90eea1e641e291f70e7e30fa236c38f020e246a1c7c0c508da0e3a1c9c04f009a1c1a1c7c66d020e03141c78c9516fe0e4c5d880330d67)) (q (ReplayFast.packedGroup 6 0x19a4518850a82ef33b433b8cea82e70134416415b912a181c9328ab882b3056c4184145828a0534823801f028a3e6a0a7c14d208d051601d85a11506053400a816f02ce0574313897f0d3e0264627823301d641847208227074104f660a87e5196a06f42ef412f881a18ea007c00f0c6a2432007c013001e187433390050ae609ec00f906b0465003e00780d1001e004c841812f0276187435b818b0386397c3e4412f8026051409e812f04650516068800e827b004c841813b9e922d12097c0132106053430e81c310c6447c3b382f5025a289c2db866a80bf017c1fd400f80261874007883d17d60ad4163819e801f187409d8013210605340e180af10be08cc17a8f4905f604bc123800e827715cc0588370825f007c136822e825b0adc15f82108027004c1a19126802704b4009863524f9004e009861d0c7a0d0c862847e825b3dcc1a18806820f26543e840138c3a0d0c13d80131065032643381e0814f029c06440e3846a02a42f240c59bca0a2c68e400380060d6205dc0030259023e34786890cd501ce10c8c750429019e205824a806700cc0178d0e80b73a2432d8d0880630a1c7f482fb077a00c410a8067013e0d3438a80a102c605b400a87431c9a0092018c067069a05b405082330e2a1984343868d0a12016c04f80150a7a0074039823b047a00c4378866b03a21aea039c1e10156023a033c8a3077a0d343308fe9017608cc73c82fb1e9201cc90083451f06019a039c8e91cf20bec17a840700e502ee05d83bd069a1bdc82488a30cc2027c09e8241216e09140bb8195218a23a42178f3902b102ee1a6805b077a1bdc824809f1fd222ca039c94d0532276202dc3bd069a027c7f4828700b608cc050916717a21bdc3ac90491ed6005417d82f51f3e32144ee8b3d04da3d2410a8433111101a60348e31119238da034c0691c1e0f8c708406987c21c3a02dc069050e016c7f482f505f60ef41a6809f002a1c5410a817102ce02840ae875f20fa41fc3604069850e198402d8fe905ea0bec1a6908f03a20d147c1823300cf4254546405b877a027c02d86e30c91016e04f84330cea228c483846280af142484a40519a1e344c1ed8d1c808332e42158040808f376c161404186fe1ffa018c23b027500a666c8218801f033410a400b816609f2004cead051a3922003c12f162227b427c8af6800b15ac3c485528007000c007800b00122e0c2c080c50ad60014003846f0b4e079c5b9400f80160014003846f001e049c66d8b60801f0014003846f0062146c28b8c7b0399002e0058005000e11bc00780510ba1003e31b8002801710fc001c00300122dc4002800708de019c0948c191d4e011c62b4009800a001c237812700cd001e00180c5000e43d461c400789fa1aac003863716d9001e27e8007188a00140938581018a15ac01486ab0292169c2f585ff0bfa311c0f3883f0f12154c2d685c50cea1122003c2031f1e13f4002812700521aac28e85190e461ca43ba86fb103e01a45e080070fca30ec1c085af188d00160628005001243d45d04009800a00240b3800b0189002600281c9018a0024005cf5d0cc61aaa004c0090076031428e851702de05c451686c5221e21f423c8c3f0d5631041fb8459166100260018565018900160028009018a1214075800b001e059c795400b818a121430d84510016005407591090076000c04180b7004a13bc02b846707b1003e06284850c361144005803b001e02140ae80a2801f0314242861b08a2002c00a803b033e15c4423400b81d600ec81c876b02ba059c04d88690242067a004c0050a32145c00483c3160d00260018ba30dea147428d8af107de2e9c57483db177100160018005174600243d98005175a000c5d180c500162ed42b585810b4e079c410400b800a2d642958bad08b60104005812b1735002e06285190a360df43b48f5b0f3210e407180d9172e4a4415182b30d6500260028bad08b6000c5d180c5029a2e4c0a48cdb1769001600180c50c561abc352851b0a2e003c2b48073017604ac083856b000a24d43b4876f0eea1e643d384c30cb21fdc02d87c3018205340a2800908963142004c003033a1ac428e85190d4a146c21c843700160024299817307022f845f285fb07de2bd20a2c14d018a15ac001844b0825016e00289350ed21e643ba80c5020e15ac01d80030a3a146428d801500b613242098439086e038c2c0800b01b214cc306858717ce3e541c08553218a231c26e405b802a0314083856b0076000c28c8517126a1da43cc814f18a2160402d8523028a2c1a0a7c5190a3610e421b80d90c1a03147cd83bd2075041e007803b018a147428c851b190e116c892893517ce1da43ba8799087210dc071800b01b214cc6078f951f360e0486289df142a31aa05dc00f029e02ec083414f829e06a406985d0829f053400180c517062dc40a4c56b089504e665a91831fc5041e0198003020e2e0c3228b710b02016c2918b750f022e1a02dc01700b5041e00190c100a6041c209405b802a411c02d8019007605740b3875a820f3dec0ab8393218102ee22d846709922dec6438c8303523dec05d407380660104264806708ae119c64181710291019e28d851718f624d2020c51b0a2e116c26285190a361e843d387990ede10dc2968394801f010401d800f1ef2132422d805199b6) (ReplayFast.packedGroup 6 0x434331803b02ce3e0c43e40bf829a3e2c119818d03321822020c041000a04e409b8583017e28ec7bf897e817f010405f85dd207e00144bf8b3b11560e6209cc0050bd102fe00285e90ad6001405f4041800a1774020813905aa006479a8136827300142ee814d0bc1010600285e9026e00142ee9023095e0af415f856b0cd601041118fd30465010659d80410f45045e0fe855d0b8d02360e4808d1a66045c898817c822f0234699903d039204e469c808d1a6634fc4088116811b35040e68cab11d2023434c8d0a839b04e469c82a5039334f40e48d331a820f9447441c99a7a072469b87831a8107260e4900f1f71072609c8d39207a34fc82c90f502fa045c220897e827304e4699903d1a7e04e4699840b0b1e072209ccd4107c223a208bc62b1a82045c6559099054a124a08bcd3b02fa045c69a9033108a34dc2d7905908ae34ec3078383007a155c3cc87210af233dc8dd8c15093610ec06c8138822f045c3e2923f1a1507264748d411a7234fc1f18d3d226205f42c78653043e34e2046c1c908ae073469983db07ca0f8469b8d3d1a72023474341cda2a605f20e4c4570c56416422b8d3308ca11cc1ed83e11a6e023469c41bd83f607a465241b781fe040448e418782f2061a0cec2cb000a425c32141959e2e19e478c41878722190a0c2c6870d1a19aa04dc1b720fe28b404d4179800a18120b9ce150e1238320b6c0e917f5058e002821482b740ec2b586e306d505160ee81f0825f04bc1fd85e7015638f2097c09f0cc605340a2830907f60fd40b183f1025e056c36181a9013a025c86d8963131a286414f8050828b058c097814482c704bc0ad814d132246ec35c81a910b616a48d981e702c625540e891bb0afa1b0c0494163818224346f68cbf09b637aa0adc14d203505160d4813d80360842097c14d251104860908884825b2c14027817281ef015459940a7966a11ac687405f80ba014c02f409392fe140c8ff8ff6809b0134204402794de029c47a400591d224342d08f71004e00c44bf8005029a00546278ab10c72024c605819d0511024e0ba816f24c5009e22b85a11ee200140f3814d1f62024c37187b51916009a049c14d06a23ec4049897f0b423dc40ad80050b3e005430388010aa603dc30a835f0f4625544ad40f788921ed2049c5a11ee2056c002859f029a0054373818f1002154c04987a306763eb2049c05b03560d24224402796e621e2002c5a11ee200141058aa3029a0054013803101420e4404c8093003213d41474093804a0bd44288ca90db601040f090b88083235c93e4027829a04b438a80a3004e08cc1a885a11ee203dc002820b032a2a8c2cf81e7025e1b9c177818f14c241c402082d507f606240c680930812128426f8f550a1e125422b8b73030e2a4a097c0f7000a082c0ca8aa30b42167c0a68015025e0a3c86187fb0aa61b6c223412f800a082c551859f029a005437181e106b504b6002820b046220241478195000a03dc2d08f7104622a8c2cf86e705de063c19d836f0e8e1f840968aa301ee16847b887e10f7a079c5b985ca825b053400a84570fda128c28886230cd2217207bc195029a3eaa020c14d002a0e1411e866a800b065455185a1000a11840208d9500820014551818f08c22b6c0a285a11ee2065409680f7163e16e438e40f7829a16847b88145025a167c00a80f70a1e111c220855310ba0c7c115823111da09bc23a412d8a2603de0ba880a808300140a285a11ee2053402084950fda0ed41384041800a2a8c0c78461028a06542d0814d01ee04bc0448f7103ce18e410e8c8b07a2134c282818504de0d3c02085c881ef2a8c0c784611ee205341398c8b0083214c59340058b420654551859f029a00542ff81c9039a01043c48005025a03dc0de8a310d262c1431f8211027a140c0f24041832a07340e481450b423dc4551814d002a12540b18385008208c4274927c82c706540e681c902c605160a6814510de04da0b1c5a11ee2065424a8179175504b60ca81cd039217fc2d08aa30b3e053400a855303de03de00a816302da05c438e80a1013216ec113866b07522b4c10888711086223409680f6839b17fc2d08aa30b3e053400a86230aa607340b1816d0e3a16ec113866b0752295443841cd954617fc0e481cd029a00542cf85a10c46154c0f7c1ef0b7e08f6334850e83df08c41138375051d073631185a10b3e053400a8a3110ba08c434b847d025d07262ff8aa3029a0a940448211003a0fec1f981c9099a462422286230e3a090c1a88b1f06be11520e4c21101121344335814d22e616847b8859f039208cc80a85bd0f123e820e4c14d003a00540ba823104860a5c287907b0a19065681e81cd032a082c55185a1025e07bc0e4879e83df167c0a680151462289c56881e18ff60a3a0e6c1951e5a07260a68fb1121a06760a6801501321b141c890b2832b05340ce886f1e5a05340ce886f0b4207240ca83b0839305340ce886f0391067609b8145033a07264a6829310d9067609b8145039206742d081cd112a1b8c3cf41cd826e0514551859f029a00542ff87e507f600147c283c7039a078484b828e83c32c141a881e5217635ea0e6caa3025d072609b81451e5906762d08231114e1e7a0cac0310f3d056e35c85fd0bb6056a0c3c14d002a17ac33a82ac82f316842cf814d002a)))) (q (q (q (ReplayFast.packedGroup 6 0xd438580cd01a6034404b839b1ee2115c29f87f1048e190407782c71d2a3a44531808c858f0824005823f051e1ec2160c46f01190afe5b98e10839301cc17d4041808204da08cc1c902310af60028218856b082c00d816d05ea24ac00790e6855b072456642a59aee09f2004c1c90011081e10388e88457019c21941ef800a0bea0efc45720ba1cea0cdd201051d0556670829f0095019e26a800b82aa102c0dd819b0346025c0058fb31cf2077c85b81ef145a0de4119824700ce1ad41158695064107be19d8067837605540cd81a305de019c8b2883483bf166c0aa400b801605520d1c40b029a0b74059896a8337055420581bb03ce002c16e415583de066c04f806722ca068c1778b0f13da20d40aa80fb06720cec583804b07fe027488041a3834607bc04f8067029a0b2c58789ed0b220ce40ef8aea83df019c8b28b108347068c8b2814d1629068e04f8067029a068c19c8a088347019c0dd814d03460cec1bc89a50d6a02740258be722020c820d1c1a3033507ae32e87190661068e0f581a3029a2bb20f5c14d13dd068e0a684fb156a03ec0d1814d0cba0cc438b88031ffe2c4a0efc5c30da218b40f591a50bee1a9c0ef41eb8c5a1ab435487c10d9d077e3ec867e83372604033c067013e239a033d16500ce066c0f5898703be25e20f5c3032449078603c896083bf05344c286c71305066e0dd840b012e166c13380b31f660b7473c90b700f20cec516854b0466091c4ee82fe80f3130455b4067a2ca053403392250982245c8f14067930e099c8f1404f826242fa026c28b194d00e62c9903a802f41bc026886f007242640268489002e1df4037809b0906013c2ac81990316182a027d099009a12243be806f013600e451682b5019a03443f88e8113fd0136026804f01a61b52027c01704f9013600b912b00ce0fec36a4017a21614e403c80172132034c5a4833d1efa013c02683d1059a25fa03cd10b0bce005c1fa877d0ade02ac317856f0ada02ac3618acf094a24da00bc03921ea066c36186b90d7e176c2f38f710ada077c00b807901562c6476b8b12802f005c6c785b5015a0ea40f041dfa13243d40cd8f710ada179c2ed847b0efa32e40558b191dae0b6c5a7419b8f2e00e4516910b0a72066c02981cd004a211c19e80b305fe034428f8fb8833728b46bb8e4d1d3905b62b58180809b014c026406b82da38cc07c856f00d634541458ddd137e004c64540f9833601ac07c8d14833701ac1528e0f165e066c73c81f116e5066e0358e0f165e066c4258b72833701ac68a8cc3024e2cbc707816d1c661be41458d911bba0a9430e81bf0ad6082c0ad901e82db01ac88240c383be1c7c179406b83360c2c01b8e2f033638cc3298e3102da04d4061855d00d6120c2448e2b1c5a183c8a087e70dda2e3c70d81eb1986014c1fe8f9701360cf20f5c0371c5e066c7198653018638c40b6806b091238b42418e2b0c1e450480387ea80d701ac0b6419b9eba05b601b813501862dcc707413583ce1df442540c38186383c233845b0269030e0618e3308d2117409ace2d12ee38aa061c4571fb500de09a8e2b006e116c22c81eb1c1d00de01b8e2d02da37c414a827f052238cc6ee8e010ad6122c061416d806e38b40b6856b091620ac0c0416d9d4e07bc7078cc3061636a44138d9104160acc0b6884f0336407a142c05d103907be01b81eba27a38b201bc0371d4e0ab401b839d1c1e15a409a8e2b198624d43b9872b03d638041428ddd211e037c6c841eb8ed21e642b580211bba45740f78e1a806f0e74707803703fe2dca01bcdf1055a15ac09a8e2b006e09fc1488ddd1c0203a430e8f4f173e100c1518f7310820f246c881eb0e62386a156c30b1c6604d41ce829b1c02138424780e9228d04d64bb8c2d1c660ab47168e310cee11a47078069126a1db43ea829b051a04d47008ddd13ee36fa156c483118903e607c82ad22510ad632587f0854b0a9468a42ad81f226fc1458ddd0043004c01042a5852637c20dbc1b713cd0a5e702828e84f723e4589825b159509e603e84b3011909c603e808c84db2a6454e84191535099e1928978849710843f842478c82033441c423d8b2609da020c041205506462b581698b060602092c56d030103960b4820d00b217340cc818b0322160c07282bd10723ea413c827510e2049431082231f0a48e20a0cdeb104237ca072c5cd02820e64072823c84870dec1b986b9129505060b485830ad6050211ec3991f2a3cf2071c0e31ed105a602c902b0b9a01042d4415f82be05a40cf423b8a8214e40c0411382260b0210fc767030107f62b681ef8b0206020f4c653029a2c4a0f1c8af11d1078626b917b17dd077643a883c839b442c29b913483930a542564187857e03c208dc11b10bd06062d38141800a168a09cc14d0b4a407c2b94111807a044205fcc150421010602085ff000a02fc0c090c90dce1adc2ee814d002a460c01e90db12c6205c0a0882f131a095420880a3030e37c205fc0050efa04dc02086b70b0604e418980050efa04dc02086b70b0604e405f890c827329144bf40bf800a1df409b8fbd000a1df409b805d152e010447482310476088c37186e70bfe053400a901317a20c54851826f12c60b7c42c4041800a177402080bf006e099a05fc041017e053409c80bd03c604da09ccf9d0082) (ReplayFast.packedGroup 6 0x20520bfc17f040e08ac215817f040e23a44bf86470c9e08dc24489a3199a0b3c1f080e7055908de008834304ed08ae284865111d205c4349848b06ee023494080fb18c22602103c17f203a18d4103814d11d210a41f78f7110d9081e0bf901d0c6a3dc4103419f9bf237ac6fa83e5061d05fe4bf864f0d6e4aa20b8c14d237d057619c815c80230e6414a801082cf11d44e28ec707aa3af2054c2350152224c0474163946613cc4de415d8da605fc3884145925615fc2be808e81ef079c0a240b78b863ba204dc01b012a0bea04ccfb100eb059c0ae80750c4e05bc516809900760b4c11b4099813201b403a820b02ce08243c6878b05e9026601b816f20e605bc1154075806e05bc03a8391045501d604c809f00da00dc0b78a2d02ce00ec03a86370d8a058c58e887c80eb026c01d807505e9026e04c809f00da00dc0b78a2d02e2059c01d907f05a621bc17a889d02c63a5a03ad10d12dd01b604f849d086600de121816f145a026c01b90b2807339f40354037806e01d4105803b02de059c0b8824320fe0de435c883b00620bbc8398a2d001608ec2c9803913461ff454680b71d3a3ce403640b782de28b40ae81670d8a1e5c447409b81321b1203ac16f02ce05c4121815d007602dc3a1809b00e902de01b82431f060852036c625139100de0b7816702e2090c83f8a2d00761df4123819f010601b405b88690d8a03dc01b824b12a6272403b8962806f00dc121816f145a067c01d816702e241fc43480b720e23ce2125c2f72176224201bc16f145a00ec0b38171048641fc0cf886900da020c3628247139201dc8398e7d006d067e0b3815d033e476c17b424782ce05740b7803b048e067c51682f701322142123c243090a05bc516803b01061b1418d4243807608de88685d724fa05bc01d88a91161007e00f8ec083d321ac432410b945a042a027c32d009d061e310818683c7002c75c412d815a04b20e6c02b0af5008e01187948387053473b41c187b618a20d9c56b0795055e01683ec824707ec7e7410580760412008c17d00220a041cc410b821632e208ec6e31116181c085c633230903e6278868281c3002c8d9408993c601f404440a3886601aa044c3bf011901c6205859b1aee2b82032c77d00920b2c0d48c1b00e2092c0324071859606a460d80d100de033441c885e80cb025c02482cb00ca08c426a844f00910196032877d00920b2c0d48c1b006a084c283807110a20b1436186b7247a034c0448091851e01aa044c0d3054901c6069877d00920b2c01281a90426141c032806f03ca4a3c1658955204a24ac13e916c80cb1df402482cb0352306c06880cd00e2090c4aa4025806a02241d881a9019a01bc06980d101c2306c10980250fe201945e88f6b01f2147c08e80b880cb141c03291751ed1019603285410a923a0c510809080cb00941e787cb1aee29f418040498efa00d402480890762033403780d301a201941048b5501c2042c3e780a28217002c077885f0a9a14fc89b8739051e01a443d40e181a2070c12340a380920ec4044877d00ca08245aa80d3035205340f380f9021601ac318899f01c233fc6e28dbb1b8200bc8f585ef177e1c8c49280a31b7903860708cf305163622070c6310af2048c8f5828b0e46377c6f285c101c2004487a8dd8824734740708d0f1ee243d4087410b809202241d8877d00ca08245aa800b051d028e3cc80a281f308c44ee40a3a22a10f424d84c7223a44d2032c0d101a601bc06681a9018202240f380351836009412387f101de2c6c0328b27011a15d48f587270e82021c2fa8e8b1d4a2dca043c26104be08d41284065a1ea0e62024c70b0efa00d403780d3010e178c452804907363dc429f83608093012406981a900c9021e024808680cb078c47480651e1e0f5477a408781a64a3c0d4814d1222078a024c70b0092021c05180d30efa079c70a8ab91211028e3be8049010e028c07c80d100de033447485f507aa220c42f86cb10722a4a07cc0d303ce03e409186811d0a115c08582c08247034c104800b051e469c19182311d9d028e04380d31e16021c3be80490146082474d40a38efa01bc066858f03ce084c0058e290bea0a3c11a8f931dc636b43ce8efc810f034c066814d00921df404380a30bde2bb413983e1124e0824005828f234e0c8c1188eb4814701bc74a8edf01f2082400584b111d20a3c7c98732810f0344069877d00de03340a68049014603e447485f107b6220c4c189ef10be1b2c07d8d5880931df402480870e160534066806f01a6034487a8f710a7e028c42f86cb107245b2051c3d71289021e043858f0efa0cf40e68f710a6e467c87a806101a2028c09180ab80160bd2043c087029a034c94790f501563c0c70e8f050bea194c58940ab8aee43d4069855d0b1e1df40f3806101460824005827d00d63c7c6da828f0ca608d40d940a3829a1fcc6fc8eaf1ea22c4a043cb05239901263be81e70382028c0558157010e3bf474d8dd1041204447148dad11b6012411b8d6d005e13da055c0d321ea3c2c7148f130bea07a2051c035039a0e6c7b885370a7e467c0518e2906260cf406980ab05fd07060e0833d1ee214fc01a839b039a014c06988a506c1028e029803522a2021c1c380a3114a1e520e0c77d006a0b1c0e08087014608c43f8801721ea0a72163c77d03ce)) (q (ReplayFast.packedGroup 6 0x17c40b78091146901167ae823100d60e746e982f9232a024478e8567016e1df467480450056037c06e872301023d6c78481cb17de0a8c04a8588816f3c7414a8e9e8123084c0c0821480a71c8c37585d48073008401c8135225602442a38053159e04d4038856d03ce06fc2c18dd701860acc44b8fef0c0d024601c80210122079c029813500e200fc2c185cd016e2722068c1fb00d502de07482b322021fd417881e88123008409a912b0a8d014e035820122560eea01ac035195d00e60f3877d00d607ec42581ff195e01c401ac29f19d9008603580350042212467181fb12b1008601c80211d0a082c02980350b0242dc93582450626088c6d3809119c6011411a81e700d601c47ec81cd0e463d6c0e582a31dd6244c8968d9881230bb48d7405380a6008601c8295052209fc7758eb700423952029c0391d0a01c477581730072014c0028e8500e202dc035809105de164c4d18da0812300144594053806a21243a78add12b100e63028035016e1ecc04882311d6e00e41118ee700d62e5402981e71dd2155c11a8ce30056073412e87250dda165c1b181e70a5e1a142e24091806a0c4c01c4053806a01ac4248a35040a338a01cc0391d6e014c1488e8480a700e475b805305323562029c0390e2a02dc03a90468073014c774803900d6024416580d10412066a068c2311b9a3b9c2ab81e700d6369c10a81430e4647ac024816f1ab10246742829304fe05646ac4053806a00e4364803500a602dc5a44039806a01ac3a781f1172a28d201ac06b007200d47738605172a2cb201ac039006a02dc03580d103ea0242068c03500d60a3c7288adb007200d40358b630efa338c4ac81f30126369a048ced9117d00e601a806b007200141ef828e807300e401a8090807303440f380351dba02dc03580391d0a083c1048b951dce114c6d38b6f0f8a1bac7d3849b1cf900e601a80b700d6062c19d8253059600d43e380b7007103460f38ee90ac601ac671802b038a1ca437d87231eb6034476e815f0462373421a8da7041609a4742415f83ce3ba467180d11d6e057c742807105363baa0afc5630056071439486fb04d23b72068c06b1dce338c76e8b950ce500d606882351dba02dc0b88e8502be1fe401a8e4d041a390c118818b85223ada0afce8503ce01ac671802b02bd05c60f38edd00d63ba42b1817119c6073439187251eb61bb4604923f1b4e082c77341719dba01ac7538e791dce2e548fe8da681a31df4671802b00d6034474281f91dba057e774856317020732068c2fb1dba01ac3be8ce31dd2158c0e687250dda48fc38f85a91dcd02de0b880d102be02dc035818b003601c40cd418b82be338c10c82110b0605b47428eeb025619544c2417182e2057c04f806f80de0606165804882e301ac7e380b7051d01be04f81a900de306c032415f80d61df467181fb029a28d471e8b94816f01ac0af877d19c607ec474800b029a28d48b28e85016e29420afc06b02be06a45ca817082bf002c8d986b71d0a02740dd909b1f92084404b862710e2011c1498d5882b33e5c72a413d835204f40388210828b0e7c573414193de22dc12d89d4823b088c338411991ca3e5c08c40ff81fe499a072cd1d1a323c9468740778e360a9a038c1410ad606045418581125601c44bf82bb00ee272c0c58fe705e901c611d8141145a15ac0c0857d125606cc07283fb028a0474474811100e104761fd856b030220ac4958141145a04720a2cea7029a002c2d4924f056905062b58145030104be01d860a81cb15ac0c08031125501c679c8fc302b101561aa8fd48083185c4b5401d8b06060400e820b08e2069a00ec1a70ada14e40de8041000a01540e8823111d23e147e1886d04e600740978fe480ab01c402a81bd12d101c60d38349051d01560de80e5034e01c429d8583213e050480e82c500aa07920a0c1a70ada06f402081e712ee0d24147814080ab01540af40418b520ef442a814d160a01020dec1a70692113a00ec6910d1600742168f85149d069e0d3853b041614e40388233151a074455441a78e2a069c1de81bd05f6459482387ee837b3cf40d3c0710a76466442b407191860d0c2c181bd1e8a1a7429c8cb9067e3b542d4828f043e069c038421f837e10cc06a80cf013a3a0c269814700ba221a0dec66706861a5a0d3c20b182a45147bf805d046608ec54688b90076202a0cec19d01c905de03e899d0119013e09882e1034e0ccc08a8265055e0da435086a30eae013a0b9c29f1ab1056e85084ea80e301c40354155883a0eba0a7ca2b029a2992066c17719cd029e59a80a71c2102fe1e480be80db3894127817280cb0334068885f01de019201bc06d000a0bdc11d871504660adc0ad81ef006e08bc2ff85fd11aa0c5a036c15b000a1d3481d806c806f1c540aa8037029d05560ad80050e9a40ec0f7814d043e1d3c42486d505120bec3738f6f0fc606f414c8154843f001449d41ef848617fc10f85dd000a08cc11181ef14c22a0c8cc806d8fde1c54002814d00da411a121c71f03dd087e0ad85dd0fc200147fe415b800a1d340ad821f07f5056e0a6801502b6222a10fc031029a1c540889047046608ec371821f0ad63b548c385b9151a3cc485b82850fdd087e11d821f1506199c85b8a8c846f053412480fb135d08ae7ac88fe840f106c2aa415f82be) (ReplayFast.packedGroup 6 0x46004802901a601cc0078029013e034c00480110392226c31d8457000e005c060864312c60b9408340118052002436182fb0c86007c820809d1aaa00a40738119046e0232003c00f0052034c205814d019e035404f812f008a004410c889b0c8628d451b8a43066e349404689b9000e170c01c862d08fa3aca008c14d0b52003c004861f2076011406780d5013e04bc0698211030e0042022c0090c3e003c01480d30ea20bec81d8072803f00a4007826f069e034c0a687510c8637a482980c680130204022854901aa033c04480f1001e027c014801f069e08c429c80e30a9a19bc1ae885f00be01742a88009001e0874022408181020226007809f0052007c1a78231019e0354022854d0cde0d7442f8097013a034c42887dd06222abc1618fe31291017e014800f069e034c2878a77029621dc0788521252d011600f82310052003c04f834f019e03540978017008a143c2898a77029622ec3ee809906ae03c2022c01f046200a4007809f069e033c06a801701a6053402e8fb9008a020443a805f037e23a4164806d0552006c3c5408180520bd202fc00f013e00a400f834f0462017406780d5025e025c04e801710a221d43ee8a4d028e076c0eb82ab10360a3c054405d829622ec33887dd013217b2022c0cf013e035409780171f720114474894d10da04a424c83cd12f90116007809f019e035409780170c76498c40d853f004602ac02f885e803f007c04f800f0052220200fc8e9001e027c06780d5025e012c014840b003e0b2c1c484251fda109a00fc0cf013e03540978029089e027c007802901a6102c1158044800f001c02e400f8052005c04a808105ea0bec04d800f012602dc04781850572075c00f81050fba022407984912129024e014808114aa0bd2007c0c30052020417a80b7037e025400780930c6a226487140938052020417d82f50d8602dc0ec809b012a053484a85850125030e014808105ea0254319861b12dd02de040802905f6025403880d30429026e040802905f60bd404a800f013502a600b80a700da2b9a02ec05d1fda12ca04dc96d1dda074404c89a88113025c04e80950102003c0478a2d0132203c3ee81d7028e2d72040c97f01520534014809b01020aa404a82870c86030c31a87010d8605fc1fd8887078e0a5a040c09b0052190c1438095010218d404480dd01a6053436c8a4281130a1c04d80290c86020404a840b09c2122c04683890fd24a02040c0290816020413c80890fd2138406e40a9813600a43218287012a102c05b896d015213840c28893010209e406187e8815302dc4b6809b0052190c1438095019a037404480a9112637a482083e8819b02dc4b6809b0052190c143809501a6053406186350152224c09c90412322031e51a8a292525030e014814d00fa05dc13c8a7b011a095c10340b7813600a43218287012a02dc0478185018608dc06382708187026c014864301ba0a1c06680c30119037600b8b2a819b205432f8232816f02544868635016d031e0148643029a08dc154808d090a108401d9171045102de0a6809b248202544868633016e0fea061c97901f6278a05bc319113102ae09084aa8137026c0699253012a0534055814922ed02ae06982188137025435b80d30d7a085c0b68218812b0254014844e812b24342c580292502025404d83270d3a1384205802911c61b8429387bb0eca4954328409b812a005c2058fed09c2126464c8f9a8133047c08d4095812a00c41c4409580620254331808c812b00a406987508123179c776408180fa023402ec0ff10fd01661418cc4805b00b41ca40298016135419d8be922ca016401480d308160864496805d1676258a02eca370982286a02cc0290016226a014c14d0b522434069801b005215ac8d986b90d6a409426a801700b2039c24c80e701a6006c00b8175163e059405f81c280b3034c00d80290ad6135400b80e70929006e038801a8053034c0a6800b0051014e2f39040808b261c48e896707ce260201fce3f053e347201ccea91bea17c47554017802e002c069875100722a8444f40398156005e069903d0432226c4ac40018002008401c8f5d02f6122401f84570906005c022839d0d3a01ac302829b1e3a3c7c2f88b14802f005c66f8ed11d9e368c7658ec90abe19dc307805900d607f40e680531d7d01667688cdf1e823b340ea81f6808b34b40ca403f807e05ec2418044807f00fc73c8f5d0036026201fcf5d19b9007e516885e8003008401c8001003e01647ae803f018d0166567897f1e763dcc1b7833b0f260d1c275404585ca258a01fc56d02d1007e567803f003e011402c890d091a208c0b783fd013607f4302806b010201741b7879313f101766ea897480b3011402c8a371142317202cca3700b2163402e848309121234022803f1e6e32d41dc83b7130a0fe40488b17203a008c27a4091819a04ac6024059890600fc00fca37037e140c4bf801f094a129c35b86bd0d86016427a8a4e8103024478c40459cf23d74156816f1025000601c8021073a00046d98f5d1b6e194c5678daf08ba2b3c6d7860f1b6a0e746d988231b6201ac8a085f115e5000602280810ca6157401f806b000217c47cb828d1cc900062bc8595022e1f140008f5b039e3124151828d0b3a08c46e34091851a398a040c0451eba3c7c1ce806b0c0a))) (q (q (ReplayFast.packedGroup 6 0x3c0f3877d249e027404b80010b3642dc7c28405219202e44e082271f723f8c327844d0951003e004801b0436003c033828f002200040588007013e053400e82cb0ca2007c0e38e7901ae068400c8267127e053c048820b064609b40128535022a0ac455a401d8012003c033828f0002053400e90b7061a25aa00ec009001e019c14788e9013a006c1128227145a00440008007013e053400c8267127e053c20280b90226074c3e5884704da1ebc16b8029043221640c8801d04dd006e004800f00ce006c147401fa16e006200dcf850031003e004800f051e00641188f848033166c00040118002014c2cd400f8012038435c800b0376001c0a6800103460d1c04b859b12ca0bfc05980d7003e1902004c01900120044007807b0722006c1ba87050676008401a861712fe25748014035829e367a010c6051136102c6cf401b8012006c1a9800e8037002401b801b0032003c004801106760dbc01081991f5e022a010c0090022003c1b7834900e201ec1c8812f006a0bdc3a681dd0071006e0048011001e01ec1c885eb04660dbc00d812f004218140c780710bb20bdc3a6812503ba45b41a5864d17fe172c2d88156806b0024008800f072228e48e4817d0c5a28da010c0090022003c1c8823306de006c097801900f61b9c010803500e217f40cb803983f62ffa01ac6e7180607c458280c880430024008800f06920cec1938391117e28e450f8a37239226cc0d281eb02c623a200dc00f0012006437383910036180c2ed80208037003c00480190dce0e44038801b1ede00865828b3280370024008800f04660d2419d807b0dce0e4420585fd06a23e543d18bff03f6367a00cc009001e1b9c00c8f471f3a132c11881ee80330024007837522de06341188f8a801f003c76980090022256412a9280801f002400888f51466095456340098032003c13d927f0011003e0078959237e09647fa401986c62b241288ff5003207440108223003608fc12083270326417a010c3631fea0944564801903a2096c13d80090972173c58140199fea096c0d8836304f60b8c56481e704a208d454e803500720ca4132800d168e2c543b0875d006200843a58753028243e485a83070032484c10d83131c8900d67fa825b04a2006c01a8335162900d680083430cce06240c9831d20c62fac34b401984c6096c16c8a9d21220d8c13d8251002a3ea4199925500361d8401c827704ea1d2c09890b50a86152429d801901da00d458183b71fad006e1b1804500360502022c25b04a2428457a8341027e308c05a866f07a62c24474842d02aa488a00dd09106c609ec17192550ec21d1412d825111862c54316838b16120474131801b05410086018800f00220a3c46182cb028200840044035a16e3e140e3821b21c22402010c0350072008408a8dab151d00e6556825b156900d646c88df009e237200dc0fb00110046007828f000a18140088f9f07f50046007828f0bba001400a83ab21de300c302840b051e35844bf801b006a004441a403588ee261200dd03f0446064c0cc8313100900464aa897f1ac222f40f080111fda130427084e5121a17cc5854011951e0034565400f801e0014267400f801e00e40228011001e23d454d8b0f156600d400d4045801e429c2d54039a11616aa008c981001f00442188f39001e429c8458039130626144ab896108ee09944c38031069224741968b19047a393a01cc00f214e270c0088f39001e422c03c81af022a0b442608b1311f200844f880311ac2197419780f911d1008607d832d01750046008800f21423e7c01a8021130100d60188834804323d454d8ab3161e006e1f589ec8023003c7c2821b216e071c8508f9f017a00844ab84ed12c20994008898521f2006c3a4891d0eaa0cb418340218042130447c4021801e3e7c85090790bce02f420f80110036056c1a486e50f7a10cc7d88d28803706e41a3886500ea10cc69440118e0a2fa4275400f8b56110c260870c8013259c4c1825b11590006008800701a200440308007018223a4004823100d6000401480210ad246c400d800f005a3ef40598fb3051d00b609e8214801f23a40088061000e00040148021018215a48d88f0307ca1ccc0078055099a208477f401b800e0c4c7f28f851e0649943994001800e000481e802116a21ca43b88569002224c401684bd146500060a68a350022001c035809f000200844d68b510e521dc449889b3005a115c07e807d1ae500061c680011ae6049c4984009829a002400d8a350b5200960038b18803700244748097013a00440308007018200a403580210ad22d448d887230e4e3afc3cc8741004a006c09e8581017e08cc0b38fe3093616f41e880d902da131c2268ed11d1e3b22012cb19010d0026004802500ce027c191828e805343d481e872e804b001c008809f0012018484d8067051e28a480083368023001c0088021000243d401a800700423dc429f809f015a0192008c0170021007e0778024802f027c037877c80230044003801703fe01c44254017800e2d44393874100220534060806b002e021c677856b1421005e0388cef010d00460038ced00220a7c6578f97199d0046676829b19bd003e00380c123623c02004c06b000f25fc069802900121b0c00786b700221f843a8801f24a6001c00b8121121a041424a401f9c7a) (ReplayFast.packedGroup 6 0xe000800300ea002c038800502ea2964018816102d61264573800f00da01a41f987df105a06745178afb15fa18b450c400ba07a000c0ba807520b243d4249800b002a20a40014015842a03d40d5400b825a0082001c017005a000c004801b001640f47b882150a762e2487a81aa80170024016800b018a007400d80148017000c00d801d001200b400a800a803b002400180711df2082c016801b03ce01c439a8b7300390056016800303ce002410a801510f22dcc39a8b7308ae24241f289eb245e346200ac02d0012000c0f3801701ea455c71a8b73092d002e0f38017059638545b98049045a455c10a400380121df40168017002a008c00180270c6200cc0e287290ee2002c00f9157136609ac080893510f1009e00a8023005a000c3be82310a2a007e318801d13d6329c67983051a3500766608d8d15021a6a005c7351c2624d46608d0f2296385a001c023002a007c270877d005a08c401d803d090e01fc0138515236e000c653817d19e6346c0158400800718c419382cb005e47ac66587230052102c00589b3109a284c0d28077003a000c51181310676287a014c06b0c0a28d43188127007e1a6c2f78d92804f008c3be801f007a121c00a802d1ee226cc0878f991332335c07d8416804740f400a802d00e2240c01981c50e521dc439a8935092d00560118017005a1df400a807103e2455c12680290099007e3be802d0462005c0118009004e007c01d8083002a01c40f880f7057200e41b782fa802b3e641018014803f00a402c8ca7003e0a2c7cc8cbd00e2127a014c203002a01c40f89157133d005600a8999103a06aa013c009005a009c05382bf014e03940b18932804f00243be802d0462009c01d803d010a077c01a816313c628f4014848109b228fc2738a4080533e64481802b038a1c9c3ea80291a3a05f41d98cfe806b00b4004803b00fe08c400b8d191b8638dc2b1828b23d63784391873704420bf47fc88071fa10006000803480770004081403980020b9a016c0011f61009e0008bee80470004582402180022d2200bc00106a1002e00088be800f176c30c4001829a46fc000859b0166005c00391a10046002c000814d127e008457586dd000225e4292815313c50086011800b000224641658009064a242c3ae873d0ec61c5c36f8419013e009c53785d3029a00047e68325035a0082013c14d0002027c7e6800900a63e14559890f04620cac1f18e0880430084559832b0262009a010c14d00023f34192802d06860082016c0170012008c0058233043608e40e3802d05f5009e1c48150804b046460540238046000400b8007029a13540dd8fc91f660d1c84d837b012e02cc057809d0d6e103c4f280fb004a011c04682e9218d00960008017029a21c43ed8040804700040a691bf013e099c7e6893f0dbe008c0128aeb0a4a054a012c14d237e1b7c000809f1f9a099c20c83890a9e054c0468133026213847cd8b07156603ac87640238002053449f82e104cd008621281528037005c3854019801a46fa00aca191f320a7c0914011802a0e440084015801a00240008015146623d4587807b1302018c25c8b010c9e0e24653890d0076008c084401591ce004400a8019001e00242ed861912f205744c38705069200da00cc015001a000403d8009098228dc03180fb194e00ec08480eb113d00560008ff480234a0400883630027003417d4011801a0044004800100f628cc47a898105d640ba008c00900361fa42708019001a000400a8011006200842ee90b10a8a1bdc00982ab24f90086371866b0cca00e2008c01b0032193c4c687130021006e1b1800d0c8500666b08363001a0024321841511d1004601884b6801b00841b1844f000a0534004800d0022181420580191102013c3b1801b1f6a23d438d89ec803710944744019801a00446b080050c0a102c0108363089e002400c8b0f082a2bba00cc00d00321ad436680050c0a102c0108363089e0534004801b03620db43b0874b004a02940c1810d0e5a071c7938a9b082a2a62012c021001a00643668363089e00240d8836d0ec61c0c00286050816032c0309200801b010c006401b91ea18b425a801b18aa1844478400d808a05340108363089e0094193804f0ec61edc0028341069a300c01381b5001a012c40b801b11f645fc87288f2801b06d45398a6b14ea295c25d90e5001a29a453690a314a5012e3b1870320cd009e0108363097e05342278026808b00940bc840b064e00841b1844f000a053400484bf0c921b8c47484251f6a009a01cc4e311d100960f3814d0012011401281111752115c01c4025808a0014012800900420d8c2278de902f2079c2f58075009618046ff86370276016a022c179046600148778c030e2a00841b1804500a22204050881900aa04ec15e40558c6e17e2028c005180605e40108363029a00240189019209220dc088810b07e207b456081b700a101160108363151a273c02288bc809f00241b38365036223e2022c83700ae4062013c009004d0086940814d0041010e002840b0c0900e603e81b7009500d657080a28053049c4bc40258012381a010c00506a5007e2488144801f166c1fd800e803b010c06d86e8803723e447a84bb11dd00660029030802300144fa400f80d60026004800f03ce0044147800b03c6226a008c009000e)) (q (ReplayFast.packedGroup 2 0x1c01b8004800f0024003800e8013004c002c009026e00142c1816d00490016302840b21de001409b890d08ae00342f58009002222ac54b8deb1bf225fc0e0849b094a29146f7819f0a8244da002c009207a218481e803d001a28dc41989888003002400040038012000c0008605081617ac008801905ed) (ReplayFast.packedGroup 0 0x8003001a1df2001c0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26939 : (runProg 6 (evenMask 217) (s26939,get4 s26939 0) p26939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h44 h70 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s26939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z985 18),Z5177,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2024,Z6411,Z2024,Z2024⟩,⟨(R Z2906 u118 118),(R Z7515 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1291 26),(R Z5497 u124 124),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2170,Z6651,Z2170,Z2170⟩,⟨Z3200,Z7642,Z3200,Z3200⟩⟩,⟨⟨(R u26 Z478 26),(R Z4881 u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1464,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1464,Z1464⟩,⟨Z2371,Z7069,Z2371,Z2371⟩,⟨Z3395,Z7778,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6018,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z7169,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4022,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5254 u112 112),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2051 u36 36),Z6483,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2953 113),(R Z7539 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),Z4698,(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨(R u26 Z1311 26),(R (R Z5623 u102 102) u124 124),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2229,(R Z6710 u118 118),Z2229,Z2229⟩,⟨(R u63 Z3232 63),(R Z7671 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4915 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,(R (R Z5803 u102 102) u112 112),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7095,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3465,Z7841,Z3465,Z3465⟩⟩,⟨⟨Z758,(R Z5044 u76 76),Z758,Z758⟩,⟨(R Z1763 u102 102),Z6131,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2686,(R Z7341 u118 118),Z2686,Z2686⟩,Z3725⟩⟩,⟨⟨⟨Z88,(R (R Z4150 u36 36) u100 100),Z88,Z88⟩,⟨(R Z1177 u88 88),(R (R Z5281 u102 102) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2110,Z6555,Z2110,Z2110⟩,⟨(R (R Z3017 u90 90) u124 124),Z7567,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z353,(R Z4775 u102 102),Z353,Z353⟩,⟨Z1388,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1388,Z1388⟩,⟨(R u44 Z2261 44),(R Z6796 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3256 127),Z7705,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4955 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1534 86),(R (R Z5858 u112 112) u124 124),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),(R Z7116 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5091,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1892,Z6255,Z1892,Z1892⟩,⟨Z2755,(R Z7405 u88 88),Z2755,Z2755⟩,Z3773⟩⟩,⟨⟨⟨Z141,Z4470,Z141,Z141⟩,⟨(R Z1208 u22 22),Z5461,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2144,Z6603,Z2144,Z2144⟩,⟨(R u127 Z3151 127),Z7611,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4850 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1406 26),(R Z5750 u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2348,Z6838,Z2348,Z2348⟩,⟨(R u63 Z3274 63),Z7745,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u70 Z705 70),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5975 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R Z7135 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3616⟩,⟨⟨Z966,Z5147,Z966,Z966⟩,⟨Z1936,(R Z6367 u88 88),Z1936,Z1936⟩,⟨(R u127 Z2847 127),(R Z7497 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1004,(R Z5187 u112 112),Z1004,Z1004⟩,⟨Z2029,Z6434,Z2029,Z2029⟩,⟨(R Z2910 u88 88),(R (R Z7520 u88 88) u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4586 u36 36) u100 100),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u26 Z1295 26),(R Z5506 u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2180,(R Z6667 u118 118),Z2180,Z2180⟩,⟨Z3210,Z7648,Z3210,Z3210⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4896 u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1469,(R (R Z5780 u36 36) u100 100),Z1469,Z1469⟩,⟨Z2393,(R Z7082 u88 88),Z2393,Z2393⟩,⟨Z3415,Z7800,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5021 u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6026,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R Z7307 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4038,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1057 86),Z5267,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6491,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2961,(R (R Z7544 u88 88) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),(R Z4738 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1356,(R Z5650 u124 124),Z1356,Z1356⟩,⟨(R Z2238 u108 108),Z6735,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3238 63),Z7682,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4920 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u26 Z1501 26),(R (R Z5811 u102 102) u112 112),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2509 49),Z7100,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3495⟩,⟨⟨(R u15 Z762 15),(R (R Z5053 u76 76) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),Z6143,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2698 u100 100) u124 124),Z7359,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4210,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1187,(R Z5294 u112 112),Z1187,Z1187⟩,⟨Z2116,Z6566,Z2116,Z2116⟩,⟨(R u127 Z3057 127),Z7574,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z377 u6 6),(R Z4782 u124 124),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1393,(R (R Z5714 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2303,(R (R Z6804 u88 88) u118 118),Z2303,Z2303⟩,⟨(R u127 Z3261 127),Z7712,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4959 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1541 86),(R (R Z5869 u112 112) u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2534 113),Z7120,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3574⟩,⟨⟨Z922,Z5116,Z922,Z922⟩,⟨Z1912,Z6291,Z1912,Z1912⟩,⟨(R Z2777 u22 22),Z7422,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3795⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4502,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u26 Z1242 26),(R (R Z5466 u36 36) u100 100),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u44 Z2148 44),Z6618,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3162 127),Z7622,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4858,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1410 26),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2358,Z6866,Z2358,Z2358⟩,⟨Z3317,(R Z7752 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z709,(R (R Z5003 u76 76) u102 102),Z709,Z709⟩,⟨Z1629,Z5983,Z1629,Z1629⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7148,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3632⟩,⟨⟨(R u18 Z971 18),(R (R Z5151 u36 36) u100 100),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1978,(R Z6378 u88 88),Z1978,Z1978⟩,⟨Z2855,(R Z7501 u88 88),Z2855,Z2855⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3978,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5211,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2034,(R Z6442 u118 118),Z2034,Z2034⟩,⟨(R u49 Z2921 49),(R Z7527 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4618 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z5599 u102 102),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R Z2184 u108 108),Z6691,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3219,Z7652,Z3219,Z3219⟩⟩,⟨⟨(R Z510 u90 90),Z4902,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1479,(R (R (R Z5785 u36 36) u100 100) u112 112),Z1479,Z1479⟩,⟨(R Z2399 u102 102),(R Z7086 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3451,Z7816,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5026 u76 76) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1734 u36 36),(R Z6114 u88 88),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2665,(R Z7313 u88 88),Z2665,Z2665⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 (R u70 Z1110 70) 86),(R (R Z5271 u36 36) u100 100),(R u86 (R u70 Z1110 70) 86),(R u86 (R u70 Z1110 70) 86)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6523,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2986,(R (R Z7550 u88 88) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4747 u76 76) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,Z5660,Z1366,Z1366⟩,⟨(R u44 Z2245 44),Z6745,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3244 63),Z7686,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R Z5819 u112 112),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z7107,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3505⟩,⟨⟨(R u15 Z766 15),Z5062,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,Z6155,Z1809,Z1809⟩,⟨(R u49 Z2707 49),Z7379,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4330 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1191,(R Z5312 u124 124),Z1191,Z1191⟩,⟨Z2133,Z6579,Z2133,Z2133⟩,⟨(R Z3068 u124 124),Z7584,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4809 u112 112),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u26 Z1397 26),(R Z5722 u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2329,Z6817,Z2329,Z2329⟩,⟨(R u63 Z3266 63),Z7717,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4964 u76 76) u124 124),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1553,Z5883,Z1553,Z1553⟩,⟨(R u113 Z2538 113),Z7125,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3579⟩,⟨⟨Z948,(R Z5129 u102 102),Z948,Z948⟩,⟨(R Z1922 u102 102),Z6338,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),(R Z7466 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3810⟩⟩,⟨⟨⟨Z179,(R Z4538 u112 112),Z179,Z179⟩,⟨Z1277,(R (R Z5470 u36 36) u100 100),Z1277,Z1277⟩,⟨(R u44 Z2152 44),Z6626,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3166 127),Z7631,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4862 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5762 u36 36) u100 100),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2362,Z6882,Z2362,Z2362⟩,⟨Z3327,Z7763,Z3327,Z3327⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z5008 u76 76) u112 112),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1645,Z5995,Z1645,Z1645⟩,⟨(R (R Z2593 u82 82) u118 118),Z7155,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3639⟩,⟨⟨Z975,(R (R (R Z5155 u36 36) u100 100) u124 124),Z975,Z975⟩,⟨Z2006,(R Z6391 u88 88),Z2006,Z2006⟩,⟨Z2872,(R Z7505 u88 88),Z2872,Z2872⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4010 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5237 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2044,Z6459,Z2044,Z2044⟩,⟨(R u113 Z2943 113),(R Z7531 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),Z4646,(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R (R Z5608 u36 36) u100 100) u102 102),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R Z2188 u108 108),(R Z6702 u118 118),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3226,Z7664,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z531 15),(R Z4908 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R (R Z5794 u102 102) u124 124),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7091 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3458,Z7829,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z751 79),(R Z5033 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6122,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2671 u36 36),Z7332,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4082 u36 36) u76 76) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1151,(R (R Z5276 u36 36) u100 100),Z1151,Z1151⟩,⟨Z2105,Z6535,Z2105,Z2105⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7563 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4766 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,(R (R Z5671 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u44 Z2252 44),Z6772,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3250 127),Z7693,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4934 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1519 26),(R Z5839 u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2526 113),Z7111,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3519⟩,⟨⟨(R u79 Z787 79),(R Z5069 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1815 u100 100),(R Z6163 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),Z7396,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4434 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1201,(R Z5450 u112 112),Z1201,Z1201⟩,⟨(R u44 Z2137 44),(R Z6594 u118 118),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3093,(R Z7595 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z406,(R (R Z4828 u36 36) u100 100),Z406,Z406⟩,⟨Z1401,(R Z5741 u124 124),Z1401,Z1401⟩,⟨Z2343,Z6826,Z2343,Z2343⟩,⟨(R u63 Z3270 63),(R Z7730 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4982 u76 76) u102 102),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5959,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z7130,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3596⟩,⟨⟨Z952,Z5141,Z952,Z952⟩,⟨Z1929,(R Z6350 u88 88),Z1929,Z1929⟩,⟨(R u127 Z2837 127),(R Z7491 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4550,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1285 u90 90),(R (R Z5477 u102 102) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2156,Z6639,Z2156,Z2156⟩,⟨Z3195,Z7636,Z3195,Z3195⟩⟩,⟨⟨Z459,(R (R (R Z4866 u36 36) u100 100) u124 124),Z459,Z459⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z5771 u36 36) u100 100),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2367,Z7057,Z2367,Z2367⟩,⟨Z3352,(R Z7768 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1656 u88 88),Z6006,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2598 49),Z7160,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3645⟩,⟨⟨(R u18 Z981 18),(R (R Z5163 u102 102) u124 124),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z2015,(R Z6399 u88 88),Z2015,Z2015⟩,⟨Z2883,(R (R Z7510 u88 88) u118 118),Z2883,Z2883⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z986 18),(R Z5179 u112 112),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2025,Z6414,Z2025,Z2025⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7516 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4578 u36 36) u100 100),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1292 26),(R Z5503 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2171,Z6659,Z2171,Z2171⟩,⟨Z3201,Z7644,Z3201,Z3201⟩⟩,⟨⟨Z481,(R Z4887 u124 124),Z481,Z481⟩,⟨Z1465,(R (R Z5776 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2380,Z7071,Z2380,Z2380⟩,⟨Z3397,(R Z7780 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6019,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z7170 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1051 86),(R (R Z5258 u36 36) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2052 u36 36),(R Z6486 u118 118),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u113 Z2955 113),(R Z7540 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R Z4710 u112 112),(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨Z1341,(R Z5639 u112 112),Z1341,Z1341⟩,⟨Z2235,(R Z6711 u118 118),Z2235,Z2235⟩,⟨(R u63 Z3233 63),Z7672,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4917 u76 76) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,(R (R Z5805 u102 102) u124 124),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7096,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3488,Z7850,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5045 u76 76) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,Z6135,Z1765,Z1765⟩,⟨(R (R Z2694 u100 100) u124 124),Z7346,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4158,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1179 u88 88),(R (R Z5283 u102 102) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2112,Z6558,Z2112,Z2112⟩,⟨(R u63 Z3025 63),Z7568,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z359,Z4776,Z359,Z359⟩,⟨Z1389,(R (R Z5710 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6799 u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3257 127),Z7708,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1535 86),(R Z5859 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z7117,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3563⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5098 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1893,Z6279,Z1893,Z1893⟩,⟨Z2767,(R Z7407 u88 88),Z2767,Z2767⟩,Z3774⟩⟩,⟨⟨⟨Z158,(R (R Z4474 u36 36) u100 100),Z158,Z158⟩,⟨Z1235,(R Z5462 u124 124),Z1235,Z1235⟩,⟨Z2145,Z6607,Z2145,Z2145⟩,⟨(R u127 Z3152 127),Z7614,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4855 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1407 26),Z5751,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2350,Z6841,Z2350,Z2350⟩,⟨(R u127 Z3292 127),(R Z7746 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4998 u76 76) u112 112),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7136,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3618⟩,⟨⟨Z967,(R (R (R Z5148 u36 36) u100 100) u102 102),Z967,Z967⟩,⟨Z1938,(R Z6370 u88 88),Z1938,Z1938⟩,⟨(R u127 Z2849 127),(R Z7498 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1005,(R (R Z5188 u112 112) u124 124),Z1005,Z1005⟩,⟨Z2030,Z6435,Z2030,Z2030⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7521 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4590 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z5507,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2181,Z6670,Z2181,Z2181⟩,⟨Z3213,Z7649,Z3213,Z3213⟩⟩,⟨⟨(R Z507 u76 76),(R Z4898 u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1470,(R (R (R Z5781 u36 36) u100 100) u124 124),Z1470,Z1470⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7083 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3418,(R Z7801 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5022 u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6027,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z7308 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4042 u124 124),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u86 Z1058 86),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6495,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2965,(R Z7546 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),(R Z4740 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1362,(R Z5652 u124 124),Z1362,Z1362⟩,⟨(R Z2240 u108 108),Z6736,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3239 63),(R Z7683 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4922 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1503,(R (R (R Z5812 u102 102) u112 112) u124 124),Z1503,Z1503⟩,⟨(R u49 Z2510 49),Z7104,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3496⟩,⟨⟨(R u15 Z763 15),(R (R Z5054 u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1789 u36 36),Z6146,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2699 u100 100) u124 124),Z7363,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3745⟩⟩,⟨⟨⟨Z113,(R (R Z4214 u36 36) u100 100),Z113,Z113⟩,⟨Z1188,(R Z5307 u112 112),Z1188,Z1188⟩,⟨Z2119,Z6567,Z2119,Z2119⟩,⟨(R u127 Z3061 127),(R Z7576 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z378,Z4802,Z378,Z378⟩,⟨Z1394,(R (R (R Z5715 u36 36) u100 100) u124 124),Z1394,Z1394⟩,⟨Z2304,(R Z6805 u88 88),Z2304,Z2304⟩,⟨(R u127 Z3263 127),Z7714,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4960 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1542,(R Z5870 u112 112),Z1542,Z1542⟩,⟨(R u113 Z2535 113),Z7121,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3575⟩,⟨⟨(R Z938 u17 17),(R Z5125 u124 124),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R Z1918 u102 102),Z6302,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2778 u22 22),Z7427,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3797⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4514 u36 36) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1248,(R (R Z5467 u36 36) u100 100),Z1248,Z1248⟩,⟨(R u44 Z2149 44),Z6619,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3163 127),Z7627,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112),Z1411,Z1411⟩,⟨Z2359,(R Z6867 u118 118),Z2359,Z2359⟩,⟨Z3318,Z7753,Z3318,Z3318⟩⟩,⟨⟨(R u70 Z711 70),(R Z5004 u76 76),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1630,Z5990,Z1630,Z1630⟩,⟨(R u113 Z2569 113),Z7149,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3633⟩,⟨⟨(R u18 Z972 18),(R (R Z5152 u36 36) u100 100),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2001,(R Z6386 u88 88),Z2001,Z2001⟩,⟨Z2859,(R Z7502 u88 88),Z2859,Z2859⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5212 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2038,Z6446,Z2038,Z2038⟩,⟨(R u49 Z2932 49),(R Z7528 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4630,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5604 u112 112),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R Z2185 u108 108),(R Z6694 u118 118),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3222,Z7653,Z3222,Z3222⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4903 u124 124),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1480,(R (R (R Z5786 u36 36) u100 100) u124 124),Z1480,Z1480⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7087 u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3452,(R Z7817 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5027 u76 76) u102 102) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1735 u36 36),(R Z6115 u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2668 u36 36),(R Z7317 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3691⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4071 u76 76),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R Z5273 u36 36) u100 100) u112 112),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6527 u118 118),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2997,(R Z7551 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z335 79),(R Z4748 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1369,Z1369⟩,⟨(R u44 Z2246 44),Z6747,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3247 63),(R Z7687 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4928 u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1512 26),(R Z5824 u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2518 49),Z7108,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3506⟩,⟨⟨(R u15 Z767 15),(R (R Z5063 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),Z6158,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),Z7380,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4362 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1192,(R (R Z5433 u36 36) u100 100),Z1192,Z1192⟩,⟨Z2134,Z6587,Z2134,Z2134⟩,⟨(R u44 Z3085 44),Z7587,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u70 Z392 70),Z4810,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u26 Z1398 26),(R (R Z5723 u102 102) u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2330,Z6818,Z2330,Z2330⟩,⟨(R u63 Z3267 63),Z7727,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4965 u76 76),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5915,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R Z7126 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3589⟩,⟨⟨Z949,Z5137,Z949,Z949⟩,⟨Z1923,(R Z6342 u118 118),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z7471,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3811⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4539 u112 112),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1280,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1280,Z1280⟩,⟨Z2153,Z6627,Z2153,Z2153⟩,⟨Z3175,(R Z7632 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4863 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R (R Z5764 u36 36) u100 100) u112 112),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2363,(R Z7054 u88 88),Z2363,Z2363⟩,⟨Z3328,Z7765,Z3328,Z3328⟩⟩,⟨⟨Z716,(R Z5009 u76 76),Z716,Z716⟩,⟨(R Z1653 u88 88),Z5998,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,(R Z7156 u118 118),Z2594,Z2594⟩,Z3641⟩,⟨⟨Z976,(R (R Z5156 u36 36) u100 100),Z976,Z976⟩,⟨Z2007,(R (R Z6394 u88 88) u118 118),Z2007,Z2007⟩,⟨Z2875,(R Z7506 u88 88),Z2875,Z2875⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4012 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5243 u112 112),Z1023,Z1023⟩,⟨Z2045,Z6478,Z2045,Z2045⟩,⟨(R u113 Z2946 113),(R Z7532 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4658 u112 112),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2189,(R Z6703 u118 118),Z2189,Z2189⟩,⟨(R Z3227 u118 118),(R Z7665 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4910 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R (R Z5798 u102 102) u112 112),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7092 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3460,(R Z7830 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5038 u76 76) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6123,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2672 u36 36),Z7333,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3699⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1167,(R Z5277 u102 102),Z1167,Z1167⟩,⟨Z2107,Z6539,Z2107,Z2107⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z7564 u88 88) u118 118),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4769,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,(R Z5694 u112 112),Z1376,Z1376⟩,⟨(R u44 Z2254 44),Z6776,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3252 127),Z7694,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4936 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1528 86),(R Z5841 u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2527 113),Z7112,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3525⟩,⟨⟨(R u79 Z792 79),Z5070,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,Z6166,Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z7398 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4438,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1202,(R (R Z5454 u36 36) u100 100),Z1202,Z1202⟩,⟨(R u44 Z2138 44),(R Z6595 u118 118),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3127 63),Z7596,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4836 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,(R Z5747 u112 112),Z1402,Z1402⟩,⟨Z2344,(R Z6827 u118 118),Z2344,Z2344⟩,⟨(R u63 Z3271 63),Z7731,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4987 u76 76) u112 112),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5967,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),Z7131,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3613⟩,⟨⟨Z960,(R Z5144 u112 112),Z960,Z960⟩,⟨Z1930,(R Z6354 u88 88),Z1930,Z1930⟩,⟨(R u127 Z2840 127),(R Z7493 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4554 u36 36) u100 100) u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1286 u90 90),(R Z5478 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2167,Z6642,Z2167,Z2167⟩,⟨Z3196,Z7637,Z3196,Z3196⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4867 u36 36) u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z5772 u36 36) u100 100) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2368,Z7065,Z2368,Z2368⟩,⟨Z3357,Z7769,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1657 u88 88),Z6007,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),Z7162,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3647⟩,⟨⟨(R u18 Z982 18),(R Z5164 u102 102),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2016,Z6402,Z2016,Z2016⟩,⟨Z2884,(R Z7511 u88 88),Z2884,Z2884⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R Z5181 u124 124),Z989,Z989⟩,⟨Z2027,Z6418,Z2027,Z2027⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7518 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5504 u112 112) u124 124),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2172,Z6662,Z2172,Z2172⟩,⟨Z3203,Z7645,Z3203,Z3203⟩⟩,⟨⟨Z492,(R Z4890 u112 112),Z492,Z492⟩,⟨Z1467,(R (R (R Z5777 u36 36) u100 100) u124 124),Z1467,Z1467⟩,⟨Z2381,Z7079,Z2381,Z2381⟩,⟨Z3412,(R Z7796 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6022 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z7171,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4030,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1052 86),Z5265,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2055 u36 36),(R Z6487 u118 118),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2956 113),(R Z7542 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,(R (R Z4714 u112 112) u124 124),Z300,Z300⟩,⟨Z1343,(R Z5647 u112 112),Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z6732,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3235 63),Z7675,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4918 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1499,(R (R Z5807 u102 102) u112 112),Z1499,Z1499⟩,⟨(R u44 Z2465 44),Z7097,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3489,(R Z7851 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5051 u76 76) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),Z6138,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2695 u124 124),Z7352,(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4175 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1180 u88 88),(R Z5288 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2113,Z6559,Z2113,Z2113⟩,⟨(R u63 Z3037 63),Z7569,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z372,(R Z4780 u112 112),Z372,Z372⟩,⟨Z1390,(R (R Z5711 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6802 u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3259 127),Z7709,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4957 u76 76) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1536,(R Z5860 u124 124),Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z7118,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3566⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z5099,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1897,Z6283,Z1897,Z1897⟩,⟨(R Z2775 u22 22),(R (R Z7409 u88 88) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3793⟩⟩,⟨⟨⟨Z162,Z4482,Z162,Z162⟩,⟨(R u26 Z1236 26),Z5463,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2146,Z6614,Z2146,Z2146⟩,⟨(R u127 Z3153 127),(R Z7616 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4856,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1408 26),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2351,Z6860,Z2351,Z2351⟩,⟨(R u127 Z3294 127),Z7750,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z707,(R Z4999 u76 76),Z707,Z707⟩,⟨Z1627,Z5979,Z1627,Z1627⟩,⟨(R u49 Z2549 49),Z7142,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3619⟩,⟨⟨Z969,(R (R Z5149 u36 36) u100 100),Z969,Z969⟩,⟨Z1941,(R Z6371 u88 88),Z1941,Z1941⟩,⟨(R u127 Z2850 127),(R (R Z7499 u88 88) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3886,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1006,Z5191,Z1006,Z1006⟩,⟨Z2032,Z6438,Z2032,Z2032⟩,⟨Z2912,(R Z7523 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4606 u102 102) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5589 u102 102),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2182,Z6671,Z2182,Z2182⟩,⟨Z3215,(R Z7650 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4899 u112 112) u124 124),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1471,(R (R (R Z5783 u36 36) u100 100) u112 112),Z1471,Z1471⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7084 u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3420,Z7812,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5023 u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,Z6107,Z1712,Z1712⟩,⟨(R u113 Z2636 113),(R Z7310 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4044 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,(R (R Z5269 u36 36) u100 100),Z1063,Z1063⟩,⟨(R (R Z2079 u100 100) u102 102),Z6507,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u26 Z2978 26),(R Z7548 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1363,(R (R Z5653 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2241,Z6737,Z2241,Z2241⟩,⟨(R u63 Z3241 63),Z7684,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z586,(R Z4925 u76 76),Z586,Z586⟩,⟨(R u26 Z1506 26),(R (R Z5814 u102 102) u124 124),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2511 49),(R Z7105 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3498⟩,⟨⟨(R u15 Z764 15),(R Z5055 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1791,Z6147,Z1791,Z1791⟩,⟨Z2700,(R Z7375 u118 118),Z2700,Z2700⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4215 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1189,(R (R Z5308 u112 112) u124 124),Z1189,Z1189⟩,⟨Z2122,Z6571,Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z7577,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4803 u36 36) u100 100),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u26 Z1395 26),(R (R Z5716 u36 36) u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2326,Z6806,Z2326,Z2326⟩,⟨Z3264,Z7715,Z3264,Z3264⟩⟩,⟨⟨Z669,(R (R Z4962 u76 76) u112 112),Z669,Z669⟩,⟨(R u86 Z1546 86),(R (R Z5871 u112 112) u124 124),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2536 113),Z7122,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3577⟩,⟨⟨(R Z940 u17 17),Z5126,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1919 u102 102),Z6311,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2779 u22 22),Z7446,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3799⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4518 u102 102),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1273,(R (R Z5468 u36 36) u100 100),Z1273,Z1273⟩,⟨(R u44 Z2150 44),(R Z6622 u118 118),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3164 127),(R Z7628 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4860 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R (R (R Z5758 u36 36) u100 100) u102 102),Z1413,Z1413⟩,⟨Z2360,Z6868,Z2360,Z2360⟩,⟨Z3320,Z7755,Z3320,Z3320⟩⟩,⟨⟨(R u70 Z712 70),(R Z5005 u76 76),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1631,Z5991,Z1631,Z1631⟩,⟨(R u113 Z2570 113),(R Z7150 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3635⟩,⟨⟨(R u18 Z973 18),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2002,(R Z6387 u88 88),Z2002,Z2002⟩,⟨Z2860,(R Z7503 u88 88),Z2860,Z2860⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5219,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2039,Z6454,Z2039,Z2039⟩,⟨Z2935,(R (R Z7529 u88 88) u118 118),Z2935,Z2935⟩⟩,⟨⟨(R u70 Z275 70),(R Z4634 u112 112),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5605,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R Z2186 u108 108),(R Z6695 u118 118),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3224 u118 118),Z7660,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4904 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R (R Z5787 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2401,(R Z7088 u88 88),Z2401,Z2401⟩,⟨Z3454,Z7827,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5028 u76 76) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1736 u36 36),Z6118,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2669,(R Z7319 u88 88),Z2669,Z2669⟩,Z3694⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4075 u76 76),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1129,(R (R Z5274 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2083,Z6531,Z2083,Z2083⟩,⟨Z3008,(R Z7556 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4749 u76 76) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,(R (R Z5669 u36 36) u100 100),Z1370,Z1370⟩,⟨(R u44 Z2248 44),(R Z6765 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3248 127),Z7689,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4930 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1513 26),(R (R Z5833 u112 112) u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7109,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3510⟩,⟨⟨(R u15 Z768 15),(R Z5064 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1813 u100 100),Z6159,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),(R Z7381 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4426,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1199,(R Z5441 u124 124),Z1199,Z1199⟩,⟨Z2135,Z6590,Z2135,Z2135⟩,⟨(R u44 Z3087 44),Z7590,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u70 Z394 70),(R Z4811 u124 124),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1399,(R Z5734 u112 112),Z1399,Z1399⟩,⟨Z2338,Z6819,Z2338,Z2338⟩,⟨(R u63 Z3268 63),(R Z7728 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z694,(R Z4980 u76 76),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5947 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z7127,Z2541,Z2541⟩,Z3591⟩,⟨⟨Z950,(R (R Z5138 u36 36) u100 100),Z950,Z950⟩,⟨Z1925,(R Z6343 u118 118),Z1925,Z1925⟩,⟨(R u63 Z2826 63),(R Z7489 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4542,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1282 u90 90),(R (R Z5472 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2154,Z6631,Z2154,Z2154⟩,⟨Z3177,Z7633,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5765 u36 36) u100 100),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2364,Z7055,Z2364,Z2364⟩,⟨Z3345,(R Z7766 u118 118),Z3345,Z3345⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z5010 u76 76) u124 124),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1654 u88 88),Z5999,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2595 49),Z7157,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3642⟩,⟨⟨Z977,(R Z5158 u102 102),Z977,Z977⟩,⟨Z2009,(R (R Z6395 u88 88) u118 118),Z2009,Z2009⟩,⟨Z2878,(R Z7508 u88 88),Z2878,Z2878⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4014 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1037,Z5247,Z1037,Z1037⟩,⟨Z2046,Z6479,Z2046,Z2046⟩,⟨(R u113 Z2947 113),(R (R Z7537 u88 88) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),Z4682,(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨(R u26 Z1307 26),(R (R Z5614 u36 36) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u44 Z2191 44),Z6706,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3228 u118 118),Z7669,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,(R (R Z5800 u102 102) u124 124),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7093 u88 88) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3463,Z7831,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z754 79),(R Z5039 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6126,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2673 u36 36),Z7336,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3703⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4106 u76 76) u112 112),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1168,(R Z5278 u102 102),Z1168,Z1168⟩,⟨Z2108,Z6543,Z2108,Z2108⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7565 u88 88),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z346 79),Z4773,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,(R Z5702 u112 112),Z1381,Z1381⟩,⟨(R u44 Z2255 44),(R Z6793 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3253 127),(R Z7695 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4953 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1529,(R Z5853 u112 112),Z1529,Z1529⟩,⟨(R u113 Z2528 113),Z7114,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3536⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5071 u124 124),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1871,Z6167,Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z7402 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4454 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1204 u22 22),(R Z5455 u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2139 44),Z6598,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3128 63),Z7604,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4839 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R (R Z5748 u112 112) u124 124),Z1404,Z1404⟩,⟨Z2345,Z6828,Z2345,Z2345⟩,⟨(R u63 Z3272 63),Z7734,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4988 u76 76),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5970,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7133,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3614⟩,⟨⟨Z964,Z5145,Z964,Z964⟩,⟨Z1932,(R Z6363 u88 88),Z1932,Z1932⟩,⟨(R u127 Z2841 127),(R Z7494 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4566 u36 36) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1287,(R Z5486 u124 124),Z1287,Z1287⟩,⟨Z2168,Z6643,Z2168,Z2168⟩,⟨Z3197,Z7640,Z3197,Z3197⟩⟩,⟨⟨Z472,(R Z4873 u102 102),Z472,Z472⟩,⟨Z1447,(R (R Z5773 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2369,Z7067,Z2369,Z2369⟩,⟨Z3359,(R Z7774 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6014,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z7167,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3649⟩,⟨⟨(R u18 Z983 18),(R Z5174 u112 112),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z2019,Z6406,Z2019,Z2019⟩,⟨Z2891,(R Z7512 u88 88),Z2891,Z2891⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z995,Z5186,Z995,Z995⟩,⟨Z2028,Z6423,Z2028,Z2028⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7519 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1294 26),(R Z5505 u112 112),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2179,Z6663,Z2179,Z2179⟩,⟨Z3209,Z7646,Z3209,Z3209⟩⟩,⟨⟨Z503,(R Z4892 u124 124),Z503,Z503⟩,⟨Z1468,(R (R (R Z5779 u36 36) u100 100) u112 112),Z1468,Z1468⟩,⟨Z2384,Z7081,Z2384,Z2384⟩,⟨Z3413,Z7799,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6023 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z7172 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3670⟩⟩,⟨⟨⟨Z35,(R Z4034 u112 112),Z35,Z35⟩,⟨(R u86 Z1053 86),(R Z5266 u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2066,Z6490,Z2066,Z2066⟩,⟨(R u113 Z2958 113),(R Z7543 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4718 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1355,(R (R Z5648 u112 112) u124 124),Z1355,Z1355⟩,⟨(R Z2237 u108 108),(R Z6734 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3237 63),Z7677,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4919 u76 76) u124 124),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1500,(R Z5810 u102 102),Z1500,Z1500⟩,⟨Z2478,Z7098,Z2478,Z2478⟩,⟨Z3491,(R Z7852 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),Z6139,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2697 u100 100) u124 124),Z7355,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4194,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,Z5292,Z1181,Z1181⟩,⟨Z2115,(R Z6563 u118 118),Z2115,Z2115⟩,⟨(R u127 Z3056 127),Z7571,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z375 u6 6),Z4781,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1392,(R (R (R Z5713 u36 36) u100 100) u112 112),Z1392,Z1392⟩,⟨Z2295,(R Z6803 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3260 127),(R Z7710 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4958 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1540 86),(R Z5862 u124 124),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2533 113),Z7119,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3572⟩,⟨⟨Z917,Z5101,Z917,Z917⟩,⟨Z1911,(R Z6287 u118 118),Z1911,Z1911⟩,⟨(R Z2776 u22 22),Z7416,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3794⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4498 u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u26 Z1239 26),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u44 Z2147 44),Z6615,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3154 127),Z7617,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4857 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1409 26),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2352,Z6865,Z2352,Z2352⟩,⟨(R u127 Z3299 127),Z7751,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u70 Z708 70),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1628,Z5982,Z1628,Z1628⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7144,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3620⟩,⟨⟨Z970,(R (R Z5150 u36 36) u100 100),Z970,Z970⟩,⟨Z1977,(R Z6375 u88 88),Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R Z7500 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,(R Z5192 u124 124),Z1016,Z1016⟩,⟨Z2033,Z6439,Z2033,Z2033⟩,⟨(R u49 Z2920 49),(R Z7524 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4610 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1298 26),(R (R Z5598 u36 36) u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2183 u108 108),Z6690,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3216,Z7651,Z3216,Z3216⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4901 u124 124),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1478,(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124),Z1478,Z1478⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7085 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3434,(R Z7815 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1733 u36 36),Z6110,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2647,(R Z7312 u88 88),Z2647,Z2647⟩,Z3689⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4046,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1075,(R (R Z5270 u36 36) u100 100),Z1075,Z1075⟩,⟨(R (R Z2080 u102 102) u112 112),Z6519,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u26 Z2984 26),(R Z7549 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4745 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R Z5654 u102 102),Z1364,Z1364⟩,⟨(R u44 Z2243 44),Z6741,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3242 63),(R Z7685 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,(R Z4926 u76 76),Z618,Z618⟩,⟨(R u26 Z1507 26),(R (R Z5816 u102 102) u124 124),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2514 49),Z7106,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3500⟩,⟨⟨(R u15 Z765 15),Z5058,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1808,Z6154,Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z7377,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4242,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,(R Z5309 u112 112),Z1190,Z1190⟩,⟨Z2125,Z6575,Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z7581,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u70 Z383 70),(R Z4804 u102 102),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u26 Z1396 26),(R Z5717 u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2328,Z6811,Z2328,Z2328⟩,⟨(R u63 Z3265 63),(R Z7716 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,(R Z4963 u76 76),Z671,Z671⟩,⟨(R Z1549 u90 90),(R Z5872 u124 124),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2537 113),Z7124,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3578⟩,⟨⟨(R Z941 u17 17),(R (R Z5128 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1920 u102 102),Z6318,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z7450,Z2806,Z2806⟩,Z3800⟩⟩,⟨⟨⟨Z173,Z4530,Z173,Z173⟩,⟨Z1274,(R (R (R Z5469 u36 36) u100 100) u112 112),Z1274,Z1274⟩,⟨(R u44 Z2151 44),(R Z6623 u118 118),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3165 127),Z7629,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4861 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,(R (R (R (R Z5759 u36 36) u100 100) u102 102) u124 124),Z1425,Z1425⟩,⟨Z2361,(R Z6881 u118 118),Z2361,Z2361⟩,⟨Z3324,Z7758,Z3324,Z3324⟩⟩,⟨⟨(R u70 Z714 70),(R Z5006 u76 76),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1644,Z5994,Z1644,Z1644⟩,⟨(R u113 Z2575 113),Z7151,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3637⟩,⟨⟨(R u18 Z974 18),(R (R Z5154 u36 36) u100 100),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2004,(R Z6390 u88 88),Z2004,Z2004⟩,⟨Z2871,(R Z7504 u88 88),Z2871,Z2871⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4006,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1021 u88 88),(R Z5220 u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2040,Z6455,Z2040,Z2040⟩,⟨(R u113 Z2940 113),(R Z7530 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),Z4638,(R u86 (R u70 Z276 70) 86),(R u86 (R u70 Z276 70) 86)⟩,⟨(R u26 Z1304 26),(R Z5606 u124 124),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2187,Z6699,Z2187,Z2187⟩,⟨(R Z3225 u118 118),Z7663,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4906 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1491,(R (R (R Z5788 u36 36) u100 100) u124 124),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7089 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3456,(R Z7828 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5032 u76 76) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1737,Z6119,Z1737,Z1737⟩,⟨(R Z2670 u36 36),Z7331,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4078 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1130,Z1130⟩,⟨Z2104,Z6534,Z2104,Z2104⟩,⟨(R Z3012 u124 124),(R (R Z7562 u88 88) u118 118),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4758 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,(R (R (R Z5670 u36 36) u100 100) u124 124),Z1371,Z1371⟩,⟨(R u44 Z2249 44),Z6767,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3249 127),Z7690,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4933 u76 76) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1516,(R Z5835 u124 124),Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z7110,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3517⟩,⟨⟨(R u79 Z786 79),Z5066,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),(R Z6162 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),Z7382,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4430 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1200,(R (R Z5444 u36 36) u100 100),Z1200,Z1200⟩,⟨Z2136,Z6591,Z2136,Z2136⟩,⟨(R u44 Z3091 44),Z7594,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z404 u88 88),Z4812,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1400,(R Z5739 u112 112),Z1400,Z1400⟩,⟨Z2342,Z6822,Z2342,Z2342⟩,⟨(R u63 Z3269 63),Z7729,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z695 u6 6),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5958,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z7129,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3593⟩,⟨⟨Z951,(R Z5139 u102 102),Z951,Z951⟩,⟨Z1927,Z6346,Z1927,Z1927⟩,⟨(R u127 Z2834 127),(R Z7490 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3823⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4546 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1283 u90 90),(R Z5473 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2155,Z6638,Z2155,Z2155⟩,⟨Z3194,Z7634,Z3194,Z3194⟩⟩,⟨⟨Z455,(R (R Z4865 u36 36) u100 100),Z455,Z455⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z5770 u36 36) u100 100) u112 112),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2366,Z7056,Z2366,Z2366⟩,⟨Z3351,Z7767,Z3351,Z3351⟩⟩,⟨⟨Z720,(R Z5011 u76 76),Z720,Z720⟩,⟨Z1655,Z6003,Z1655,Z1655⟩,⟨(R u49 Z2597 49),Z7159,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3644⟩,⟨⟨Z980,(R Z5160 u102 102),Z980,Z980⟩,⟨Z2010,(R Z6398 u88 88),Z2010,Z2010⟩,⟨Z2880,(R Z7509 u88 88),Z2880,Z2880⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4018,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5248 u36 36) u100 100),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2050,Z6482,Z2050,Z2050⟩,⟨(R u113 Z2952 113),(R Z7538 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),(R Z4688 u124 124),(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u44 Z2197 44),Z6707,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3229 u118 118),Z7670,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4912 u76 76) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,(R Z5801 u102 102),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7094 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3464,(R Z7832 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5043 u76 76) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1762 u100 100),Z6130,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2680,Z7340,Z2680,Z2680⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4110 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1176 u88 88),(R Z5280 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2109,Z6547,Z2109,Z2109⟩,⟨(R Z3016 u90 90),(R (R Z7566 u88 88) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z349,(R (R Z4774 u36 36) u100 100),Z349,Z349⟩,⟨Z1382,(R Z5707 u124 124),Z1382,Z1382⟩,⟨(R u44 Z2258 44),(R Z6794 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3254 127),Z7698,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4954 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1530,(R Z5857 u112 112),Z1530,Z1530⟩,⟨(R u113 Z2529 113),Z7115,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3546⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5072,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,Z6246,Z1873,Z1873⟩,⟨(R Z2750 u118 118),(R Z7404 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3767⟩⟩,⟨⟨⟨Z139,Z4458,Z139,Z139⟩,⟨(R Z1205 u22 22),(R Z5460 u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2140 44),Z6599,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3140 63),Z7609,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4849 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1405 26),(R Z5749 u112 112),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2347,Z6832,Z2347,Z2347⟩,⟨(R u63 Z3273 63),Z7741,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z703,(R (R Z4989 u76 76) u124 124),Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5974 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z7134,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3615⟩,⟨⟨Z965,(R Z5146 u124 124),Z965,Z965⟩,⟨Z1935,(R Z6366 u88 88),Z1935,Z1935⟩,⟨(R u127 Z2846 127),(R Z7495 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3831⟩⟩,⟨⟨⟨Z194,(R (R (R Z4574 u36 36) u100 100) u112 112),Z194,Z194⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5495 u112 112),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2169,(R Z6646 u118 118),Z2169,Z2169⟩,⟨Z3199,(R Z7641 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4874 u102 102) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1452,(R (R Z5774 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2370,(R Z7068 u88 88),Z2370,Z2370⟩,⟨Z3392,Z7776,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6015,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R Z7168 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3651⟩,⟨⟨(R u18 Z984 18),Z5175,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2022,Z6410,Z2022,Z2022⟩,⟨Z2902,(R Z7513 u88 88),Z2902,Z2902⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26939 ok26939)
