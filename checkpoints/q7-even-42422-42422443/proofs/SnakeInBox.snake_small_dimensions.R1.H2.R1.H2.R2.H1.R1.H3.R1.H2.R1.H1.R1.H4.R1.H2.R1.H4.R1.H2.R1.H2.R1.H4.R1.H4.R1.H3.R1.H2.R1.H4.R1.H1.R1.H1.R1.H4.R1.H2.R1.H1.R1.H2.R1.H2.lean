import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s27140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 57349) (lf 57349)) (node (lf 2214830097) (lf 112159850037264) (lf 2214830097) (lf 2214830097)) (node (lf 4899528713) (lf 1117024662674407536) (lf 4899528713) (lf 4899528713)) (node (lf 8389533805) (lf 1044909887589253128) (lf 8389533805) (lf 8389533805))) (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 892941) (lf 1008918476918358040) (lf 892941) (lf 892941)) (node (lf 14698602707) (lf 115455096930316) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 9002812830075578630164) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 1080971123422527516) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675319574676) (lf 981883680853491752) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956382669815962) (lf 1099000916571226162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 8117396152626348228658) (lf 1056887) (lf 1056887))) (node (node (lf 12416393353) (lf 1135014320695902262) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504349) (lf 9150666023434607001652) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315726437) (lf 134148204101727) (lf 7315726437) (lf 7315726437)) (lf 3424537))) (node (node (node (lf 1204363) (lf 3195229) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 1080943082922901520) (lf 1466531) (lf 1466531)) (node (lf 120410282221707) (lf 8855446081551400173658) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 1098969576328445964) (lf 1974385) (lf 1974385))) (node (node (lf 80396297311661228071944203) (lf 878300893047848976) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1433745) (lf 927827290380107804) (lf 1433745) (lf 1433745)) (node (lf 1613973) (lf 828743701672427540) (lf 1613973) (lf 1613973)) (node (lf 13872528070710125199416) (lf 8117450179329202356244) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537312403) (lf 117658683621416) (lf 10537312403) (lf 10537312403)) (node (lf 1107986675685277846) (lf 131948912115752) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16980386013) (lf 1004418178241675324) (lf 16980386013) (lf 16980386013)) (node (lf 2023663) (lf 882806689282687032) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 136352529055816) (lf 14698373275) (lf 14698373275)) (node (lf 16980091037) (lf 1080966172667084858) (lf 16980091037) (lf 16980091037)) (node (lf 7986815079) (lf 8559955857719852957704) (lf 7986815079) (lf 7986815079)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3539303) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 918820096091324440) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449731143) (lf 122604673400840) (lf 7449731143) (lf 7449731143)) (node (lf 16577880243) (lf 882806686598234124) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 878287699444989976) (lf 5301985295) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 927827290380369948) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430036119) (lf 1099000914557960212) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 8117396146029278461990) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 837765199141748782) (lf 5838921751) (lf 5838921751)) (node (lf 11511308765289616048152) (lf 1117024657037197352) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1827035) (lf 122608700719172) (lf 1827035) (lf 1827035)) (node (lf 2105593) (lf 7748524331441874059332) (lf 2105593) (lf 2105593))) (node (node (lf 103914654638229) (lf 1080977173353726030) (lf 103914654638229) (lf 103914654638229)) (node (lf 680003) (lf 1135020364117164104) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 7305676339897124077576) (lf 1908841) (lf 1908841)) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3228021) (lf 13355786375) (lf 13355786375)) (node (lf 3959808043) (lf 918833290231054360) (lf 3959808043) (lf 3959808043)) (node (lf 7583948817) (lf 74774039224328) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028069) (lf 120953527566348) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956873) (lf 1080971123154092056) (lf 9731956873) (lf 9731956873)) (node (lf 4094074901) (lf 8043744272225569259548) (lf 4094074901) (lf 4094074901)) (node (lf 51133398278219) (lf 1004411579963850794) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 6936804527508742930474) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330320810210796666888) (lf 1116999921649516590) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399648923) (lf 1116991671688036404) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 122609103372362) (lf 1892581) (lf 1892581)) (lf 3440907)) (node (node (lf 188431) (lf 1080987068958376032) (lf 188431) (lf 188431)) (node (lf 47834058006599) (lf 981897982155374670) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465828) (lf 8560136001704948105224) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3227987) (lf 155655) (lf 155655)) (node (lf 6509830161) (lf 1116971880478474256) (lf 6509830161) (lf 6509830161)) (node (lf 57729259970569) (lf 8855401038958056620110) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584210991) (lf 846758097832804364) (lf 7584210991) (lf 7584210991))) (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142328850567594852366) (lf 8265069170114444247064) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 122610311200780) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 8560117993903508357140) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944596496403) (lf 107214061027368) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 100060390408232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 1004411580903374904) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 9002857882564526833714) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 963877535123947578) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 963870381587365942) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 765686706262343688) (lf 7852630117) (lf 7852630117)) (lf 3375389))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 434181) (lf 1008918476381487120) (lf 434181) (lf 434181)) (node (lf 8634004080183119200394) (lf 9150666047623862812768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17248952553) (lf 882798990016725004) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624369291) (lf 112161125957648) (lf 13624369291) (lf 13624369291)) (node (lf 16107552912) (lf 1080949679992406044) (lf 16107552912) (lf 16107552912)) (node (lf 16443482261) (lf 1004406080929234964) (lf 16443482261) (lf 16443482261)) (node (lf 16712130745) (lf 9003001981259928535060) (lf 16712130745) (lf 16712130745))) (node (node (lf 99516071190661) (lf 123156241842216) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813353) (lf 123158993305640) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218653) (lf 122608163848252) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 9003056044246666379320) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129505521685) (lf 117661435977814) (lf 51129505521685) (lf 51129505521685)) (node (lf 516151) (lf 113263388508232) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 6789149491433807593480) (lf 7986798663) (lf 7986798663)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 3825541159) (lf 9297861658262689251352) (lf 3825541159) (lf 3825541159)) (node (lf 113813078204559) (lf 1004396184519131144) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 101162317971468) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 878297595049787416) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 1116978477548503068) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843415) (lf 1004406082137194534) (lf 1843415) (lf 1843415)) (node (lf 16980599019) (lf 8560136018197622521894) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429659287) (lf 112161864310830) (lf 14429659287) (lf 14429659287)) (node (lf 12416639129) (lf 8264961095818015064110) (lf 12416639129) (lf 12416639129)) (node (lf 8657838173) (lf 945864779774967878) (lf 8657838173) (lf 8657838173)) (node (lf 3162371) (lf 1044942872938086468) (lf 3162371) (lf 3162371))) (node (node (lf 846764701413228692) (lf 1008923975214694486) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1728707) (lf 1135024762163740744) (lf 1728707) (lf 1728707)) (node (lf 66527500738601) (lf 6936804508817045258248) (lf 66527500738601) (lf 66527500738601)) (lf 3506487))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 9150404799263056248856) (lf 102816082649227) (lf 102816082649227)) (node (lf 7584096273) (lf 81370235961356) (lf 7584096273) (lf 7584096273)) (node (lf 16980549861) (lf 6567806583544469602324) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675923) (lf 107212853018652) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 9150593952646429409308) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 93465736896554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 9002839863767970807850) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10330428900450345582600) (lf 878304193998700596) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001394393243) (lf 981896881033134132) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876131) (lf 115455969452114) (lf 1876131) (lf 1876131)) (lf 3408145)) (node (node (lf 1319067) (lf 1135039060579942512) (lf 1319067) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 1135020369486250062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355549880548) (lf 8560172030501967134728) (lf 136355549880548) (lf 136355549880548)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 15100813469) (lf 8264952072126085890064) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 9150593980134220103758) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194347) (lf 1098959680723648524) (lf 16175194347) (lf 16175194347))) (node (node (lf 83572078723204) (lf 3539327) (lf 83572078723204) (lf 83572078723204)) (node (lf 16040452267) (lf 8265123213309972791320) (lf 16040452267) (lf 16040452267)) (node (lf 1728661) (lf 14966161420) (lf 1728661) (lf 1728661)) (node (lf 66528440295481) (lf 7453331363877431509012) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182728842672787832836) (lf 107214597963816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669491) (lf 1116992771199516712) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 990893079467360312) (lf 15101305051) (lf 15101305051)) (node (lf 115457138689183988937637950) (lf 1044932977333436466) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361555) (lf 13691805768) (lf 10537361555) (lf 10537361555)) (node (lf 8389107741) (lf 1008918478931623990) (lf 8389107741) (lf 8389107741)) (node (lf 958565) (lf 891787497707765768) (lf 958565) (lf 958565)) (lf 3490077))) (node (node (node (lf 73733) (lf 3473761) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 8855364976076177129488) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960038027460) (lf 122604673818632) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679219) (lf 93465736462348) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946296333) (lf 963877532305375248) (lf 1946296333) (lf 1946296333)) (node (lf 63225878470707) (lf 918833290499489820) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426781003847) (lf 1004413777510744084) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238713) (lf 6789167522324991524902) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537312389) (lf 136350381572136) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136297) (lf 1008919572671741992) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053652125) (lf 909834883244310596) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034785) (lf 8560172059089269456956) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569877) (lf 131955086876784) (lf 51131384569877) (lf 51131384569877)) (node (lf 2105533) (lf 131955086458952) (lf 2105533) (lf 2105533)) (node (lf 16577798375) (lf 7748380183268449107976) (lf 16577798375) (lf 16577798375)) (lf 3522857))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 112160386908184) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998050958) (lf 1004410478170505224) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681396) (lf 103361341259788) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13892968591) (lf 107212584845336) (lf 13892968591) (lf 13892968591)) (node (lf 4094074931) (lf 981896879422521372) (lf 4094074931) (lf 4094074931)) (node (lf 15101255833) (lf 1004418176765280294) (lf 15101255833) (lf 15101255833)) (node (lf 16846315707) (lf 8560172046994641551398) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 963865988708352046) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 8265105211006091182126) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564941984) (lf 1044943972181205062) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293443) (lf 8560235114981610897478) (lf 3293443) (lf 3293443))) (node (node (lf 990895282651873428) (lf 1135024762163740739) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953940559313576148996) (lf 1135026961187029064) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500509225) (lf 7748461248061741924360) (lf 66527500509225) (lf 66527500509225)) (lf 3359035))) (node (node (node (lf 22541666164743) (lf 3506553) (lf 22541666164743) (lf 22541666164743)) (node (lf 1053944578863022218) (lf 963853888912949272) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271053890732048) (lf 122607492284428) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 2023543) (lf 7453250299084138692628) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 5570453523) (lf 5570453523)) (node (lf 103916265447573) (lf 95662343831592) (lf 103916265447573) (lf 103916265447573)) (node (lf 138003542139083) (lf 1004403883919212594) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224522429) (lf 7305793452179133595690) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12416393367) (lf 1080971125033140276) (lf 12416393367) (lf 12416393367)) (node (lf 138001260044443) (lf 1135019268364009524) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892515) (lf 1044956066809110620) (lf 1892515) (lf 1892515)) (lf 3358995)) (node (node (lf 1269911) (lf 918817896531165200) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 1135024767532761174) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449960523) (lf 8117459179931387346952) (lf 7449960523) (lf 7449960523)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 15100813457) (lf 112159850299408) (lf 15100813457) (lf 15100813457)) (node (lf 120410416455883) (lf 8265123247394833252438) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 882796790993436684) (lf 16040943823) (lf 16040943823))) (node (node (lf 1006739467) (lf 89619861667856) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 9150593950447406153752) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810629) (lf 1004393986301149204) (lf 1810629) (lf 1810629)) (node (lf 113643749955258445950943288) (lf 846758101054357524) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836931263069331460) (lf 13086818344) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135801968418983) (lf 13690798120) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 1098979471933562936) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 846777892263657528) (lf 2105567) (lf 2105567))) (node (node (lf 12550627475) (lf 123156241842248) (lf 12550627475) (lf 12550627475)) (node (lf 103916399665309) (lf 8855446061760190873654) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443547845) (lf 6124985639985762959368) (lf 16443547845) (lf 16443547845)) (lf 3440927))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192706764806) (lf 8855446040869469945872) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 120960038027460) (lf 122609103093823) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577896691) (lf 945853783786012684) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 1080953530431176720) (lf 3154255887) (lf 3154255887)) (node (lf 102816619602099) (lf 9297969746852769595420) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104422856248672278) (lf 1044916484390510612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302812360888) (lf 801732000385220646) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 810743601377476654) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 1135026961187029032) (lf 66524279119897) (lf 66524279119897)) (node (lf 778331) (lf 990899676537126980) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 990895279363031100) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280076) (lf 963883583041880142) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 981897974504865864) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 9002758780282980319240) (lf 16040911015) (lf 16040911015)) (lf 3506479))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 7046766601) (lf 1116976278524985368) (lf 7046766601) (lf 7046766601)) (node (lf 7583948873) (lf 1004418174752014344) (lf 7583948873) (lf 7583948873)) (node (lf 139104933028083) (lf 107759387836428) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973577) (lf 963859940656201752) (lf 1140973577) (lf 1140973577)) (node (lf 4094107701) (lf 1135019266753396764) (lf 4094107701) (lf 4094107701)) (node (lf 2039961) (lf 1098969576328912934) (lf 2039961) (lf 2039961)) (node (lf 9298289549712696230074) (lf 1044926380263669798) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759301641) (lf 1008913530592428078) (lf 31337759301641) (lf 31337759301641)) (node (lf 33539064487979) (lf 927840484519903284) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 1099000917913403462) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 1098993765584830546) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 1080983770423492698) (lf 778273) (lf 778273)) (node (lf 13758931077) (lf 1117024657037197384) (lf 13758931077) (lf 13758931077)) (node (lf 108807751456828358694338600) (lf 9002839845076273135624) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506491))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 40133852274697) (lf 40133852274697)) (node (lf 892971) (lf 1116976278525247512) (lf 892971) (lf 892971)) (node (lf 12470512453668972421186) (lf 122608700391436) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130803) (lf 6936777493816350752788) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 927848736091652124) (lf 12013707411) (lf 12013707411)) (node (lf 846777897163571348) (lf 837768490630152232) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9224371956933029675210) (lf 1004413779524010034) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345000124) (lf 990885383758381098) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268876937) (lf 963877534855512118) (lf 10268876937) (lf 10268876937)) (node (lf 1126003273486385306) (lf 8265123228703135580212) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1990819) (lf 1099000919389798492) (lf 1990819) (lf 1990819)) (lf 3293461)) (node (node (lf 1826967) (lf 918820095554453520) (lf 1826967) (lf 1826967)) (node (lf 4899528773) (lf 1135026966556016730) (lf 4899528773) (lf 4899528773)) (node (lf 16846250187) (lf 909801898767892488) (lf 16846250187) (lf 16846250187)) (lf 3293515))))) (node (node (node (node (node (lf 90117) (lf 3293521) (lf 90117) (lf 90117)) (node (lf 6509830173) (lf 927820693310341136) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 1135039061183922288) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408036) (lf 1098953083654602760) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 1080976070956417048) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 122609640030220) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 6936804515414115024916) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520925844) (lf 1008905279020367912) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1810525) (lf 1004406083345154104) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 9002839868166017318962) (lf 1056879) (lf 1056879))) (node (node (lf 6789122479188201341064) (lf 107214866546746) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570860085) (lf 9298276004821570879540) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 134155384815724) (lf 7852597349) (lf 7852597349)) (lf 3473689))) (node (node (node (lf 1597579) (lf 3244381) (lf 1597579) (lf 1597579)) (node (lf 434217) (lf 1116971880478736400) (lf 434217) (lf 434217)) (node (lf 129207314800843) (lf 9150593986731289870426) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194665) (lf 801734195516096524) (lf 7584194665) (lf 7584194665))) (node (node (lf 11476787339) (lf 878301992559493136) (lf 11476787339) (lf 11476787339)) (node (lf 1974447) (lf 963856087935942684) (lf 1974447) (lf 1974447)) (node (lf 2007189) (lf 1004403881905946644) (lf 2007189) (lf 2007189)) (node (lf 136905775554793) (lf 7748524305053594992660) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147925139) (lf 117653516083240) (lf 12147925139) (lf 12147925139)) (node (lf 1107986675685179542) (lf 136347495497768) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101304989) (lf 990895278490615868) (lf 15101304989) (lf 15101304989)) (node (lf 2023647) (lf 8560181064089500958776) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 138551552344136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971869) (lf 1135009369000837178) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047274567) (lf 666607518889443336) (lf 7047274567) (lf 7047274567)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 8043483061248158040088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 61028197556295) (lf 666607518017028104) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 891813885987192844) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 89620398538776) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 981870486714122268) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16577650839) (lf 1004396186532397094) (lf 16577650839) (lf 16577650839)) (node (lf 8255266907) (lf 8560118003799113007142) (lf 8255266907) (lf 8255266907))) (node (node (lf 10268893331) (lf 878304193596047406) (lf 10268893331) (lf 10268893331)) (node (lf 12416639157) (lf 1135039055815114792) (lf 12416639157) (lf 12416639157)) (node (lf 1827031) (lf 1098986069003329604) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 8560181070686570725444) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506840682645) (lf 1117005970372755534) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 981902372551442504) (lf 1614019) (lf 1614019)) (node (lf 66527500755017) (lf 8560054936911655288840) (lf 66527500755017) (lf 66527500755017)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 3154468875) (lf 9150395792063801491480) (lf 3154468875) (lf 3154468875)) (node (lf 7584096329) (lf 122604674187272) (lf 7584096329) (lf 7584096329)) (node (lf 16980582645) (lf 127550597431308) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805715081) (lf 1116999920173121560) (lf 10805715081) (lf 10805715081)) (node (lf 7852236853) (lf 8265105201110486532124) (lf 7852236853) (lf 7852236853)) (node (lf 51133398278171) (lf 1004413778987139114) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419772) (lf 7231952432688632627242) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330428900450345598996) (lf 1135002774548742190) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001394393267) (lf 1135006070465953844) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 1099000918181838922) (lf 1925349) (lf 1925349)) (lf 3293453)) (node (node (lf 778263) (lf 1117015865977405536) (lf 778263) (lf 778263)) (node (lf 98531217821735768226848834) (lf 1008919579919646798) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131957033582820) (lf 846751503984590856) (lf 131957033582820) (lf 131957033582820)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3277139) (lf 155659) (lf 155659)) (node (lf 10805813401) (lf 810727102596153360) (lf 10805813401) (lf 10805813401)) (node (lf 7047028745) (lf 8265123242996786741326) (lf 7047028745) (lf 7047028745)) (node (lf 7449960527) (lf 882786895388639244) (lf 7449960527) (lf 7449960527))) (node (node (lf 684626317392527492) (lf 3408255) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11142328850567594819598) (lf 8855364980474223640600) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810643) (lf 127550328922124) (lf 1810643) (lf 1810643)) (node (lf 9150697582724241866934) (lf 828743702544842772) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944596496389) (lf 98966985670696) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407757334) (lf 112162400288808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 1004413779926663224) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 882803390747803698) (lf 1007711) (lf 1007711))) (node (node (lf 3959644171) (lf 981891933633462330) (lf 3959644171) (lf 3959644171)) (node (lf 4094074909) (lf 1080963973643829302) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 828737101985054728) (lf 7315693637) (lf 7315693637)) (lf 3391773))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 827445) (lf 1080976070419546128) (lf 827445) (lf 827445)) (node (lf 8634058123378647646346) (lf 9298240000213807661152) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140753663541480) (lf 891806189405683724) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624500363) (lf 112163273441296) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 1116978477548240924) (lf 1466419) (lf 1466419)) (node (lf 16443285653) (lf 1004410478975811604) (lf 16443285653) (lf 16443285653)) (node (lf 141303956283625) (lf 1044916484659019796) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268876933) (lf 123158389325864) (lf 10268876933) (lf 10268876933)) (node (lf 31339772813337) (lf 131955086458920) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353229) (lf 1099000917242314812) (lf 16980353229) (lf 16980353229)) (node (lf 8658067569) (lf 1098979471933669432) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129505521677) (lf 119860459233370) (lf 51129505521677) (lf 51129505521677)) (node (lf 516143) (lf 117661435084872) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 6936723444023752441864) (lf 6912794663) (lf 6912794663)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 2751782921) (lf 810731499300388888) (lf 2751782921) (lf 2751782921)) (node (lf 131405532717199) (lf 1004400582565707784) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867109) (lf 1098979471933243404) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222795) (lf 878300893584719896) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 1134992876326420508) (lf 1482805) (lf 1482805)) (node (lf 2040023) (lf 1004410480183771174) (lf 2040023) (lf 2040023)) (node (lf 16980599003) (lf 846767996659007526) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 112163273687086) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 112161863565358) (lf 16711622839) (lf 16711622839)) (node (lf 6510321697) (lf 1004418178912763974) (lf 6510321697) (lf 6510321697)) (node (lf 3187075) (lf 9003056050843736145988) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 1008923977362178134) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 1008926169741606984) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 7231952413996934955016) (lf 66528037642313) (lf 66528037642313)) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 837765199679471754) (lf 918836588765986840) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513271053890732104) (lf 122605478772748) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 16980549813) (lf 6789167512429386874900) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812111379) (lf 783715955829489692) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025331) (lf 9150666010240467468316) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357895706) (lf 122606955888682) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 8117414162626811232298) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84122774184073) (lf 112163273736244) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816351084699) (lf 1008918478797406260) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 122609640243282) (lf 1925351) (lf 1925351)) (lf 3440913)) (node (node (lf 1319063) (lf 1135043458626453624) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 981902380201885782) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 882780301003620360) (lf 1925227) (lf 1925227)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 10805780625) (lf 8855247882485865283600) (lf 10805780625) (lf 10805780625)) (node (lf 12175256455500754599946) (lf 9298167932724164952142) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194343) (lf 765703198936973324) (lf 16175194343) (lf 16175194343))) (node (node (lf 83572548509830) (lf 95668450910254) (lf 83572548509830) (lf 83572548509830)) (node (lf 11745419407) (lf 9150566928849641881624) (lf 11745419407) (lf 11745419407)) (node (lf 14832787653) (lf 134148203995148) (lf 14832787653) (lf 14832787653)) (node (lf 70926621122665) (lf 7748479269057321205780) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182836931263069331474) (lf 102265520603176) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101717107859607) (lf 102259413696552) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977997) (lf 1004423675531460664) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105595) (lf 9003056040948131495986) (lf 2105595) (lf 2105595))) (node (node (lf 10537361547) (lf 113262784528456) (lf 10537361547) (lf 10537361547)) (node (lf 12685107381) (lf 8265069186607118663734) (lf 12685107381) (lf 12685107381)) (node (lf 827461) (lf 990866690986311688) (lf 827461) (lf 827461)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 30239321546759) (lf 9150512881256066826256) (lf 30239321546759) (lf 30239321546759)) (node (lf 120960038027460) (lf 122605479125012) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986896979) (lf 1098971775351734284) (lf 7986896979) (lf 7986896979))) (node (node (lf 1946263557) (lf 981891930814890000) (lf 1946263557) (lf 1946263557)) (node (lf 11289920815357227335731) (lf 8043591149838238384156) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 47834326425623) (lf 1004418175557320724) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114361) (lf 6936741474914936373286) (lf 16712114361) (lf 16712114361))) (node (node (lf 12147990677) (lf 136352529055784) (lf 12147990677) (lf 12147990677)) (node (lf 66524279136281) (lf 1080977167783411752) (lf 66524279136281) (lf 66524279136281)) (node (lf 9298167940976811278492) (lf 1004413780731969604) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8657969249) (lf 8560181066288524214332) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569869) (lf 131955087138928) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515681) (lf 136353133035592) (lf 1515681) (lf 1515681)) (node (lf 15638257863) (lf 8117315064743311228936) (lf 15638257863) (lf 15638257863)) (lf 3359023))) (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 927825091356852248) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998018190) (lf 1004411577682149384) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724918087124272316468) (lf 1098981670956531724) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7600842263877932630150) (lf 112161126023192) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3557187605) (lf 1008918477186793500) (lf 3557187605) (lf 3557187605)) (node (lf 16711868569) (lf 1004423674323501094) (lf 16711868569) (lf 16711868569)) (node (lf 16846250203) (lf 8560181054193896308774) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 981880387217866798) (lf 14429905047) (lf 14429905047)) (node (lf 16711622809) (lf 819754093060210740) (lf 16711622809) (lf 16711622809)) (node (lf 843877) (lf 108858899685446) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 8560280150977884684358) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853224596) (lf 1135024766928781398) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 11953940559313576148996) (lf 1080987063388209224) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205487820872) (lf 8117396129536604045320) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3391803))) (node (node (node (lf 40133852209159) (lf 3539321) (lf 40133852209159) (lf 40133852209159)) (node (lf 8633913991695749628042) (lf 981868287690866712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890682896) (lf 122607894986764) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 8121147479) (lf 765693307761541140) (lf 8121147479) (lf 8121147479))) (node (node (lf 82814444134824463330082835) (lf 878304192388087836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702859493557) (lf 112161863352360) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510733373595) (lf 1004406082942500914) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664395965) (lf 882798992701292586) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88520954912905) (lf 1135014320561684532) (lf 88520954912905) (lf 88520954912905)) (node (lf 846779546229620890) (lf 8265069185507607035956) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990891) (lf 120953527591004) (lf 1990891) (lf 1990891)) (lf 3490067)) (node (node (lf 1269903) (lf 8264825971336519286800) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 1008926176989413466) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255266891) (lf 8560181037701221892104) (lf 8255266891) (lf 8255266891)) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 1843361) (lf 927820693310603280) (lf 1843361) (lf 1843361)) (node (lf 129206509478091) (lf 9150566962934502342742) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 945847186716147724) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 107212047712272) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 9298167903037351002136) (lf 131403384971407) (lf 131403384971407)) (node (lf 2007261) (lf 1004396185324437524) (lf 2007261) (lf 2007261)) (node (lf 13872528070710259515448) (lf 9002857866071852417044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99516071190675) (lf 13691543592) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968320663) (lf 113254932742184) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 1099000916973879352) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 9002857885863061717048) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 123158389325896) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021045) (lf 9298167919530025418806) (lf 139100906021045) (lf 139100906021045)) (node (lf 134155989721284) (lf 6567707497755597504520) (lf 134155989721284) (lf 134155989721284)) (lf 3490079))) (node (node (node (lf 172037) (lf 3309923) (lf 172037) (lf 172037)) (node (lf 10847144912193109417990) (lf 9150593946049359642640) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14765629636) (lf 122609640030271) (lf 14765629636) (lf 14765629636)) (node (lf 16846332147) (lf 1044932977064558604) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 1080971122617221136) (lf 5301739535) (lf 5301739535)) (node (lf 133602945179827) (lf 918834390011133980) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104422856248573974) (lf 81371108990996) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 6936804525309719674918) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 878300895061114926) (lf 3691192343) (lf 3691192343)) (node (lf 66524279021593) (lf 1080987063388209192) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 1004423676336767044) (lf 778327) (lf 778327)) (node (lf 2105597) (lf 1044938474891575356) (lf 2105597) (lf 2105597))) (node (node (lf 103914386186389) (lf 1008919577168183374) (lf 103914386186389) (lf 103914386186389)) (node (lf 565315) (lf 1008919572671742024) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 6789167505832317108232) (lf 16577781959) (lf 16577781959)) (lf 3522863))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 918829991696121880) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198289) (lf 990866691188293640) (lf 5302198289) (lf 5302198289)) (node (lf 16712114419) (lf 1044943972181000204) (lf 16712114419) (lf 16712114419))) (node (node (lf 18143082815497) (lf 963877532842246168) (lf 18143082815497) (lf 18143082815497)) (node (lf 3825639445) (lf 7896134290838605381660) (lf 3825639445) (lf 3825639445)) (node (lf 16711950489) (lf 1099000915765919782) (lf 16711950489) (lf 16711950489)) (node (lf 2072701) (lf 1098969576329019430) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 1080959579020197934) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665754) (lf 981883680853655604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843843) (lf 1004418179181199434) (lf 843843) (lf 843843)) (node (lf 3260681) (lf 1098999263142969436) (lf 3260681) (lf 3260681))) (node (node (lf 221207) (lf 1117012567442522202) (lf 221207) (lf 221207)) (node (lf 15369543813) (lf 1135039055815114824) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803303) (lf 7231970428395444469768) (lf 136905372803303) (lf 136905372803303)) (lf 3522875))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315218445) (lf 1134990677303164952) (lf 7315218445) (lf 7315218445)) (node (lf 12470404365078690807826) (lf 108858027065356) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130791) (lf 7305712375291212873748) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 963877533110681628) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675520925874) (lf 98960878764072) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8191345281055680184474) (lf 1004418177570586674) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606779068) (lf 1044928579286925354) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12416393365) (lf 981891933365026870) (lf 12416393365) (lf 12416393365)) (node (lf 1126002723126591642) (lf 9150566944242804670516) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1597603) (lf 127550597431391) (lf 1597603) (lf 1597603)) (lf 3326229)) (node (node (lf 1826959) (lf 810727101253877776) (lf 1826959) (lf 1826959)) (node (lf 57729259987013) (lf 1080987069562355808) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 8560235080896750436360) (lf 16846250155) (lf 16846250155)) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 1008885487810969616) (lf 2214797329) (lf 2214797329)) (node (lf 7047028805) (lf 8043744299713359953998) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 765693303332175884) (lf 1957999) (lf 1957999))) (node (node (lf 79791760605869320014209028) (lf 3539325) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 61026049777679) (lf 1117004867975446552) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309248211) (lf 120952453586956) (lf 16309248211) (lf 16309248211)) (node (lf 16577781975) (lf 7305739396888977145876) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 1135014318951071772) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 1080962874132037672) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 882806688410271800) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 8117414167024857743410) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 112163273785402) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 8264979114614571089974) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 666607512983797768) (lf 7047258181) (lf 7047258181)) (lf 3490073))) (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 335877) (lf 1134986279256653840) (lf 335877) (lf 335877)) (node (lf 8634058124478226456770) (lf 9298167939321234718810) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13577380161132323242088) (lf 828755793682972684) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624270987) (lf 89619861930000) (lf 13624270987) (lf 13624270987)) (node (lf 16174669969) (lf 981870486713860124) (lf 16174669969) (lf 16174669969)) (node (lf 16443482309) (lf 846758098034458644) (lf 16443482309) (lf 16443482309)) (node (lf 16712130805) (lf 9002902902068126203924) (lf 16712130805) (lf 16712130805))) (node (node (lf 99516339658901) (lf 117660831105064) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107986125593821334) (lf 138546787188776) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103322218701) (lf 1004423675799896124) (lf 139103322218701) (lf 139103322218701)) (node (lf 1958111) (lf 8560280143281303289912) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 113263389204558) (lf 1286173) (lf 1286173)) (node (lf 1135011022429913244) (lf 1008918479200059450) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047274535) (lf 9002677715489687502856) (lf 7047274535) (lf 7047274535)) (lf 3260709))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 8264843990133075312664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 43435743043599) (lf 1004384089891045384) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 990893079265738764) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 107212584583192) (lf 9731956871) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 1008892084880998428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 1004400584578973734) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 828753598149492774) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893319) (lf 95668450951214) (lf 10268893319) (lf 10268893319)) (node (lf 101717107974297) (lf 1135043453861691432) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827023) (lf 1099000917779185732) (lf 1827023) (lf 1827023)) (node (lf 2105585) (lf 891820485607211076) (lf 2105585) (lf 2105585))) (node (node (lf 121508719763613) (lf 1135020368882270286) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630403) (lf 1008923970718318664) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 765686710691774472) (lf 66527500754985) (lf 66527500754985)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3309941) (lf 13355835527) (lf 13355835527)) (node (lf 3959775243) (lf 819738699897421848) (lf 3959775243) (lf 3959775243)) (node (lf 6510157841) (lf 1098953083654496264) (lf 6510157841) (lf 6510157841)) (node (lf 16712114405) (lf 134148204101644) (lf 16712114405) (lf 16712114405))) (node (node (lf 87970662170760) (lf 1135014318682636312) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852171285) (lf 9150566931048665137180) (lf 7852171285) (lf 7852171285)) (node (lf 67626206978123) (lf 1004418177033715754) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 8560118005998136262698) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330428896601853558792) (lf 1135014320159031342) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399583387) (lf 927853685504589876) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 990907373118521426) (lf 1990885) (lf 1990885)) (lf 3326221)) (node (node (lf 778255) (lf 1135030264486920288) (lf 778255) (lf 778255)) (node (lf 98530627489893313900199942) (lf 1080977173957705806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093924) (lf 9002857859474782650376) (lf 136355080093924) (lf 136355080093924)) (lf 3227973)))) (node (node (node (node (lf 9518817189505810874372) (lf 3293523) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 10805813393) (lf 918833289694183440) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 9298140911126400680014) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 1044916484389896204) (lf 7449960495) (lf 7449960495))) (node (node (lf 684626317392527492) (lf 3441023) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452199) (lf 9298086838244058185752) (lf 11745452199) (lf 11745452199)) (node (lf 1728709) (lf 127558314950668) (lf 1728709) (lf 1728709)) (node (lf 2039929) (lf 9002839851673342902292) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 107214463729704) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 1008906378532012072) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846489067610) (lf 945857083193573432) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 974943) (lf 9002902918560800620594) (lf 974943) (lf 974943))) (node (node (lf 6107127819) (lf 1135014320964337722) (lf 6107127819) (lf 6107127819)) (node (lf 8389107765) (lf 1116992771199664182) (lf 8389107765) (lf 8389107765)) (node (lf 893029) (lf 846751500762972168) (lf 893029) (lf 893029)) (lf 3440925))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 1315106070263562244) (lf 1117004867438575632) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8634058124478159274122) (lf 9298276029010826690656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 990885382684229644) (lf 1990771) (lf 1990771))) (node (node (lf 1140957195) (lf 927831143100301328) (lf 1140957195) (lf 1140957195)) (node (lf 32439284441139) (lf 1134992876326158364) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098999269451923604) (lf 891794096455729172) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17249018101) (lf 9003056024455457079316) (lf 17249018101) (lf 17249018101))) (node (node (lf 12147957909) (lf 131952334995496) (lf 12147957909) (lf 12147957909)) (node (lf 66524279136309) (lf 136353133035560) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832738461) (lf 891820484734795844) (lf 14832738461) (lf 14832738461)) (node (lf 8658067553) (lf 7305793462074738245692) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537050976269) (lf 123158993854560) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548473) (lf 119860458373192) (lf 1548473) (lf 1548473)) (node (lf 108203214782563847118569510) (lf 7231871349203642138632) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3309863))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 7046766631) (lf 819738698689347608) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998051014) (lf 1004403881100640264) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867061) (lf 990895278289027084) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706443) (lf 878301993096364056) (lf 13892706443) (lf 13892706443)) (node (lf 3825639475) (lf 927853683893977116) (lf 3825639475) (lf 3825639475)) (node (lf 1761433) (lf 1004411579695415334) (lf 1761433) (lf 1761433)) (node (lf 16980598971) (lf 9002857875967457067046) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 927837191689322542) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297241) (lf 1008901980485648430) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450695200) (lf 990900776048754758) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 1098986069003436100) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939732) (lf 1080981571400237142) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259681833026) (lf 1080983764853276744) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 66528037642281) (lf 7305739390291907379208) (lf 66528037642281) (lf 66528037642281)) (lf 3277113))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 112160387170328) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513262256589701136) (lf 122606686879756) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 16443547829) (lf 6936741465019331723284) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422724115) (lf 878297595318222876) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995733) (lf 9298275991627431346204) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510733439179) (lf 1098971775352168490) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 8560136020396645777450) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10268893333) (lf 963877534721294388) (lf 10268893333) (lf 10268893333)) (node (lf 138001260109995) (lf 1080976072835465268) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 1098993765584724050) (lf 1990887) (lf 1990887)) (lf 3457297)) (node (node (lf 1319055) (lf 6641512492847125954576) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 1008923977966157910) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 7453376393276635529224) (lf 7315742795) (lf 7315742795)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 1319065) (lf 9150395787665754980368) (lf 1319065) (lf 1319065)) (node (lf 12175328513094792527882) (lf 9150666037728258162766) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194319) (lf 828753594659684364) (lf 16175194319) (lf 16175194319))) (node (node (lf 83572548509828) (lf 878285499884830736) (lf 83572548509828) (lf 83572548509828)) (node (lf 16040452263) (lf 9298140881439586730008) (lf 16040452263) (lf 16040452263)) (node (lf 14832787605) (lf 134155384815628) (lf 14832787605) (lf 14832787605)) (node (lf 66528306077753) (lf 8117414150532183326740) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182836929063844724740) (lf 107214866432040) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669479) (lf 112162668757032) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 101162318291000) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 1098976173398786098) (lf 2105591) (lf 2105591))) (node (node (lf 12550643867) (lf 117660831105096) (lf 12550643867) (lf 12550643867)) (node (lf 12685107357) (lf 8855364996966898057270) (lf 12685107357) (lf 12685107357)) (node (lf 16443580645) (lf 1044909887320064008) (lf 16443580645) (lf 16443580645)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 9298086833846011674640) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758972100) (lf 122606687084582) (lf 13758972100) (lf 13758972100)) (node (lf 8255332403) (lf 828760191729549324) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887580933094851559428) (lf 1008895936393117712) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920813158069854226) (lf 8264952078723155656732) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12618104422856248672326) (lf 990873288258060308) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018089) (lf 8560054953404329705510) (lf 17249018089) (lf 17249018089))) (node (node (lf 12147925125) (lf 138549404860456) (lf 12147925125) (lf 12147925125)) (node (lf 31339638497305) (lf 1008926169741606952) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826911) (lf 945863680263340100) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 8117477222917199183932) (lf 17249050873) (lf 17249050873))) (node (node (lf 85835946946058649289785356) (lf 136353133650040) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105529) (lf 138552156323912) (lf 2105529) (lf 2105529)) (node (lf 15638257831) (lf 8560036922513145774088) (lf 15638257831) (lf 15638257831)) (lf 3440943))) (node (node (node (lf 4764852231) (lf 3408241) (lf 4764852231) (lf 4764852231)) (node (lf 3825541129) (lf 1008889885857480728) (lf 3825541129) (lf 3825541129)) (node (lf 8781650092016033906830) (lf 1004413776705437704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798452) (lf 891820483057057804) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187857) (lf 112163273506840) (lf 1187857) (lf 1187857)) (node (lf 7852171315) (lf 1080976071224852508) (lf 7852171315) (lf 7852171315)) (node (lf 2040033) (lf 1044957720237375526) (lf 2040033) (lf 2040033)) (node (lf 16846250171) (lf 8560199068592405823526) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253401) (lf 981891932828155950) (lf 1253401) (lf 1253401)) (node (lf 1116994424628740248) (lf 918834391621746740) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 942181) (lf 122608834936902) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 1044943972449714246) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 1008926174237950042) (lf 270359) (lf 270359)) (node (lf 1459221259480481796) (lf 1117015860944044104) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108807751488355205487820840) (lf 8560117987306438590472) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3440955))) (node (node (node (lf 22541666164741) (lf 3187075) (lf 22541666164741) (lf 22541666164741)) (node (lf 499755) (lf 1008889885857742872) (lf 499755) (lf 499755)) (node (lf 1728595) (lf 122608163454988) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 9002776801278559600660) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 107212853280796) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 1080959575597105192) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407855819) (lf 1004410480989077554) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 891806191956049962) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10805780629) (lf 107214598111286) (lf 10805780629) (lf 10805780629)) (node (lf 1126003273486450858) (lf 8855364995867386429492) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925315) (lf 122610311331932) (lf 1925315) (lf 1925315)) (lf 3178773)) (node (node (lf 1826971) (lf 8855121781696298680336) (lf 1826971) (lf 1826971)) (node (lf 1035945575395639430) (lf 1080983771027472474) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 891787500258377736) (lf 16040943819) (lf 16040943819)) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 981863889644355600) (lf 1368227) (lf 1368227)) (node (lf 113813212455051) (lf 9298140915524447191126) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 1044926379994693644) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885804043) (lf 783715955024183312) (lf 2885804043) (lf 2885804043)) (node (lf 131403384938639) (lf 85766739132444) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810581) (lf 801722103908155412) (lf 1810581) (lf 1810581)) (node (lf 13872496543863466164280) (lf 7453367392674450538516) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268876947) (lf 113260637044776) (lf 10268876947) (lf 10268876947)) (node (lf 828762948696850582) (lf 119852807815208) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733389981) (lf 1004410481660166204) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056431) (lf 7305793459875714990136) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 131952334995528) (lf 12550627467) (lf 12550627467)) (node (lf 12685058205) (lf 112162668871738) (lf 12685058205) (lf 12685058205)) (node (lf 1892455) (lf 6936642379230459625480) (lf 1892455) (lf 1892455)) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3424615) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 9298167898639304491024) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 14966161471) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 1098976173398310924) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723147) (lf 1116999919636250640) (lf 5301723147) (lf 5301723147)) (node (lf 102816619585683) (lf 918836589034422300) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430134471) (lf 122605479493652) (lf 14430134471) (lf 14430134471)) (node (lf 8389615731) (lf 7231952430489609371686) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838675991) (lf 819750800632234030) (lf 5838675991) (lf 5838675991)) (node (lf 11511025036863824265240) (lf 1117015860944044072) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778319) (lf 1044942872669577284) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 1098981670956924988) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230805) (lf 1008919579315667022) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 1080977167783411784) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 6936741458422261956616) (lf 16577781927) (lf 16577781927)) (lf 3162419))) (node (node (node (lf 10134560903) (lf 3506545) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 6715425574329711493144) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7584096335) (lf 1004423672310235144) (lf 7584096335) (lf 7584096335)) (node (lf 16980549875) (lf 108858899480588) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140957193) (lf 981891931351760920) (lf 1140957193) (lf 1140957193)) (node (lf 7852204085) (lf 8265069172313467502620) (lf 7852204085) (lf 7852204085)) (node (lf 136354475983000) (lf 1004400584847409194) (lf 136354475983000) (lf 136354475983000)) (node (lf 70926889558125) (lf 6789203553321033809962) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31337759285257) (lf 1080971124630487086) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 1008905279020531764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 1044946171204460618) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 1099005860212736104) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 1135026965952036954) (lf 221199) (lf 221199)) (node (lf 1026932878448541828) (lf 1135043453861691464) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803301) (lf 7305757404690416893960) (lf 136905372803301) (lf 136905372803301)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 499725) (lf 927853683625541656) (lf 499725) (lf 499725)) (node (lf 12470512451469747699730) (lf 122608834625548) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130775) (lf 8117369114535909539860) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 981891931620196380) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 112162266054696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029675162) (lf 97863783407666) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054572732) (lf 1098971775352274986) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805780617) (lf 1008913531129298998) (lf 10805780617) (lf 10805780617)) (node (lf 1548349) (lf 8855446060660679245876) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 127558314983528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375385)) (node (node (lf 999887088542466190) (lf 819734300642836496) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 40136939708425) (lf 1117015866581385312) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 8560280116893024223240) (lf 15772246187) (lf 15772246187)) (lf 3211601))))) (node (node (node (node (node (lf 90119) (lf 3195219) (lf 90119) (lf 90119)) (node (lf 6509830169) (lf 1080943082922639376) (lf 6509830169) (lf 6509830169)) (node (lf 4899512329) (lf 8265105228598277226574) (lf 4899512329) (lf 4899512329)) (node (lf 7584211023) (lf 828743699054886924) (lf 7584211023) (lf 7584211023))) (node (node (lf 84122371432583) (lf 3359103) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567594852390) (lf 1135019266484961304) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14698569875) (lf 120952655151116) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 8117396136133673811988) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 95668450738216) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 1116991671687872552) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 1004410481391730744) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 846774593728774194) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 927848738104918074) (lf 3959660571) (lf 3959660571)) (node (lf 8389107771) (lf 112162400436278) (lf 8389107771) (lf 8389107771)) (node (lf 860261) (lf 747672307484426248) (lf 860261) (lf 860261)) (lf 3522841))) (node (node (node (lf 1597587) (lf 3293533) (lf 1597587) (lf 1597587)) (node (lf 827433) (lf 927853683088670736) (lf 827433) (lf 827433)) (node (lf 8043708269824413548682) (lf 9298276025712291807322) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194345) (lf 846770192460890124) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476885643) (lf 107212047974416) (lf 11476885643) (lf 11476885643)) (node (lf 1974417) (lf 1008892084880736284) (lf 1974417) (lf 1974417)) (node (lf 14832672917) (lf 846758100181942292) (lf 14832672917) (lf 14832672917)) (node (lf 16712130793) (lf 8117513229723985657876) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537345173) (lf 119859854393384) (lf 10537345173) (lf 10537345173)) (node (lf 1515577) (lf 113263388508200) (lf 1515577) (lf 1515577)) (node (lf 123709890863261) (lf 103361341546556) (lf 123709890863261) (lf 123709890863261)) (node (lf 1153058960071049438) (lf 1044936275868319800) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 51129237069845) (lf 113263389466702) (lf 51129237069845) (lf 51129237069845)) (node (lf 516155) (lf 8265105217603160948794) (lf 516155) (lf 516155)) (node (lf 7449927751) (lf 6272640657369000624136) (lf 7449927751) (lf 7449927751)) (lf 3309861))) (node (node (node (lf 107762072748165) (lf 3309929) (lf 107762072748165) (lf 107762072748165)) (node (lf 8486322024707295297670) (lf 9150287705672744402968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 1004393985495842824) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 1044936275599491084) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 783715955561054232) (lf 11745239183) (lf 11745239183)) (node (lf 8929061900174174208146) (lf 1080949679992668188) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 1004403883113906214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 9002839861568947552294) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282175639) (lf 107214061240366) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297269) (lf 9150395804158429397038) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 1004413780866187334) (lf 1843297) (lf 1843297)) (node (lf 2105569) (lf 8560280149878373056580) (lf 2105569) (lf 2105569))) (node (node (lf 121508719730837) (lf 981902379597906006) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 1080981565829988424) (lf 1663171) (lf 1663171)) (node (lf 57731273269289) (lf 9002812823478508863496) (lf 57731273269289) (lf 57731273269289)) (lf 3473719))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 7181131819) (lf 918834389742698520) (lf 7181131819) (lf 7181131819)) (node (lf 7583899665) (lf 1099000913752653832) (lf 7583899665) (lf 7583899665)) (node (lf 16712114357) (lf 8560036929110215540756) (lf 16712114357) (lf 16712114357))) (node (node (lf 1204243) (lf 89620666974236) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 8855446047466539712540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398212635) (lf 1044928579018416170) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 828755797172748330) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330428900450345598984) (lf 878301994975412276) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393259) (lf 963882482523619380) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 1044950569250971730) (lf 1876163) (lf 1876163)) (lf 3375377)) (node (node (lf 86441664369572614215221262) (lf 1117024662070427760) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217785703672605851654) (lf 1117005970976735310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355549880550) (lf 7305793433487435923464) (lf 136355549880550) (lf 136355549880550)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 1106053) (lf 1106053)) (node (lf 1319069) (lf 7600869285471334072336) (lf 1319069) (lf 1319069)) (node (lf 58829979639883) (lf 8855446074954330406990) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 81371108376588) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174032212100) (lf 3506559) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452175) (lf 9298122867041077215256) (lf 11745452175) (lf 11745452175)) (node (lf 2007251) (lf 7248535564) (lf 2007251) (lf 2007251)) (node (lf 66528440393833) (lf 7305757411287486660628) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 83417800140907063963435012) (lf 100066497314856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957911) (lf 1080963973643681832) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567305453124927516) (lf 1004418177973239864) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 909407) (lf 9003001997752602951730) (lf 909407) (lf 909407))) (node (node (lf 6107389979) (lf 13691543624) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810909) (lf 1135007169977581622) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564549) (lf 882780298318807048) (lf 7852564549) (lf 7852564549)) (lf 3473693))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 8265069165716397735952) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 9298276037806919712880) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852679251) (lf 1044928579017981964) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946263563) (lf 927848735286345744) (lf 1946263563) (lf 1946263563)) (node (lf 32439284424723) (lf 918829991964557340) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 1004411578487455764) (lf 1761367) (lf 1761367)) (node (lf 16712114409) (lf 1098959680724369428) (lf 16712114409) (lf 16712114409))) (node (node (lf 99516339626117) (lf 131954482479144) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772715033) (lf 138552156323880) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353181) (lf 1004411581708681284) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 8117450201319434911804) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 123158994116704) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548449) (lf 123158993305672) (lf 1548449) (lf 1548449)) (node (lf 16040927463) (lf 7305658325498614562824) (lf 16040927463) (lf 16040927463)) (lf 3424553))) (node (node (node (lf 2617319431) (lf 3260781) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 83567715876888) (lf 31338833174537) (lf 31338833174537)) (node (lf 999912930287337614) (lf 882780300131205128) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681444) (lf 1044938474622779404) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706439) (lf 878304192119652376) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579221) (lf 963882480913006620) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711950551) (lf 1004413778718703654) (lf 16711950551) (lf 16711950551)) (node (lf 16846315739) (lf 7453367402570055188518) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 927848737299611694) (lf 12282159239) (lf 12282159239)) (node (lf 12416622745) (lf 1080959575597318190) (lf 12416622745) (lf 12416622745)) (node (lf 15101304993) (lf 1004423676470984774) (lf 15101304993) (lf 15101304993)) (node (lf 3285391) (lf 8560199086184591867974) (lf 3285391) (lf 3285391))) (node (node (lf 990895282853224602) (lf 1117010368419266646) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1459205866317692932) (lf 1117012562409111624) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 62129453998121) (lf 7453313342881852227592) (lf 62129453998121) (lf 62129453998121)) (lf 3309881))) (node (node (node (lf 22541129293831) (lf 3473785) (lf 22541129293831) (lf 22541129293831)) (node (lf 1053937981793255562) (lf 927825091357114392) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271052682723344) (lf 122606955347980) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 9298276040563618513076) (lf 7231889370199221420052) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570207763) (lf 878300893853155356) (lf 5570207763) (lf 5570207763)) (node (lf 134702859460787) (lf 810743593928343592) (lf 134702859460787) (lf 134702859460787)) (node (lf 138003542139091) (lf 1099000916034355242) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719037) (lf 846770195682263082) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268893321) (lf 981891933230809140) (lf 10268893321) (lf 10268893321)) (node (lf 138001260109979) (lf 1117004869854494772) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 1099000918718709842) (lf 1892547) (lf 1892547)) (lf 3490065)) (node (node (lf 1826977) (lf 684626313029550096) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442498) (lf 1080981572004216918) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742763) (lf 7748524298456525225992) (lf 7315742763) (lf 7315742763)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 1319057) (lf 837748700360425488) (lf 1319057) (lf 1319057)) (node (lf 12175328519691862294538) (lf 9298239990318203011150) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194287) (lf 846767993437601804) (lf 16175194287) (lf 16175194287))) (node (node (lf 1138699) (lf 878287698908119056) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 8855446045267516456984) (lf 96218744414351) (lf 96218744414351)) (node (lf 14161584277) (lf 747678908379611156) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710259515496) (lf 8560136008302017871892) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182836931262867980292) (lf 10939334696) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 1080966172666970152) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 122607895412792) (lf 14832853197) (lf 14832853197)) (node (lf 2105583) (lf 8560136028093227171896) (lf 2105583) (lf 2105583))) (node (node (lf 14698127515) (lf 119859854393416) (lf 14698127515) (lf 14698127515)) (node (lf 16980091067) (lf 8265123229802647207990) (lf 16980091067) (lf 16980091067)) (node (lf 15638241477) (lf 74774038544392) (lf 15638241477) (lf 15638241477)) (lf 3408159))) (node (node (node (lf 106501) (lf 3539297) (lf 106501) (lf 106501)) (node (lf 10847144907794660253702) (lf 8265123208911926280208) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14765629642) (lf 122608834625599) (lf 14765629642) (lf 14765629642)) (node (lf 7718199347) (lf 882803388063301644) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 1008913528579162128) (lf 1171471) (lf 1171471)) (node (lf 11289920815357093109778) (lf 9150395794262824747036) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12617996332616565440534) (lf 1004423673115541524) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712016057) (lf 765703203366191142) (lf 16712016057) (lf 16712016057))) (node (node (lf 6641530511650192507012) (lf 138551552344104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524279119913) (lf 1080983764853276712) (lf 66524279119913) (lf 66524279119913)) (node (lf 794719) (lf 1004418178778546244) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 8117513251714218213436) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736280084) (lf 138552156905596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750106329248) (lf 963883575726948424) (lf 140750106329248) (lf 140750106329248)) (node (lf 16040911047) (lf 747672312182259720) (lf 16040911047) (lf 16040911047)) (lf 3457327))) (node (node (node (lf 4764917767) (lf 3441009) (lf 4764917767) (lf 4764917767)) (node (lf 7046897705) (lf 1080947480969150488) (lf 7046897705) (lf 7046897705)) (node (lf 6510207049) (lf 945830694914506760) (lf 6510207049) (lf 6510207049)) (node (lf 13724936103172250566708) (lf 1044942872669356044) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9346855575561) (lf 927848735823216664) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 1117004868243882012) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843353) (lf 122606687453222) (lf 1843353) (lf 1843353)) (node (lf 16846119099) (lf 945847188461338662) (lf 16846119099) (lf 16846119099))) (node (node (lf 13745439023113) (lf 1008901984982138926) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 112162266218548) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 1098987168514957382) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 1098987168515063878) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 1008926176385433690) (lf 270351) (lf 270351)) (node (lf 15369609413) (lf 1135030259721961544) (lf 15369609413) (lf 15369609413)) (node (lf 108807456308923179341512744) (lf 828737105475076104) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473723))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 352269) (lf 1080947480969412632) (lf 352269) (lf 352269)) (node (lf 50033618214931) (lf 107758515421196) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 6789203541226405904404) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 112163273539612) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460757) (lf 819754091852234792) (lf 134702859460757) (lf 134702859460757)) (node (lf 138003407790235) (lf 1004411580500721714) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975676) (lf 945849387484594218) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 101715094446217) (lf 112163273752630) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126003273486450842) (lf 9150512901047276126260) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990851) (lf 1098999263142862940) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 1237135) (lf 702640711539064848) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 1117012568046501978) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 8560199052099731406856) (lf 16040943787) (lf 16040943787)) (lf 3260747)))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 1008885487811231760) (lf 1400995) (lf 1400995)) (node (lf 129207314784459) (lf 8855446079352376918102) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 91266713174028) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033287691) (lf 878297594512916496) (lf 5033287691) (lf 5033287691)) (node (lf 1071952929991475342) (lf 112160655343644) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2007237) (lf 1004400583371014164) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259417144) (lf 7748515297854340235284) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 99516339626131) (lf 113262784528424) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986675685277862) (lf 123151745351720) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101305037) (lf 1004411581171810364) (lf 15101305037) (lf 15101305037)) (node (lf 2056415) (lf 8560172056890246201400) (lf 2056415) (lf 2056415))) (node (node (lf 14698111115) (lf 131954482479176) (lf 14698111115) (lf 14698111115)) (node (lf 16980091061) (lf 1008908577555415098) (lf 16980091061) (lf 16980091061)) (node (lf 7449944167) (lf 8117233999950018412552) (lf 7449944167) (lf 7449944167)) (lf 3178789))) (node (node (node (lf 565253) (lf 3506535) (lf 565253) (lf 565253)) (node (lf 819750800901554310) (lf 9150666003643397701648) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 74773166129160) (lf 5302214727) (lf 5302214727)) (node (lf 16443662515) (lf 846777889042399244) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723143) (lf 1135014318145765392) (lf 5301723143) (lf 5301723143)) (node (lf 133602945163411) (lf 112160655605788) (lf 133602945163411) (lf 133602945163411)) (node (lf 16577650887) (lf 1098959680724262932) (lf 16577650887) (lf 16577650887)) (node (lf 8389615707) (lf 7305739406784581795878) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175955) (lf 878301994572759086) (lf 3691175955) (lf 3691175955)) (node (lf 11511308765289750364184) (lf 1135030259721961512) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1843423) (lf 107759388057668) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 7453376426261984362564) (lf 17249018081) (lf 17249018081))) (node (node (lf 121508719730843) (lf 1080977171206242382) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 1117005965339246664) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 7231889363602151653384) (lf 15503777959) (lf 15503777959)) (lf 3309875))) (node (node (node (lf 11208302727) (lf 3178869) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 810731500642664472) (lf 1400875) (lf 1400875)) (node (lf 6510206993) (lf 1044909887320743944) (lf 6510206993) (lf 6510206993)) (node (lf 16443662517) (lf 115455969345548) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035172900632860393480) (lf 1008913529116033048) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 8855364982673246896156) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 1004403883382341674) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 9002812842170206535722) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84626873552489231146975240) (lf 1116988376039227438) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399648939) (lf 1080962874132201524) (lf 103916399648939) (lf 103916399648939)) (node (lf 13060808272824844976194) (lf 111057922941002) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3326217)) (node (node (lf 778267) (lf 1080987066810892384) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 963883583645859918) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 8117414143935113560072) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 3441021) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 892989) (lf 981896879154085912) (lf 892989) (lf 892989)) (node (lf 12470512453668770955282) (lf 122609103093772) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130743) (lf 8560090972305744085012) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 1008913529384468508) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319124) (lf 927840484519739432) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029609626) (lf 122607492759602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609204125884) (lf 6936804531906789441586) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12416458905) (lf 1080971125167358006) (lf 12416458905) (lf 12416458905)) (node (lf 4094124085) (lf 9150593965840568942644) (lf 4094124085) (lf 4094124085)) (node (lf 1876069) (lf 1099005860212703327) (lf 1876069) (lf 1876069)) (lf 3408153)) (node (node (lf 2214830105) (lf 79169669365776) (lf 2214830105) (lf 2214830105)) (node (lf 7047028807) (lf 1135030265090900064) (lf 7047028807) (lf 7047028807)) (node (lf 7584194667) (lf 990866692060708872) (lf 7584194667) (lf 7584194667)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p27140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e423eec83510391dbe41a876e8f0b20d43c2400d8fba00323d4c7dd0f511d963ee87648ebf1f743af475190521d42413c829104d200e41488028ec720a43b1480d90522032428c85b10b11ede42d87b68f3721b43cd481390da204a420c87d10f51f4e43e87d28f8321f43e0479d91121e723b0c8890ec11d5644487549033222440c4811911220423e8c8890fa11f0e44487c2907f2144431482590a220923e6c8510f99208e43388228fff219c3ff47f590ce1fd23fec8770ff9157e43a855e8e9321d43a4480590ea2012388c8910e2120f644587109077223c3884839911a1c423cec8870e2116b642085ac8f3720f42d64799907e16b22afc8390abd1e5641d855e83cf1e6c0f347738f3a079a3b8c79903cd1d863ca81e681e71dcc07947558ee203ca050c761014100363aa800c8ea31d4400647498e9200321adc3a706b50d761d3835c89d314e427444b58a7612d225cc53b097112de29d84b6897714ec25d4413877e104a20bc3bf082d10461df841088ff0f0423f454d8a6e1532800c21f202d02562a080949fef08747fb4fff843e40027f3c34f1fcd3ed62df8fb49f7319147dc4f8787763e1a7d4c3a71f513e6e1de8f9a9f470f0c7d14fab8a823eaa22ac54508a909ae10f826a84df087c137426d843e09b21eec3c307b913e62a084f8885b0f1c2164427878e109a212c3c70849113e2a2844e889b151422644538a8a114a122c21d0489090610e8240848f08741234271843e09c214bc0a3052d0b0611082c0858b088416244898792122211fc21d047d0fd61e283f4898f150c26342c984420b22161c22105850b1e11082c684e7087c13943f3878a0fca1f7c3c507dd0fc61e283f088570f1c2154f6b8c2a3daa280c5410a0113f62a084fc89f7150427d44ff8a8213fa2a8c53f0aa10fde1e283f69fc3087c7f0457b8af63ffa0e9c22103a50c4e10e8312a05f1654337502d82c640ae417878190da1e02814c20101623da40ee81b4848716fc12147978f2e079a813c0ef20091de64148779022940962b6866e8f5f21b43d750238f92205641a88148f8b21b43e250218a162dfa80fc19503914076329901b87a61fa4432501981da401280bc28f014609ba80acfd710c9404e2de85b50d710a76393829d03f90fde03585bf07ed0f4e1dd83d2a02315bc00f8faea01f051c190500d830e06da805c19f018607f23c9c7df0f2540261098182a00f1b341ba4ddf8b6a17926d0c6130c2215f26cfc147063921ae436886a9b0b37846ca81ad1b4106ce6ef8d9f036206cc6c24d9f9b3e06b46c94ddf9b3a36340d78ddea00b0eec01e81151fa20f4a801c93311c601dc45e5001878e17f42be4fff8ade007c1224ffd83d207c40c14ffb83de07e40c14ff9802e007c0454ff780be09127fac5bd0b721c9a7f9c20b03053fc639d83b69fdf168c02885d901063fb6423875d90521d727f5c04102f202427f4c21d0b6a09027f3c2151fcb0e7c1db4fe3832a073a7f0c5fd015609c27efc7290c9a1b927eec5850bb13f6e50c80b1157d3f66204858507a5300e5fa8c030a0a2fea1eac58b07a91fa641487e89faf20a43bc4fd58c52189c3934fd38676194a7e8c7eb0ef71f743bd4fcf8ad615b436c4f6d8b7e3db2228c53f019211427e6c74704360eda7e5c7470aa13f2639d86fa90ab21ec43e885487a30eec2c583d09f8f1b1c39a87269f8b0f142a2854307ed1ef643a87bc9f8718045ff4fc184263efe06480e49f7b09541258ebc9f7716442c68f4c9f730414244430987520c223acc7590fc53ede01983d084870874035829504853ed61868f6c9f6711a422e8a268f6722243d9478b905a1b2643e878a83c319d40f046c78d921b1c2be4fb18bea187a7d7c21d04853db610e8f6c9f5b06242754f758a8a03447ba4fab8d9e121427e4833906a20ca0f0c3a90462182414581e106153ea6362818f06b53e9e36a86110e4d3e962a086d70e4d3e8e02283dc9f43198c37c41d38c8a041416241d183a207a40e94f9f85ae03b408b4f9d8b0e08b27cdc5ab00b20fa27ccc7a10eb321dc3ac4f9782aa020a7cac6cd0e4d3e4e39b86f49f232044444877c9f1f1d2c3f043cd87760f327c6c6df0ca93e2e1dd83d49f130d940fe484d90ce21323a7c74f10c619523f9c68902a60c820b9c7f310ea1f820b5c17302d607f27c3c58f007a0f527c2c0ef022d3e0e10181e70a9a1e54444882a9f03045c3bbc7a50d5721443bb46a38d461aac3934f7f827a19cc7bec1671ef71a7c7bcc785106a21c27bbc3a9027619d4185869f0f86222443440958d9613f2049c095001e024a214c6a70d6a1c9a07bc3c701ed0c4e2da831300ce091207bc5fd015610a207ac0f701ea07f27bac61d08a11bfe2a2861d08a91bf637e87130dfd3dce0a3834503053dc62a284509edf0a3415447ed90ea1fca3a5c74b0fd9212e0a481fc90171d3c40548458bb21d363a688448ff31fcc43a884a8ea71d4c3fc47ab8e5e1a6a3b6c8750f55053642d876c828b05340a88028828705140a180289edb01ac1224f6b8a8210642284f698162037a14bc21d052e09aa7b3c1eb03e2073a7b2c5830d2a193a781cf031eca0b741668f089e070b647814f659eca3c0e17182d11e053d9677f82d51e353d8e5d7846914313d86231845917c50f3e1dd83ce9ebf00c401d80371b09) (q (ReplayFast.packedGroup 6 0x127c35c50fd807e0f3a87dc5b307e943e687a822ca1ef20fc32950f58ca643ce41f87a4a1e3408c25d50ef80be08fa876c3a70d821e7250dd0ed14362eec2308a1e943711a422e8a1aa1db28845de845f17a541f6321907ca1d71b0437350e98e86405a873c6730d2d439601882550b220b747ccc0831f3208b2871c04f0066020c870c759079d437e0d086d709f93dae3968f6a8327030c06280288323064c0c890dd8112021c01450998e72426286dc1870d820d6a86cc21b10b5435e33b8141061543561c8826120e9434e28581b8a1a304f433984b8a19f1f143ea50cd8556191c18045e9830e0e242f44b7787122dda2f4c5e920e9432e3e58836a17f123c263478f90a21e3a5dfd0bf08c611745df4adf88c6115c56f50c988ba2b1a819c2030312141c819854c96f7080c5bd50c7866604ec33a830a9f873f0c5fd50c58b9a3c9a5a2c5cb1689430e0a984c69493141452450c1840e059a081c6730d3503fe08180ff03f930560ca8378946728cc60a8bd908c22efa60ac45b08ce3052519ca3f1466116451150a780f2422a835c52d20d6429c01450bf97b2115c60a4a6384de186453150bd8c3a0344229505b8282416a85dc46917a913ae36284eaa17342e451d8c1108b62f5285cd0b91466115c51150b988ca117c5df4b7b830e1b14283835d0bd32dec0dc45e78bce15842f450b7885a10e285ac1410cee079c3e48308a16704740958028a163013c11c50af8bf609c2856c10d03fe06da855c6bf0dcd42a63c287c8a14f064409081caa14b0ab47d450a3855a0d6a850c0f905813dae2a68f6b0dc93c1616082ad1e09427e240871b09f942761e483c709f542560ca81cca0b719dc18450478842067c27f5037803604da5c1c419170540867ec81b49f6f066c0fe4b838e261c5c27f8b8183e63dc25bfc88503712dee3c887d896ef061c360905b03712d1e3c08770960f07cc27f4a158e9a1f8a228c451054e2d1a228ca15168e11445838b6f206e2dfa5b7c21120e12d1e5c0909d142a2d1c5bb80c908a20834583904716fe154438b84531f6e3efc0e88b6180c23faa5a3c45916c12c1e5b7852d08a12ade0208f8d0051298e2fe8f70911b16ec1fa45259bc6092c76544518a4a085c55b888d16fe1d1c2a8852116de0a9c5c08b830c020e445838747042e1544281851316f62d840c484590b9e11445bb488d8a4a0a9c8238b808a4b2adc50a8525111a2e0a292d03716fe086c84e8b810e8a40dc5bf85510a4a2dba446d09d1702080453181ed04362dfc22f872d0a162ddc5b7888d103220ac2a64a63a13a2e043a28fb701620e44531855120423932531d09d17023edc3a282a3168e02e41c880b1160e0edc19382010a0642546c6886d03021dac3b48a630f021b240b381db037142762348b7f16de410610d87472081426e10c8fef8e723fba82fc26f04d617f482f50998a4a154284bc21b208112ae0e886fd095610ea828c2110e86414284ac07b16c1424e108852720e14246295843aa11f41941e942bd847a0af40145073830e41ca846c191032600a2839c38920e5422e09d8166a113065c0e7508783fa0c5c14f5085832204840e650838e2a1c6c37d508189ae024a83fc6810e4d41f63208726a0f7183c1445079841e3f8a83bc5d90f431d343d05075830e41ce360835ca0e31d0c2a8484b8a86212a837c26106b941b641c8813097541260cb9048a0d704c40e550698e72149480b409583e60252833c22d20cb1ea43f5506383ee060a830c6d70a01417e0d084fea0bb1b243cb505b8dce22163c988848cbb197437a44eb831e13aa822c147064540e62da90589f6f3edc5bf90452071416602f8faea0171d0c80550578c2e18aa82ac5b51f5d414e0c08092a08b0a9c8224fb796de41143a18b0706fa086c2a885030a4e144c55b8b7b03122d841538a15040201ec1518b47016202e40dc8fb701bd41462918550a08b0ec4822504f8b7e0fd2826c1f301c9412e0c485090d7e13aa824c41909fd077642987b30fa20774144504788c62d82822cb8116de2d84231846716fe2854821c2192083147c2a844518d7e1cac373888311021f7442884eb0c4a10343028450a07f068436b84fe910f221c441503d8f0e207a81dc605051140e650a903788ca2d8281ac6690de940ce3c581b8a06316542f2501784321542805c2191fdf14842a84fd98d921dfa105c20b024e072a0eec1dd06b93f2e7c6808e8517183c1454fb7829a1e3a7d6c80b0fcd3e8635f84e89f3f15343738f6b908220b2446c6151ed622347b84f8d80b601740fe47518ea21e527c1c1e710753dde30a84529ed3006404548918b1e4072447c6150c5522365bd840d106b1afc41a488b8e5a2226285854c910f20cc2a6487d820a1914163487b8a6e3e0a43bc4031fdd078619881e08b1316247c6487586663dda436c2011ed1219e2a0900a90c700cc7ec485b8a7e3f2a1eac3bb07a921661dd8fb6906b14e47d64829807a3e7a40ec7351f410a261d5828887c70ef41f143e9877a0fa2185c3a906150a2e1d5828a882b0efc20a428787560a1a3efc03d079d11f61e0847c87cb0ef41f243e7877a0f9a23cc3c108f111ee1e0847a89d714e427547738fbe1dca3edc7df0fb51f2e3ef87ca8f771f7c3dd47b18fbe1ec23c3c7df0f0d079e41a81e681e720d40794791906a) (ReplayFast.packedGroup 6 0x32f206bc0d7191907ee564850717a9035e2468cb309c207ec0f7854105d232bc8c78c4501ca102c06b42e98a8215141ff843f17710156250805481af037450e405598ba466c64684910ea60eec2c2803900aa035c6ad8d630c5e3e2c3f0855f0357150c2a285a50b46333c1fb8d4681af00e46468585077612442a185350a8a026c23b8c3b1ade0ba4204886301ae1f843f587e30e961db43f6875f0eca1d3420b841501b6139412c81ab1a960fdc66885a5009e42c411b90e30bb2175c33a860902761a4c27341ab8b46014422181ab07d111de01c913902e63e2a174cc8d0b0a124462c918f1f16352c3f087ed2269015624880551ab617b46b541ab8bb2020c34786932236434206bc4090b0a012c06b82590eb1015662e919b0ea632343ca805518aa102417440db807206ac06d80b485d307ec0f780dd0866039450c4055a3361e546b18c3918ba1d4c01c8c8d0b0a3e2c3f3883f0fc220143a5855d0aae0eec29a82e90d86138c8c78d4707f601543058b4708ee12c425980bf08661e1c282864f0d2620ec2a581e68f0f14fc5d747118f0e1c425a3c55d0aae458202ad18f1a8e05e40368c390a7e14d42a283e307ce12cc02a843317c629f42a58b4702c10ba601c85851f161f9c412883f0fd61d943f088050a8215148a4847f19f2002c07382e908662f82174c179008214fc2a08d790d2a342c1748433026e2fcc0d2845f01691e568cd85ed0f2a360a699c585081209642ec47958aba466c62e8753007232342c28f8b0fc22014270847f01ce1fb404d84130fce209441f87eb0eca1e5402081791a6635e632982cb026e06948b380b49a6705e429f85430fe91e568cd8c5d0ea6323427085ed0a82318c204843917591d4e2488c8d1a66351469b85830c5e46846bc83bf22721d4c3ca51a18a8615142d285a3233f332c1fb8d2e9af317b46a044e789ce13947c14d3b80be0242689c5430a8a336c1fb8d5898bb466c6468d79233e128469d85831f161f8c3a68c5d0d1a34ec219919d0a7e151420285d3175211745d74c5da33632346bc919f094234ec2c18f8b0fc61d3429f854318ba1a54689817b09b931766468d3b234246742c185d92346096462e51a38a7e150c0bc84dca34314fc2a1840909ba05e462e519f8072128469d519d8a8615142d285a319a60fdc6a7519b894646661408cbc9afb13848a44c8d991a0a046be50758d2e21ac41c4a95978a11745e3481f80b216ac1f3481b8c5e2a547c247db82aa13a629f854309b9014e318877b0b1e0eec16b882901da195432981ff031218d415b82b50a1213a41c4813b1036207c3e287db0ee6431c0299074a32f204c3b8502d827a081c396902d0a99465619d8f7e8feb1a3426e40038bda202440587f50fce105c00183d4a32701847e25191809e1d228c7c5430a8a2b025b4cb6b1562141c5b4518d81de0442213c5430a8215142138425004215cc2445153a2a61faa8c5c5410a8a462605585fd0859461e3158a44888b12cc258844508863e0a05fc0bd017e1d228c2c5430a8243228c1c50714fd405619283549537092c8714a95a02a1952521ca4315362a442858a949537141c2848a9aa3030e7409981cca2ff128c0e5517d8e3e1c641d086faa0f7030483d517b8e3e1c648bcc66b0de945de86484ac95c3150c2a085050a162b828bacfd1022145ce2a1854101ce03bc0768c8318e219142445171990631c4864c3c91f71413e172822ca09b150c2a2912521c62b7e63e83f718d92b0603083f08dd31cb437446358c6a1b0415b4a4980d6413a522cadf21922b02521ca43149229127cac7371f29285650a85d69c0707a48264dff86ae09c26fcc059046d368e02180451b460a040158e0307b2010c0088df9093237fa8b7c28d1f5d44e604d91389b470a046d1516d84ee37126cdc2d505ca366a701c0430502380a8b5c57304e145a61af8fe0a2cf117c28751658e3a13e23dfd149101a1efa8b1c7210c55458623e800907d1457e2b68244a2bb09bc2b58fae9bf30b9431780ef035e3e143ba880508fe137c27082771bf237142fe842a82ff05fc0b881fca2b7026c2f68414a2b3168c201805107cd455e1868244a2ab1b3437b50b18b4a42c28a9c77b0229454634490c2a29f0e2432a514d8b2218c411682b50f7a1e7a3a8c233046a1d428a5c1b90d3e21ac3c6514981e218dc23f5117a22e20ea029c09d00a600328a3c4e108fd45160bc8092a2871fa47c3514182ba1024802513f8fd23e2a89ec6950ca540f681e8166a27710141e9513989c2105a89bc5a30c460ffc2eb4fed81023fb42eb5135887e1052899c5a30bad44c62b98272a25f1374317868d0ca544b616e822c8eb300cc1e987590101444e136911304d544ae09e810322533de40b1512781da0452892c0510105448e34a8450a24300ec0ae82551f31447e2b9866e8f431e842ea508f807e423c116511d8bfa02ac139511b902a20ea88cc5ef0abd41de2c390771f39445e29e80c103cd441e07682d3220d445601d82db02ba441a889c56b0032091a888c5a307c5443e25e910d80c20fd2082c1050c8a0b22885c04307b91eee30482870f761c42884c63101da442415a87bf0f7a3f5c42f8fd39fa60452884c32f0662045480a8652a047408c86b5107822a1ddc7ce510580a20fa2881c03b220304543bb822ca1ff))) (q (q (ReplayFast.packedGroup 6 0x123c68945c38a86248c431848d1a5d168681184b68af718dc15a847d21ae19dc87844438a8a150c1fb84e30eb246141868adb0af60f044318d2f093e344c221865508fe142424c8d4e896303bc07684b115b61914042455b999a0f14271875904b200c42c3822d0f4a20fc29f8543222a4404361815509ba1a343598d130886194a2a9c2e105b61b0c1d685430a8a1e52271c64f231e12d61408d548963150c2a080e701de122456d44438a861504317863115b63ee404241ab8ba2194a0adc7bd0abe0adc2f58dfe809b17042ce85a50b46170c02687592326056c27281ab010a0b5425841ab8b8216742d285a3009a1d648c9815b09ca06ac3618765096106ae8c98c3282b716942d1804d0eb2170c2ce8ccd05a60b6c0428adf0d8501362d185a50b82013404ec0550c9d01362d185a5009a1a4c68940858a8615143c3404d8b4616943a991a1081200cc61a85a10aa615642ad85430a6a151425184430936123c1e9919d15b61f84077880508fa11fc27084e30356462c026815b02ae12ec40b877300961d2404e84b4809b02142d285a3091e2b6c24d919d0ab2311c251844301de1d4c8d084090066154c1e987e1100a11fc271847d0fd61d7c3bd86b3186a168429f85350222141c02685c5153102162d285a3091e2b6c24d919d0ab2311c251844301de1d4c8d084090066154c1e987e1100a11fc271847d0fd61d7c3bd86b3186a168429f853502aa04440d2804d0b8a07ea026c08501060804026804b232e12ea623c5a30b4a170436187651a26182c2d185a50d861d94689825b0ea6468420480330aa6057424d848f07a6467456d87eb01de1dec3af8111035e41323b2c2dd0b851d4e2e08c3b0b461694349849f1a251a4e17285c38b4616942ce85c10ea6170c8d08765199a30dc3ac8693187712842724c3783022d1e0218d3a8d27168c2d28b471a26170c8d08c350b42167c2a985590a6a00bc2e3879f0f4e1e944028fd7107e1a4c2468ada8d2703bc23e811508fe194c32a813d0d261afc8364b478b86127c8d045c784b208b22e1c5c7007a168c2d28753064e30d42d085530ab2156c2ce85430a6a15142e18d13080a0f4c3f087eb100a1dec61b83f71f8a463c0248759187633148c282eb15b603bc23f847d200a045c3a48189027a12ec0ad8b47017a465a61bc5c7007a154c3a985a30b4a170c689840507a61f843de83270b4215642ce8ccd186e3fdc3ac8c3b19ee18fc17582c50036091261dc03d07a61f8440287bd01da401415a815706161f24247881515b612ec23e4c37860a0c3467b80ed0569170e2e3803d0b8530d62a18545186e0fdc61a45c38aa615642e145c78b4616942a985590b821394251803f1a26170e2e1901d07a6171483345c38aa615642e185c721f130e6879822c9867333456fc05f22ad287601d81148f2b347c1fb8cc88f0f33dc1fb8cc48ea716942d186c30f0e46143ca87590ea600bc56d80ef14392b6e2a1854519a20fdc6a547538ea6170430547538b4a168c36187190e46170468986b90d2a114456d84e5025a1d4a56dc7190e46170435c87950a7e150c0838ffb09b91e5638c853f0a861c8c2e08adb0e221e1c3ca8443093e2b7c8d04bb9a27e1e9a56fd1850b46463c56f8d4a968f14fc2a28b730936141c8ce4adf807603bc2d285a30936467456f8117035e193a56fc5530d561f9c7c54adb8f0e46142d1918f1a961e54221803b01de1694361855302aa04543558fd70fce219456d8d13093e44ec8d04adb8aa6156489e479582f21d4a3c3c5a50b4616740fc872306421e1c2218795199a2b6c0178ff718a52b6e2d285a30f2a33340fc8723064216747fb87870886168c2d286c30f2a33dc0768759143b05742d185a50aa615648a0811523423f5c24f8865227a344a3cac59d0ec91e1e0fc8723064216942d186c30aa6167412b875302aa05e43ac8031045a1e9c3ae8765199a102c041804904891d962a1854507dd1d662a1854518a60fdc62347538946170438c853f0a861c8c388c6b909b91b0e2a185451a120fdc663464f8a86151456f460b894613922f9c04f1f31176624e8c6a8aaf31bc8c58c7e8a97160488c44e79ac213846b544e580aa31aa25acce107ee330a258c4a31a2511de3178652882f127421d440f804204da02ac055077f462c140827719d50ba621f881e827f0e048a740578812216202ac055093a015a06dc5a5009e094c11b40d78b0a44ea02bc055191a32c402b84991956161401c83fb07a61f843f6843f22b632f202bc05700a9020621a853280af32342a28543195e0fdc64c918f188a126465580570936330202bc583009e094c016840907a61fac3af80dd01010156646854303de07d429a85452336015465b8cb11866072c66083bf0136160c06b8cab00723e2c3f087eb0fc61db43f6875f0eca1d342218057082e17c42f982e9195e0fdc8c78c99188a013c20480db04a61d247ee8083047204fc34786950d261c440b142e9998232dc655858300723e2c3f087ed013607bc0fa81cb00ae10fc20940578886160c01c8f8b0fce20fc3f0874b077e30cc2a185350a8213842728cb307923ee464f863105d21a3c349855f0be2103c41d881508ee12d425c83fb00ae0f9a23bc53f0a861514603850715b5110e2a185450b4a168c64c83f7195d0ba6318864f0dbe) (ReplayFast.packedGroup 6 0x1cc48cf51b78a0e062443d478b8a161e2c6f351b58bee09b28d9c45d14dd46c62d785e2986707542008c328e030d1438051af8ada15cc30f4885836e22147ef414f86420c7c0a78faea1e71cb4086850b21e543c68788770a3431ca410191a0a35b15d430f51ab890a106427c51a9821a44a28d3c19507320ae41bb51a58a5a07428d1c71d0e2e1bda8d0c38f234143ce0ff854d105e20b43c086c921e6058a8d0c50b0c9a467e8cf854ca27b16bc2ef481b8c36206a7a7c2052279149e29390169e7f147c42d46a18d4244e2380c2bb201d1a86339881110d21a7a34ec6a10e021a726f6cded1e9e102479f519f905e20b443588410d361c1c7ef519d814609ba8cdcbb508ae2fa28cbc6bf03121b948c9c885036d461e86a81870f2f1f4c3cb4887910e43aa8b0d16109b945be077854aa2cf123426351618902454289ec07922793f667ec815ea25344a434d515b86be09b28abc0210036034a8a7c2b90fe545360a98324a133086c84c5149891610e268ec5471a391ba60ff87290a16221c374514795be30cc20181d4a2830d2c35c478b8f16153289fc397073e0b1a89ec13d22723e067c881669ef304ec1998f791f0144e609e9138999f04ec667513b821a408289cc3e1097719cc25d51378276058a810c1ff2042058a89ac03f1f15442633a83330d3d1f263e4813b2211448608081fc9ef33de40b3511b81de11f288cc731222b059c7bc869aa2131e140b3510782a60c8a880c03f0459408e7318e5907f639727aace011e920ff47aa4df98b5637e26e3c101204536960c48b7f2155366e35b85e683ab366c6d282d31b8d05a61af82fe82cb05a40ea8164a1e7076c0db50f18f8a333a86dc52d0871435e26e848b098d434e281843aa187019c12250b586a6024a858cafb214f293c0868a9ca0db18045da506780d63eba7bdc6751ef635e2826c64d17b141260d08197074940d603484c107e9408e1b082c6a03b004400c80909fcf19d409d8f829fbb1f1486b4f6980223da27e2c0f905893ee607a81369f6f100c2048f449f3319347954f818cea1a7a7bbc0ef0e91215e435885685330a6430f4f4381fa0b12789c20d03913c3603083f2942b28541e94ead81da0ad2752c01904dd39fe16f91089cf714ec85a42bd84420af2255c531095537fe2c1913c9be700ec8834de985b644826f3c20321a535e610290a698bb119462e47598a0e1d622e3c5870b8d138e01d84e29a9f14ac81a48678d12219a6a3c38921b5349628e904890b7085c42d4d1f81923dda66ac73b1fcd0fde1fb8cd480af161402b4d1d964e117c5944cf3883a03342274cef8b2a1abc6ef4ceb8b5e16c43934ce18b6a45ba669c5972215331e28d8cc6999f19d41844cc78902331250dca2f143533160cb84fc981f15bc2b385de947301a41f84a3183e207ac0e54a2f946228bc22d8467181d28be5188a2f08b228e2661c5f5085928c6232846308ae28c265bc5b707e531fe03281fc98eb31d4514845b17c531d62328457144d31be637846508c628aa637ca2908ce2fea62ec4691761311e10680c503f9248e56d8c4712460ffc6f44c47988e2b6e2038ada988f248c6f34c358b4a08da619cc3305aa0b4c7524c339cf60b947864adf95be3c4c1728e7e95bf0b541698eac95b7102c2008f42924710141fc8df291b741f416348d98a8a03240fe4867891e430a431c8d911b615f2404c8231011206e30c857c902f02a4279842a8feb1c5c38e86f48f2b084c43390dd0a823eda3c3c20f076d1d660c487588ecb080c0db4759840606e2081c73102051d4e01d82e510351a4e6b1918b19dd0ad631882b48cef14fc2a08bcb1586142c5e8464f8a8615042838bea8b8b150c56745c381de451a2d0c0ef01da33ea258c5430a8218f4244409d893e12c404e8d408af718fc337454b80763e04116409d8b82182c258849f0b0e02142a5913710921ea41fb803b09c63e7468382d3013a33d22add18b0aa709e4637454b8962152c24f8257075a341a2a5c4b1093e347413e8c7889631704305854b096202141fd8585007a0f4c3f587a909c5152e12b84b18aa60eb42e085530946139401e808507f616141e987eb0ef6152c07783f7013a12c408b849b0ab631d40d78d248ab709f413f8c908aa731cc1408d168a97123c641854b1a1e123c1d6827d1a41152e2e08055006a02141fd858507a61fac3d48257006a138e16d822c813b0bac04e44b185a60b84679409d8e3e07d431f830d058a0b0c1d6801b01390fde2e083f700aa31b21fbccd707ee334404284b119960fec01f858507a61f842718cd30936336c317854b199e0ef402685ed0abd152e04283bd009a462c661854b19ad138e04284b119960fec1fb8cd109c6154c667918b1986335c13d8c6c8aa715042708bac89c712c42818c6d19ae10e48c5827b198512c624c8cd3020e02140f781f50b820ffc63681cb035e1c9438c853f0a8a461c56243f7810a12346658585007e0fec2468ccb0a8615041e48fb9198a0fdc29f848f19b60b5c3189005203a110e0aa87f487ef150c2a080ef01da33448648cc4813b08fc1468378810b1704042809c82af150c2a2919e810b12c42718759006209642c385430a8a154c116879f0f4e1e943de88051fae1fa441f91152202045c2ad86c302ae0fdc22180850af62b6c2e185a1229a)) (q (ReplayFast.packedGroup 6 0x14dc1f1857f07a61fac3f187a90ffa11ac310859d1afe36046cd8d1909c6092412a8cd918ca017c670827919d916766bb85370a7a43c465f803d07c615fc94e83d288f7095c27143e3a1e232fc6bb847b1ada00f429e8537079e1f843f1874b0ffa11ac31083e3253635fa1f1c53b0a6e0f8c6ab85b3097a177c26a8bc487c714f429d83e30b3a178a04dc09b082511ee01e83cf1f5a11ea6bbd0f1197e324c6a1803d080e10141fc8c651afe355c2d9910d097a35b423d880b0fce164c7c54c939aee324a950c53d0a6e200423880d5011d35de8788cbf0a7214dc24c848d1aee35b40d7847b252f2024287447b8a7214ec077847aa1e34a5c878529f8e86223a94cc53d0a6e4a8294bd29f18ca4a5c29e853721fa1f8c3fe929908d94a7e94f80410a7a14dc87e87e10fc61d2c3fe846d01aa05e4045853d0a76012403083e51aad4a8687e927908d949fe29e853724fd4a7e1fc8b611aad4a763f187fd08d64a6e3118d80a53303746495297880e43c62508d4281d303ac07480ed21e1475e8eb8baf08be2ea294ad11d1ee14a4e33f8726a32b081403b9194a50f01ac94343a387461bf2948c5dd0bb615f2947c67d0d714a363a186150aa207b4229528b93f601e4525528994be01dc50552878b7e0fca4f6c07d00f627b2857c367215d4a162b585630bc94a0e83e82c2a5032f441f08c0ca4ff43f493c846aa4fb16d4122527b94da286403b8b1888e711cc93cc7ff0fc918e631d86390e4d49de1008391016206e28d5c6cf235549d6366837a8517030414552738cf619e42be52718e820d44935526f8ce61a7a1a6c34d208949b60fb8452897704f425d526b873a1e1a934c7350de9499e26585e4a4cb0834072526387de4724930c5bb0e4d497e67585dea4bb172c582525b885a10da92cc21d053d495e7f0829e80cb01941f84777828e060a087c03b045a1ddc0875255878e0f0c21852538b961a7a928c08f00b60184229524f87de49361fa80651ee1492e030808ea4930e741a78786a48f198c35c52458e3a1c4c3154b3f8cd61bf2363c5dd0bb61b1a08cc09d1919044e2c980ef2205001608c800502252a9e2d985e28f2b2cfc2848aa68287050c3ca47d78fae3c7c1fc8f228ea716443a942998bee0a62667c333199d171e01885c68e031a0c38051078d12441a833c5bf20cd111629e84448f770eac3dd52438b9a1744920cbd3179a141c563523f8e62153291ecec1049a3c9291dc01300360242728ce271ca148e62d785970bc538a614082791c51389e13f8e269df73bec7314e27850209e471352379d96093479d4f61a46e3d8422b8be49ddb005400e8090996f018465b4e4f9c9e09dc77652379ec22fea91ac3f9080a3cca90fc5b7088e3c328f9c05f2425208e28688230fc9423e8f98abea037164c84740b584fa09d4910824d1c5d002e0d78117001602d2733c58f007a406c32b41ad836609640d64d8584323efa0d6d2051b0a487c0d6824b1ccd16e62dc8240a4673aec1258dc8853316e414c4dc384fa38c2128cdc304a2369a918cd9504a2361a6dbd2311c0209446db523184b6093c76c522fa45e09541248db6a45f375c1258ec49dcf392413b8ee69b130a046c4522da45a3b641258e00a45b09641268db6a457084c072522980fa059a913c45908c62cc2912d1b314ed36466c883fb1b29488e26583ee9cb7396c5d8522184fa09d4709521f8496387290ec217073e3fc290dc25504963b1a90ccd87049a365290bc5871eb9483e761920f04ae09246da520fa41e3752761c25504b2092c76152158b0e16342c98f48a42716e47d752118b720a547d7520f849a36a2906c62f1121482e76282791d6148263188654a40f18bc32a5205a40a37841268daaa40b092c12c8ec8a40711645985201935a118c4d84b2788b22c9a8ffcb2123fb2c6c22e8b1e980317442e78c009b1309e46c44efb84ee3bea8b6d16d1b2d3ec62238fb0a3b308848ec51fb807a22428fcc58d04593b5621f8ed4a3ef162c7dd51f584f236ea8f9cad508b22b328f8c12d1ff9459e8b384dca3df0a0479347d7880a0ffc78e47b78fae1edc83d4eef8502393a728ce5104ee3bba3b2c1890a0e1d9272dc45d17511f1e1fe8e5a850f0c2c3e3828690af215c31251ed8832113a8f5c1eb03ee03928f4c5cb0c49120e24184dca327464c3735121a2420b225dfcbbf1852304422c8bd4a39f473c60051e78a321bd28f2c1970415283e5078457141521f643e9150a3c7016411c51e182664692444c7291111477e29d86731f05477608381628f8f1edc3e351db9d060b4c77f51d9a24200a28ebcc75143146ee15c91bb06ed28d622b8a348cbb1c7438b865ca3ab073c24e81c8a35b26bc8d689a6a36747548d98a74a3ab118c22c8a88910f142c44351218e4a03f489051cb814e472a7a9c3c51ea51bee37b849b0df5474e31f82c49ea70f1c7a991d18192113a8e7c45d17cd473619c91a0a39717dc13951c98b6e0fba30fc5610c3d2e2609e813b1711187e2b1861ea35b115c4c846698cd21fd27a9c56f23593d1e2e58dfd1ea60ff47a34d1d9a3a28027c4c725236a46747c44a03940a115c50151c780ca0fca8e2c5f704dd470e156905aa383029c0fe51bf828246da8dec2ab1f5146ee0f88320a1d3148c87451b980320fca442c6bf0a120624442519f8c9a) (ReplayFast.packedGroup 6 0x15747b285ff00860184046848d0302343206fc0f307c6026c05686230b06170429d85371a72202436f8d3507aa12f469880ff0816313c90f80df17e22fb45f787390c5503fe1f1823b013503ce1f1809b015a188c29e853701fe05ac696859d01e611aa0b5c0ff0136188c1f1853d0a6e12340b5849481ff03fc1f1809b015a0ffc6968d4d10121c2a07fc3e3013602b407f83ff02e503fe1f1809b015a03fc0b9c4991a5903fe04d83e3015a16743f8880b0916126415940ad8b0610140f2409b87c6026c2c18d3f080a0f343f0874b100a03fc23c8d531ad212f40ef848b015903fe1ff859c81bf018429c85350a7614dc25e910f158215b420c84491832122407f84d700262f1204dc0df07c614e429b8c8f02e6026c6af842f1ae612842468cbb1ad206bc94b847882e70f8c3fb880b0a1905ae3a588050b3a11e46a440f38ffe1fba06fc0f300de0f8c06f8173101e1ea47d1816b197505ce28683e281e70c2c1f185830a7214ec69f8c8f007205cc66c83d31abe35a43f080f30e9635cc2ce84ed1aa612f45f540f38b06140c07983cc82e700e404d817307a50f6e4068864861701bc202840b01be34fa0d5c2df1bfd037e1ee910b187e368c2ff406f87c61584037859701be06ac6bd83ff0816354c630804300c20c2a0d5c1ab0b2e12346b38809093235c21eac5ed08221fe430141ab8c46102c1ff856103560f6c2ff83d50e1712346a443d580c2443424c83d518f6209495045ff891a315a1eac4bd1ac906ae2bf84990c5e11e440788050f52217c40481ab094232d20d5c03b0355037e1ea83e301be01ba2d6c73d0c55143e03080908a1b11e42468d6881bf037c64785390a760f5c286880508f232045d5848117591436311853d0a6e12563fd846a81bf0a0429e853701be1e7c3d3874b100616742368d5301aa037463084138086492a06fc57f050200dc13e835d01bd0f9622491c687ab01bc2cb8c8b050235ea1aec25722590c2e88684cd01210ace23c8d3480df01bc632423b8a7a14dc31180a188d620044128c7a80df0f8c1ea857f00de02841e687e1188603ca0f2cc9303c903ce3f087e30e961ff42ce81e51ad2354c25e81df015b02b4218841901e5079629e85370c4611aa0efc5390a762f0a0b5c2e50b8d03ce29e853b176d02b629d8baa814301bc1f183d50afe14f429b80a10072336405683d2814301bc1f183d5014102b63f187fd08d6188c2458d68814315fc29e8537191e188c649846a813714f429c809a80df0f8c1ea80ad047605ac0378c61050230fa037c7e30ffa14f429b841308da11ac06e857f00663364050806f20360b94640849518d102863f5827f0a061dec2bf870d03be076438280a105ca37a480d860100ee399c8a5850c814314ec3f0874b0a7a0f942bf803319b21fac3af87690eaa4394041824b0a1e1f5429d874b0a7a0f9413f87bd077615fc387870d0e16077c0f180a104f217fc1ae855f056616b43e5830a814314ec3a5853d07ca1fb4208857f19b20eec387870d03be078c0f282790bfe02842af874901e61e623aac7ed082200cc66c83bb03be07640f181e500ee406c13c82dd05aa02843a487550efa058a3b4c1d903c61e043b4807720360b740b147698a761d2c29e83e50afe00cc66c875f07761c3c38690e50106092c3cd85ff0abe143e318850f092a3202287ccad194232747da8c968a1b0b9400242b38c620b541594413a5320374647423b8afe2164630803f07a105ae3f3882502d6318463d8c5a82d715fc3f388250e1e14e40ef81d90e0a14dc0b5823b1ae64a6493f850d0a1e037437081b50f1e189211dc7e7104a31ec65f80dd190d05ae3f3882502d631ec13f82e51a46406c12a83ad1a2105ae29c85371ae60b94286901b0dc2095406fcd27075a3452056c3e307aa02b42bf853d0a7605ac0248061079a1f843f3874b100a20941f2847918f635246a6849501bd05ae2bf816b0fc20f320b5cced01be01040bc808a81f70a0c15440df815a4a6493f803f21fa1fac13f87e7104a20fc3bd876d00da15fc387853903be07640f285370502037c3b587670ed21ebc3e287b30d9209e4144860101f6406c6348e670a1a19540dc85590c62045c0028ccf00120cec11d825c81f70b741728ca7075a3282056cced00da15fc387853d0a7207640f28705007e336494c90fd24fe1f843f587ed0ef61d2c6b48d1901f632ec312885d0ede037c43680ad04ee09f4414841319d2349c67e91691abd03ee2b485670a7a14e429a804101f600a404b84131abe02a4052816b0115346629e853b009201841f28d5299db03542bf8cbe99b30f4c7d68478997f14f429b846d192749e41e641ab85ca06ac7ce44798c5e14e429d8478901314e429d862f18f6202423c4c7b8a7214dc65f43d587aa3192621c62f0a7214ec6214c659a7e0a0463b4c43900a11e21eac40707f20f546324bc5843202321eac5390a6e2f1401f83d518ae12446218f870fce20942458cbf18b50f5629c853b07a92f166498c7a87ab18bc5e283d498f70a0463d4cbf8dbe1432649cc930ac2443425e82811901324e2bf85390a7618bc23c880b0fce44d2632c57f0ac214e429d8d5318c2443401f84bd1ad218bc7c58bc59f5a11e2208c53d0a7217b420843e387c6324c6a1459d8a7a14ec88843e3a1e232fc01e8d770a7a)))) (q (q (ReplayFast.packedGroup 6 0x1cec612444b8896111c05085390a6e1d143008c208897107c225886f10a2111c050870f0a721c1429b874523d23082225c06f0c8e1c34382869a888f1d1c050441f8142107c29c853b0a6e306439f8c1a883f1324050806f0a7214dc3568c22882302843a38411014201bc3568745093e14e429b8bcb0a76306403785650ada1c340ec81e30e0a177c0b5806d099a308c3238a91222a197c19c8b78882301bc31e80a10e2e1c4c15984190bfe33143a3853b0a6e2fb4037865b0cbe191c38681d903c61c1429b84cd06172b4c5408b6b17fa0ce48d442b3889a11c47b8423b8616114a050c5ff00de107c15983eb0476104429b85390142275438285350e1a111c31c8bcb13ae191c0ec81e3093e13342658a9118462fcc20d857d0b2a19b40b58b7900da0ce488a42b38a7214dc20880a1083e01bc323870d03b2078c3828867172e0acc32f865b099a2de46118bcb15220cb424f84f122290ace208841f014214e429b82b3047627544eb806f1036114c0fb8bf3083615f434290be856701bc29c85370b3216541ea8bca8477104429b8539014201bc5f9849f0861028620f823b0902028211dc41f0822106411d81f30896427c280423b8832108c20f841100de14dc24a823b0e3a18ec4d683c700de14dc2be85990b2a14345d78bfb0cda19940b58b6b17fa133403685cb15020ce4159423b883e14d424084fd03e208ec39384bf08a5107e20f84110a6e14ec29c8c1900de1a0407fc41101fd1b3e1a587868d03106424780a0883f104429b853b0a72107c60c45ff893601ba2cec353042a0eda2a7c5b3221914362ca862a89e3101c2008d2c82d713c40b58d3c8a0303240fb85350e4e14041e283eb00de14dc4d680df0b2a18ac6378bae8a03131c27a844c89e310142058c4e89db0ccc88a44958c360fac22943d587aa10141ff8d2c890b066c01444798c2a46c2238c1f308921402235c3331ef50f8e226844f0e420c2e0fb84c683bf07cc2804173889a113c38e8b06814313e427d871d1701026e0d0906080df104404d85390a6e11ac0378bcb099a132c548830b184501be208846b013614f429b806f177613342658a8903be3042037c06f01421044235853707c63dc422681f3078a12f40b984fb0a2e26b21f1c06f014211ac04d83e30a7214d438b871d0c2a132c240925f09f235746b3849908f234f40018d7a88d714ec29b8411014214f46038f7516a214e460c809b00de11ac7b8844d019a033c1fa856b0b662fb428b903f174e09cc1308ce688d714ec29b89c90a7a301c29c8c1913961c7440d848509f2107e28b8bec8823132486c85110a7214ec28f8bea82e711347b884bd07d607cc28080df8d9e1b4c2be40a18142132405080df0a6e026c26684cb15022ff45d781731651028629b853b0142037c5f640a18142436206fc0df08321044050853b0a7a14dc86c8c068823132420880df083214f429b84cb1821104606f84c9013614dc20c853d1776133454481df82e62cc206fc0a101be13240ef43d59aa20fe469e41df8a7214dc0ef80a101be026c2668a910a6e14e46118bcb06172cd40b9c07d02e50796064845283bf028426580df8a7214ec29b90d91831028629c853b0a6e028406f81df0a3e30620efc53d0a7614dc2898419180d05ce19d82b281ff14ec29b8bec81bf028429c853b0a6e2fb42888bea8143026c03785390a6a14dc05080df03be0f5407f84250856004405283dd1a7a05cc22981e50a9e2fca0b9c5390a6a14dc38b871d0c2a497c2678bf281ff10bc0ef809b1a7a037c037853d0a7214dc07f84c9181630845e58467146e032418540ff83be10bc06f80a1078e132404d8d3d00de14f429c853713aa302c0b98615082216cc2ed84cd01fd104629b853913aa15f429c85350a6e2cd42f284d30d6a1adc548907d1a0a1fcc1978b9687ab077c06f80a1013601bc0f980a9085610b42178d3d0616185422983eb24cd0c2e55391b108a50ace38681d903c61c147be423b8e42111c26341df891612740ef41e5898211240fe41df87c6163c0ef847910161f9c7c38f8b007231a20efcc81050235a2056c53d0a7214dc05640df8992037a0b5c40718bd037e06f83e300de02840b5851709e20f1c29a8537093a133426581e508f2202c3f3823b056626b40b981de85670f8c0f2847910161f9c24e809b061605aa11dc09b00de0f8c29b823b05660c2e7c38cb88567177c89e81730615079626584cd01be05ac27884ed01420f1c04d806f1ace0acc0f285df227a0c2e2d980fe83cb0f1c0f282b38a6e12fc0b98d4907f2266206fc51701bd05ae28b816a847748044cc416b899214dc0b58bae83cb14d40efc6150e8a1c9a0b5c3e309da132424c8d3508f2201c3fe8519099a05ac69f41738b621a042be416b8a6e2a0429e816b0c4211c406a80790126313a0b5c5371f8503fe93690d68143028420f842301bf14f429b84c917c502b62648c0a814314f429c85370992302c20d8bf2813702841f1809b015a037c63b40f3851a419a06fc2810135028624c80df0136188c1f1853d0a6e0284250848d196a35943178479100e20143fe885f08d611c40d5840b01aa34448298c5a8143026c31183e30a7a14dc079840b014103ce1f185830136188c36f880901e614f429b8c7b1042209441387fd109e2194238860301aa) (q (ReplayFast.packedGroup 6 0x6544c5826104de39b25cbc9c722a225ea3dfc39d1d2918d643780230aea0e1c100826f10ba06544c5850511a51116323854705960f24251844506fa0bbc1798ca5172e3a9c73e80f119721afc3df8634997303fc7b582071181329639683c5078e0f2484e84f903e21c6c35d84c7064203fc47d88f11182240c09e86730666081c89444458e5a151c1e283c7079232e47488e8f194a3a4c74a850b1522230484e84f9040e06140f881f30e361aec38e84c708aa23ec22288f899730f0c1e38391086223da65bd13f1fe132d645f8c21138932b628382030e5a465a653c3c5078e11748e8899299431b0435f898a993b0eac64bc20112b1324e303860913ab26f44ea8958991f148c47c4c8b825a0d3c17c4c89991214b429789b6991323dc2958904990f0d2410090111b3d32061408f1498f70eac100893a98ef07d43934c698b264402632c67f063d31860ca8372821f03bc0874c5f858a0c1411c4c5b8e5a46da3c5c72d0f15249649283e1123d1c1e15c831f063a1c6c3834c578c12181c4a589d5134d25864ea8960989f16ac8f14c438e361bda61fc98122a2274a499c937121a24444998c39865a4682612c3a9075624fa610c3c5078e474260dc3c5078e21f25cbca91172e24125d5c9e912e227844f388e1239a24025bbc335067224ca5a8c3c3078e14ac2184201854208024c3c3c3078e436a457c51b10dd08065a88201054622bc4c34b078ee60b42457c8af13aa14b458389a6930f0a8c45789d511f21184480420196a22eac1518200919f237404d88ce93070f1c1e489830136265a100c2010ed70f0c1e3843513650806457850313aa306c3b58c2101620804395860116ee11844c34c1b88c2247a3b5c3c9078e026c45789d50ed60e4c60d8391184311844e24c1b915e02c47288c1b051a3f3470b834f06a2092c7fc8c0f24311dae0588201044625cc4b7872b0c020e443b54c1b834a02061e183c701012eae5a882a30a4222bc4ea8baa98230cbc4bf4bab975626f423089e098170f141e4813b027a25f4602d151139522be45788b70a3e22aa5f8c60121d52fae0f483b6915f275445782a308ba22ea5a8cb5105462faa5f7c2d31e1d2fae453801f0ace0f0c2b78017078a023c2f18922978b128c37e4bc388a2088c4994bbb841e0e847f84b97972e27925d5c45f08d227025d3c8f122a223ea5cbc50713b92e061a88fcc96ff1cbc2e6919496a327541e183c70872269c1518b0788c226ca548ca910a12142c4eb4a9191fe141447e4a8987860f1c21a45158a2a21ba51bc4e11bf5275630e83c5078e034422a49c983e207ac0e649ad914201dc48648d591a63ce413c8eea91a709d413f8ef890fb1854226486f832e427237fc0d10dfd219e33f831f2026053a42ec20f073a073242cc2071112432c667416982d20c0a42ad27908dd0da682483691f9d213e2dd86892219209e1a48d9e904b117458d41438112050a410c735248d203e2dd867d2219203622b8b7c9017185465b480982760ccc86048078ac6447a330c2db2035196632c86610af912de5a083391609032e06580a903f9059e09e81671f2212da401c67d0d120d52400c73b22a91ffe137826b0bf60dda3fdc03907a51fe631882b68fef00e43f8c5850b4a28523f7c13d1f0212ea3eac8550c491f2e0a390c28f5f1a248a6479b842a1dda336cf2b0cda392a3ccc383055a4294867905a8bfb02ac2fe826e8f1f1d2c8ac477385aa0b8c1728e7885a30b4416982e11e110b4674d82d11d010d3633f834c8edf19cc929476b8a1236922cec7410b391da643e87f28eab198c37a473f8ada15942f247398a8641fa243d07d0591066e0cd848709f51c3e1498fae8e1b0d84164470b875204ec3b9470783e20dda1adc70706b51c1639891be8d9f1b347e44681848208fc2b58ea48cdb09ec77445318e821b3a1d1c5310745197e13580a3238118f61a191068c7715ac2b982c7029d17fe2ff845106762bf22ffc33506722cb22efc52321b1166646a88d3005114f639091f30645143679883ff1e59140613a8e3089e3162c2c2858f1eb913b62b885690bc1121610f9258890319fc19044718b2e16cc2f2444ba11a0722223ce291de609dc72c441f849a37ca208c6af20610fae2a18545033d0f5664482811ae90ace2c88c39240d078e317847e83b3295c554810d160903fe28582031ed502b61a88fe48143199432d857c80df14ec29c853d014201bc0568c0480df01bc07f851321b1067e2d983ee81ff01bc26480fe82d7067c242406f87d60acc29d85370a7a0284603806f0c8e1c340ec81e30e0a2eec94383d5097e13342658a89182210440b5806d222a0c9c19991071725104629e85390a6e302c4de89bb0a6a16cc06f8fd50bbd0fae29b80a10a7a14ec60384cd0a6e028429e8bbb0a76301c03786470e1a07640f1870515120fac608849f10ce13c42768b9287d714dc050853d0a76132c60343d5893e01ba185cb7f0dc90ace03785950b321584050853d0a6e2eec1ea8f0d02d5028620f80a100de0acc24d8b82856701bc05086ad088e107c20887170e261c5438681d903c61c1429d853717da26b44d78647091e133466382b304760c2c21183eb0cda15f220fc0a10e8e14dc29c841f089614ec60c84cd15220cec59a444b8a7214dc2238bcb088e028429c85370896) (ReplayFast.packedGroup 6 0x26120b9c50b0e5a080c2a6882f10d60f1c1e4864709363dac35d86c10d7e13e44c189c713b6249c2e890e6805f266c2b3856f0bca00bc4f0804b88ce22dc6108459137900be4cd83c3078a248c00f8017054e023a001c003005e26bc001802f0096261c47f40c18e8a49aa017c04b018205cc01784c9042208dc28f88f6846f495447b4211843206341e183c90a2a04cc29184ad088a49542cf8647194208444c88441136a26a462b85cb0ce641d2108d255136500be0258173003e0f0c00b83c5181e0234017892311e900be00f8017011a132402580c102e6303c0c683c3079204cc29184ad005e08441029041115508461e183c5124623420c6c72b0e52279a017c515031a0f141e3821103e600bc302845513821824100894e805f1454017844508820634323828505fa08dc83a860d1176172c453460d817208044ae85cb128d0bf645e89c301722582142c515005e111422082fd046e268445e846713cd08de00f8017011a303c2bb85670aea15bc1e3867310c622c44e68995050a08da108c2110395167e1cc9094888b0e9c1d582010c6a250a220c53b0a72271a017c6bb0d821afc65091a7005e265c45989d913b625ec1dcc5cb08d50bf628a818d078a0f1c42e818503e63e0c22788d7027a26e20c6c01f002e0234607818d133e1184453418d87860f141e4818d050a0f8417e83b9088a01e445d8441117911161e183c50792238c47084418b963d1c2708f5087730f141e48df109c237ba17ec8b308ce2762142c5770ace15d41e1856f078a0f2443189cf116227344e380790b9628dc7a3418d8aee159c2ba856f078e06341f08863139e22c44e6823780f2172c6fb418d87860f141e38dec82e705cc0c68897212622aa0c6c74321d2410c47b4173983605cc6479255134d05ce22d88f521262642060c04b07860f2447289eb120a04cc29184ad0c8e13244d189d3018227a484989b6818319cc1e283c70e5e172c34b8871102a44e44e2846700e7474445f404b8006012c4f28073136d012e001804b11be278c4d7818d116e08044ac8c21137a03043078172831b02ec0b98c9313c2306c4de860f192d05ce39481ff181632741e283c7079205cc4eb8517213a13e40c281f10e361aec26391df139505ce39481ff181632741e283c90a721afc0c481e71fce20ec4be8673180902ee05d80b913a901ce28f9254809713241e183c70096147c21c404b804e007c0118575002e26d42cc89a90e5207fc29d813d0ce60e44100826f12960eac7288393130a1b040c390d50d7a1f4c4d3883d1836315c4d9402f878e0f24467400380961114017850b0e5a080c2a6882b0fa2000c1e383c900e608040b9894b1356026c86a898482e7142c39682030a9a20ac3e8817313b625540c68107046e43544c542378a161cb4101854d105e21ac3e28781046e25ec86388092212094c493423787260bf20c6c50b0e5a080c2a6882f0f020f141e4818d02c640b409d8b96831b0cec493418b871240320b9c50b0e5a080c2a6882d0d920f0c1e283c70792026c28b84ad213a13e4083818503d207c438d8713036e131c1be838913120edc193902c80e706942a383c30792137c0398107010212b2039c50b0e5a080c2a6882d0d920e443b2404b803e005c013802315121662017c003004e007c01183c3002e0f2401788c1026612b42968598805f000c1e183c9005e240c09984ad0a5a26d2017c207088a1cb400185470a6e0f0c1e283c7079200bc3be8781102220bc2a68503095a04cc3748a910136427427c817311e607c438d88f921da131c22084bb11f500be2228003078a0f2401791510a8e1372017c02f06760ccc488402f840e1cb41e183c9009612b4281854d105e21ac0178809031623c2025c1070266058c09d88f0805f081c396853705960ee41e183c90f8a012c039818d027619d46679109218e058c34d80ed0b06094c2d2804f020e00bc7c284ad0eea140c3b687bd0abe153461a823710561834876418d87860f244788133095a062e296897680e718cc324869a80971f1410382cb07860f141e4804b02c604ec47881331d3e3a8c1fe89748097081c396853707720f0c1e48107005e12b4281854d105620dc02580eb022e1dd43de818b10de063c0c682370e9201cc4ba42378cea333c3fc869a83170ee41e383c90136146c47988f103164644863404b9032140c01783c707923e84437809b0a3623cc37488f121da1a7c667870b218e0a142cf80ed0096094c11b81171fae1eb2437c3c3078a0f244bd9109132e100c2048f40888b11144378c8885fb0ae41a182fc90df0f1c1e4886f0312061c4ee809b131921be472820713d61cc422285030a9a20ac47287bf040e14dc437820112c921be1d587610172030465a47bf878a0f2409e813b187d000e001849b088b49544db4003888a1efc24d80028dd30f141e486730cea2e9a001c64700061cb42a38537078a0f1c1e4850b15222304481809b213a13e410388f3030a07c40f9871b0d761c741d38455098e23e447d813d0ce61af410088ec8d7b183c88b4003804615d4100826f11a60f0c1e383c919721aec36086bf0d7a13e44c589db11fa23741c986e902123cbc79a8f37000611fa3dfc4450936041c1ce81d08c6b065442e444589361114099863510de008c2ba87bf0a0a08044aa839d10ba))) (q (q (ReplayFast.packedGroup 6 0x316c49342fd864e08040ea80030e82091c05d83c9078e026c7e68211076e085c0f58335065e404417e83ab088a228c05c8441888225f2222c67f06451106001898112f6316c265813d12f10bf649f8707127508460018741076e085c7e688ff112e119417340bb864e000c3a08247072602ec477833511d102ee1e483c701360f14100832703aa000c3a0824707260a148a8844106fa07fc17e8335021a0844493818901761efc4b288bf075602e405883e38ec21e240da40bb83fe000c0c48509215a1e24364882d077202ec26a8c0a8177000c26a80ba87731cb42a64211854e24dc493892f0a121afc0c4872b04210bf60ff83c9078e026c1e291510882000c33f839303aa1d04100856f12e625bc49d8c7b12da14240c4813d05fa22841539011029e0c8c1b181f91ea64a4a17ec0b920ba49da142c28512ce0cd44884285865e0cac4864247872a1e1a0eac0030e82080401185750d9a0e5c1db81e904de0de20e6c72f0771000e0e6800316a226d20e6c1d5078a07341e383c907c6091c00141cd839a000c5a889a883ab073400184c9132a07548058c1b1162116c4dc41d5839a000c26b84c9132a303c7f7801f0786005c1e2821903a907360e682850006135c5a889ae850b0a1400182fd08ca2d4445542fd850a0b9e453845f08d2264c60d899e850b000c0e684d7078a0f1c8e8824796a246b205dc8ff193a22dc0c480bb0ec107360e684af000619ac1cf84dd046f148437e4229a05648fa0e6c1cd0452000a115c52121b108a65a8896a839b07341148027003e008c00b92550b3108a60e68003004e007c01180170a5616620eac08d1245073616580030aee009c0ea820f0a5e0e8411581cd1392065416383a11776080484182288457000c0ea83a10a5e2f12114d0112029075609e8339059619cc0018027002e04dc11b8247045207fc0ea88fe845319cc19c813d0596005c0138137048e0804011857504de1b6c1e183c902c61df43bf878510221f0443890d109760a14256864722561a7439782fd07860f1c115822905ce39bc73883fb07a6138441142e78456088c114827505ce0ffc1e183c72266210c42388050fd235f41e98e9c85fb168c1e18ea107f6161401f83d30fc61d3411185d6850b148429589ae848f0f0c1e48731040e44a40b186470f0212b44178503247d08de001810d0db60f0c1e388f7191210c20eac1d520d223da0eac8f50402008c2ba826f003e005c44b808d00f206366c4916c820739a416a8e7480e70e54630402f872a083c80f4003805e000c4b98223126d00be011800300e615d4100826f005e02061d68e50805f0f0c2bb8567000619bc1e48017005e009c0818137095a140c0118575040209bc03983c701020e9404d81d5050a063447188cb0c9a3cac16d8eae831b06342bb85670cde091c11b4285878615dc2b380030cde0f2400b802f004e04dc25686011366147c5d54247848e31ec49d897112de182429c86bf215621e4440879d10a23b9c3488624848f0ce47cc4237831a114448189db13ce07fc08686bf03120846300919283ab008c2ba820104de00bc2b380030aee19bc1538ff9042207547738237200636220eac1d516ee243211bc66d1dce19344d68d888423238c46588c5066e193433641d582e6238c19b88ca82e70cd419d84508207040c2b38003004615d4100826f005e15dc337898702e626d4013801f0046005c4b583390b3105ce336896b0c9a26d2081c3ad0103000c03980230aea08041378e5080e70df41c68387072225a4477820f02e500be001802f071a008c2ba820104de0df42bb8027070e0e444b488ef032a30541b98713058a0d243c3402f805e0604081800309ae0f0c1e38073086a25ac4d789b511ee30e44bb4073805e321c0a382150402000c2bb801f002e023c80890450e2a1c8c1db80e11b8e07f2017c1030402000c2bb85670cde135c11b81d50102127403983c7079240445e19045241e1c6c486892b09f219340174073803e15bc123920f00e5075611b8577004e007c2b783c5064e0d240bd8247058a2f0c0ea91471336468447a41d5921a0eb49024103800615dc2b3866f004e0f0c1e48127095a14b411b810301020d24162896b078a451c56f81d504b22462040c2010aee009c00f856f078a1e6c12382c5241e0202081c5770ace000c337812707860f24256852d0302084408142378ace15bc2f24211842a15dc0138c87058e0e540b9c19523a9040e0118575040209bc4b589b512ee1934196866c810324348a3891880e723a4499892a805f249c47486bf01fd000e00184d70102268c040802f078a0f1c22b846500e62712040c02f0102040c0b989191842115c48f41739232119444d41038006040c924874502e5040e00185670ade040c2f28211064e0cc4100901124921c543a2904508c625fa108c3c3078a08440c0892284230f0c1e287d68207000c1088103041249243a2899f194e229a108c3270662080480892490e2a41144ba4103800613344ca88af00061cb409683c30792265c282854d105e21ac0818647095a14b44c84081805e020447a84631202115c60d88f881030e4404041739342118c4f340818786000c09683c9099a00bc0b984ad01020f0c1e484ad0a161cb4101854d10561f440118575078e026c28b82711ca20eb417f82ab1a8e) (ReplayFast.packedGroup 6 0x8841a8839f05f501d60d2804b12820884012801d043a005403a8109118e07fc0dc8107026e0d44632893d03ce062c3c8888302ee256c1538907113a022c19780b100ee362a0f3c50b09aa255a0dcc1a50c8e012c4a081a106a20eb425e41a18442087463282ff127a24e419582ad021a39da084c0750db6191c08441778e562fc2084c3530b3a012c0d283a501e3088404fc12d05fd01d6323822112be193449c8073118e04b41a782fe80e701cc285895720822522039c90703fe257c394804b1282088410e833b013e01cc49e87af0686254417f813d23b901ce025894112be1ca40ff8073013e0cec03a908a813f1b040c3877d0efe1f44364884120e606e413d86e6813307fc7ec818a80eb15a410e857100ee22741d68ec3054e1782039c33b03fe1ca4025894104420bec1808343020e24f40c583c70f19012e4498221043a087c025807312a623ac29c818902ee0e6c1c9896306e60dd428486bf03d207c438d8713064a0edc49e832706a20d3c1d4895f118e241c394867503fe04ec04c86470c92192c1808107021206dc3c687890f021f1440c87610f3a057c66790c7106a3e8404f85f100ea03c43a8410982ee088410f807311d60e6c1c889628133088410f807311d605dc1c9837303d20dd438983b7069e231c10e81f10e360c9449e839b12c60d444af8907064e012c4a98893072204ec0ff86750e520ea435f8509031214e43729197061621fc4418879021604243e2886b0fba079c3ce8ccf218e1a6441a8fa1013217c431b85c90ea105de110821f00e623ac2bc856912720684803837306ea258c0f481f303ea1c4c1db84bd02ee0b44337851506a6043446342d184420b4228ac221043e01cc0d0900706e607a40f981f506ea1c4c1db817712c612f44758939071e012c4a98509195a14544ab417792c612f44758939071e15e42b4821d002a3ee40bb859d0cde241c766824b1bc9145674a851f129112f649c8221004a0054326895f06a604dc3b941a19272088410f807311d6012c4a9818906fa0e5c4b18509097a231c0ff90ad021a22143c9895f09aa06844ab44bd927212f426b8956897b0e5c4b184bd0c9a13644af44bd872e258c110821f00e623ac02589530d7e0df407f41a18096254c2838203106e0ee2025c1a100950e6e110821f0736401a220c34324d50776130860903ba18921f4c1ff1a8e142c3ec883307710f2638d871507262fac1bb43c78cea04ec3c087c510d6058c667869b078b041c86643c3a39e2ff217ec4bd14910b9e01e858f1cfd0a2e35286ad0e4d0a165eb8ac50a122f2a108ca490403213c82241d5807a03bc8ba83d28177010c047409b80061b4436a92908097088410f86d706f5009e0a9868921ad008e0118ddb08063cc2011c3fd07f6378200bc58f07a5000e00184d5002e009c4cd4017804e008c00b40278006135400b84630095008e65382e6803f485488140178ed6009c0ea80230136005c15388a6802f080400f856f048a000c1e18017078a0a9c451808f113e0f2411886b71b5e36d41fd8dac804f009c06a800305ce02ea013c023002e007c06a808f004e000c1e183c512461adc17e41d5804624bc0ea889b1232116c60d891e83ab0f1468f891f0006007c1e180171232075404889230d6e08420eac3c51a3e247c00184db08ae24aa011c00309b2026c220828b03aa008c142801f0ade091415283c70a460f1468f8514878f009c1e183c51d7e0ff475e4023803e15bc12282a5004e008c2ba891912ea251c118826f24150a2e220801f013615bc1228003078a1adc2b3899f123223444ba82a500e2251c118828b04b23b4a145c09b12ea267c152894704620f1468f8993078e0fa476a858505150fa61e183c7087e3b3a145c231004e000c34685a30ba6210c145874b0f6a3f741f4456780061adc1e183c515b5148e03e88c90462233228ac00309962492220c515118a1104468409b80060d2c04d45158a2a229c03b89188a2b01f403c889a83ab24bc4708027003e159c1e1856f002e0f144cf80910bc601f40ea8dca888301ec44a43c9804e0f0c1e282fd9b960fe46e64285804e0f0c1e284071e39084601383c5078e373421f8dce83ab37341fd8dd481370804011857504de026c01383c303aa2a242238407132107568fa8dd68137075417e4027813608040138327003e159c2b780172022178c0ea8091241e23120eac4d90005026e0018027054e026c44a84db03a9026e00184d90135075660d8a892359026e04d80271836116c46b409b804e000c26c88d0804f075404d8327000615dc013856f04220b1c142867f0402053a108c2110a4611041e485148883084419384408a47084419385230883159c2b782a70bc61102291c211054e3044497451592fa0cbc4954441800619fc2b782010e82085c1db86b905de053a1e4c463194d0bf600f801701210846011809b0aea0804139801f002e055404683c3078a084448a889b1232242403c82611b820fe46df421184024044011809b0aea09cc00f801702aa0234193922f1512264403e8d8883ab135400140bb89aa266a04dc327000608043a080bb076e085c17e81d50136226c05c890883ab000c3a083b703d64044222409b85fa0c9c10081d500061d0412380bb07920f1c04d8fcd04223094220813b12560f241e3809b126e)) (q (ReplayFast.packedGroup 6 0x5448e470d802a24a2373c0151131065e28e81970dcd1c2e0348c7e8e0f1cec8bc46e98c6a072a373c20d03951b961178ff50b6a046236ac0cf00511b4629586fc8d8f419c35ecf75250d00060008009022911fe077847e8d5b15c42b485e48d2f163c329914310c9196639087170d71192e2db926082870e347ef40038006050a31bc0030cb1028600180a081bf000c06f416b800605aa225c003089518d6001908c8c67000c363460f800649ca306c003252117c600191d88bc3000c40d45c9800643720c8c0030321064e00181928b33000c859458b800641aa15ec003057915f60018ab68aef000c6d0457580063f1a0a2c003028900a600180288adf000c2be456785be20fc3558fd28a77106411345138a26216a29cc4050ff5148e110821d068a367a25ec2790502384a00ac4ed097a007400a808f0a4512f627682a7097a15a42b885e28a5313343454523843a087c91782790a46092c12a920a8a47087410f8dbb0492369a28aceb704ee387a276c3ad00950dee38d837a897b087410f84bd09b7095c1248e1d04ee3ad225ec21d043e121413b8eb1049a3b92242ce15049a391a184c203061111ee101878a87371cbc3b743838d96479a1aec58706b90dfe63a91d685a30a44168437382021c321adc3490f350d662c3847a815b1d04056430b8a2e46aa029c53900a5002e01a800a86131cb444342d18bee3e22158c38f21e50abe1d48e7a854b07fc4444267866635e2132c58b0c05089e0648f70844b088410e813b027a243c3d7892083cf0ccc1e3882e81f703ec012404b83ce09d402541e7843e389c025821f1b8506e628490ac83171cac0c541b79d6609e476541a183d60eda0c5c7d52155057e1079088829b0984489413788ca245a092c2151fe101ce4618d9f121d009601282a300e501d639b862a80e704940a68075004a01cc0af81371169057e03a802500e611a423089ba829b0094092807500e622e44df845f13bd04de22e88ac824b0a8401241099d8a09347934099886e126421a40758e8e425c03a408b9c2a092c6c54075804a01cc4d28075054a26c422c898e80eb00944548073134a116c4c7407381a21874242404b843e3942012c907024a231c012893d0276053403a804b1282224c10e832f00e6022c111813712720e7c938896311d6199c0d0921b020e079c04c408b80e60d440c5407380e604940a6801d043a087c00a815f1d66092c6de81090115057e11282271126012c4a0814d004a24f4039826704ca09e40af81b705620abc3a841b784423c1a0afc125118e053400e821d002a042444e808b00ee36aa09bc221043a087c77f8ee1036e3aea039c137004a24f403982f3075e0b4209bc223127101ce09288c7029a0e7c1ce896300e623aa012c0250686062a012c125118e088410e87af12a204f40a6804b1282009410f801518ca0c7c18e895f0ce21c5439081eb03ee0edc0af896317760e7c47581371272061c0868339227605de13b8e6a82bf0494463895f027a053403a804b12821b04394815f12b60c2c09288c70a76012c4a083a710fe21e4409879d0976181c1ef84531299057e09288c700ea0a9c44e8907040a01dc19d9114824b088410e8125104e24f2092c215029a01d40258941043a057c1a9817712723354092896311d61b040c383591a8e0d6c44e80b106121e44441830b12b6241c0dc83070cce38821adc04b128205dc49c8cd512c6057c1a9812511d60d646a38569043a15c410f82a7120e256c3008ee7128a178c18385cf1db10d66025894102be0d4c0bb8939024a23ac0c38cd512c61b040a680750fb21f443c8887906122274153895b06171cac30086e2861302c46f384db12ad057e0af821505a2241a092c221024a0e7417c42d192be087c19881b912b613b42e68ee504f23c9a0dcc04b1282224c110821d043e1d1415383b7113a088c49c839d11d602c470a8e251c6a06de133826505620abc11382250ea1057e1a7818a829b012c4a0814d009625040af838511d5057e0db8351120e087410f815f054e13b405a415f8372258c0db8343127a0d3c463813b06a2257c33a8907064e0df403a804b128222740af820500ee041c88c89570a5207420dcc04b070e25020dbc37d0096250411081b912720bec17c866b12c60e240db41b9809625041c0838311d62eec4b1414d86fe24e203ac07506fa191c02589410442053449c8301070a06de09988ea82bf231c09d8907003a087c00a889d011601dc0af877d0f86333c1ac827f1b89057e102807702bd053603a804b06fe250203ac18b00ea23ac3238221073a04cc1804109920e257c10f82d080eb191c110821f00ea258c084895f036e231c0dc8939073e0bec18083270686041c483893d02760534168c2a712b613b42e68e4e829b241c46381ff113a01dc0af877f0f061b240a69028837306dc463810912be0694012801505960ce40868137037208841d687728373088416a8e76836f01d44b18cd5031724e40bbc223120d042603a89630c8e042449c82e50c8e01d44b18109009625040d28025002a13544ab81770a06141c4a986cb103a13644638137075a06820bbc07512c613544ab82030c8e04240258941030e06dc26c87890fa21e343e28939009625040c381a5004a0054463813703420c9c1a5893d02760ab41ad83088213) (ReplayFast.packedGroup 6 0xb54904455b81d60efc2a5d0d304150efe1df847f894232f21dfc7190e3e140c37a85430a821514250848d19821b7c1df9281183911d61f08c1281d703ac1fbc58d0b22360a075c0eb068b360c0b3c281192903ae005853f0a860b94075847501de18bc35b84dd02aa28740adc775100a0efc23f40eb81d6335c13f83ad199103ae172803b020e002c281853f0a8615040ad84ad01d61adc26e824b0e7e05540c0848918a2039c2a4415b85ca1c6438f85030dea002c1a283f702b61624318828119064614638415b8dbe092c172832710be21944308fd7109a0a040ad81670aba180c3108d9a82cf0fac8b981668467150c2a0854a82cf00ec2a185410a8a045c50e81a902aa059c1198c7d0b56157c2f585ed085a152e67c90c91ab508ce04b901d0e920164629415b85ca00ec13c88651fae217c3de86df049603b43188ead022e287411a82330352059c3a4809702b5059e2a183bd02ce27420adc5410a8a157c0ad85eb0bda10b4671434585ca00ec11687a50f4620fc42683450dbe0fde2468d6a868b195432b855d0c621a3411c86030c42179a005c00b07ed08e62a1854119fe43246b540eb8a0612b48c2877301d208b46a28d4119ea1e9436f86310e9d03a689a906518d1002e6468587068a3234281854303de07d42a2824d0016325402a81af020e072c54e840b18ce463c6ac8aa107c22a8a005cc8d049a0c9c0058c3b05ca00ec8b9822d22061e940aa883f091a14fc2a1912f1905002e646824d009a140c29f854303de07d429a8055035e00dc08382e50396152c116800901da03ac3cf87a70f4a1db47eb8763107e30d411c800500160eac05c8205055e03a45718ae10cad0d1664685870a0609341a28d4518f201540d7810705ca12b42a591850b890d1664685870a06150c2a091350fd61ea46348345192a015408391770edd0d1617280550689155e2e585cf155515267c3803d22a5139e2448021216d109e634859320ca44d21e1d0c91a1d0d1610585030872156c648420b8786082c29f83450f322daa1e1c20b0a7e0d145b5850303de07d48c0879a868b15042a18345219214fc1e143458a7e15041058bf3077e139c213834489cf123c29f85410787082c5f983bf87860efc14084e687873244641827909c2155a1a2c53f0a82082c5f9877309220d142708d6305aa33e21a2cd6f05aa33ea105c5030e3e1c642a0820b0c0e1e6c1a2870d0f3a1e2c1e18ad1021a1bd410386470cc62fdc2a4833922550f0e30383c30e12141c3a847978f2e41ba3cec6070f361e66281917a8e1b460c52046078a8a1edc30385052335181e2a085450c0e2f82105c20b0e191e3600c808e8417140c0fa820a8e1b1c341e187090ea30a9c22f89f88e1b150428381a50e12181e22b8bac8787150430381a50e120f0c386853f17f613645fe87550ea232323aac4d90bcd0f0e29f878d0c0e06945fd879b0f3a041c281871f0e321c1c3c583c30e5e1d545fe43c38a7e2a043cc838b03fe150c29f8bed027a15045f981890e3e1c642a2816320421e1402a88710b8249bc3aa83c28f3314fc19a8b288f1b181c0d2878c8c0f1eb429f87b517f615145f186070a822fcc2a18bed0f3a041c3db8fc317fe30f4395813316d60e34694839519222e9402a85c10f7e1f043cc82dd1a2d1e66193834b0f322e423e0c4a31b051efe29f854117e61afc2a18bed0a6a2ff4339864d20e91ede281917c8f6b1e7408385030e3e1c642a185410a8a1ed43db873308ba2f7c5f08a7d0a0a081c5f483a117761be440e83270c8e44ac5f347b78a7e1504601879d0a061c7c38c83a109461be23dac1270f391eb629f85410e121c34569479d8a0607bc0fa854103961c24386850303ea07bc0e5879b0e3e1c6437a850303ea07bc0e5879b0cd61e2c29f822316511e6e29f85410f271e4c5ff8bf30a122b4a3c9c79315b21414568478d8a821e323c9c5070a162fe23c6c70d0e111e2e29f854116d11e0e1728d6e8ee71dbc66082d5193d1dbe17282d31a011d462e68b288e1b117456a850717e91c2629f85410a8a2f845f1850715991b9e0d88d208c9f013c02880848b8b03b467a457b8c5e18c469b83c9a30a33d21a2c64f0b890c961918325068a0b1a0dbd221036d06861a183c923760c8438981a08af30b9470745239cca089613b8efc843f0d4490e414d819a033c2cc41378b2a1ac42bd40fb956a14245bc4025802a0092039c2890e1241ba012c14d126a03ec039890b009604dc039890b0a46243c44c804b004a088410e821f01620e4c1a7891304c2388c70983071c490536039890b073e012a07dc8c300e6242c02580fb026f0e7447340fb913208141128025017201cc48583ab009601bc1c99187122501ce07d8327002a088410e807306720cac4988c65121d01ce07d8015064e230c039832d09b224c207dc6e7002a03ec09b804b004a1d141d68247029a15e2373c015026e012c110889911ce02c41d68e4b05aa38d2356c2e51ced01ce110821d00e515e6110821f1dba0b5477441b9831206e209bc579002a04dc26a89288af30b2c02585790ad219bc37787510d5a1c344ce89df08ca22e2356c6e70c2a1ab431547518de64362386c70d116a118c452470d88ce11a44cc4137826e2262373c7510dce117c3b590410e191dae00a891a8ecb09843db90d48ea3))))) (q (q (q (ReplayFast.packedGroup 6 0x14391800b0e321ae42c3853f0a8203a46a2869508a204b40998a471526141c54c4035801631cc0428c8d0b0e002c0028d07226a1fac3bd803500a90016005850303de07d40fd918f0942001405f8d08800b021425084e503f6463c646858704ae0b6c1ac8df322061e9c3d280ef1fae20fc00281a502221a5432b86df047107ee042872300161c6435c80fb191a313463382dd0d2a1144274812d1ff5059e24f87108223021464685030e3e1c646ac86f507fe19da05fc1cb010a02fc64640358016150c2a081af006a04440b380ef078633c20b3c00b01da045416782d71a35056e16b901881f7021407d84e5191a002c250815b1a0e102402b803304b22a6c3f581fb0d85056e04280fb09ca14fc0ad854309ba04b425084a3191a096c0b382dd010a03ec27284a1094632346a2840900ae00cc54d87eb1a2607ee3af912482cf0214646825b08a21a546a284092035056e042800b0e321c8c25186b881f707bc0fc806d0016041c0c180850a0614fc0fa87230a8203ec410816681f707bc0fc806d0016060c274408581f6152c250800b045a02141598c62810b056c2a584a1045a02140fd83bf077a32c48c58c9b04f631aa1dfc0fb18aa462c624827b18810ef6005815d1a16462c66f827b18e5021611680fb0a96128424f800b010a0acc36f8d1b02ba3302159ccbd02ba345a116c54b093e1c6438f85030dea07bc0fc84a1001603ec0c1853f03ea15040b3c1cb1485056e0f781f90a96128400580fb0306123424f83eb0a061c7c38c85430a8a352c6598d0f18b205740ad86f5151a2a3c1f08a7a82b7152c246849f1ade1b7c6b540fb8416152c1ec83d7077a1234250849f07d6002c0ad8d091ab232bc6a58ccd05be00ec07d82490565056e105854b07b20f5c1de83bf045a03ec0b3815a845b00ec005872303f20c8c2a5848d093e343c3c18d6f19a235ac2c882490dbe08b413f879f0f4e1e94690876d1fae20fc62786550cae16ac13c862d066633ec6728a1d06be039c16443bf8a96127c1df43bd80be377c26c809082cf152c24f87190e3e140c37a816701de14fc2a2862f05ca1d4c2c481a510be19dc40281e308fa141c23a41fb8a96127c38c871f0a061bd425083eb0016150c2a0854509c230345e88c1d07c234246ac8caf05be18bc2e183db0b11056e07d854b0942127c6c18cbd0ea606bc64840fb8a96127c1fb854b0942127c10583d7001603ec0aa84d902b6346c66082db01de440c1248ddf19b5056e2a5820b07ae002c36f81fb01de0b940ad910318e609246ef8c6c83f711fc2a5415b806e18bc2a5848d01de0b940ad811481f7082c2a5850303ea12840f781cb093e0f6400581f90e46407491d8d3b064607ec07d82af85fe0c0c1c982c881f7152c250849f0a7e150407d82c50ee507ee10585030a8215142b9925a81f703ec2858505156507567c387e10f7a03b43188ead0b1e3e1c2a487e7066643da0d4ca1d01ce168417782c4834f069c65182d91951069e16d82e11a0503ae50e800501de1b9a05ec03d22a61f7a04ec59305b603a2042cc670dbe318a024c5b50bc5002e005820b0a06012461b843a8093002c04e8c8d009202f4250800b045e021428181ef03ea072c05fc3ff0a061c7c38c81a6817b002c117809d191a02140248503017a02fc2c281a918ce075408380eb095a461462541d580160274646822f010a02f405f81a900aa31020d4c09d191a16141e687e30e9a013400580490a7e150c0d484e502f613743468d328353140c38f871903de07d408381cb034f1bd433b40eb879a1f9c41f87eb0ef60b5c31888290caa069436d8676817f0274646800b045e021405e80491a8a31440288c8d017e0b9402a8c78817f0964018804d0a7e150c7ce90770f4e1a343ae8f9709b902f620183fb18a1027600580490416140c2a185410a8a1adc3038ddf0e7e4a142cb84e709590126117871f0e321b9420881188017002c1938049191a0fac04e80bf03aa128c24f848f01d632ac6658d2f18a234dc0aa803b01de016412583bd224a1d5c3ad874b0eda1d243558f9b103e313c05e8111143a069c0d482d3055d0756024855b191902fe0248c8d0ab6012464680bf02aa03aa05fc5c5013a002c0248c8d0d620c9c2c986470946123c05f8cd1193207540d78c6c817f164c1e687eb0ef61f843a5803f077614fc29a85411f36207c54d8c31188a316420f80ef096606940d381a9017e1dc4435869d03f5171604e8049191a0fac666855b01d6314c0aa8a9a883f31148c68c58813b0124646855b07d6027420f8d2f080e314a20fc049191a156c2e2809d893e002a024c00b093e01242c3800b013a0934026853f0a861acc26e81550302107c1e690e30fc61d342eb862318c5107e29f854300161acc26e818102aa0124386803b0b0e0274126804d18a2013c041875f1092175c3118d4080931c34005809d0a7e150c35984dd02aa060420f804908163142024c587013a093402685430a8a0fec89a80e908121f841658c5318961db41f8863f0092006c62f470d8b82182c00541fb83f62f3a384c5051549045e01e81171fa20f3a33bc53f0a820a1433b85070a0a2b2a303c17b01d517161fc840118a1156e0c080eb8a7e150c35b84dc8017156c075800b0b8a181c1f584a1195d181e1f58d2e8b8b0f2c2a545ab8b22) (q (ReplayFast.packedGroup 6 0xd162ac86490ba90c36262888c861302a421542e983260392173c1ed20c50b5e0a38030856f101c7de42b583ca4942159c2b3056a27fc58f81e510490ad62318459140a079459842b396422cec503845703ca2cca0efc4230da6077c22a41a185720e4c0d0429d9ffe10d2145c5970bc9098e14685fc8473019c0318030846b038c018423380820752116c145026228c2105c0a7006107f633f914081ff1b041c480fe83f741b45d841f982021722002c0050e1507d6002864a83df001414541e3800a4a0a0eac0051f71032e00280ca83570014214417f800a05fa0d4c0050cbd069e002848682cf001446d415b800a18e20abc00524c504fe0028fca823300149494117800a311a08ac00519d504460028fd481f700147ca40f5800a41f2074c0050af9039e002908681af00147c640bf800a0a72057c0051fe90156002857480a70014351404d800a3e9a01ec00501e900d60028726806300140fe400d9eea298a005c0050e160fca003c5b3221d00160038005006a4662002c007000a17641ea4007801a0d1400380e70b1e02bc005853f0a8618bc813844323f5001e026823901ce163c057803d07a61f9c41f87eb0ef61f843de80070b820154018806d001614fc2a185410c6203ec07682e7056a20a415b91fb0caa0ea409f81ff0e52014c7bf8309183101362a18541050202fc02685ef22e2039c2c780af007a0f4c3f3883f0fc21ef400385c100aa0eec005863101f603b415a91fb0caa157c394823510e9013614080e70b1e02bc01e83d30fce20fc3f5877b0fc21ef40058005009a18c407d80ed10520adc32a81ff0bd1013605f80e70b1e02bc01e83d30fca2134003800b009a462c11985ed01ae180c73386210d1a179a06bc0bf0502039c057800b01ae06948b9811681af1b6c026800507aa14fc2a0853301ce0f2c8c58434817f039c2c780af007a0f4c3f3883f0fd61dec3f08805000e170402a803100da002c077862f1f0a481c8138567223647ec0ff86dd1efd01360748ce4800f0154646824d000e103408c804d1b06325413d8692809b02fc073803d191a035c3f3883f0d2a06ac317804c817f001c8c580bf02210136073803d191a035c3f1874d0b0a0134057800b0ba61a5c31186310471044600283d50916320c672827b1ad502fe003840d01ce00f464680d70fce20fc3f5877b0fc220142c280af006201b40058110800f039c01e8c8d01ae1f8c3a687e7107e1fac3bd87e1100a161402680af006201b4005800507aa001c6b086230ba602fc08c8d630d2a122c6ad811181de18bc7c281e3240e409c88d81ff209604f481e40bf991a093402a400781ce00f464680d70fc21fb43a5804d00aa02bc00580bf0c46173408882e9087e04641f38d83000e1a5c2ae8414822300c48c78d54817f1c9438c862b015e039c1e58435176102be073803d0062002c2a185410a8a0fe42028ac1191a156c0068d091ab2163c7c381d50fd61f9c67b877b107e43246a580ef0c5e0454329868d0fb5015607380310016150c2a28c690f4e1fa402a83f9158200347c38d5880ab01540734097983e116460340718ada15942f14031806206a202ac00b203500c60388327001600141ea81f90e3214fc2a181ef0e4600c412a800d012e127424c848b0306137434686b907d601542c890f90af618bc1fe8d4a812f00340388255001600141ea849d0932406c6558d4502ba01c412a800b203600141ea859121ca0444004864f00a2440c646815707d6129c6574071817e002c0d480e702ce01c401a809702b600d41dd8031000a0f541f584b500a2122c1e787e10fd60a043bd8cbd03ea35ac0578f76812f0f2c005800507aa14fc2a1840907fa1374646849b091605541f580551a9632bc077854880e3039c0d4807108120ff464683eb18f901c605f81a901ce00d463591730b260eec018800b079e406c80287e104b2092c0388749191a31b404b8c91034e154a0b3c03100161a3435b8c8d009a0964204907681cf059c0738c7882cf0a040b341f580163e146b541a998820a0463141a78e3e07d41468fe904d60c341d6837682cf00141ea84991a8103ae0189076817f07bc0fc80bf020e060c626800507aa126c075415b991a096480d41118062092c2f940fb8b1e056a075cd1b001600141ea87190a7e150c391848b093a13746878ca309321a3435c862f1a0e0fac8fd83fd1a1103a68c28cdc81cf001424c83d48017039c1d6800a81cf00340738d2b05c200d466040e7800a0f5417182e5093a32a2005c00b001a346c17280bf806a328a042c02104e10166007903680ab319c6a283fd1ab1002e00283d5001a12740054035800a12741ea400d800a126c1ea400b85b60b7466040058416434c0028155010a002c38c853f0a861c8c0b34005800a127c0058035010a32340028119049a01546f98cf1020e161c2a085432192343c0779103034e1c8c0fc822f064618fc16582c306be337c1e0803b01f631346839135231e1f843f58d090eda01646fc82630019015601a800b010a01546394035810a0014305800b0e4607e40428005023208bc1918c8d049a161c27182db22061e9c0738fd709621684075863f035100160428c8d0b0e140c002803504ae02fc08382db1be612b407483c8817f00d404284e500aa02fc16e8c94817f0214646803504ae) (ReplayFast.packedGroup 6 0x1fae28f843a8fbf3f3c0fa41c5838a06fc01847dd8dd604523d1c5612049114622887a308a22bdc1998a4a8fb717fc52847a386761e8a3eacafb0672293a080d1d301fb040407e80308fa711443e98afb0b9a2d7a3e9c5d124b913be2778c011656172c59647c78a8210aa3d4c32914d11cd60b9832b162117d639a86b88a8317d42a0478d8f521e323e0cb191656118c59447bfa44a46cc5458457152d1ef608681648f6f47cc0f247b58bc207923d6cb2716551ea67d98a2b08be2f923c1cf610f05028605086588c37143c00142279582443430d82268f470cc452e479993e22a0c2348a80807f1e642fe4037807e00da3ceca4f163e2a7459283e916251e6e1b5913105910a762b585630ae60a72343c68720b103fe5928b13163e03fc54e45e38ad6158c2f14799a17a03da01bc0370076382a3c6ca2917c611845fd478b9f1e207a3c1ce5b175d0fae5228ac507d62b9a2abc55715d6174455446198bc2114a277cb19176617345d8443389ea13bc21945c595aa173456b45839f9e02ba1a2c5830689026e39e809a81d709640754325828e0c92225c04b08950eee39785c485d7080c44541df8c32077a001c3bb000504de17581368ef70a9c01244b782e612da382c3a90e091dd668e8b2885c70b841718e8c885b10d421687738a2e10ea3b8c2ff06e60c0a3b7c0110f191d8e1958b0a8bb311445308b7116ca2d9c2ec8b568bd317a410e831c8ebf15ac00c8fae8e9f40743a7448389ba120c8a8475b8096064a2adc55b00691d5e30b85b88ea708e47d7475189ba12448a8474fa47603a23a4d2450ded1ce612a82491b551b9637286f584ae09546f046e59e2e09646e441298dca095c1248ec8823704a408d80288b931cf437a419983321722393c62b0c22184c05047258d564112391c2d71b8e367a126c24d1d891c7e32c862a8e3309246d6471189ba1a248b34669893610ea32ec6690cb91c3605782408cbb19742bb404d8ad615cc345804c8e1707d42bd46fb8c56223c66146f5901618aa305c20d1c06182a1e0c583009d0a1614283c11596141c5e846f1964a2c7c2858a9c8dcf086407246e59d76093478b43bf81220efc23e46358096073c0e880410c690c261268e4e82d705ac18446dfa3d6402236ecdd304b23c922c5c72d1f3d045e10691eb1c06039408b858a8cef2c6433b8b4a8a1f010c28746db9d7a093478f46c38c2e47ca358c7370c561c7437d46a38d46102c2038f1e8d571c548b146a39b9610146ea46a184de029c425901c88e711cc3fd469f84f20a047174027804e1372027c253009d1406728827d0a0114ce29983dc8d3b0ffc1f3462d814e18b234bc85507a11a4e13c8dc08cef08c45c3465f87f2111a32ac5fb04d901fe01990e100fd193e013843a8c97181c12a818c8a9315bc2a480f5029d19266c582811bad18e613e8e488c6309fc1408e3e8c5f0a04790462d88fa4072305c4990395055e259928f02ad181e773828104f23892301d20504fe48b22f7c1490d15002e2c481f50bde0d9400545f38b621a2a2f7c26d04d615ac8dc45ed8e6e1bda2f4c5490641176639486a08baf008413545d5814e09c22e9c72f0d3d171639887291855162e061858a8b87048c01445358a6a06a22d5c47d1ed116262fd85888b431fcc524458986ce09b22bec41d1ee11126103919e80d301a4224803083fb1d040fe457b800a0fd22bcc239047d154e37685528aeb1c6c1b183208abb15746c884090f8d159e00283f08abf02bc122455d9caa395c2018d8e8ab71ce4342856e8aa71bc401a454b83ea0fca2a4c6870d0615ba2a2c2710a8715cc16445418bf200d2286c50d1c8d14fe26184dc8a6b0d94018430d8c861b62034c069061914ce24c84368a1b101472044e9a46a1432273cee3080a3b92272cf551f6e37ac1fd8df489c313942708de089cb13842008f3289c30ffc2058ddc898b102c6e444b182da05d40184023804612c479644b5a50a09c2259c71b0e261ae2258cf3308123772253cf1b05ca3a0a243c60f00a911fe2c28a14809f013c2d28fec88fb05bc0be803088eb161c2c68e6288ab06540e5444388c6115c5ca443f86c2068a214c5910076413a211c62f21e9107e57d8aff08ae2c0a20aca0f14210f862bc8e64877b03d4162434da08a0d342d885e4800712641de80e300060f8406b43f788b2115c61543eb88b22b721e1c3c307d6116440643eb87862dd42318b7287cf0f9c72e82771de90f9e13c82811c550f862cb83e707c21c6c2d881ab05150f9e31391b087c30f8438986290356179a1f0c0030032334c01a83e1086e17e421643e187d600d21b8c37104e10ef6021809302fa04fc1ed873f0006165c2f285b107ce024c94283bd0c4e18a426b801919a631dc1f083cf0d96496a1f0c6db07c10fae27b843687cf000c2cb83db0bca16c494283bd0c4e18a400c8cd31f4a496a1f0c43709ee1b621edc4d901250f5622f8b1a879f0f3c1ea8c1308b628f21eac46514690f3e5128bc108be2f5a1dec755012509ce1b8827281771b2c0d1409b813600d2001c4990086334c05d83bd0ae215ac0488213086e0384001842d015205bc01840038842000a1e4c0a9086d0f0e5af8b5908ba2d721e0c50b0a0a2b0a1dfc19d033200a21dec0430122136414543bb8b2e11e402182b486ef280c22d84651661))) (q (q (ReplayFast.packedGroup 6 0x1c6c390855a86e342f47b6886e865b049c7f940bb848202bc3668241047e15e40578019003602ea042c0a706e100ce2fd836d010a069a005c00b09b200ca18fc6270135094e39b8748829328042328b28800b1f7c00c801b000902f650489fd065a27ea005c0bd029200cc3a2888f001502f605e8149241e2c6205ec7eb0179002e10a82a3112e094c18f800b088e063420482811df50c7e14084e484a715740058447031a102471782791cc502f60a480bd0292094c1538745111e0f5205ec7450179094e0a4920e849f1f7420841498066135c0a4420b8146082a0a4c033054e009410a88970e7e05246cf877705da1274391843b029a0dfa0a4d285049e00cc10a82a3112e189c153831f029205b4129847f0c9622220a4c73f042a060c7fe82e70292221c2f98453111a0d9e3258250863f1cfc9428033042a225c31382a719aa0e4c266812d0be63ff41738111110e1b64229877306fd094e8ce8534849f00cc1518897250a093c6cf915b0c0d093e313873f00660a8c44b84cd0be6223430340a181f2059a019c3e90065015631586110c260282019c24f06ce094c0198743113a18ac35586111f9a15ec18f915b00aa1fda2bdc0330e86094c7e6862b113a093c1b38451072646d439a805510e90d9e129920f06cd0fa626a803284a700cc26a803304a61d0c10d85510936127431382a3054e414426490411fde0fa4303847f02e50fa67e683a5250a086c2e0888d0bfa0d94800915b0b6215ec7b885ff10c230cc2ec4253806613540198fcd07260a8c820928504da2082127c0330e86425a02acdb704a609ec12740338066015439e871f0066015439e82a7004a1c9a132c36d114d052e54f80b11401022e39e82a7004a026c0b340558066177415380250bb6189c39e86a7006a015404d86af054619543ed87a910ce11142a482ab01ea07dc0a590350bd618ec30c9271054e0994128922f1172101c04542658066189c15380250d4e026c357862110c61e7491788b923ee0f343f2884d04ca0fa403b885e87d3287c4fb83e9142d1ea63ed80330c4e0a9c01286a701361cf401a82a30caa1ea423f8328915308241dc47a98066189c15380250d4e026c39e8035054619543d488218c961fde23f8b188f530a9c01287a88fb700cc31382a7004a1a9c04d873d006a0a8c32a86068f531cf435380350d5e10ec21a8541093a183432182fe8d271d1429fc2a7111e0dfa05ec0bd086a18ac44787730032330a12dc0a5085500ce019824ba41e1d14153824a817b4914491888f0a9500ce314862700660a9c94284dd220e114415180bd04b60e4c136847f888e101c0c6425b876e22d40f6843b104102f626e910708a24a143138865017a096c325408b87f21a4a019c2a70c42022c907803286cf0a9c31080338d4600cc4ff424b911e0942045c6310116189c153928509ba181c80082511ee2114c7f084bf06ce0442045c6310c4e48bc045928504f6092c12dd00105460ebc446853f0a6909461bb83d4849f094412d824f1d6900ce3d4803301ba372c3fb8da88067362c720803308fe38523d4cdd501ba391a23fc5a51c8e11fc72045ff8bfe1f6c530833715091cd64548a5088a31cd43d4845091733ef438c48b78a12308a45ac49d09360c0a459c5fd0c0d1c26285870891633c7c12c8dca8e6b1cd4228419fa49a067a125ceb1049636ea427c01b109d21867ed8860915f09f46cb48ad8cce0e923dcc7b920f522ae4ff80b1153922a6542833114cd229e2fd86d8914b2c843008b24914702bc3a948a1a3de391a44fc0c70dcd0fbe94383ee858b03f4162489d8e86415a430d27b1b1502f605e88610a01226e5868b3d065a2c0a44cc745111d225e10a8745076d225630488938c02062a446c3b10b1200d2444cb2316120cb457d40bd817a18c2443c5b30af5221685e8a1a9103362c12c8e468c3b187437f80d124ad16ee22980cf20a90fbe88383ef147216ec191486f8c3a21ba328c2a30ca121964328a4e90ff0cbc19d8b8c90eb2cb41998b0a90df034414f43d593fe0f5458f486596120ccc591425384a648c412d824f1c39218e4f78a7508be29ba3afc28d0d020684136875f04d521861468ce10d0200640d0826a90bf092413c8da68d030a34340485d94ca0cc453c485b806a07d4345484f8032068c11c40bd909e48ba004c009017921560a78fe8909f092412a82811b0d212e85e82a8904b09541248db28c73208c15442539c8e362c1298e148c6318c431c8824863729dc3008a7a852f0ec41d78589222646d414b8035063614d232bc0fd059100160d180048ca30e4c13545558cae155432845c3826a170a424c2a320cd1cd639a8a59065a293239ac3390e69211e14891c4908709246cc48418296111241dc23920a920de82a801b0c750ca641b883b06520cd453247d5854e282a0b9c7d502e629e419b8a5e907b374c1258ec08fab1f54591483b949e0cac584483796a6297c1978afa906b165c21d48298e8a1e1a163c0fd058d209e3a08786904b38fc1408f189047085c3a083b68f5305cc19b87a8904314041bf85fd1ee1206e2f0844c90272cf42348a088207040c16982e51dbd20367778f3a9017395c1408f48900b127480b47df8fbe0fd23fdc7bf021a0faa1fbc3f7182e118c60947f984fa09fc73147ed870e162a280ce270a01) (ReplayFast.packedGroup 6 0x4482194c0870c3642f419491d086eb021c04880e108a6038c06b80870c3610ec15380712476179c38e8cf323da42f429681a30a7a0d441d6834b14c60b141ba453d81c2114c07180d7010e186c21d805d054e46c42ca8071217a474429e849d0ee20ca62fe83290cbf197c1f343298652181a1d3c3a701721e5a36cca2301622b22369cbb1143211845d446878026006c047461f869e024a069c05b01a5182e13390a9199d0c5618a82408983130426e41ad862a06b22f8c5cf185d16de54a8bb68b3312742b4c4a10875073e24e84a10871071e2fd826e825f3d9c7f181a8823f08340e7811f025e071a2b3c59707b9157656a855788c62b4a2a2c087054e1fea2a1c45718110b462c482d1006913e62db8fb0809f188c02744c78f5e054c0fc803084cb03d4132803482832e24538814114c9071e0e3875b0379129e18e8687201d105e0f991cb2529027e04f8afa85331eb458c427381520a6463b40a7814e31dc2fd82728813155c54e8ac90b9a2b1a1fec58305fd0fd612487d687d3181c12b8508843b164c7dd4029843a01ac01443e18c3e46c21dfc6af0bcd0dae3f286dc853313dc2154213831a111c20485088423029c07e836b0a8907e6053836b22d60b1a0c8c3d5098d05ae07e816a810f07e4070808709ae11f4108819083f3021c093821303f247ac0c141f9810e049c10980e5075a1b620d6c299006906761a48d9f208a1c543208723076d066633186d0813f0e2c54e4087833a027c025808703ee030c062859901c24022044c4d50f05021e9158089013e012c04383bf02de084c15081a90a01064e83d8af082d70b148d783bc823b0664284409f823a027c070847c82570a9c0d6411d813e05ac0fc812b023a12c43b5819287932c7c4268bd482d705ac20b81f8856b09b42b59034853f063422383fd07cd0a1616f912283f3067436f409f89ae027a0ccc3ff080a39547a2827b1de103c61248ed0813f07c410980f103e60a8429a8e03054e13642f3819d013e0662078c2a70eaa13640f881f304260a8429a80f1054e0666277850881e3380c0b59091074a08440cc409f82d610ec21a849b015203c40fc809e833b06040bd819c80af111c284818d07ce129c02b422794920a7c43791c8835b3efc3c1419d869e05c426b8213054e067470188d90f0506760ce849b02d610ea0cec2a709b2179c7e0817109ae1334109922b018a031c1d68349076a08fc1f4920507860e2c1f540238aba09f4011416b842606b40b5819d0112021c093849909ae1ba4108c0151252245c23187a8833b049c2b38499146105ae30580e1033a182c88585690ac615841538089010e133426b847d221a05ac3c1419d891a1284305816f09b2133424c84d707ae022404381ad093e084c0708031033a03c417f80fd079200a20cec21101c205bc1098031054e0674044808702aa14cc0548227056a47b485e9211238a1fd42f883e10a860a1456f422781c205bc10980310152089c27c9188844f03840b7821300620a9c06a83e105c62efc11382b3066e181a113c0a90e2e330c1c1904884230384153819d0112021c1098211044e0fd42b68571058a0efc7f0810307c31f4c284410387c2040a305c213035a47ac2b3c4a10305100e284818d08060f9a2a1c79d05ba2082225c35f0a86456a0d6c567011206b40438213024e0eb42254567835a049c30543e184ee09e41f041ad82f606b227cd0df1fc209c436984f8883f2e6422c8b92835b060426b849904260a9c6cd841f06920a841d682a71f7e380c2bc81ad07d5107e1a7818102e2135c266849f04260d2415083ad076a0fa615380d51f7e0394701841f0186159c58382b307d21c748e28378909b17442e68bd28d3f140434086028a131a7c77d419d8b2e0672142c2850e4e490c27285090aad20867808f251d0e48f46f9419d954e000a0ccc19d03311426284850b166915be2fe8500857f09e471941b7857e15ba05ac0b5036d1fb636087ec9003185c90947f79b3a096474b44ff8e3a13fa3f2c25504ae37f23efc0a50c31112619c84488f37029c3cd47dd872a41e21ddc547077517de1cb8800853717dc14d47db804a0a9c4ce47a9804a0a9c49646a1a33a1a821e3c333078d1e3e2d992228c5b028c3164033908e00ca2aac83f0aa91c9e3938ae915da1414572473585c63f14781440f8022103a098c84700690486098812100511c9e393850b0a0e309a184cb3d161a0ccc52a40b5816a0c22019c03300690a6e14d919c8d0715b4341814e894f1e3c3f042e38e6a0b8c25343d58e2a0f5239ac2db05b20b7474d457b8b9a15ea0e1c73503862d7a3cecbef1d5105ae0f9816b089d1c7e7ba90670e3d17ae2f585e11ee105360a684528e93005448b4743838206ec06b47358e6a284c2328b7c8e6b119c2318a108afb00a42f5857c83eb07d4886456791b2159a398c84f1f5d1c9e45b8c2c8d371cc434d471f889e113406792128db307cc0f681c8861f0c3c188836f18ee00c236acbdb17ae11745e0463b93fe2c842f9c469163d12462328463140d0fb626e849107da131a1ddc3bb0e5a1ccc61745eb819a1b522eccc6f1ec62ec22c1c0fd034d070e505846916b906f60e181bd006115ee39788570ba50dbe018836f058d13c627885910b0e3d2a2adc5831f5d13965a28b4287d30b0c8d781e287ab)) (q (ReplayFast.packedGroup 6 0xc9c56082a7010e1efc04480d50542407407483c3066a0ce41598bbf0e421c5c8e290ff0cbd03a604380970166022426e8327243a0a8404382a70f7e208c1c9813d01d2118c22b8443065e2cca074c0e9065e16aa09ec66703f9025e10b8087054e1efc0a083eb03fe02cc1938097027a02240368375066a0cec1e18bbf0542038410f88230daa0e4c0b281610f0220bc1758bd3173e15545a64165820e199c1fe41418166021c15387bf02ca05048ff4165854e02cc56080870f7e022406a82a1203a050415991c50d3a14220a0c33506760f0c9388bbe81d3480c59d4097812e16da059c2a702d60f0c04381770326010408382a702d60f0c15082171582021c3df808900da03840b2923b203a3bb40478d3b0efa1dfc074805d10221b2426e84a109460614099868d0e82208c22287d70d720fac1be868306ea05042db867103fe06d436d866d097202cc9064193854e05ac1e182170112021c0c980e109ba199c411839307f9064e153816b0786021c0bbc35109b905ae153878302d605dc083819302d605dc083802f010e4074150826b0c0d05de043816b203a0a9c3c182a10466150c0178e0704d605da2a1c52d0ad108ce165823300471274011423382d60a9c3c18193875a46920b5c2cb042e2b0404382a707d61514070823309ba03841508087054e1efc044806d0f7a1df43d9816b075a3a14703819307fe3a220c9c22304ee064c58d416b8e820b2c10b82a710460d2c0b586b3160d025e04b84630a850236021808c8dbf29d44f7846914ed1246248863a820b0bfc0b481048d831b0475746dd854609ba360c2811c21000e0448002859b0b3406e458b8a22137220ac51f09b9089e35f85050b1507b620a845b08ca2dca0e5c1f303da072a032ca4910de0194113455b8e8a0a8c2ad444f893a154214dc44d0536113a18fc6a7063d1a4612b86da8d0707c429a46358e7618be10b83b683ab03d40ea461b8ff220322e0c5c1050209fc70b45c19d9609f470f424d8c4609321fec7410cb207f41fe45ab97362e645a48555170915fe41982ea8aab1cac30083870d8215fa0eec06f0c021cbc30483870d82155434881dc8aff095c0ee45558d821cbc876885310f2189434a86e285770aec34143158e361c5405783148a9b225c154454b9f0e0b7c2aa87e68a7b017c276c043011d13a602f808e88df179c6ef800a88830a9c82944138112414a1f8c05f1fd503766408e3c811f023c043809080ff02248a2404f81ba013a004c00900fd000e2098002846b038411a40a9815216aa1e6c23924f90f1e88390670ed10ca638a8c4286370a9c6ef830f8126002a03cc07914010bd611386fe85e312fc38542298b2e0122110c3930345075618782c482c71bf48579268824704f491440238ad2008c10b808702c6048c0ea416381c2085c0afd0d9025504be10b80e482470eb410b82a1025e140200ec3ad024600741538b2102c6151c24e8023042e021c06a82a108ba2c6c0648fbf03aa18d40af8f67025e018458e88d505661414390871d164a20741f64163803a127486c8b1e824704cc15082f506a20d0c178849d003a041c1938087054e0ed45278b2115e22a745848b23075618240ff813b0cea1cbc1e390d9163e14dc09188390de21aec37c4123840e08a40b1401d893a436418d8023010e0a9c150801d0bce1374250892320ce088409181348443008c10b808706aa1ebc11080f905d1007618d8023042e1adc25084cb12460ca400e801b05d10c6e1d68b6101121284274827f04fa408a09ac21709da0ba2011c3b5100a021c007804500820eb41da831b054e366c01182a10022085c09a8fbf079a152a011c4cb09aa0cfc1f8802306eb0a9c8ff431b80820044007831b05420eb41ba83cd838e14021bac3b5042e3efc2a5433f842e3efa194c2171f7e0fc218dc2a71b360eb4020808706520cfc18d84dc867f0ed4402432989920eb40208087026a0c6e1a5869e826b04d43a88354811302242a782a70996179a09cc62f1c81022604482a71b3604e2098d0af026104e615385e3010e4074150826f0c0d022615385e3027202242f380870c361ad480e85c1054209bc04382a70cbe29b45a581fb17622c645da832f0c121cac19a8b870c4a2d5c220885303422afc3e890d51739022615385e70d6a1a9c3578087203a04e4070808908a647443fa85190f8d022609c82a70112179a09cc2a70bc6021c80e81390c3610b2163c8b30869062e70282791c1d04e61538d9b06ea00ac043861b01c2114c15391b10afe01c42f391d10e2e42f481c843d01c61704036832918ca111409c833f058e0c6c123818a86371c7438b8d4e8317062c1be8822831713540c591d1217a021c2fe831b0cbe2d7429e8b1e8637197c53a418b88a610ec28191d10c0a47b485e85fd010e0a9c1e6846f0cbe0c6c53d8a77031629ca237c65f054e11bc29ec3350c0d11be5b18b5b11262d7a1e6c087054e14f423781d9079a118c57d453d810e197c527446f840e05843c0882f0a9a0ee43998b42879b021c15381d908c6429a19fcc65060a181415c911d059610ec281868d0c0e0f3419f87cf0fd23e2c22343cd81aa197c1f38447079a1f843f1874b0ffa207c237846d0e66081c2a6883110a212f4312432986ea01040708453054e46c42ca807101c60ca418182ff0726) (ReplayFast.packedGroup 6 0x2b621cdc39b0aad104e20983f587ea2902268ca4108270cec54f434d869a135c569439b8736132456743f5810e27e455f846715a90d36043846513f10cc626882c988ca2b4a078c0f104ae0fe41fa40699eea019405581311fc20d940344275848209d42a4427f9b2e09fc6c64265893e12647ad424f85b614e20f6c1ed044104966778413093e1abc2ca84110e7e0c6c1a681250cde093c2d985b102220e4c7e782a70ede42bc3b9865f0c0e2c645d98331170d093e357873f0b2a0494337849f08260c6c247841119de0d342d88613054e1a1c251849b05f20b2486f862904ca1402092c49f08261654357831b049e0492010c15902ce00842b480fc8aef187415444b1896211f4023456f897e216a057c0af1f5d15a6147826a8ab3127c0054555863216f4122801b034d151615380250aed056614891b480df01bc0ac43a780de0e9a29bc06f0f750fde037876087a31bbc3758034817f02fc45142d184720912136c5b3082102a62648ac0802f163c00b88910fc61564422403980720f42052c0a5015106b6266854e823f09b41fb81a90ad615cc0a385ee812f0c9c08f85df0542021c80e80e10112025c53183e8823f0c9c08f920f0a8a08341508e030af1047e1938545041a021c15091eb1c06047c22885370d4e1d04168864a823f0e7408f81ac8a8b08341538327054247ac7018545107611142f34545841a039406280c3064e0a84907915d0c9514de043832710461142237c07f08dd125e9228f9286bb1a543d0835c886708e42af43e38502062a16aceab05023832169c2d50d820b4c06e42d585aa1ab20acc15902ba0f8a1fac3f51da503c636d869101e110ae12482571db1102612482571c390fb60c083c9812606041d682a1014e032480e8a630a01068e28b81a2878b0a548f9402383020f140118092878b01045b0818106a2024c04780a703ca0174390849d21b20fb21ddc7370d9604520cac49116462c8459283c9077614dc0438a4f032a102417591cd105e20ac57d878110d60a84578860908560e4c0d08b0910ca216433a87ab078a1432215cb25162603fc34790ec832b0f240ca8b13164a021c5278207164222941c387ed23fa089c2818b1d163210ac0cb8d25092e10ca0cac087042e2c8448b8195072a47f406492650e9e3c4a2a1c3fb07cd14e616e86c08a6b02c456344918c76124450284671675149604382a88a1f1e0c153837e8a1b07fc89b408b8c4e022a273c46708b2289a06bc04301ad0a6e85e85fd0535139630a90bd0b75130e2cb8aa689733a641408e08890b0a5482a4473851a16241d783b106ea228a22ec45d04fa0a0479e445d9cca09fc729419f8c2a067c43e4045808a10ea09ec409016222ac09e86d888af0cec2bd442b8a7610648b243c38b0a14e218ac2a7061d0c462da8854849b022436d8485062210142c2803901120354084824d0d2e11cc21e8547012d0c4604488a085d3419c3db423585da371a03dd27b00f601f44f841c9854e021c52b41c789ca2c920d6c20f039104f62e68a2081af018404740a788560eb415380d7014e366c30140a7814e10ac1d683b50542021c044901d0a02211c0e38091006a1aa40a082a7016a300430d40d7842e0a841da83ad009604f428040a7876a029c82180d6827b0a9c1748681038e06b206bc42b075a0a9c6cd80d701221a7a06bc2a71b36029c21583ad00960a8404383430696024411081170a8a0fac1e1838b20ce1d443fb40a7854e029c06b81fa814f021c09a80a708560eb41da82a1042e0a9c280826f108e071c3ff856b0ae6178c45180350622180c354868b098608d2053c45708560eb41da82a1054e1404701826f108e029c044908f0ad60c5491b839107162d5c09e8bb488af380c2ef8090826b0044010901d0269110e1c8847a85d3021c0088021203a0ba2215c42b054e0a62215c425076a410a212c425085611742318b1a88570a9c598845923fd10961538b331676115c59043c387d60f0c8ff838b2409107e19d90c488031ecc3e181e087ef46d44464157893e055a1f9c3f3115e14921f9c27f050236321a3c34708890f562b6870104890e16131850886eb07cc34142f581a20bd20cec21503390dbe0e3905e8673018c38742c7872e1b3a143c089012509d641b8fe8849f1bbc12742338c860dba0cfc5b3033d08865ae8b590786117c3ea421f841609ba0dac42b0fbe10920c9c72f0e562f720bbc1771e4610046ea417787fe102c6e6416b8e7248ca0b2c3d50c1e13720a2c261070a2dea0a0c49921b104f61538bb105422d2c3048635064e021c536821f06862ecc2778b870cee090433a813b1d9209d414340d7a1361e0a048c2a70f06025c15083ad012202d62b78434812f025c2658091012e0a9c3c18087016a0fbc32740b5854e2efc0488097010e1efc04480e3054202d406b83330fae143403083f30ad61a8413b84e6816b1e0c8ff833b058d024604b8043010e024404b80b5010e143c265916681af110c20f40b5812e1a24342813d1fee3c3439082a70086022404380d5042e48ec047880305660a841d680d7093e1284180879b016904f604b86851e1a0a9c33e8bbf0e42021c3df80d5027a0cec159413d812e1c540218087042e0edc15080e1203a3bb40a285350c0d03a61ce82208123054404840b387ee1b5204bc0970166)))) (q (q (ReplayFast.packedGroup 6 0xa7e14f8515854e420214fc5df04361d1c2a885210a223f3410d84d706fa13540a0800b08e614541c9800b10920a7c0b980808a2b213c2ad44fd854e1f0227dc49d06b50f4635784110f4616c42d783d089cf17c45ee41dd83ba2c4a227c33b06662cbc5958af3161607740d08b148703113c13c82811c5900b67638dd91e5600b479440a78702029a0dcc38f0371134638a855485e31c6c1784297851a0a5a139c54104e5028e051856886eb07a41ba44bd801a187a108c1f3042107e60f981f88977003485a43fd86a20ff218dc31b0bcd0426215810885e31c5417844a7828e129a1dec2cb0e6908460f4821083f307a40fc431d85720c72185c3bd0632059a167c6c101ba0b3c169414982922c620cdc0251436106425d841903360c2c2f583d9086112ee1eb843088b74434524800a880300345dd40818102181a180c3ad1c89077e59681df20822cf2118c6cb0a321c1a0efc5470462204c0ef8b4084630a9c5a084631645077e59682a7164628248208465167902b60ef928915f501ce0398a83015a2a042318a6c815b29b40398a8308ce27c426a8a850b9602b4543807315061d1c00690d90c5e140c288837d054229fc44a8a5a817346f418040ad94a201cc54180ad0b9e29b2056c4bb076608c454280ad017108c605c807315061cbc25e84bb064e1cec1a18a670cea116c1508a5b0c121004118885310d2189434c82790c8e14dc35d86f688b712ec335845a897712ec25e8fcc897712ec25ec39f017112ee03986350f31116e03983ad0dfa14843cc425b801a18d20cfc26b0352004400c808f23d501ce03980b994c2088c528407380e62a0415389f108ca29b2039c2a713e20a8c52d80b900f2067c9388b8100fa0df41c98a6b10da01cc3b3419f94da0a9c10d89f10992116c53e861520e212ec2c59285033e205c12d888708a512ee15389f108ca2a0422d929f14f911e60c6860702ba062a235c76315f909fe28781e50bb109f613f828104fa378a22ad0af002202ac299444f9cc209dc77c444d8b423192214c71b0aea0c8417680a088471d1c10d844e819f02241ed408d800610d201bc4d509b200dc7af849f084610a432c85ad07c6035c20b8453019e0232214c4d9050e3d7a211c3ed1ebd105e0f2809080e71ecc3e8807286ff4154909862a84e31b4c2738be508b628aa0c3c5d910fa0dfa09ac5fb04e1029e0c390a2801b021c1cd82a1014e17f406481350019104e83385b908a5027e57d809f214e12e21fdc43b0bb10fde043854c87eb0b8c18181c287c7024450d43df8836206a094c3ed025108ce2118428822308cc08843a989720b6c8ed43138b6640d200bc695002d070604388850a4906ce0e881b300f9013e85d8bd8805b00b42c0840b009d06ee0339055051a0c4c303407b837607040184079a4f601ec03c8a50822b3f3c08a40ef81de1de21d3c1ab06d304542f24331904a20f20c5c3e3031609dc73941df93da4a2a019c20b0065033606681410a1d03361b48499091a003c30a928d217a114c0f980cf019a077c1988fab09fa1c4c44781f309fa1c6c0fb82a7004a003c66990550c1a459c1cd81e0819b003c1b4861508a621f412d856b0ac617e406681ab0bc903361b4800f10fa185422980cd0e8a1bea1cdc3ad0a010da600783690282212c3c6436982821264246800f0a1e47440f287210e2e1c741b4821705361f0409583ed07d10da666985671c06004427e87c686c718549284167806a0d8c0b3400f801e05041b486930bb10da60a080d7069b0cfc2874331a1be447420b84fa801f165c2d985670bca003c26590fa859b0b7416642c988f21132144c48d1eb10916427824484eb12f428a427186da09c2133c3fb0fe1097674582811c0d08be107845483c70f443d141e185ce0736250800a837f09042bc83690e19040e193862924d6040a091c2a70b2e0c3a081c1030c520c9c228820f048e1e1c1518123109216d43a98769037e2dbc26e412382060c9c2289107054e137404981410015040e31486270bb6048c15380250136177401a80df24e2073435d8093064e1abc15182750f0e002c25081d7029e040c1be83270126192c5778a4b160227ec57c8af7040a04ec0c783a683af189c1538025013618a40f188410115073601a82a30ca9048e313871b035501ce0c3826100e501f62a481e102460a9c4fc81cd1482081403e8acf153e01dc3f783df157e155c7a785d115a62b348ca928d0e5214e2091c549153e2b5403e8acf024627e45bf83f482472b540f0854900fa2b3c339868d153e17142e98871102a021c52084bb07be21a43d98785157e11640918acd03ae0a840f28aaf0c0a40ec13c857a83c3152426881cd869a2afa03ec1cd15762afc2a481e113f20a9c0438ad5082629042e5839b10e61ec454f807d04ba08bc31e82231561078655f84c90591073655f81cd1482021c19889f8839b152455f826715aa07344fc855d157e1524199826715aa19d42e585d310d21f0c3d981e1153d099e2a4813b07520a9c4fc8267040a182c3be82ab0f6611ac381872915b20a8c55780b905120fdc12f8261030a49d455e446b8a920a9c4fc846b0ba22a7a2abc54708ca155c4fc82a715a915761508aae8a9315242a3858f0aba2afa2c7c2a713f215242328abe8b0b18cc0d5454995ae135456945398a42) (q (ReplayFast.packedGroup 6 0x12c24e831f07f5072635b8f0283631adc2ce8823012a000c25081c905c60c0c12e80ad03b202546ec8dc9104e374c37081b10dfa2ae20dac0190022023a0d9c07308d60cd41978b54830f10dc2528434826f07dc173819109b9025624f8669012a0a9c1df40958d5e02541e882f304b6179a092c49b0946074204ac4110b5e1abc24d85b104da025424787a3077e096c09b8125251a08ec64584dc824b049407b8500824b0efc09284a3093609b40d9818709ae01e204ac4110ae21abc942856d093609b42ca848f043e098440d8619012a06d2130d0d90f19087e35784110ae24a142b6849b04da16541dd81b5043d096e20885b504b50436086825c844b021c90e85fe83b7126c21841d9894a362c0ed842f03b2362c2cb8da30a65076e2cb83dd1b4607662498dd080a719fc7f4403183b216d401882a7004a076c818861100a500c60ec85b503fe0ce401881eb21861f2c0a98fef09b907fe15380250c66189c0d5403183b2377c2cb909103b207fc01883af06521bf442482150436435a0ffc5f70e6e07646ef85970c4e4a142ea81ff03a613947ba837114921a2413941ffa50e197a0ddc5b50f96040c0dd41d9854e00943138585054e07fc132859700161a1c0918627044a098401281d90e6e09ac1c184cd091109ae0ff82650b2e002c03f8627044a09842568627044a154c0ff82650b2e048c31382a7004a07642b0800b02fa0a9c3438cb71b3e14a2132c2250e6e0da4376826508761b3421b8fe10006426438d862703fe0a9c01281d906ce12342f285b3054e009430c823b03c21372132c5e50b661cdc1b486cb250a189c0ff82a7004a07640da80cd0636135c0c342618e6e165402986eb06d108960ff822504b704942ac4053854e00943198052844b1bf40ff82a70932002c44b809283ff01341d682a720a607fc03c827c843f0b2486c850e83ff424424f83ad0da1076e31b903083b315b42b98565090e1cfa0a4c4fd0291072619384a106060b8c26c80ad04f906e624c86fc834b14bc33183a10df905c658d89ff08c22c8208ccddf1fd21cf415d8545023101360b883ad06920d4c1518745042a1404266804c832f08fc0318412809b06a4026821e809f013c51141858eaa0a1a02ac73d00a905862328afa82171414454401d82162cec590801d08ca281a085d041165500760cb8aa9003a2d0c0e480d5072205840c28b3b0e5a003441181df054247341528af5160a20bc41587810f8a21ac3e890d5162e0684587867505ba2024863910906661a6c085806d098a0f020c2c161001a3f320b0c197155200745a18b2b02c2140c28590d9167505860cb81a5003a2d0c554839102c21b2441681851e7e2cea0c2c1c9032e2aa40ff801d07722d0a0b0c087032e0e4c0ec8b050542072455481ff003a2d0c10b90ad0372076c0c28b370a261b5c59d83ad0762473445181df05d60ac4417832b0f022c3c0b0867f064601b48f541a585422bd400e8b43032e2aa40e481ff162e43543ec88331e7e222c59d419f875a181a0cbcb2b010e06941ca82a1042e067c00e83b1073a2d0c3d485271676045c29680dd032e2cdc2828380834b00745a182170392003441182a115ea2cac1808b17033e0e1c1308ee123c212da00ec01d08022aa200ec225160a07241c5810d034a18d400e84b8834b07241128b05021a069404383970542099406e825b164109961d68225160a072412e84b70cc6093a12dc087081e1284135847e83cf1ca40ff81e7054908961cf825a81e3089407887d6844b038c829892281e3038c49180f10e8a0c9c14f82a301261dbc355862b111e0fdc09883c509b60dda078c0e312464204071884b145d038e49182a7044a0f8c13284d5124600343eb80e301e20a848774265844a0a9c3f58298844b0a6c32f40e381c6021c15387d712463bb486c82a1093a08940789107082a126c2cd824f15fa0a6415d87b4844b021c80e805f22ba197a071c7d7044a149449180e3010e137415382a1243a43bc078865f03be1a8414e844f00e5089604384dd1246441c1e2841683a7419c27241af96ae2dac2328a0c810b17ec0424181830211942338a96830327d423189f2821f016c00340dd8082023c3a1805880b70a0415f40238e824a3a003c007004613b2003c21d1e9a399402d817903021b04795824f01ba138c3d387e90a92001c1e18f5c800f016c0bc86c102aa3d340c08f2b049e03740898f59000e0fe47ab40dd80b606047958e650046092412b8edb1eba3384112405b80b60fb41438f2b04ae3d7202dc09301123d747a68023080a406c22e83ad1e563fac127402380461b0402f8edb00c23d5c02d8e650a8205540c0847d1e56092412780dd04ca000c0d78539021e0a2206ecf2b049e0924360821d1e9a138c089879f1eb21db46278305060e0374322877103a5150602f854107da0a1c08445419cca008c36085411e9a09940d783c91e56093c2468f5922de0a1c29c454180461b0401d859307923cac5dc84e28047017c76d805b00ba05e40118f2b049212847a68541084d0d8e248836304a1152680d8f4c8a83117416585368a73163490b453780f60162292c08708a1148612b82551b291436099839d23490c0629687dc85bb0ccc28642d386023932167c2d305ba0b3a28ccfcd04361d1c034c0692179129e877830b094d) (ReplayFast.packedGroup 6 0x2f340548bd9099a1c145e340e18a562ec2059c0b301c603845e940e394420a2401c8e0301c603b407f851717b62b1c5e9850b00720a845a7800d042e041c5de80e501860dbc00e876517421b5c1bc83b111460cc2083c41909fe14ea07fc217007204aa076c21700721f6c08b851b02bd038e118801d04462d7a070c0d518ba145c0cd40b38a224362054c37d0b39024601c833e81130a9c1f58089072218d4059408980720a9c37284e123fd017619c812e805b00b4725404197a62b1c23d8bda807713542f34039801a00e4044803b101e01040438039036a00ec407805d24763bb432d86670cca024441183b10262181a048c0870366208c1d8844d07de17840b3405d8076017421d8039101e022424d80418e821ae201dc089007600e4020808701c23bb401d80390cca196c30c809080bb127c06b803900760224020c659082d00ee26a8039807200ec02e8041011202a4071405d8076017421d851f0081017601c82a70532021c04482a7176201cc5d9841f01da07ea01cc0410a8e00ec0448087054e035421e805d020e03fc2368bb100e62ecc58c84ef0ffa107c7238f1f0fc600e207fc08701120a9c05e817301fe0a840d081fb05d2042400e81df164a07745784107808200ec3f540eda136010202ec03b011206d416480c90542298a020c08701da137402e803b01120a8431a921d17760e5c06e83c704ba43bc1268041216103b602e803b01d90416150906681ff021c90e817281db4244112405d8112024406481b505420ba4531805d220e03b407f83e9010e0a9c00e8463061103fe076803b01120102076c08700ba024415082e9220e00ec04482a7017a09340ca88a0817b219443f885c80bb021c26e40419142101409c403b8282021c021808f00ba035c20b872122cd007e05581b0800f001c01582bb02de05f4284820b0361001e00f803b021e0aec0bc80070076111c0c582dd05be1a5400f8007007600ac27886211f0e152c3f387e3107e1d3432983e9068900ee00382bb02f2007c1738515054e00ec23e900101460d7c0b4829d059e06ba01dc03b05cd001e15d817d05ce0a9c0218007027e00ee1518374800f0aec0bc803b003e0b740c5810f000e0a1201dc4d90575007e16c803b006e127c00f82e7054e1dbc857803b108e07ba00fc02b07d2007a01dc2e70c8e00ac28a803b00820fa424f844701820e7c1c9840501fd0106173803b054e1dbc328403b854e1dbc17382bb0546085401d811f04de0e5c403403b835a0b740158515054e0fa4020401f817a00ac2e48266800f0b9c15d8007003e0bdc0c5817d02de082c328401f85ba007c12b8007035a0a9c01d86c103160bfc10f81690d2a185c34381df0e7a069a01dc12d0575007e003802b057604b416a4007835a0b2c17380bd00560aec0aa810702260a0408480070a1200ec1778f1101da127c00f403b85fe087c10882e0800f02f401581130502042413b803b020e06b416582dd0c42161c13a80070d2a0d7411985a51dae041475b427585ba0d643d287cd017a00ac089828102120b2c17382bb02aa0bbc13a82b5093e109c7854275850204240aa8df31d71044e0d682cb017a00ac16e82bb02aa10241758e1d04ea0bcc24f8e190226123c70d42f3820e0b2c71081050d2a08cc70d42eb805611d416e80bd081200ec0d682e70576188417d85a506ba0bac1778e6505e6016a175c2cb020e0bfc24f82ea85f700ac23a82dd017a102427187a71fae00ec0d682cb05ce0aec0aa850905e6449c71d42f384220d7c051847c85d7138c3d287cd02aa0ad471b8113091e38e215ac3070679047624f811c80430d7c01041ad817a00ac39282ba817b00ac1e2809d8e8a18aa015c02b054640e2020c89b1112119405e402b80060b7401581ad0c2a0a9c928804105760ad4266854f0536062c04e8446856b00ac16e81ad057613342a7829b049209d20d6c003019e0ad2015c5150a1e185421e8003054e494401581ad053602541f3844704ea197c10e878b07a506b60d682ba85cf225c15d42dd8c0e0a9c3b782dd03610b86147847c85bb0a9c06792850ede1b7430342d982f20aea133c2670a110afe06782be8593111c2028508857f145439e853e84cf188422383e704ce09d215dc2a70125087e10f8302856b4a14153876f08590a96313862905490ac600582a58b2e0e9a008cfe10b2e115429981ab002212d2144d041176107d601a84bf03e909b62648bc884d7060436f426987520b64170825c80ab1dec02a42338b2208ca0cbd0bd032d09961248db884c33f841c0425b84d204c211dc69503bd064694284710321087e17f81690bae112a0f5c4df0f2a1c242838aac83b3172c2e781de83a303cc30341c98b2e377a0d8c745108e18aa0d4c3ad009502d615a81a880b31484440404b8d6e016441182a31f9a012c04a83f480b31d0435b83b703d6012c04a8059088a120433f85b51f5e006c05a8303011502d635b863880b3167435b8287104606c47f4800b0551012e04a804b06a206c42ce8059062a1d7c2804059812a012c1a88823170217642808351012a0bec0d88435016a3f84148836d0355012e35b859d104e01647e681c9009606c40e882a30385074615490550629072635b8822809707242ce87410d6e209c1db805903d6012c85080a1090a1112025cfcd0362))) (q (q (ReplayFast.packedGroup 6 0x240f641058012052a07fc009027903b6006816481cb002413840a580120292071c00d02350386004868681a7002406940df801a048206cc0090385035600485d8819300340a640c780121242062c00d0b85030e0048250817700243ba4079801201e204dc00d013502e6006822c816f00247b740b3801a037a057c00d0c19029e0048a2e812f002450d4091801228ca044c0090551021e00489fa80bb002451d40498012289201dc00913fd00e60048a2c804b00245064015801228fa006c025001300340438039002a0a9c024803b01aa002411484c324720acc24c88248013005401c803b0122109400485b500b9002604380390092002424e88248013021c01c800904aa210a004c039014e005404a821d010e0a9c2f3868d00920b7c00487191f0e1f9c41f8477049236cc2458db0801300e405382df01aa057415b80091f79021e00a82a70072085c15080871f7e0f82043c015054e179c35382a1010e22340cf4087802a0a9c41185e68093012400a837d054e012c2f3405983d62ce43848b34809300e400a850300b200ec024859708760d32024c01500720a9c2f386b50d4e00ec0248aa7236209fc21d84370c9605ac2fe825b00210166281801500760a9c00e808708c60a9c3e0874900b247fa043c015007624a45948b1f0166016641a80ae802b005401d805900722c7c19f80b280b300e41538015003a00ec231833f23fd005601c920f002a025c02c80c7018a030c8ae860680b30054106803901c9005605b8039002a016437a84730c9501661be80b70076085c15083b720ce1c5c0f28088802b02e40438259002a02dc05d8ee5010e0964793803904f6016205dc473104502e605b8039017205dc079864a81730a9c0174015802a02de01c920e810f00e46ea86231bad00560828039016e22c4043803b09ba005406481e5092a42f40cb87210e2e484c8b0814f0906085c1db8019087e08e200ac0870076137425782a7002a00bc01c87bf177e17346ea8f23044643f411087e10ebe1d2c772910504f216a42d38456816f021c01d84dd054e0054017848d03a2454434081970f7e2efc2e68ee504f2107a00ac0390076021c351817709ba130400784bf07b20f5c90780151eda01ac2df82430d8e4a1c190857d083606da059c2a7244e0072057c2a700e22a9c3da403b8076086401c86e7113e47ac7018063067215e47e690d90e8e02bc2b0856b0bd21bb42ba8511061900ee01d82a70072361479f8298807700e4153803b241d029e9078095243609946ec40938072024a029d107088a1372020c4410bcd00c60298310805700c401580950d6100c601580950d561cdc01586eb0de60a9c0128040805717dc151802b075a17b432a8500805700ac1cf88b50df900ae14f802b014e189c15185f7054e00942c280311fd20f1c26e4031854e00942c28287001606e40188737050e0ac40b985890c0d00ae0538031054617dc39b804d112e085466a8bbb06fa02cc08f80b70102016c05c818b05be00ac3258afa817305e40e640b78b6a0e0c39840b383fe029a054c2a7004a1612053c0a709b2029c026889706fa085415185f7023e020428483e903be1a5402dc05b0a45029e053839f04a5029e12983ad053e029c26e86ab0be9029e1518253075a0e841d780a70bee1cdc15383c701760c3a053c499092d01be02683548083197401a402f81660a2401780a9158e49040208327001a01bc5108b5f0a6a0e2c1694041808200bc0538b3f015201040538635144214d4059828924822b1c0178b5f07163932053c0a9158e2f6c1c8828917a61cb410180b3179a40cc140822680df01040548ac7005e0a245e98351069e0d0c59f8bd914ee2e2c0f38bda808302a405b8a210a6a01045af828917a602dc51080b3179a02a4563837d0eb2117c5de878910321f440379241005e02e45ed82c717421b145bd8145014e3ea4275825f169e2e2c155840d06921fcc17a40b980822d7c0598bcd01522b1c1be828917a61d643c8888300de490435f814309b22f62020c37d01662f340548ac703120a241cf804080df01bc05b809280df29dc05b8a2106fa02cc5e680a9158e06241448bd30406490401783ad0a6a39146428d9301b201ba05bc0b701660a240549241005e00e4006801d08760dac1148330816f0a2407f82890bb102a65d880a917b60e8425540a985122f4c3ed80b71442082401780a9024e08bc5d08387017214345af40b985122f4c0598bcd0a0a1afc26c904d1ed502de01c811681530a245e98a77040e02cc5e685050d7e083c0178a2101522d7c099839d0b3e2e84085838710563dac3e88647017102a601780a90fba2e82054c28917a629dc0598bcd0a0a0e342248bd9144200bc05483ad0126007403b83351ba502a61ab82cb041e00bc84285311e0a2e2a017c0b3179a12740548189031e2b1c0178ba081530a2407080a9016e14b45d840b797b62b1c1c880408153038c01c82a1169e0eac10b828917a6021c53b820701c22f6c0598bcd0fb604ac7df80e5022e2ef405b8ac70152089c2bf827b0f71038e14485d901662f342968ac703120a245e98a2101c22f6c29a8442815302cc5e68ac703120a245e980e117b61cb4281838f07122d7c5d081a1171602a453b813b10f502a65638bdb07122e841c78b5f03422e2c1448bd30166) (ReplayFast.packedGroup 6 0xe4c041801b0b2e11c40e4848d024e022a00dc00700d60064041809500060c0c1d78393054618a400f800b0ee6213c1bf40078036006401f92450e8a0a8c447870d0186001c907401b8036006401391070032000c3af8606804f006c00c802b004e00fc00284dd0196000a015c0830061006e015801900060304001801f003600b404981b501c21d140d082a3111e034c0d1847c805b00b400d8031800a00fc27d84dc805b006c016848b22a100b600c8849220d006e00d801f08760064049814700061c04070853d063a1aac192401b807e006c01680590032000c002803f00620ae48a784dd1b3e47c4807875f06f500c600f8261086d00b600d803f0062030a00dc003000a00fc016801b0032007c92290470362192a018c01f1706223a016c01906d5006e393833b0196290a00cc2a3075a007c28085fd0131000e00d82a30032000c0188317063200b4002803f003e419c86b8711087500c600c802d000a00fc3f984dc803300b404980030032001403784510eae1924056803100820b3c15182410b7a078a020c02d007e001426e800300320104151823e808305440314031800a01bc01684510006006403f835f0c0d00b602680030032007c01687450056085415181bf0b321dda016c0030032038436187450546129a013c06d00860f2c21d801e8007006c0038003003600fc90780310036002c24f84a1049e006c001825d05ca00b2001c01b000a00fc942873f0006024c09184dd001602540768133220e0f2c238916708a23d0c02182cf0159000e00d8003033a001c0f040038036001c00d80050e7e000c8178627042a00fc0f0800b058a11c4250845300f1000e00d801900aa0014001828b08e2078430985b101f6022a00dc3ad0033010400c801b007e030c09b80930c05006600c80268083006c44c40198036226400d809d000a006c3588807003e200400c849f0859009e013801b007e226408340278036094c44c80808037009c00d80f30a01006e01380050036021c04980410401021e002802708e2002c01385b3003e0014238843507ca18a4313801b007e04dc1d981d50f5e1372013c01f012a1b4404a803f004e02040834027800a00fc09b8027051616c4309845303ee459a040c005007e045c095864d08b90156848801e804f001400d801f087600fc09b8026803700140378007003601543ab809c80ab006c002806f007e092a018cb0302c2021a00dc03f000a1cfc0378095077a041c09f80070a02002c238829a800b00141d6801b0e7a223c25d834b007e1a7c061401b83520016002800700aa012c04a82a30036002c250803107260bfc04086270117002c01f801108a6192c061408180960e4c39e801f03ee0d1c31381a701ea043c08980ae8063001c02a801b00161284353809500960014015803f003e189c04d83a503ae01e443e8453085e072a00dc05505461a9c01890550036022c02a82a320aa012c7f485dd0bb649c40d0811901660ebc4274005800a033c2e4400590921cf400580a91092002c00286150275001602585dd0bb60204015873d0d4e06ac04d80b3075e132c00240818e7a091c041820f10520a8c1be80b501760c4c1968103010102ee041884900161cf4054c88f02ad018e031853680f30bfc1678106807f410400fc01f009a020c01f801e808f0eb413e403f875a01e200fc01f007e1c7c06b403f810602a200fc03f003e00fc44c80830736192c14f80ba807f011c1cd803e808f0a8c2fe403f810601ac07180ab01ee00fc7f085fd001e16cc005804708b604fc15e87f281c70a7c325814881af0a7c28740838126013400340018002020a066c213001e100a064c5870c0e016c0c683e70d2a21da05fc2811b29010e09c86490086000c05f82811c8d02fe31180d7017e001c01740bf87fe0a0472140438c92000c02180930a7a042426b811a80a7032406a805301921a4a029c0c901c6143c30a80cd017e014c0fb831308a502fe07180bf042a051c0038182819b038c06480cc81c70354064c1111f9a132414f821b0e8e01a407240bf81921a240a987f3220e03e40a0874704363f3409682ed017e038c1b083c68283035406480cd220d03260a1829f0a1e18540a284dd028203220a2c143053e0afc25080cd0015050e21180d48283292410a90451b3e1c541788641046a0eda066c7450546143c0e9853e804b00942338b6c81530334005407980f209f203ac19900ea02a406a40758cc6468c03a40a98cc608da03ac0a900e904a60949204825b1c4c096413f9eda065a089c563022504f639084d082771e3c2384137809a225a01ac56f006904ce250846e825b1c7421441138ae6044a088c29f0111038e1d88295061502c60aa809280fb0dc404b403980fa02c401c40cb825a0d6a03fc2c10586006c8af406b8196128403f806b093a0a8c21d90d900f2143c0a483ad03a60fca03bcb2500ee0122068c1bb0379032e03f84a10016127421d82a3053e074c287406b80fe12840bd816d02ea002c2da81330e3e13940e980d108b601ac7b680cb0d121fcc07181108267128424e84d70876143a004c00907b500360068190825f0024135412b80120f3a027c009009d049e0068136815b00240564121801205c208fc0090301046e0048362822f002485c4113801a0f7a087c00922ad042e0048576820f)) (q (ReplayFast.packedGroup 6 0x9f4205804b0c35005e280800d000e0fb4316804b108e005c5b084a101e1005e009804d026a07ba00ac0bf1c01003600683ed001a0eb401580010c06077a006c00d00323f343a38001003e42f47ba851910de12fc038400d800e017400684650029001e003801709aa08ac02c8001003604240ef4017800e08ac023805909aa077c1d6802b000200a491b84bd0059001e02780070012069402c802f005217cc01d4007809e005c03a83ad073e198c1d787410032000426c8007001e00844378024800f01d41cf800b075a198c2fb849d081e1fd40b180a1000d005e02c8019004a00fc85e8017005100b61c6800a80530004916802b245d005e00080930976018426990fb0211001e16686068003001c3238039000200dc01e800e8003022400b80070072000426a801b0089005e00084d70125001e016805b011202542848257005a016c251802d000e111c02180890cc2062a003c039002e00b4000805b0052063400383e700a202540218475011200f46f4818a800f006400386bc808700b402d80950032001c021853d0d7a100a021c02d00b602541644039864e00641468088802f005c0168038807b108c00040398946016a00bc017006e016c280863f05de371c000801904360a5414980e7020100de0008fcd06be0a5a014c4d7168d005e00b801308e601da00bc00f0026002c24f839d000213543af8095002e041401c85090ba2018a000c029000e000402a84348003000401680890a121a5402d849f005a022400085090d2a017c02d400180860eb401680010c9600dc00380290a7a4522000c0010012077a000c037005a00f40c5808900860eb402982cb031a11e47af83410f9e3f5c3ae80010052001c02b80552291015e01682fd080500de01b802d011200a4003825704aa1424046818c806f00b401e818b0112014c165803700ae0d043e787cd0f4a03bc8fc8ef704ee397a02bc029000e015c21a4037807a00dc0ef405f802e00a202bc043075a00f40168155168e11e2029c00b007a00b401480070112062c16f818700b50116325823b0a11010e0168500807b00a400381ce8053001c38f850e802f001c0ed401385f209a4005400f85fe0b3c005400784c602241938013001e001c7fe850100320ebc1ad83cd1eda0dc4325840300fd001e131801301120c9c0078479000d003e00c829304c614041d883c5001e038405280930a7a10ec23e84f301d2126c00b4013801e098c009841d0a020ebc1d88029012a16d400c837106720a5411e803d018a005a014c2630026003c20e8501010e00a403d806701bd00a60078013083a098c28083af07e210640148393109e0312014c08704c6004c0148295008500a61318013001e107428083af007a0ec42298017005212a40224043887a010c25080568027003c8208024801f003c1318500801f003c009801905260a541318053094602541d6864b019a14241d883af08f201cc1ad8ffd08661bac26b806a80a70ec41d6805f093e014c04780930abe12c438d8272802713543a0800f0cc6006414a826303de1a9424d82730a020ebc1c0917f0f261b5c456400f84c6004c007850107620ebc02d80890a121a541938019052a0a4c01e8017059602440fe90130115024612b81de811714247b68ff707ce100c0c685a301d5005e04480170a01004e0078263011214042da801906720ebc1d88295007a004c00bc00b06160b32009c019052a098c28083af0b6a0224193839d0726006c02981ab05a213dc122400f84c60224193805b0a02062c16f800b05fe003c2da801906720ebc1d88393052a03f40d3813d04e6039a007c26300b6062c04482df00160c9c00784e90126017c00983d500a60aba007c2630a12016c0c5808905be0c9c7af864b08f2005c00780c88113067c28040179ebe098c1c2805b019a005c223408785260062026c2e30606002a003c0732082001a005c04d21b2147c005408390de0062040c5d100f901de30382db031501c6055813080b3011c300802e8093011c02c85d100e1011e0408bd7008e135c53d4047808e2c9419d8bdd010213545eb404780ee011c3248049174605540408bd70e8e3f34123839301ba2b2c0868b62808f01dc02381550791012603b8083009200bc1a88193010d01260418077009208140458b8f0f920222045c08117ae0124017834b164a2f745bf826c81132d8c0408bd7171e0ab48e18ccf1792133c5ee408780920814017835106862c945ee8b8f0b9a3de2041c07701621922040c04908d200ba02ec46708c6017203ec1d90039000e001807c805f000c017404f8006013a03fc00302410076001801c80f3000c08f40718006139a037c003038101b6001810a80d7000c0ca4063800603fa02cc003038d01560018228809b000c06c4043800613e2020c00301a900fe00180c68063000c038402d800602da015c0031b35009e00180a6804b000c04b401f8006024200dc0030bcd00660018088802b000c00a400d800630a2005c003004a2d5a003c003025d00160c28003803e000c00c8007012a006c04180050876002c2da8339037607140688302800b007c0018007012a006c1d18629000a0a2c006811507324782006c007054a165c00d8005007e007c28e91e5086e108427a84dd0172003200dc0070c4e025400292850032000c01f806b0606) (ReplayFast.packedGroup 5 0xc800700061a3400d800900260004211801080030004001800700121a3400d8005093e007a000c00d075e0ec4001800700121a3400d8001001e005c127800b07260014907801d0a120b5400a828f05223f840ae85831ee63dd422c8a52800b000c00380090d1a006c0028508803f202c2038014802f000c00380090d1a006c4504011800e000400880030d1a006c0028028801b000c346801b1f9a00340038001002321bc0134007800e0044000807f007e21bc7ba90bd0e8e086c7e68fe100d212fc12d40078022000c346801b00020c9c1d6807f000e21ba008c01100061a3400d802f0b9a004e1d6861a802300bc00185cd0d1a006c000801110de0094115805908563c9a008c0030d1a006c006802f00061734346801b000204244508059066e0e7c005400d800a001c19380011f9a007a004c68d0101001e0038005051e000410a8009069206748f882d68013001c148828f00061a34318817f076a0d3c0bd808503f2002c583815b09ae00d4037400780061a34000861b000e08ac024800900160e34326812908ba01f42518125013d002630d800504fa0a0c0044007851e001400383b30c3609f414180030d1a1374006800985960022006c001098e0d52004c00901b61db43cf85c6801300042e0400780061a34000920f1f9a137488380030d1a18c430d807d01790016002817901250016147800508fa024a002c1f103d200141f68001002608441918715076d001631690af05220a3c0008093076211f40fa836500da135c0124003800600440048007000a11fa001c007000600240088021088e005c1d6800d0e821ae41098509101e150a010c09504262d8408e40118006128c0068017075a00443a086b90cf219ec004859b1ffe001c32c8023249e03c2008c0090006005c006874109aa1a9c09880ab093a10e402040098942000e0018017075e0eb40068741001200ac007802106be028c0ac801107f900ae24f80028013002400b83ad001a001c26c84d508f201e2004c0090019000e0158003012a005c0068741000e006404981b509a61a940988065023900ae0018095001a005c1d684d50053000400fd20f007d000e014801707260ebc00f83ad000200b40019107110e003426a8007004e00040364003802e0eb400780290726007c1d7800303ee00aa001c00d003e005c1d686a7001e0ebc3a084d50066000c00c402d802e0eb4007800d00520e4c1d7801f000207c40f98445005700c432b4029801a005c1d78741075a002c16780210002001c26a8083004d007e00b83af075a00343a080070966008c35c81fd0cf2003c1b9870b01e1005e0068007002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27140 : (runProg 6 (evenMask 217) (s27140,get4 s27140 0) p27140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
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
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h38 h40 h70 h82 h84 h86 h88 h96 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s27140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R (R Z4775 u38 38) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1825 40),(R Z5814 u38 38),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u22 Z2768 22),(R Z6881 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z164,Z3877,Z164,Z164⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z5025 u38 38),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R u106 Z2110 106),(R Z6079 u70 70),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),Z7106,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4180,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1339 u82 82),(R Z5230 u84 84),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨(R u63 Z3233 63),Z7574,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4468,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1506,Z5584,Z1506,Z1506⟩,⟨(R u49 Z2542 49),(R Z6711 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3743,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4865 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1906,Z5863,Z1906,Z1906⟩,⟨Z2859,(R Z6931 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z218,Z3996,Z218,Z218⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5065 u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6123,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3097 u44 44),Z7133,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4230 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1390 u95 95),(R (R Z5274 u84 84) u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2386 106),Z6512,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3257 127),(R Z7650 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4584 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 Z1542 96),(R Z5669 u100 100),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2596 49),Z6745,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z965 u84 84),(R Z4912 u38 38),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1983 40),(R Z5956 u70 70),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2953 113),(R Z6972 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4052,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1282,(R Z5149 u100 100),Z1282,Z1282⟩,⟨(R u108 Z2224 108),Z6168,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3128 63),Z7339,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4322,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1420 u32 32),(R Z5310 u84 84),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6564 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7735,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z709,Z4640,Z709,Z709⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5767 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z6784,Z2647,Z2647⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3845,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1025 22),(R Z4970 u38 38),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u40 Z2040 40),(R Z6023 u118 118),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3002,(R (R Z7032 u70 70) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u88 Z385 88),Z4112,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u18 Z1305 18),Z5178,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2300,Z6316,Z2300,Z2300⟩,⟨Z3196,Z7423,Z3196,Z3196⟩⟩,⟨⟨(R Z587 u44 44),Z4364,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1479,(R Z5549 u100 100),Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R Z6624 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3365⟩,⟨⟨(R u15 Z735 15),Z4712,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1770,(R Z5791 u38 38),Z1770,Z1770⟩,⟨(R Z2695 u84 84),Z6836,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3701,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R Z4782 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1834,Z5825,Z1834,Z1834⟩,⟨(R u63 Z2815 63),(R Z6890 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z178,Z3881,Z178,Z178⟩,⟨(R Z1153 u24 24),Z5032,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,(R Z6088 u70 70),Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z7115,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z460,(R Z4196 u84 84),Z460,Z460⟩,⟨Z1364,(R (R Z5237 u84 84) u100 100),Z1364,Z1364⟩,⟨Z2358,Z6460,Z2358,Z2358⟩,⟨(R u63 Z3238 63),Z7587,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4492,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R Z5611 u100 100),Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R Z6716 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 (R u18 Z881 18) 22),(R Z4872 u38 38),(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨Z1920,Z5869,Z1920,Z1920⟩,⟨(R u88 Z2903 88),(R Z6936 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4014 u38 38),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5070 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2181 106),Z6128,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u108 Z3107 108),Z7169,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z499,(R Z4238 u84 84),Z499,Z499⟩,⟨Z1396,(R (R Z5281 u38 38) u84 84),Z1396,Z1396⟩,⟨Z2390,(R Z6528 u118 118),Z2390,Z2390⟩,⟨(R u63 Z3265 63),Z7686,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z684,(R Z4600 u38 38),Z684,Z684⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5753 u38 38) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),Z6767,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨(R u18 Z972 18),Z4920,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2016,Z5972,Z2016,Z2016⟩,⟨Z2966,(R (R Z6980 u70 70) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),Z4064,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,(R Z5155 u100 100),Z1287,Z1287⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6252,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3152 127),Z7350,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4334 u38 38),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1426 96),Z5439,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u40 Z2468 40),Z6579,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3317,(R Z7766 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R Z718 u70 70),Z4678,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5778 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2662,Z6818,Z2662,Z2662⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,Z4989,Z1063,Z1063⟩,⟨(R u40 Z2050 40),(R Z6031 u70 70),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u106 Z3008 106),Z7069,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4124 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1317,Z5188,Z1317,Z1317⟩,⟨Z2318,(R Z6343 u118 118),Z2318,Z2318⟩,⟨Z3203,Z7433,Z3203,Z3203⟩⟩,⟨⟨(R Z591 u44 44),Z4376,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1483,(R Z5554 u38 38),Z1483,Z1483⟩,⟨(R u113 Z2529 113),(R Z6667 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3393⟩,⟨⟨(R u79 Z742 79),Z4728,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,(R Z5795 u38 38),Z1789,Z1789⟩,⟨(R (R Z2699 u84 84) u100 100),Z6845,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),Z4822,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),Z5833,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6900 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3886,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 Z1159 88),Z5047,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z6096 u70 70) u118 118),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3080,Z7120,Z3080,Z3080⟩⟩,⟨⟨(R Z481 u42 42),(R Z4204 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1371,(R Z5245 u84 84),Z1371,Z1371⟩,⟨(R u106 Z2375 106),Z6479,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3247 63),(R Z7630 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4556 u38 38) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1520 22),(R Z5621 u38 38),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6722 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3761,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z922,Z4880,Z922,Z922⟩,⟨(R (R Z1971 u104 104) u118 118),Z5874,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R (R Z6944 u70 70) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u22 Z261 22),Z4028,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1248,(R Z5106 u38 38),Z1248,Z1248⟩,⟨Z2203,Z6140,Z2203,Z2203⟩,⟨Z3112,Z7295,Z3112,Z3112⟩⟩,⟨⟨(R u106 Z503 106),(R Z4246 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1403,(R Z5288 u84 84),Z1403,Z1403⟩,⟨Z2394,Z6539,Z2394,Z2394⟩,⟨(R u63 Z3270 63),Z7694,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z690,(R Z4610 u38 38),Z690,Z690⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z5758 u38 38) u100 100),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2622 113),Z6773,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,(R (R Z4928 u38 38) u84 84),Z979,Z979⟩,⟨(R Z2027 u104 104),Z5992,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2988 u42 42),(R (R Z6990 u70 70) u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4084 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u18 Z1293 18),(R Z5160 u38 38),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u108 Z2275 108),Z6272,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3163 127),Z7359,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4346,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 Z1433 96),Z5495,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2504 u104 104),Z6591,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3325,Z7784,Z3325,Z3325⟩⟩,⟨⟨(R Z722 u70 70),Z4691,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1735 u38 38),(R Z5782 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2667,Z6823,Z2667,Z2667⟩,Z3589⟩⟩,⟨⟨⟨Z149,Z3863,Z149,Z149⟩,⟨(R Z1074 u86 86),(R Z5015 u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z6052 u70 70),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨Z3018,Z7074,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4140,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1326,(R (R Z5212 u84 84) u100 100),Z1326,Z1326⟩,⟨Z2329,Z6404,Z2329,Z2329⟩,⟨Z3219,Z7444,Z3219,Z3219⟩⟩,⟨⟨(R u108 Z601 108),Z4412,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1493,(R Z5558 u38 38),Z1493,Z1493⟩,⟨(R u113 Z2533 113),Z6691,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3401⟩,⟨⟨(R u79 Z747 79),(R Z4742 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),(R Z5806 u38 38),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2712 49),Z6852,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R (R Z4859 u38 38) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1899,Z5853,Z1899,Z1899⟩,⟨(R u127 Z2846 127),(R Z6922 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3982 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1168,Z5052,Z1168,Z1168⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6108,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3093,(R Z7126 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4216 u84 84) u100 100),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1382,(R (R (R Z5268 u38 38) u84 84) u100 100),Z1382,Z1382⟩,⟨(R u106 Z2380 106),Z6491,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3251 127),(R Z7641 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4574 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1532,Z5647,Z1532,Z1532⟩,⟨(R u113 Z2575 113),Z6732,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u17 17),Z4898,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5922,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2940 113),(R Z6965 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4038,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1262,Z5114,Z1262,Z1262⟩,⟨(R Z2212 u44 44),Z6159,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3119,(R Z7330 u118 118),Z3119,Z3119⟩⟩,⟨⟨Z512,Z4314,Z512,Z512⟩,⟨Z1410,(R Z5306 u84 84),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6555,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7728 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z695,Z4628,Z695,Z695⟩,⟨Z1659,(R Z5763 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2633 113),Z6778,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z986 18),(R Z4935 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u40 Z2036 40),Z6008,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2992,(R (R Z6999 u70 70) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u40 Z360 40),Z4098,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u18 Z1299 18),(R Z5164 u38 38),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6291,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3175,(R Z7395 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z573,Z4356,Z573,Z573⟩,⟨Z1452,(R Z5543 u100 100),Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6600,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R Z7842 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),Z4700,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1756 106),(R Z5786 u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2671,Z6828,Z2671,Z2671⟩,Z3595⟩⟩,⟨⟨⟨Z159,Z3873,Z159,Z159⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z5019 u100 100),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R Z2104 u42 42),(R Z6064 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3045 127),Z7096,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4160,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1335 u82 82),(R Z5223 u84 84),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2342,Z6420,Z2342,Z2342⟩,⟨Z3226,(R Z7484 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u108 Z606 108),Z4448,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1497 u95 95),Z5577,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2538 113),Z6700,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3418⟩,⟨⟨(R u79 Z753 79),(R Z4759 u38 38),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1819 40),(R Z5810 u38 38),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2743 113),(R Z6861 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R Z4776 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1828,(R Z5815 u38 38),Z1828,Z1828⟩,⟨(R Z2774 u38 38),(R Z6883 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z165,Z3878,Z165,Z165⟩,⟨Z1129,(R Z5026 u38 38),Z1129,Z1129⟩,⟨(R u106 Z2113 106),(R Z6080 u70 70),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3057 127),Z7107,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4184,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1340 u82 82),(R Z5231 u84 84),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2348,Z6452,Z2348,Z2348⟩,⟨(R u63 Z3234 63),Z7577,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z612,(R Z4476 u100 100),Z612,Z612⟩,⟨Z1507,Z5586,Z1507,Z1507⟩,⟨(R u49 Z2543 49),(R Z6712 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3745,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 (R u18 Z875 18) 22),(R Z4866 u100 100),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1911,Z5864,Z1911,Z1911⟩,⟨(R u40 Z2871 40),(R Z6933 u70 70),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z232 65),Z4000,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5067 u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6124,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3099,Z7139,Z3099,Z3099⟩⟩,⟨⟨(R u106 Z495 106),(R Z4231 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1392 u95 95),(R (R Z5275 u84 84) u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u106 Z2387 106),Z6519,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3258 127),Z7657,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,(R Z4588 u100 100),Z669,Z669⟩,⟨Z1545,(R Z5671 u100 100),Z1545,Z1545⟩,⟨(R u49 Z2597 49),(R Z6746 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),Z4916,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1989,Z5959,Z1989,Z1989⟩,⟨(R u113 Z2956 113),(R Z6973 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4054 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1283,(R Z5152 u100 100),Z1283,Z1283⟩,⟨(R u108 Z2225 108),Z6236,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3138 63),Z7340,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4324,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1421 96),(R Z5311 u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6567,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),Z7738,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z710,Z4644,Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5774 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2655,Z6790,Z2655,Z2655⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1026 22),Z4977,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u40 Z2047 40),(R Z6024 u118 118),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u106 Z3003 106),(R (R Z7034 u70 70) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u88 Z396 88),Z4116,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u18 Z1306 18),Z5179,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2302,Z6320,Z2302,Z2302⟩,⟨Z3199,Z7424,Z3199,Z3199⟩⟩,⟨⟨(R Z588 u44 44),Z4366,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1480,(R Z5550 u100 100),Z1480,Z1480⟩,⟨(R u113 Z2526 113),Z6628,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3378⟩,⟨⟨(R u15 Z737 15),Z4716,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1786,(R Z5792 u38 38),Z1786,Z1786⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6837 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z785 79),(R Z4816 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 Z1837 40),Z5828,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z2820 63),(R Z6891 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z188 u84 84),Z3882,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1154 u24 24),Z5033,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6091 u70 70),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3068,(R Z7116 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z470,(R Z4198 u84 84),Z470,Z470⟩,⟨Z1366,(R (R Z5238 u38 38) u84 84),Z1366,Z1366⟩,⟨Z2364,Z6464,Z2364,Z2364⟩,⟨(R u63 Z3239 63),(R Z7595 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4496,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u22 Z1517 22),(R Z5614 u100 100),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2547 49),(R Z6719 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3452⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u22 (R u18 Z882 18) 22),(R Z4873 u38 38),(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1922,Z5870,Z1922,Z1922⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6937 u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4016 u38 38),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,(R Z5071 u84 84),Z1235,Z1235⟩,⟨(R u106 Z2182 106),Z6132,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3108,(R Z7170 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u106 Z500 106),(R Z4240 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1397,(R (R Z5282 u38 38) u84 84),Z1397,Z1397⟩,⟨(R u106 Z2391 106),Z6532,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3266 63),(R Z7687 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z686,(R Z4604 u38 38),Z686,Z686⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5755 u38 38) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z6768,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z973 18),(R Z4923 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2019,Z5980,Z2019,Z2019⟩,⟨Z2976,(R Z6981 u70 70),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z340 79),Z4068,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1288,(R Z5156 u100 100),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6256,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3153 127),(R Z7351 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4336 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1427 96),(R (R Z5464 u38 38) u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u40 Z2469 40),Z6580,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3318,Z7767,Z3318,Z3318⟩⟩,⟨⟨(R Z719 u70 70),Z4680,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1712,(R Z5779 u100 100),Z1712,Z1712⟩,⟨Z2664,Z6819,Z2664,Z2664⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),(R Z4993 u38 38),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R Z6032 u70 70),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R u106 Z3010 106),Z7070,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4130,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1318,Z5190,Z1318,Z1318⟩,⟨Z2319,(R Z6344 u118 118),Z2319,Z2319⟩,⟨Z3210,Z7440,Z3210,Z3210⟩⟩,⟨⟨Z593,(R Z4388 u38 38),Z593,Z593⟩,⟨Z1490,(R Z5555 u38 38),Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R Z6668 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3394⟩,⟨⟨(R u79 Z743 79),Z4732,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R Z5802 u38 38),Z1808,Z1808⟩,⟨Z2700,(R Z6846 u118 118),Z2700,Z2700⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z789 79),Z4823,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1893 u38 38),Z5834,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6917 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3915,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 Z1161 88),Z5049,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2167 106),(R Z6099 u70 70),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3082,Z7122,Z3082,Z3082⟩⟩,⟨⟨(R Z482 u42 42),(R Z4206 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1375,(R (R Z5248 u84 84) u100 100),Z1375,Z1375⟩,⟨Z2376,Z6480,Z2376,Z2376⟩,⟨(R u127 Z3248 127),Z7631,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4560 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 Z1527 96),Z5628,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6727 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z925,Z4881,Z925,Z925⟩,⟨(R (R Z1972 u70 70) u104 104),Z5882,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u49 Z2926 49),(R Z6945 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u22 Z264 22),Z4032,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R Z1257 u17 17),Z5110,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2204,Z6148,Z2204,Z2204⟩,⟨(R u108 Z3113 108),Z7296,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4248 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1404,(R Z5289 u84 84),Z1404,Z1404⟩,⟨Z2398,Z6540,Z2398,Z2398⟩,⟨(R u63 Z3272 63),Z7702,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z691,(R Z4612 u38 38),Z691,Z691⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5759 u38 38) u100 100),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2623 113),Z6775,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,(R Z4929 u84 84),Z980,Z980⟩,⟨(R Z2028 u104 104),Z5996,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2989 u42 42),(R Z6991 u70 70),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z349,(R Z4086 u38 38),Z349,Z349⟩,⟨(R u18 Z1296 18),(R Z5161 u38 38),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u108 Z2278 108),Z6280,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3164 127),Z7367,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4350,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1439 96),(R Z5511 u100 100),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2509 49),(R Z6595 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,Z7791,Z3326,Z3326⟩⟩,⟨⟨(R Z723 u70 70),Z4692,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1736 u42 42),(R Z5783 u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2668,Z6825,Z2668,Z2668⟩,Z3591⟩⟩,⟨⟨⟨Z150,Z3864,Z150,Z150⟩,⟨Z1075,(R Z5016 u100 100),Z1075,Z1075⟩,⟨(R u40 (R Z2056 u38 38) 40),(R Z6056 u70 70),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R u63 Z3024 63),(R Z7080 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z429,Z4144,Z429,Z429⟩,⟨Z1327,(R (R Z5213 u38 38) u84 84),Z1327,Z1327⟩,⟨Z2330,Z6408,Z2330,Z2330⟩,⟨Z3222,(R Z7451 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z602,Z4420,Z602,Z602⟩,⟨(R Z1494 u95 95),Z5562,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2534 113),(R Z6695 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3408⟩,⟨⟨(R u79 Z748 79),Z4747,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),(R Z5807 u38 38),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2717 49),Z6853,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4860 u100 100),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1900,Z5855,Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R Z6926 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3984 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,Z5053,Z1171,Z1171⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6112,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3094 u44 44),Z7127,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z488,(R (R Z4218 u38 38) u84 84),Z488,Z488⟩,⟨Z1387,(R (R Z5269 u84 84) u100 100),Z1387,Z1387⟩,⟨(R u106 Z2381 106),Z6492,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3253 127),Z7642,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4576 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1533,Z5649,Z1533,Z1533⟩,⟨(R (R Z2593 u82 82) u118 118),Z6735,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3465⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3773,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z943 u17 17),Z4899,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5930,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R Z6968 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4040,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1265,(R Z5118 u38 38),Z1265,Z1265⟩,⟨(R Z2214 u44 44),(R Z6163 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,Z7332,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),Z4316,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1414,(R Z5307 u84 84),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6556,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7730 u118 118),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z703,Z4634,Z703,Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5764 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6781,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,(R Z4957 u38 38),Z990,Z990⟩,⟨(R u40 Z2037 40),Z6015,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z2994 106),(R Z7006 u70 70),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z364,Z4100,Z364,Z364⟩,⟨(R u18 Z1302 18),Z5166,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u108 Z2287 108),Z6292,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3177,(R Z7397 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z576,Z4358,Z576,Z576⟩,⟨Z1470,(R Z5546 u100 100),Z1470,Z1470⟩,⟨(R u49 Z2516 49),Z6608,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3355,(R Z7851 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z731 15),Z4704,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1758 106),(R Z5787 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2678,Z6829,Z2678,Z2678⟩,Z3596⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,⟨(R u22 Z1086 22),(R Z5020 u100 100),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2105 u42 42),(R Z6067 u70 70),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3049 127),Z7098,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4168,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1336 u82 82),(R (R Z5225 u84 84) u100 100),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2343,Z6428,Z2343,Z2343⟩,⟨(R Z3227 u118 118),(R Z7486 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u108 Z607 108),Z4452,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1499 u95 95),Z5579,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2539 113),(R Z6703 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3420⟩,⟨⟨(R u79 Z755 79),(R Z4770 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1821,(R Z5811 u38 38),Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z6871,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R Z4780 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1830 40),Z5823,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2806,(R Z6886 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z167,Z3879,Z167,Z167⟩,⟨Z1148,(R Z5027 u38 38),Z1148,Z1148⟩,⟨(R u106 Z2115 106),(R Z6085 u70 70),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3061 127),Z7109,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4188,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R Z5232 u84 84),Z1341,Z1341⟩,⟨Z2351,Z6455,Z2351,Z2351⟩,⟨(R u63 Z3235 63),Z7584,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,(R Z4480 u38 38),Z618,Z618⟩,⟨(R u22 Z1508 22),Z5594,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2544 49),(R Z6713 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 (R u18 Z876 18) 22),(R Z4867 u100 100),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1918,Z5865,Z1918,Z1918⟩,⟨(R Z2881 u24 24),(R Z6934 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4010 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R Z5068 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2179 106),Z6125,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u108 Z3100 108),Z7144,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z497,(R Z4232 u84 84),Z497,Z497⟩,⟨(R Z1393 u95 95),(R (R Z5276 u84 84) u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2388,Z6520,Z2388,Z2388⟩,⟨(R u127 Z3260 127),Z7682,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R Z4590 u38 38),Z671,Z671⟩,⟨(R Z1551 u86 86),(R Z5676 u38 38),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2598 49),Z6747,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),Z4917,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1990,Z5960,Z1990,Z1990⟩,⟨(R u113 Z2958 113),(R Z6978 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4056 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1285,(R Z5153 u100 100),Z1285,Z1285⟩,⟨Z2235,Z6244,Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R Z7341 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4330 u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1423,(R Z5312 u84 84),Z1423,Z1423⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6568,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7739 u118 118),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z713,Z4648,Z713,Z713⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5775 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2656,(R Z6791 u118 118),Z2656,Z2656⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1031 22),(R Z4981 u100 100),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u40 Z2048 40),Z6027,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u106 Z3005 106),(R (R Z7036 u70 70) u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4120,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u18 Z1308 18),Z5185,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2303,Z6328,Z2303,Z2303⟩,⟨Z3200,Z7431,Z3200,Z3200⟩⟩,⟨⟨(R Z589 u44 44),Z4368,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1481,(R Z5551 u38 38),Z1481,Z1481⟩,⟨(R u113 Z2527 113),Z6659,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3380⟩,⟨⟨(R u15 Z739 15),Z4720,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1787,(R Z5793 u38 38),Z1787,Z1787⟩,⟨(R (R Z2697 u84 84) u100 100),Z6838,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3704,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z786 79),(R Z4817 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z5831,Z1871,Z1871⟩,⟨(R u63 Z2821 63),(R Z6898 u70 70),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z189 u100 100),Z3883,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 Z1156 88),Z5035,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6092 u70 70),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3071,Z7117,Z3071,Z3071⟩⟩,⟨⟨Z471,(R Z4200 u84 84),Z471,Z471⟩,⟨Z1369,(R Z5243 u84 84),Z1369,Z1369⟩,⟨(R (R Z2369 u38 38) u42 42),Z6471,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3242 63),Z7604,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4512,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u22 Z1518 22),(R Z5615 u100 100),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6720 u70 70),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4874 u38 38),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1923,Z5871,Z1923,Z1923⟩,⟨Z2912,(R Z6942 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u22 Z250 22),Z4018,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1236,(R Z5072 u84 84),Z1236,Z1236⟩,⟨(R u106 Z2187 106),Z6135,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u108 Z3109 108),Z7171,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4242 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1398,(R (R Z5283 u38 38) u84 84),Z1398,Z1398⟩,⟨(R u106 Z2392 106),Z6535,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3267 63),Z7688,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z688,(R Z4606 u38 38),Z688,Z688⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z5756 u38 38) u100 100),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2619,Z6769,Z2619,Z2619⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z974 18),(R Z4924 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2024 u104 104),Z5984,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2978,(R Z6988 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z341 79),Z4072,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u18 Z1290 18),(R Z5157 u38 38),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6260,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3154 127),Z7352,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4338,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1430,(R Z5469 u100 100),Z1430,Z1430⟩,⟨(R Z2477 u44 44),Z6587,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3320,(R Z7768 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z720,Z4684,Z720,Z720⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5780 u100 100),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2665,Z6820,Z2665,Z2665⟩,Z3585⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R Z1071 u86 86),(R (R Z5012 u38 38) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R Z6040 u70 70),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u106 Z3011 106),Z7071,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4132,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1320,Z5192,Z1320,Z1320⟩,⟨Z2326,Z6347,Z2326,Z2326⟩,⟨Z3213,Z7441,Z3213,Z3213⟩⟩,⟨⟨(R u108 Z595 108),Z4400,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1491,(R Z5556 u38 38),Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z6671,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3395⟩,⟨⟨(R u79 Z744 79),Z4737,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,(R Z5803 u38 38),Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z6848,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4824,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1894 u38 38),Z5835,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6920 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3976,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 Z1162 88),Z5050,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2169 106),(R Z6100 u70 70),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3086,Z7124,Z3086,Z3086⟩⟩,⟨⟨(R Z483 u42 42),(R Z4208 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1376,(R (R Z5249 u38 38) u84 84),Z1376,Z1376⟩,⟨Z2378,(R Z6487 u118 118),Z2378,Z2378⟩,⟨(R u127 Z3249 127),(R Z7632 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4568 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1529 96),Z5629,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2569 113),(R Z6728 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z4882,Z926,Z926⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5890,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2930 49),(R Z6959 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z269 u38 38),Z4034,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1259 u17 17),Z5111,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2210 u44 44),Z6155,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3114 108),Z7304,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4250 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1408,(R Z5303 u84 84),Z1408,Z1408⟩,⟨Z2401,Z6547,Z2401,Z2401⟩,⟨(R u127 Z3291 127),Z7708,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z692,(R Z4616 u38 38),Z692,Z692⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5760 u38 38) u100 100),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2624 113),Z6776,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 Z984 18),(R Z4933 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2029,Z6000,Z2029,Z2029⟩,⟨(R Z2990 u42 42),(R Z6992 u70 70),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z353,(R Z4088 u38 38),Z353,Z353⟩,⟨(R u18 Z1297 18),(R Z5162 u38 38),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6284,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3165 127),Z7374,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z565,Z4352,Z565,Z565⟩,⟨(R Z1444 u84 84),(R Z5512 u38 38),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2511 49),(R Z6596 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,(R Z7794 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),Z4694,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5784 u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2669,Z6826,Z2669,Z2669⟩,Z3593⟩⟩,⟨⟨⟨Z155,Z3866,Z155,Z155⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5017 u100 100),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2083,(R Z6060 u70 70),Z2083,Z2083⟩,⟨(R u63 Z3025 63),Z7081,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4152 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,(R Z5219 u84 84),Z1330,Z1330⟩,⟨Z2338,Z6412,Z2338,Z2338⟩,⟨(R Z3224 u118 118),(R Z7459 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4432 u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1495 u95 95),Z5563,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2535 113),(R Z6696 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3412⟩,⟨⟨(R u79 Z750 79),Z4748,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),(R Z5808 u38 38),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6854 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4863 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1901,Z5856,Z1901,Z1901⟩,⟨(R u127 Z2852 127),(R Z6929 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3990,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1174,(R (R Z5063 u84 84) u100 100),Z1174,Z1174⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6119,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3095 u44 44),Z7129,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4222 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1388 u95 95),(R (R Z5272 u84 84) u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2383,Z6496,Z2383,Z2383⟩,⟨(R u127 Z3254 127),Z7643,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4578 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 Z1538 96),(R (R Z5663 u38 38) u100 100),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2594,Z6737,Z2594,Z2594⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z960,Z4900,Z960,Z960⟩,⟨Z1977,(R Z5946 u118 118),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z6970 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4044,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1273,(R Z5129 u38 38),Z1273,Z1273⟩,⟨(R u108 Z2217 108),(R Z6164 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3125 63),Z7333,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4318,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1415 u32 32),(R Z5308 u84 84),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6559,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7732 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z704,Z4636,Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5765 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6782,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z995 u24 24),Z4966,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z2038 40),Z6016,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 Z2997 106),(R (R Z7007 u70 70) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u40 Z366 40),Z4104,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u18 Z1303 18),Z5168,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6300,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3188,Z7411,Z3188,Z3188⟩⟩,⟨⟨Z579,Z4360,Z579,Z579⟩,⟨Z1471,(R Z5547 u100 100),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6619,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z7852 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),Z4708,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1761 u100 100),(R Z5788 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2684,Z6830,Z2684,Z2684⟩,Z3613⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z5021 u38 38),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R Z2107 u42 42),(R Z6068 u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3050 127),Z7103,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4172,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1337,(R (R Z5226 u38 38) u84 84),Z1337,Z1337⟩,⟨Z2344,(R Z6443 u118 118),Z2344,Z2344⟩,⟨(R Z3228 u118 118),(R Z7488 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u108 Z609 108),Z4456,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1500,Z5581,Z1500,Z1500⟩,⟨(R u113 Z2540 113),(R Z6704 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3432⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4771 u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1822,(R Z5812 u38 38),Z1822,Z1822⟩,⟨(R u113 Z2745 113),Z6878,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3699,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R Z4781 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z1831 40),Z5824,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2814 63),(R Z6889 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z172,Z3880,Z172,Z172⟩,⟨(R Z1151 u24 24),(R Z5028 u38 38),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2116 106),(R Z6087 u70 70),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3062 127),Z7114,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,(R Z4194 u84 84),Z459,Z459⟩,⟨Z1343,(R Z5233 u84 84),Z1343,Z1343⟩,⟨Z2352,Z6456,Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R Z7586 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4484,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1509 22),(R (R Z5608 u38 38) u100 100),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6715 u70 70),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3747,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 (R u18 Z877 18) 22),(R Z4868 u38 38),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1919,Z5868,Z1919,Z1919⟩,⟨(R u88 Z2892 88),(R Z6935 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4012 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5069 u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u106 Z2180 106),Z6127,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u108 Z3105 108),Z7159,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4236 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1394,(R (R Z5277 u38 38) u84 84),Z1394,Z1394⟩,⟨Z2389,(R Z6527 u118 118),Z2389,Z2389⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7685 u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z678,(R Z4592 u38 38),Z678,Z678⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5694,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2606 49),Z6764,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3799,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z969,Z4919,Z969,Z969⟩,⟨Z2015,Z5968,Z2015,Z2015⟩,⟨Z2965,(R Z6979 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4062,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1286,(R Z5154 u100 100),Z1286,Z1286⟩,⟨Z2241,Z6248,Z2241,Z2241⟩,⟨(R u127 Z3151 127),Z7342,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4332 u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1424,Z5429,Z1424,Z1424⟩,⟨Z2454,Z6572,Z2454,Z2454⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7763,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z716,Z4676,Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5776 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2657,Z6817,Z2657,Z2657⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1032 22),(R Z4982 u38 38),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u40 Z2049 40),Z6028,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u106 Z3007 106),Z7065,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z406,(R Z4122 u84 84),Z406,Z406⟩,⟨Z1311,Z5187,Z1311,Z1311⟩,⟨Z2304,Z6339,Z2304,Z2304⟩,⟨Z3201,(R Z7432 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R Z590 u44 44),Z4372,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1482,(R Z5553 u38 38),Z1482,Z1482⟩,⟨(R u113 Z2528 113),Z6663,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3392⟩,⟨⟨(R u15 Z741 15),Z4724,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1788,(R Z5794 u38 38),Z1788,Z1788⟩,⟨(R (R Z2698 u84 84) u100 100),Z6839,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4818,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1885,Z5832,Z1885,Z1885⟩,⟨(R u63 Z2826 63),(R (R Z6899 u70 70) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3885,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1158 88),Z5046,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z6095 u70 70) u118 118),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3073,Z7119,Z3073,Z3073⟩⟩,⟨⟨Z480,(R Z4202 u84 84),Z480,Z480⟩,⟨Z1370,(R Z5244 u84 84),Z1370,Z1370⟩,⟨(R (R Z2370 u38 38) u42 42),Z6472,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3244 63),Z7629,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4554 u38 38) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1519,(R Z5616 u100 100),Z1519,Z1519⟩,⟨(R u49 Z2549 49),(R Z6721 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z4879,Z917,Z917⟩,⟨Z1955,Z5872,Z1955,Z1955⟩,⟨(R u49 Z2920 49),(R Z6943 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u22 Z255 22),Z4020,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1247,(R Z5093 u38 38),Z1247,Z1247⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨(R u108 Z3111 108),(R Z7172 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z502,(R Z4244 u84 84),Z502,Z502⟩,⟨Z1402,(R (R Z5284 u38 38) u84 84),Z1402,Z1402⟩,⟨(R u106 Z2393 106),Z6536,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3269 63),Z7693,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,(R Z4608 u38 38),Z689,Z689⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z5757 u38 38) u100 100),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2621 113),Z6770,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3814,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,(R (R Z4927 u84 84) u100 100),Z978,Z978⟩,⟨(R Z2025 u104 104),Z5991,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2986 u42 42),(R Z6989 u70 70),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z4076,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1291,(R Z5159 u38 38),Z1291,Z1291⟩,⟨(R u108 Z2274 108),Z6264,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3162 127),Z7354,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4340,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1432 96),(R Z5470 u100 100),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u108 Z2493 108),Z6588,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3324,Z7773,Z3324,Z3324⟩⟩,⟨⟨(R Z721 u70 70),Z4688,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5781 u100 100),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2666,Z6821,Z2666,Z2666⟩,Z3586⟩⟩,⟨⟨⟨Z147,Z3862,Z147,Z147⟩,⟨(R Z1072 u86 86),(R Z5013 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 (R Z2053 u38 38) 40),(R Z6044 u70 70),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨Z3013,Z7072,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z415 1),Z4136,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1321,(R Z5208 u84 84),Z1321,Z1321⟩,⟨Z2327,Z6348,Z2327,Z2327⟩,⟨Z3216,(R Z7442 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u108 Z600 108),Z4404,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1492,(R Z5557 u38 38),Z1492,Z1492⟩,⟨(R u113 Z2532 113),Z6672,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3397⟩,⟨⟨(R u79 Z746 79),(R Z4741 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),(R Z5804 u38 38),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2707 49),Z6850,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4839 u100 100),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1896 u38 38),Z5836,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2841 127),(R Z6921 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z194,Z3980,Z194,Z194⟩,⟨Z1167,Z5051,Z1167,Z1167⟩,⟨(R u106 Z2171 106),Z6107,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3092 u44 44),Z7125,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4214 u84 84) u100 100),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1381,(R Z5255 u84 84),Z1381,Z1381⟩,⟨(R u106 Z2379 106),(R Z6488 u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3250 127),Z7640,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4572 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1530 96),Z5643,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2570 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3764,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z940 u17 17),Z4894,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5918,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2932 49),(R Z6961 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,Z4036,Z300,Z300⟩,⟨(R Z1260 u17 17),Z5113,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2211 u44 44),Z6156,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3117 108),(R Z7305 u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z506,(R Z4252 u84 84),Z506,Z506⟩,⟨Z1409,(R Z5304 u84 84),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6548,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),Z7719,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z694,(R Z4620 u38 38),Z694,Z694⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5762 u100 100),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2632 113),(R Z6777 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3828,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u18 Z985 18),(R Z4934 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u40 Z2035 40),Z6007,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2991 u42 42),(R Z6998 u70 70),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z354,Z4092,Z354,Z354⟩,⟨Z1298,(R Z5163 u38 38),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6288 u118 118),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3166 127),(R Z7386 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z567,Z4354,Z567,Z567⟩,⟨Z1447,(R (R Z5542 u38 38) u100 100),Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z6599,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,(R Z7796 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),Z4696,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1755 106),(R Z5785 u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2670,(R Z6827 u118 118),Z2670,Z2670⟩,Z3594⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z5018 u100 100),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2096,(R Z6063 u70 70),Z2096,Z2096⟩,⟨(R u63 Z3037 63),Z7095,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4156 u38 38),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1333,(R Z5222 u84 84),Z1333,Z1333⟩,⟨Z2341,Z6416,Z2341,Z2341⟩,⟨(R Z3225 u118 118),(R Z7477 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z605,(R Z4436 u38 38),Z605,Z605⟩,⟨(R Z1496 u95 95),Z5564,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2537 113),Z6699,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3417⟩,⟨⟨(R u79 Z751 79),(R Z4758 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R Z5809 u38 38),Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z6860,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4864 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1905,Z5857,Z1905,Z1905⟩,⟨Z2855,(R (R Z6930 u70 70) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z207 1),Z3992,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1181 u95 95),(R (R Z5064 u38 38) u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6120,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3096 u44 44),Z7131,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z491,(R Z4224 u84 84),Z491,Z491⟩,⟨(R Z1389 u95 95),(R (R Z5273 u84 84) u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 Z2385 106),Z6500,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3255 127),Z7649,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4580 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u96 Z1539 96),(R Z5668 u100 100),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 Z2595 49),Z6744,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3791,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z964 u84 84),Z4901,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1978 40),(R Z5955 u70 70),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2947 113),(R Z6971 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4048,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1277,(R (R Z5148 u38 38) u100 100),Z1277,Z1277⟩,⟨(R u108 Z2223 108),Z6167,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3127 63),Z7334,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4320,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1417 u32 32),(R Z5309 u84 84),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6563 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),Z7733,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z707,Z4638,Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5766 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6783,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R Z4969 u100 100),Z1023,Z1023⟩,⟨(R u40 Z2039 40),Z6019,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u106 Z3001 106),(R (R Z7025 u70 70) u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z374 u24 24),Z4108,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1304,Z5169,Z1304,Z1304⟩,⟨Z2295,Z6304,Z2295,Z2295⟩,⟨Z3194,Z7422,Z3194,Z3194⟩⟩,⟨⟨Z586,Z4362,Z586,Z586⟩,⟨Z1478,(R Z5548 u100 100),Z1478,Z1478⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6623 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3359⟩,⟨⟨(R u15 Z734 15),Z4710,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,(R Z5790 u38 38),Z1765,Z1765⟩,⟨(R Z2694 u100 100),Z6835,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3620⟩⟩,⟨⟨⟨Z163,Z3876,Z163,Z163⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5024 u38 38),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R Z2108 u42 42),(R Z6072 u70 70),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3051 127),Z7104,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4176,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1338 u82 82),(R Z5227 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2345,(R Z6444 u118 118),Z2345,Z2345⟩,⟨(R Z3229 u118 118),Z7567,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u108 Z610 108),Z4460,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u22 Z1505 22),Z5582,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2541,Z6707,Z2541,Z2541⟩,Z3433⟩,⟨⟨(R u15 Z759 15),(R (R Z4774 u84 84) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1824 40),(R Z5813 u38 38),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u22 Z2757 22),(R Z6879 u118 118),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27140 ok27140)
