import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s30389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087473688) (lf 9002956978249003581520) (lf 57349)) (node (lf 1342130966965370923) (lf 1134992876326354972) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16443400389) (lf 828743701672427540) (lf 16443400389) (lf 16443400389)) (node (lf 1121531563521933496) (lf 6789203536828359393292) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5033517067) (lf 102265521045562) (lf 5033517067) (lf 5033517067)) (node (lf 12416639129) (lf 917568) (lf 12416639129) (lf 12416639129)) (node (lf 1827023) (lf 891813887665029176) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 7453331363877431509012) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237015) (lf 13825064976) (lf 1237015) (lf 1237015)) (node (lf 127008023060679) (lf 123152819290176) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 1062972121162809418) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506479) (lf 7674692309255023198258) (lf 3506479) (lf 3506479))) (node (node (lf 720662262378037388) (lf 7600878297068635340824) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 663621) (lf 107758515421192) (lf 663621) (lf 663621)) (node (lf 16577896691) (lf 97862440861704) (lf 16577896691) (lf 16577896691)) (node (lf 3375457) (lf 8707746011679214305340) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335431) (lf 10940022812) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 9150593952646429409308) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 1044916484390510612) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084845) (lf 846753701665669132) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537246853) (lf 1135017070347386952) (lf 10537246853) (lf 10537246853)) (node (lf 9224227823600260169882) (lf 136353804124246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1044940129527726140) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 9002920916466635718676) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301641) (lf 963880277192015888) (lf 31337759301641) (lf 31337759301641)) (node (lf 48933703852103) (lf 9150566955237920948296) (lf 48933703852103) (lf 48933703852103)) (node (lf 8255283307) (lf 1044950569250971730) (lf 8255283307) (lf 8255283307)) (node (lf 3375425) (lf 945853784188928050) (lf 3375425) (lf 3375425))) (node (node (lf 1826977) (lf 8043681219631762702360) (lf 1826977) (lf 1826977)) (node (lf 131405666967751) (lf 134153237331976) (lf 131405666967751) (lf 131405666967751)) (node (lf 1675407239156768868) (lf 103359999082504) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3244397) (lf 9002947960054632546364) (lf 3244397) (lf 3244397)))) (node (node (node (lf 565253) (lf 12483584058) (lf 565253) (lf 565253)) (node (lf 1089971177395601554) (lf 1116992771199516718) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12691900407449987498056) (lf 882798991828877354) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153060609606910140) (lf 909804096448970764) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1204243) (lf 1117012567442522202) (lf 1204243) (lf 1204243)) (node (lf 516155) (lf 100063074844726) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1062957271447494724) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 828753596807315494) (lf 3277077) (lf 3277077))) (node (node (lf 101165808427156) (lf 1117015860944044048) (lf 101165808427156) (lf 101165808427156)) (node (lf 99135754527527676485877828) (lf 9150593980134220103758) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68727060930667) (lf 1099005860212703327) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293511) (lf 7453367412465659838520) (lf 3293511) (lf 3293511))) (node (node (lf 4362346521) (lf 9150593950447406153752) (lf 4362346521) (lf 4362346521)) (node (lf 44535523123217) (lf 891817738975625228) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130791) (lf 1062960569982205960) (lf 16712130791) (lf 16712130791)) (node (lf 3449251) (lf 7748569367438147846212) (lf 3449251) (lf 3449251)))) (node (node (node (lf 891803995751956615) (lf 837769597188259894) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 135802102669491) (lf 123157516910646) (lf 135802102669491) (lf 135802102669491)) (node (lf 1024091) (lf 891817741525762098) (lf 1024091) (lf 1024091)) (node (lf 2105583) (lf 9002758786880050085908) (lf 2105583) (lf 2105583))) (node (node (lf 7748434236364146507923) (lf 83570400100368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 963880277192015936) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1098987168514957382) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 9002812842170206535722) (lf 3309861) (lf 3309861))) (node (node (lf 1286173) (lf 963853888912736280) (lf 1286173) (lf 1286173)) (node (lf 129207314768011) (lf 9298276029010826690656) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129722695761) (lf 801722100888010760) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342675) (lf 936849883469054008) (lf 3342675) (lf 3342675))) (node (node (lf 19596607492) (lf 119857237147676) (lf 19596607492) (lf 19596607492)) (node (lf 14027440328) (lf 1044940126306500620) (lf 14027440328) (lf 14027440328)) (node (lf 113643749955258445950943320) (lf 6936642381429482881036) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 123156241842243) (lf 9002947965552190685254) (lf 123156241842243) (lf 123156241842243))))) (node (node (node (node (lf 155655) (lf 107212584779800) (lf 8707908152260916215888) (lf 155655)) (node (lf 15772115115) (lf 8265042150715703230492) (lf 15772115115) (lf 15772115115)) (node (lf 16376283332) (lf 891817739512496148) (lf 16376283332) (lf 16376283332)) (node (lf 8389615675) (lf 9002812825677532119052) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624254603) (lf 119859854393408) (lf 13624254603) (lf 13624254603)) (node (lf 136351858475160) (lf 117661166649416) (lf 136351858475160) (lf 136351858475160)) (node (lf 141302345375905) (lf 105015709204536) (lf 141302345375905) (lf 141302345375905)) (node (lf 8657838145) (lf 8707709960891962720276) (lf 8657838145) (lf 8657838145))) (node (node (lf 3691175943) (lf 917520) (lf 3691175943) (lf 3691175943)) (node (lf 118211393151111) (lf 138546787516480) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282160193960349040712) (lf 945870277333106768) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227955) (lf 9002857882564526833714) (lf 3227955) (lf 3227955))) (node (node (lf 846764701413179532) (lf 9150404799263056248856) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 663565) (lf 111057050353672) (lf 663565) (lf 663565)) (node (lf 16577880275) (lf 891813885987192840) (lf 16577880275) (lf 16577880275)) (node (lf 3514795) (lf 891816086218522684) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 107212853215260) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 12214255662) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 1098983322371915796) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389500989) (lf 7305793435686459179020) (lf 8389500989) (lf 8389500989))) (node (node (lf 5301739535) (lf 1008919579315667022) (lf 5301739535) (lf 5301739535)) (node (lf 68723570860061) (lf 136354072559706) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 891820484734795844) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 1044916484390453268) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233353) (lf 1135017065582231568) (lf 48930482233353) (lf 48930482233353)) (node (lf 48933166964745) (lf 9298167929425630068808) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181262891) (lf 1098993765584724050) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 9003056040948131495986) (lf 3506497) (lf 3506497))) (node (node (lf 1826971) (lf 9298059816646293913624) (lf 1826971) (lf 1826971)) (node (lf 131405532717199) (lf 1004384090159480844) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980582645) (lf 936856480001851400) (lf 16980582645) (lf 16980582645)) (node (lf 3457393) (lf 8707908141265799938108) (lf 3457393) (lf 3457393)))) (node (node (node (lf 107762072780933) (lf 13423108168) (lf 107762072780933) (lf 107762072780933)) (node (lf 31339772796967) (lf 138546787123246) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 945860936517435434) (lf 1794139) (lf 1794139)) (node (lf 1056887) (lf 8560226075896518934540) (lf 1056887) (lf 1056887))) (node (node (lf 3422740499) (lf 1135030264486920288) (lf 3422740499) (lf 3422740499)) (node (lf 1564855) (lf 9150512902146787754038) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 909835989198389318) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 846767995316830246) (lf 3490073) (lf 3490073))) (node (node (lf 3959644179) (lf 6862891440528599253016) (lf 3959644179) (lf 3959644179)) (node (lf 128107132035269) (lf 9150566962934502342742) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484331) (lf 666609712007053320) (lf 16980484331) (lf 16980484331)) (node (lf 3244363) (lf 8560172056890246201400) (lf 3244363) (lf 3244363))) (node (node (lf 6510092321) (lf 9298275989428408090648) (lf 6510092321) (lf 6510092321)) (node (lf 6510223433) (lf 909804096918732812) (lf 6510223433) (lf 6510223433)) (node (lf 16577880247) (lf 1044949469739221000) (lf 16577880247) (lf 16577880247)) (node (lf 3219847) (lf 9002947964452679057476) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9739988966106397196292) (lf 927841589735833654) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7010591510958326464662) (lf 12482773050) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794653) (lf 945860937054306354) (lf 794653) (lf 794653)) (node (lf 2056431) (lf 9002812830075578630164) (lf 2056431) (lf 2056431))) (node (node (lf 1243008891927830546) (lf 85766202163216) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 13490495621) (lf 1135017065582231616) (lf 13490495621) (lf 13490495621)) (node (lf 6912794663) (lf 945866985240674378) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 8560136020396645777450) (lf 3227943) (lf 3227943))) (node (node (lf 33537319477269) (lf 100065759117336) (lf 33537319477269) (lf 33537319477269)) (node (lf 1053962173196812426) (lf 122604941836296) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323209296) (lf 891794094777597960) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3490135) (lf 8707809059874974351416) (lf 3490135) (lf 3490135))) (node (node (lf 1324114369164140550) (lf 138548935098396) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1728595) (lf 1062926485121916940) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 7748299120674179547148) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 548880) (lf 9003056051943247773766) (lf 548880) (lf 548880))))) (node (node (node (node (lf 9518817189505810874372) (lf 981891931351760920) (lf 8707908153360427843666) (lf 9518817189505810874372)) (node (lf 1400973) (lf 9150512887853136592924) (lf 1400973) (lf 1400973)) (node (lf 134154513055892) (lf 1004413777510744084) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980599003) (lf 7453313345080875483148) (lf 16980599003) (lf 16980599003))) (node (node (lf 1155085) (lf 13087146048) (lf 1155085) (lf 1155085)) (node (lf 33539064422427) (lf 136352864600136) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214564843680) (lf 1098983324787834936) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304157634784) (lf 882786896731209748) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 12282175639) (lf 1116992771199516688) (lf 12282175639) (lf 12282175639)) (node (lf 8486430125394151096454) (lf 8265069196502723313736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 1062963874087403600) (lf 16712016103) (lf 16712016103)) (node (lf 3424567) (lf 7674737345251296985138) (lf 3424567) (lf 3424567))) (node (node (lf 778267) (lf 927825091357048856) (lf 778267) (lf 778267)) (node (lf 7315431437) (lf 115461539381256) (lf 7315431437) (lf 7315431437)) (node (lf 16309182643) (lf 1044936275599491080) (lf 16309182643) (lf 16309182643)) (node (lf 3228003) (lf 909830484728037436) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1409359877) (lf 1008895937198424092) (lf 1409359877) (lf 1409359877)) (node (lf 1378164162030911539) (lf 13825065006) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 53332287348761) (lf 846767995786592294) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067180221) (lf 8560172032700990390284) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 113259295359110) (lf 1008923975214694486) (lf 113259295359110) (lf 113259295359110)) (node (lf 1423205656265465884) (lf 138553498501216) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1990891) (lf 936856480001851455) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 9003056024455457079316) (lf 3244301) (lf 3244301))) (node (node (lf 84628054252200188107210760) (lf 1117005965339246608) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 44535120437257) (lf 8265105228598277226574) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 129749620613208) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 7453331383668640809016) (lf 3195205) (lf 3195205))) (node (node (lf 1564815) (lf 9150512885654113337368) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125265038) (lf 801717705861644300) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 1098986069003108360) (lf 2023543) (lf 2023543)) (node (lf 3178869) (lf 8560181070686570725444) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2617368583) (lf 15033983072) (lf 2617368583) (lf 2617368583)) (node (lf 30239992635415) (lf 1135020364117164078) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967331868874) (lf 1098983323848310826) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1007727) (lf 8560235083095773691916) (lf 1007727) (lf 1007727))) (node (node (lf 10403094675) (lf 83565970915344) (lf 10403094675) (lf 10403094675)) (node (lf 11806492703664705568800) (lf 927843783054721082) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 827461) (lf 945864779774967878) (lf 827461) (lf 827461)) (node (lf 3440927) (lf 7674737338654227218470) (lf 3440927) (lf 3440927))) (node (node (lf 12550643867) (lf 8264843990133075312664) (lf 12550643867) (lf 12550643867)) (node (lf 127557309112518) (lf 9298167937122211463254) (lf 127557309112518) (lf 127557309112518)) (node (lf 7584211023) (lf 882782497342062600) (lf 7584211023) (lf 7584211023)) (node (lf 3457359) (lf 891813887195267128) (lf 3457359) (lf 3457359))) (node (node (lf 123156108116120) (lf 927827290380156956) (lf 123156108116120) (lf 123156108116120)) (node (lf 6510223377) (lf 1004417075508805644) (lf 6510223377) (lf 6510223377)) (node (lf 9150697582724241866934) (lf 127550328864776) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3473789) (lf 9003056050843736145988) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9740205143287027277830) (lf 107214598438966) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 9076653868811560468630) (lf 12483166266) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1062972119552196658) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 7453313349478921994260) (lf 2023615) (lf 2023615))) (node (node (lf 86321931657363) (lf 1134992876326060048) (lf 86321931657363) (lf 86321931657363)) (node (lf 98531217821735768226848834) (lf 1117005965339246656) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257831) (lf 111057050468426) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 9002920928561263624234) (lf 3195179) (lf 3195179))) (node (node (lf 4093878285) (lf 113259898847256) (lf 4093878285) (lf 4093878285)) (node (lf 7315529803) (lf 105014769303560) (lf 7315529803) (lf 7315529803)) (node (lf 8255348851) (lf 1098959680723648520) (lf 8255348851) (lf 8255348851)) (node (lf 3277145) (lf 8707908139066776682552) (lf 3277145) (lf 3277145))) (node (node (lf 1515687) (lf 837755300114546716) (lf 1515687) (lf 1515687)) (node (lf 12470512453668770955282) (lf 1099000914021089292) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905775456441) (lf 9002677717688710758412) (lf 136905775456441) (lf 136905775456441)) (node (lf 13086752784) (lf 8560235117180634153034) (lf 13086752784) (lf 13086752784))))) (node (node (node (node (lf 1335429) (lf 107212585173016) (lf 9003074085033454960744) (lf 1335429)) (node (lf 1941645) (lf 8265123215508996046876) (lf 1941645) (lf 1941645)) (node (lf 103366625961301253300994070) (lf 945837291984273428) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846250203) (lf 8707691942095406694412) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140957189) (lf 138551552344128) (lf 1140957189) (lf 1140957189)) (node (lf 7010609527555859234970) (lf 136353267253326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 936853738470637628) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 8707754996888236507156) (lf 3219847) (lf 3219847))) (node (node (lf 12282159239) (lf 123151745286160) (lf 12282159239) (lf 12282159239)) (node (lf 44535120453701) (lf 9150548940839411433544) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241481) (lf 1098992666073096272) (lf 15638241481) (lf 15638241481)) (node (lf 3309881) (lf 7748569357542543196210) (lf 3309881) (lf 3309881))) (node (node (lf 1319067) (lf 83570400428056) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929432590) (lf 127556167467016) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936103172250681444) (lf 891816085010481160) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3211625) (lf 7748569363040101335100) (lf 3211625) (lf 3211625)))) (node (node (node (lf 106501) (lf 13086752814) (lf 106501) (lf 106501)) (node (lf 133602945163411) (lf 917550) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769417) (lf 1044940128051331110) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104664527037) (lf 891789697939456012) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10035172900632860393480) (lf 1117010368419266646) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16980091037) (lf 900819985864589366) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 107758515585092) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 9002812839971183280166) (lf 3490065) (lf 3490065))) (node (node (lf 87971199107220) (lf 1135024762163740688) (lf 87971199107220) (lf 87971199107220)) (node (lf 57730333810761) (lf 981897975981359182) (lf 57730333810761) (lf 57730333810761)) (node (lf 16846250155) (lf 1062977068226936936) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 8560136028093227171896) (lf 3162439) (lf 3162439))) (node (node (lf 2214830097) (lf 9150548914451132366872) (lf 2214830097) (lf 2214830097)) (node (lf 6510223439) (lf 846753702135431180) (lf 6510223439) (lf 6510223439)) (node (lf 7986896951) (lf 1062958370958917640) (lf 7986896951) (lf 7986896951)) (node (lf 3342709) (lf 909834882774548548) (lf 3342709) (lf 3342709)))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 102266795671606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 860290894866645042) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 1098955282677694476) (lf 909407) (lf 909407))) (node (node (lf 14161207443) (lf 900803493189845008) (lf 14161207443) (lf 14161207443)) (node (lf 680003) (lf 1135009369000771642) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1044943972181205062) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 8560226090190170095654) (lf 3178789) (lf 3178789))) (node (node (lf 12550627467) (lf 10200924184) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385788735498) (lf 1008926170815397978) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 945832893064773640) (lf 16040911055) (lf 16040911055)) (node (lf 3195219) (lf 909828285704781880) (lf 3195219) (lf 3195219))) (node (node (lf 2392068) (lf 10469507100) (lf 2392068) (lf 2392068)) (node (lf 62127843385361) (lf 105012756414476) (lf 62127843385361) (lf 62127843385361)) (node (lf 66528306077753) (lf 1099005860212703240) (lf 66528306077753) (lf 66528306077753)) (node (lf 3473791) (lf 8707773038774536716358) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2885787659) (lf 900822190994817082) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136281) (lf 13825065024) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 860290895269298232) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 8707691946493453205524) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537345173) (lf 12214255632) (lf 10537345173) (lf 10537345173)) (node (lf 98531217821735768159698950) (lf 1117010363385823296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 1044946171204460618) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 8560118010396182773810) (lf 3326251) (lf 3326251))) (node (node (lf 88521223348365) (lf 10201464856) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730061) (lf 105015708942344) (lf 5033730061) (lf 5033730061)) (node (lf 7986896947) (lf 846770192460890120) (lf 7986896947) (lf 7986896947)) (node (lf 3277149) (lf 7453367414664683094076) (lf 3277149) (lf 3277149))) (node (node (lf 15570763942) (lf 981870486714056732) (lf 15570763942) (lf 15570763942)) (node (lf 16309248211) (lf 1004396185324437524) (lf 16309248211) (lf 16309248211)) (node (lf 141303956185273) (lf 7305658327697637818380) (lf 141303956185273) (lf 141303956185273)) (node (lf 13087146000) (lf 8707908148962381332554) (lf 13087146000) (lf 13087146000)))))) (node (node (node (node (node (lf 90117) (lf 819744752580083736) (lf 1044949469739286608) (lf 90117)) (node (lf 1342130966160039946) (lf 7600959364060951412764) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14161584277) (lf 860290892853379092) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315186360) (lf 6936777489418304241676) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9597722763) (lf 1116994973108994106) (lf 9597722763) (lf 9597722763)) (node (lf 16711622839) (lf 16643981376) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 936853738202202168) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 7674692292762348781588) (lf 8658034753) (lf 8658034753))) (node (node (lf 3691192343) (lf 14362001424) (lf 3691192343) (lf 3691192343)) (node (lf 118210990497927) (lf 1117015860944044096) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642341) (lf 1098989372571549770) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522863) (lf 846774592386596914) (lf 3522863) (lf 3522863))) (node (node (lf 846764701413228692) (lf 7896026202248525037592) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7315529797) (lf 108864469516296) (lf 7315529797) (lf 7315529797)) (node (lf 16846332147) (lf 1098976173398310920) (lf 16846332147) (lf 16846332147)) (node (lf 3440993) (lf 9002893916859104002108) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1204363) (lf 819744752848519196) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 1116978477548830748) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553951430) (lf 1062954525352886292) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566573) (lf 8560136003903971360780) (lf 8389566573) (lf 8389566573))) (node (node (lf 85771370446980) (lf 963883580894396494) (lf 85771370446980) (lf 85771370446980)) (node (lf 1548349) (lf 138552827412566) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 1062952873400983612) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 936830092259754004) (lf 3326211) (lf 3326211))) (node (node (lf 31337759285257) (lf 981894675969933328) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729796874311) (lf 9298140907827865796680) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742795) (lf 1062964968028889170) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 9002956961756329164850) (lf 3408193) (lf 3408193))) (node (node (lf 1269911) (lf 8265042148516679974936) (lf 1269911) (lf 1269911)) (node (lf 114912858267791) (lf 134148203995144) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104933028083) (lf 1044938474622779400) (lf 139104933028083) (lf 139104933028083)) (node (lf 3285391) (lf 1044938474623008828) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 12482797626) (lf 10000375941) (lf 10000375941)) (node (lf 1089973376418857106) (lf 102258876825646) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12691792317210438467608) (lf 1004410480452206634) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1139548161054703804) (lf 8560199054298754662412) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1812111379) (lf 123156241973344) (lf 1812111379) (lf 1812111379)) (node (lf 516151) (lf 8265042165009354391606) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 1062972120760156228) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 7231970444888118886438) (lf 3293461) (lf 3293461))) (node (node (lf 1269787) (lf 136347495825424) (lf 1269787) (lf 1269787)) (node (lf 114912455614661) (lf 1117005965339525198) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584194661) (lf 1099008064269221996) (lf 7584194661) (lf 7584194661)) (node (lf 3342663) (lf 7674728341350577111096) (lf 3342663) (lf 3342663))) (node (node (lf 6509830169) (lf 9298167903037351002136) (lf 6509830169) (lf 6509830169)) (node (lf 62128917192783) (lf 891789698409218060) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130775) (lf 1098989367538040840) (lf 16712130775) (lf 16712130775)) (node (lf 3506553) (lf 936856480538820676) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13745036271623) (lf 100066497396790) (lf 13745036271623) (lf 13745036271623)) (node (lf 135802102669479) (lf 12214730806) (lf 135802102669479) (lf 135802102669479)) (node (lf 745501) (lf 909832140035276850) (lf 745501) (lf 745501)) (node (lf 2105567) (lf 9002776801278559600660) (lf 2105567) (lf 2105567))) (node (node (lf 1220629) (lf 1116976278524854288) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 981894675969933376) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 936859785985917002) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 828755795830571050) (lf 3326245) (lf 3326245))) (node (node (lf 15944730714125) (lf 1008889885857529880) (lf 15944730714125) (lf 15944730714125)) (node (lf 1053962173398212802) (lf 107764958093380) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242088) (lf 828743699054886920) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359063) (lf 8560226100085774745656) (lf 3359063) (lf 3359063))) (node (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 15034097870) (lf 1044912086343999500) (lf 15034097870) (lf 15034097870)) (node (lf 113643749955258445950943288) (lf 7231790286609372577804) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 89620666875920) (lf 1044943972181147718) (lf 89620666875920) (lf 89620666875920))))) (node (node (node (node (lf 155659) (lf 900809545872900120) (lf 9003056057440805912656) (lf 155659)) (node (lf 129205167022219) (lf 9150485866255372320796) (lf 129205167022219) (lf 129205167022219)) (node (lf 14094467220) (lf 891794096455729172) (lf 14094467220) (lf 14094467220)) (node (lf 8255332411) (lf 6936804511016068513804) (lf 8255332411) (lf 8255332411))) (node (node (lf 13624369291) (lf 123156241842240) (lf 13624369291) (lf 13624369291)) (node (lf 1531963) (lf 119860189937736) (lf 1531963) (lf 1531963)) (node (lf 140752589668560) (lf 1044940129259290680) (lf 140752589668560) (lf 140752589668560)) (node (lf 17249050873) (lf 9002857866071852417044) (lf 17249050873) (lf 17249050873))) (node (node (lf 5838921751) (lf 16643981328) (lf 5838921751) (lf 5838921751)) (node (lf 127007486173319) (lf 1135043453861691456) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196222757368004680) (lf 114355585351760) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277107) (lf 7674728338052042227762) (lf 3277107) (lf 3277107))) (node (node (lf 270363) (lf 837753097870065688) (lf 270363) (lf 270363)) (node (lf 7315529741) (lf 122609103093768) (lf 7315529741) (lf 7315529741)) (node (lf 16577880243) (lf 936849882931986440) (lf 16577880243) (lf 16577880243)) (node (lf 3539297) (lf 8560181066288524214332) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7158066364012550996100) (lf 900809546141335580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32439284424723) (lf 12482723886) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 1098959680724262932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 7453367388276404027404) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5301985295) (lf 113260637323342) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311901) (lf 138553095848026) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 909834889686761540) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 1062930883168370708) (lf 3260681) (lf 3260681))) (node (node (lf 48932092846089) (lf 963883575726948368) (lf 48932092846089) (lf 48932092846089)) (node (lf 57729259986953) (lf 1117002666804641864) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 127556167467096) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 9003074055346641010738) (lf 3522881) (lf 3522881))) (node (node (lf 1237135) (lf 8043708241229526974488) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125297862) (lf 860280996711710732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712114405) (lf 107758045659144) (lf 16712114405) (lf 16712114405)) (node (lf 3482023) (lf 9003056046445689634876) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 13423370312) (lf 1105927) (lf 1105927)) (node (lf 65424767508531) (lf 981894675969933358) (lf 65424767508531) (lf 65424767508531)) (node (lf 6107586635) (lf 1004418177033715754) (lf 6107586635) (lf 6107586635)) (node (lf 1056879) (lf 8707800028486463782924) (lf 1056879) (lf 1056879))) (node (node (lf 5570256915) (lf 136352529055856) (lf 5570256915) (lf 5570256915)) (node (lf 11806492703664705601592) (lf 9150593966940080570422) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 893029) (lf 1004413780866187334) (lf 893029) (lf 893029)) (node (lf 3522841) (lf 7453367402570055188518) (lf 3522841) (lf 3522841))) (node (node (lf 6107389979) (lf 702645109048705048) (lf 6107389979) (lf 6107389979)) (node (lf 1044949476249747652) (lf 9298140915524447191126) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16980484325) (lf 747674506507681800) (lf 16980484325) (lf 16980484325)) (node (lf 3260747) (lf 8707746009480191049784) (lf 3260747) (lf 3260747))) (node (node (lf 10805813401) (lf 10469359644) (lf 10805813401) (lf 10805813401)) (node (lf 7583965257) (lf 1004413776973873164) (lf 7583965257) (lf 7583965257)) (node (lf 16577781975) (lf 1062963868517138440) (lf 16577781975) (lf 16577781975)) (node (lf 3391869) (lf 1044942872669519940) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79791760533807327459983364) (lf 963870386754863158) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 9076653869361651925158) (lf 109963645616186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402653) (lf 105015306551346) (lf 8389402653) (lf 8389402653)) (node (lf 2056383) (lf 6936804515414115024916) (lf 2056383) (lf 2056383))) (node (node (lf 1243006692703223812) (lf 900805692213133328) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 15369543813) (lf 981897974504865856) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 945866978798223434) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 7674728333653995716650) (lf 3309863) (lf 3309863))) (node (node (lf 33537050976269) (lf 102264782405656) (lf 33537050976269) (lf 33537050976269)) (node (lf 8634058124478159274122) (lf 105013292728328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132188991568) (lf 936830091722391560) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3539287) (lf 1044936275599753272) (lf 3539287) (lf 3539287))) (node (node (lf 12282290311) (lf 819740898383806492) (lf 12282290311) (lf 12282290311)) (node (lf 12470512453668972421186) (lf 1062972117002059788) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955257345633878072) (lf 666609716570521612) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 100066497314832) (lf 936859779073704010) (lf 100066497314832) (lf 100066497314832))))) (node (node (node (node (lf 1106053) (lf 1008895936929988632) (lf 1062977062656868440) (lf 1106053)) (node (lf 1941675) (lf 8043744272225569259548) (lf 1941675) (lf 1941675)) (node (lf 16376168596) (lf 936853735786283028) (lf 16376168596) (lf 16376168596)) (node (lf 16980598971) (lf 7674674273965792755724) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944059559947) (lf 136350381572160) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439015923739) (lf 138551887888456) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 882810542942093372) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 8707745989688981749780) (lf 3162371) (lf 3162371))) (node (node (lf 14429659287) (lf 102258876825616) (lf 14429659287) (lf 14429659287)) (node (lf 8486466154191170060422) (lf 8043744296414825070664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 1062963868517261392) (lf 15638257865) (lf 15638257865)) (node (lf 3522871) (lf 8707755013380910923826) (lf 3522871) (lf 3522871))) (node (node (lf 188431) (lf 963853888912883736) (lf 188431) (lf 188431)) (node (lf 892941) (lf 115455096930312) (lf 892941) (lf 892941)) (node (lf 9224480056519836713138) (lf 1062950674377408520) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309923) (lf 8560199080687033729084) (lf 3309923) (lf 3309923)))) (node (node (node (lf 73733) (lf 89620667564060) (lf 73733) (lf 73733)) (node (lf 1378164161762451474) (lf 14362001454) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 66526426882121) (lf 882810541465698342) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304224719085) (lf 8707745985290935238668) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9346855575561) (lf 1008923977362178134) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107357) (lf 16643981424) (lf 12685107357) (lf 12685107357)) (node (lf 1925315) (lf 936856481008582724) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 9003074038853966594068) (lf 3375377) (lf 3375377))) (node (node (lf 101715094462613) (lf 981902372551442448) (lf 101715094462613) (lf 101715094462613)) (node (lf 57730333745221) (lf 963883577471844430) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 129757338239064) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 7674692312553558081592) (lf 3260741) (lf 3260741))) (node (node (lf 8191210140627507527822) (lf 8043744270026546003992) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 860288693293219852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147507) (lf 936857579513495560) (lf 8121147507) (lf 8121147507)) (node (lf 3195253) (lf 8707755023276515573828) (lf 3195253) (lf 3195253)))) (node (node (node (lf 2617434119) (lf 1335408) (lf 2617434119) (lf 2617434119)) (node (lf 65424633258023) (lf 1008923970718318638) (lf 65424633258023) (lf 65424633258023)) (node (lf 999919527894007962) (lf 1098971775352168490) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1007711) (lf 8707809035685718540300) (lf 1007711) (lf 1007711))) (node (node (lf 12013707411) (lf 10200743952) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 1008908577555349562) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 108864469663814) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 891803991590617126) (lf 3473695) (lf 3473695))) (node (node (lf 14698127515) (lf 702645112269930520) (lf 14698127515) (lf 14698127515)) (node (lf 127557309112516) (lf 1117010363386036310) (lf 127557309112516) (lf 127557309112516)) (node (lf 7584210991) (lf 891789696731021320) (lf 7584210991) (lf 7584210991)) (node (lf 3490127) (lf 8707755016679445807160) (lf 3490127) (lf 3490127))) (node (node (lf 1368227) (lf 1116978477548290076) (lf 1368227) (lf 1368227)) (node (lf 7583965201) (lf 945860934504169484) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 129749620555784) (lf 2039929) (lf 2039929)) (node (lf 3359103) (lf 9003074065242245660740) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740205143287027277828) (lf 1116992774085738550) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1098976173398417458) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 7674674278363839266836) (lf 1958079) (lf 1958079))) (node (node (lf 10268876947) (lf 376848) (lf 10268876947) (lf 10268876947)) (node (lf 98530627489893313900199942) (lf 1135020364117164096) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 122609103208522) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 936842186887659562) (lf 3244331) (lf 3244331))) (node (node (lf 85835946946058649289785356) (lf 117657945423896) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5436432397) (lf 93464864047112) (lf 5436432397) (lf 5436432397)) (node (lf 7852679251) (lf 936839987327189000) (lf 7852679251) (lf 7852679251)) (node (lf 3293529) (lf 9003056044246666379320) (lf 3293529) (lf 3293529))) (node (node (lf 1908903) (lf 9150422815860589019164) (lf 1908903) (lf 1908903)) (node (lf 14698602707) (lf 860278798225293332) (lf 14698602707) (lf 14698602707)) (node (lf 141303956283625) (lf 6789149493632830849036) (lf 141303956283625) (lf 141303956283625)) (node (lf 117658683621392) (lf 8707809069770579001418) (lf 117658683621392) (lf 117658683621392))))) (node (node (node (node (lf 1597573) (lf 1116982327987077144) (lf 1597573) (lf 1597573)) (node (lf 15906349197) (lf 981870488190664732) (lf 15906349197) (lf 15906349197)) (node (lf 103367511432038939215151126) (lf 105013293285396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250171) (lf 9002839847275296391180) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946296333) (lf 1008916278633300040) (lf 1946296333) (lf 1946296333)) (node (lf 9224227824150620029098) (lf 138552290541646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876611) (lf 936852082962071612) (lf 876611) (lf 876611)) (node (lf 3260675) (lf 9002902902068126203924) (lf 3260675) (lf 3260675))) (node (node (lf 14429642887) (lf 136347495432208) (lf 14429642887) (lf 14429642887)) (node (lf 48933166964805) (lf 9298122893429356281928) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016073) (lf 115461539430482) (lf 16712016073) (lf 16712016073)) (node (lf 3244349) (lf 936846584934170674) (lf 3244349) (lf 3244349))) (node (node (lf 1319063) (lf 1116976278525181976) (lf 1319063) (lf 1319063)) (node (lf 114912858300615) (lf 127550328922120) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407239156768882) (lf 909830483788398600) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3260777) (lf 936852082492309564) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4630618117) (lf 136352529055790) (lf 4630618117) (lf 4630618117)) (node (lf 133603213598867) (lf 16643981358) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287234073) (lf 1062972118746890278) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153060609606975724) (lf 8560181039900245147660) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10035389081661512728588) (lf 1135024766928781398) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 138551150198940) (lf 927841584031465526) (lf 138551150198940) (lf 138551150198940)) (node (lf 8929278100447367282850) (lf 1044942878508122180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 6936804525309719674918) (lf 3522833) (lf 3522833))) (node (node (lf 828750302635278484) (lf 1008926169741606928) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 48933703852041) (lf 9150566958536455831630) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772246187) (lf 1062977062656868447) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 8707709980683172020280) (lf 3211591) (lf 3211591))) (node (node (lf 4362346525) (lf 8265123213309972791320) (lf 4362346525) (lf 4362346525)) (node (lf 7583965263) (lf 882810539720867852) (lf 7583965263) (lf 7583965263)) (node (lf 7986798679) (lf 1098987168514752520) (lf 7986798679) (lf 7986798679)) (node (lf 3252619) (lf 8560199085085080240196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407757334) (lf 12214337590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794715) (lf 846774592856358962) (lf 794715) (lf 794715)) (node (lf 115457138689183988937637950) (lf 8707908114877520871436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12013756563) (lf 927825091356721168) (lf 12013756563) (lf 12013756563)) (node (lf 1614019) (lf 9298059835337991585850) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1062958370959122502) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 8707800042780114944038) (lf 3195173) (lf 3195173))) (node (node (lf 14698111115) (lf 819738698689396760) (lf 14698111115) (lf 14698111115)) (node (lf 129207314800843) (lf 9150593986731289870426) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407344877774) (lf 76971719622664) (lf 131407344877774) (lf 131407344877774)) (node (lf 3227987) (lf 8707773031077955321912) (lf 3227987) (lf 3227987))) (node (node (lf 2392164) (lf 109961632350236) (lf 2392164) (lf 2392164)) (node (lf 62128917192721) (lf 76972190007308) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528305946681) (lf 1099008059235991560) (lf 66528305946681) (lf 66528305946681)) (node (lf 3506559) (lf 7748569368537659473990) (lf 3506559) (lf 3506559)))) (node (node (node (lf 5033271307) (lf 927843788759089210) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023577) (lf 14362001472) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 846777891391242296) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 9002839851673342902292) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268876933) (lf 12482723856) (lf 10268876933) (lf 10268876933)) (node (lf 118211393167559) (lf 1135024762163740736) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 1044957722653294666) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 9002839868166017318962) (lf 3359023) (lf 3359023))) (node (node (lf 103914654638229) (lf 136349643374616) (lf 103914654638229) (lf 103914654638229)) (node (lf 893003) (lf 101161445556232) (lf 893003) (lf 893003)) (node (lf 8255332435) (lf 828760191729549320) (lf 8255332435) (lf 8255332435)) (node (lf 3293533) (lf 7674728343549600366652) (lf 3293533) (lf 3293533))) (node (node (lf 1400875) (lf 1008892084880932892) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 860285395295158292) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315284712) (lf 7674593209172499939340) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 136350381572112) (lf 9003056054142271029322) (lf 136350381572112) (lf 136350381572112)))))) (node (node (node (node (node (lf 155653) (lf 878301993096364056) (lf 1062963868517204048) (lf 155653)) (node (lf 1342130966965346314) (lf 7896107269240841109532) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 16443400341) (lf 882810540257738772) (lf 16443400341) (lf 16443400341)) (node (lf 1153058410180968632) (lf 7305712370893166362636) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10403029131) (lf 117658683621440) (lf 10403029131) (lf 10403029131)) (node (lf 136901614297241) (lf 16912449600) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288929) (lf 945860937456959544) (lf 6510288929) (lf 6510288929)) (node (lf 8657969249) (lf 846758099712180244) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838675991) (lf 14630469648) (lf 5838675991) (lf 5838675991)) (node (lf 127007083520135) (lf 1135030259721961536) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642313) (lf 1098989367538212938) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 8560136024794692288562) (lf 3162419) (lf 3162419))) (node (node (lf 846764701413228684) (lf 8264961083723387158552) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5436383245) (lf 108858027065352) (lf 5436383245) (lf 5436383245)) (node (lf 16443662547) (lf 846777889042399240) (lf 16443662547) (lf 16443662547)) (node (lf 3473761) (lf 7453376421863937851452) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1335435) (lf 837759151358033948) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594819598) (lf 1134992876326748188) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 999917328870719638) (lf 1062930883168428052) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366077) (lf 8707709956493916209164) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1171471) (lf 981897979403911246) (lf 1171471) (lf 1171471)) (node (lf 35738222026781) (lf 123159932829786) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 1098983325056270396) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 8707800032884510294036) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 1008916274136809488) (lf 48929945329673) (lf 48929945329673)) (node (lf 44535120453641) (lf 1008916275210747976) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742763) (lf 1062972121699680338) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 1044932977064869938) (lf 3440961) (lf 3440961))) (node (node (lf 1269903) (lf 900803495874592792) (lf 1269903) (lf 1269903)) (node (lf 131405532717255) (lf 860268902083624972) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114419) (lf 1098981670956531720) (lf 16712114419) (lf 16712114419)) (node (lf 3375473) (lf 1062952873400926268) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221601413) (lf 1335360) (lf 13221601413) (lf 13221601413)) (node (lf 8929061901273685835922) (lf 123151745286190) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12691900407449987498008) (lf 1004411579963850794) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1153060609204256956) (lf 8707773006888699510796) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 3422724115) (lf 1117015863829921888) (lf 3422724115) (lf 3422724115)) (node (lf 516143) (lf 900819988549009462) (lf 516143) (lf 516143)) (node (lf 860261) (lf 1098986074036666436) (lf 860261) (lf 860261)) (node (lf 3326229) (lf 7305757421183091310630) (lf 3326229) (lf 3326229))) (node (node (lf 1946378251) (lf 85772107743256) (lf 1946378251) (lf 1946378251)) (node (lf 128106595147973) (lf 8265123247394833252438) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389533805) (lf 1099008059235991647) (lf 8389533805) (lf 8389533805)) (node (lf 3424585) (lf 7748515317645549535288) (lf 3424585) (lf 3424585))) (node (node (lf 4362346513) (lf 1116976278525575192) (lf 4362346513) (lf 4362346513)) (node (lf 53331750412305) (lf 1004411577950584844) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130743) (lf 945870276460675080) (lf 16712130743) (lf 16712130743)) (node (lf 3539321) (lf 8560226106682844512324) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13745036271621) (lf 107214598045750) (lf 13745036271621) (lf 13745036271621)) (node (lf 100617327796375) (lf 136351656640566) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389353501) (lf 936853737799548978) (lf 8389353501) (lf 8389353501)) (node (lf 2105535) (lf 7305712375291212873748) (lf 2105535) (lf 2105535))) (node (node (lf 10182728842672787832836) (lf 10469212176) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11953940559313576148996) (lf 1008916274136809536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274535) (lf 936859779543466058) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 7305757423382114566186) (lf 3162407) (lf 3162407))) (node (node (lf 33537051025429) (lf 83570400280600) (lf 33537051025429) (lf 33537051025429)) (node (lf 981897982089117834) (lf 105012755791880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577312605488510992464) (lf 846758097832804360) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3424599) (lf 8707800052675719594040) (lf 3424599) (lf 3424599))) (node (node (lf 30239724199943) (lf 10469900316) (lf 30239724199943) (lf 30239724199943)) (node (lf 123159329751240) (lf 1044957718492545036) (lf 123159329751240) (lf 123159329751240)) (node (lf 113643749955258445950812216) (lf 7305577262904345001996) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 13086605328) (lf 1062958370959065158) (lf 13086605328) (lf 13086605328))))) (node (node (node (node (lf 548875) (lf 963859940656201752) (lf 9003074071839315427408) (lf 548875)) (node (lf 1053944578863022218) (lf 9298059818845317169180) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16376283284) (lf 909832138022010900) (lf 16376283284) (lf 16376283284)) (node (lf 16980599027) (lf 7231952416195958210572) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624500363) (lf 123158389325888) (lf 13624500363) (lf 13624500363)) (node (lf 33539064487979) (lf 123158724870216) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709957996704) (lf 1044936275599810616) (lf 123709957996704) (lf 123709957996704)) (node (lf 17249050849) (lf 7305793440084505690132) (lf 17249050849) (lf 17249050849))) (node (node (lf 10268893331) (lf 16912449552) (lf 10268893331) (lf 10268893331)) (node (lf 8486466157489772093634) (lf 7896134315027861192776) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860028488) (lf 1044949475577888848) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3309875) (lf 882803389405626418) (lf 3309875) (lf 3309875))) (node (node (lf 778273) (lf 9297996766251510611992) (lf 778273) (lf 778273)) (node (lf 892997) (lf 114362027737096) (lf 892997) (lf 892997)) (node (lf 16846315731) (lf 945857082320945160) (lf 16846315731) (lf 16846315731)) (node (lf 3162467) (lf 9002902924058358759484) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1089541) (lf 900827138327379996) (lf 1089541) (lf 1089541)) (node (lf 63225878437907) (lf 524334) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332287348809) (lf 860285396503117862) (lf 53332287348809) (lf 53332287348809)) (node (lf 139105067245805) (lf 7674728317161321299980) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13892706443) (lf 1117005970372755534) (lf 13892706443) (lf 13892706443)) (node (lf 1423205656265465914) (lf 15033303136) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1892547) (lf 909834883244310596) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 1098959680724205588) (lf 3293449) (lf 3293449))) (node (node (lf 84628054144109948558278664) (lf 1008919572671741968) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 48933703852101) (lf 9298276015816687157320) (lf 48933703852101) (lf 48933703852101)) (node (lf 16846266603) (lf 127550328922200) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 7231970454783723536440) (lf 3547567) (lf 3547567))) (node (node (lf 1564823) (lf 8265069170114444247064) (lf 1564823) (lf 1564823)) (node (lf 8191291231262545068174) (lf 765688908842614796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549861) (lf 1044942872669356040) (lf 16980549861) (lf 16980549861)) (node (lf 3506545) (lf 7674737355146901635140) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2617319431) (lf 14362632278) (lf 2617319431) (lf 2617319431)) (node (lf 31339772698647) (lf 1117002666804314158) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003407855819) (lf 1044940128319766570) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 9002947933666353479692) (lf 1056863) (lf 1056863))) (node (node (lf 5570453523) (lf 138549404860528) (lf 5570453523) (lf 5570453523)) (node (lf 96718788228421268288241696) (lf 1116992771199991862) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 936857580520210502) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 7674728331454972461094) (lf 3490077) (lf 3490077))) (node (node (lf 10537361555) (lf 7379400274593406222360) (lf 10537361555) (lf 10537361555)) (node (lf 114362699792580) (lf 1008923971792142422) (lf 114362699792580) (lf 114362699792580)) (node (lf 138554371817700) (lf 828739301008310280) (lf 138554371817700) (lf 138554371817700)) (node (lf 3342667) (lf 9002893914660080746552) (lf 3342667) (lf 3342667))) (node (node (lf 15100813469) (lf 85766202310684) (lf 15100813469) (lf 15100813469)) (node (lf 5436416017) (lf 936853735249412108) (lf 5436416017) (lf 5436416017)) (node (lf 16577781943) (lf 1098992666072973320) (lf 16577781943) (lf 16577781943)) (node (lf 3416479) (lf 1062957271447437380) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205138888510980100) (lf 1008906383028650038) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651925142) (lf 117660227125306) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1024029) (lf 1044940128856637490) (lf 1024029) (lf 1024029)) (node (lf 2023663) (lf 7231952420594004721684) (lf 2023663) (lf 2023663))) (node (node (lf 1243008891726479364) (lf 963856087935844368) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1026930679425286276) (lf 1008919572671742016) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 1004418179181199434) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 9002893906963499352106) (lf 3326247) (lf 3326247))) (node (node (lf 1946329101) (lf 10201071640) (lf 1946329101) (lf 1946329101)) (node (lf 5436432453) (lf 81370235961352) (lf 5436432453) (lf 5436432453)) (node (lf 1990771) (lf 81369766199304) (lf 1990771) (lf 1990771)) (node (lf 3178841) (lf 1062950674377670712) (lf 3178841) (lf 3178841))) (node (node (lf 15503646887) (lf 9150404801462079504412) (lf 15503646887) (lf 15503646887)) (node (lf 12470404365078690807826) (lf 1098983321835044876) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905775554793) (lf 8559955859918876213260) (lf 136905775554793) (lf 136905775554793)) (node (lf 102265520603152) (lf 8560226109981379395658) (lf 102265520603152) (lf 102265520603152))))) (node (node (node (node (lf 1138821) (lf 1008913529116033048) (lf 1099005860212703320) (lf 1138821)) (node (lf 1548429) (lf 8265105201110486532124) (lf 1548429) (lf 1548429)) (node (lf 1761367) (lf 936830092729516052) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 828739303156154380) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140957195) (lf 136352529055808) (lf 1140957195) (lf 1140957195)) (node (lf 67623924949035) (lf 123159127523406) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 882808887433527356) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 9002893894868871446548) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 1135009369000722448) (lf 12282159251) (lf 12282159251)) (node (lf 8486466157489704943750) (lf 8265105225299742343240) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 1062972121565462608) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178809) (lf 9002902918560800620594) (lf 3178809) (lf 3178809))) (node (node (lf 778263) (lf 981868287690801176) (lf 778263) (lf 778263)) (node (lf 1695823) (lf 12818513928) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1098979471933243400) (lf 2007157) (lf 2007157)) (node (lf 3342691) (lf 8707773033276978577468) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630585349) (lf 1116999920441557020) (lf 4630585349) (lf 4630585349)) (node (lf 1378164162030886930) (lf 14630469678) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 48934106505241) (lf 882796792805621798) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224719037) (lf 7453376395475658784780) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18143082815497) (lf 117658683834454) (lf 18143082815497) (lf 18143082815497)) (node (lf 16980091067) (lf 16912449648) (lf 16980091067) (lf 16980091067)) (node (lf 1925283) (lf 945863686705791044) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 6936777503711955402790) (lf 3440913) (lf 3440913))) (node (node (lf 101715631349909) (lf 1008923970718318608) (lf 101715631349909) (lf 101715631349909)) (node (lf 48933166948361) (lf 9150548944137946316878) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 134153237332056) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 7748479288848530505784) (lf 3293509) (lf 3293509))) (node (node (lf 1318945) (lf 8265105198911463276568) (lf 1318945) (lf 1318945)) (node (lf 1712209) (lf 828739303625916428) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 108857557303304) (lf 8121147479) (lf 8121147479)) (node (lf 3277173) (lf 9002902928456405270596) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4765048839) (lf 917571) (lf 4765048839) (lf 4765048839)) (node (lf 65424633258007) (lf 1117010363385823278) (lf 65424633258007) (lf 65424633258007)) (node (lf 1126021967331868826) (lf 1099000916034355242) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 974959) (lf 1044912086343942156) (lf 974959) (lf 974959))) (node (node (lf 14161191059) (lf 819738698689216528) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 102262098100282) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 108858027212870) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 7748569350945473429542) (lf 3490079) (lf 3490079))) (node (node (lf 12550627475) (lf 9150287705672744402968) (lf 12550627475) (lf 12550627475)) (node (lf 1663051) (lf 1135024762163953750) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 909804095508938760) (lf 7449731119) (lf 7449731119)) (node (lf 3539279) (lf 9002902921859335503928) (lf 3539279) (lf 3539279))) (node (node (lf 1400995) (lf 100066027552796) (lf 1400995) (lf 1400995)) (node (lf 62128917192777) (lf 945832893937762316) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926621122649) (lf 134148203937800) (lf 70926621122649) (lf 70926621122649)) (node (lf 3383707) (lf 909835982286176326) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 1116999922186387510) (lf 1138699) (lf 1138699)) (node (lf 35737953558553) (lf 138550948364346) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 1098983324385181746) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 828743701202665492) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537312403) (lf 109955994992656) (lf 10537312403) (lf 10537312403)) (node (lf 98531217785703672605851654) (lf 981902372551442496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 1044946171204288575) (lf 16040911015) (lf 16040911015)) (node (lf 3260715) (lf 6936804531906789441586) (lf 3260715) (lf 3260715))) (node (node (lf 86322065875085) (lf 119856968712216) (lf 86322065875085) (lf 86322065875085)) (node (lf 614469) (lf 105015306240008) (lf 614469) (lf 614469)) (node (lf 7852679219) (lf 1062940778772611080) (lf 7852679219) (lf 7852679219)) (node (lf 3342681) (lf 9003074058645175894072) (lf 3342681) (lf 3342681))) (node (node (lf 15637880999) (lf 900805692213428252) (lf 15637880999) (lf 15637880999)) (node (lf 16309215443) (lf 747678908379611156) (lf 16309215443) (lf 16309215443)) (node (lf 141303956283577) (lf 6936723446222775697420) (lf 141303956283577) (lf 141303956283577)) (node (lf 123156241842192) (lf 1044946171204403274) (lf 123156241842192) (lf 123156241842192))))) (node (node (node (node (lf 1138823) (lf 1116999920173121560) (lf 1138823) (lf 1138823)) (node (lf 129754989936780) (lf 9150566931048665137180) (lf 129754989936780) (lf 129754989936780)) (node (lf 103367511432038939215052822) (lf 81370236518420) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846119099) (lf 7231970430594467725324) (lf 16846119099) (lf 16846119099))) (node (node (lf 9887580933094851559428) (lf 109962102440008) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9224227824150620029082) (lf 123159664394326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13060808272824844976194) (lf 105015977639996) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3285391) (lf 8560199058696801173524) (lf 3285391) (lf 3285391))) (node (node (lf 14429905047) (lf 138546787123216) (lf 14429905047) (lf 14429905047)) (node (lf 57729259987013) (lf 8265123239698251857992) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 115455096979538) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277117) (lf 8707800049377184710706) (lf 3277117) (lf 3277117))) (node (node (lf 1319055) (lf 1134990677303099416) (lf 1319055) (lf 1319055)) (node (lf 131405666967755) (lf 129755190755336) (lf 131405666967755) (lf 131405666967755)) (node (lf 1675405039932162148) (lf 936852081955274760) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3309929) (lf 8560226102284798001212) (lf 3309929) (lf 3309929)))) (node (node (node (lf 172037) (lf 12215148598) (lf 172037) (lf 172037)) (node (lf 837769598262853778) (lf 16912449582) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769369) (lf 1098983323579875366) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445872513900345131196) (lf 8707754992490189996044) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10035389081661512728584) (lf 1008926174237950042) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1564735) (lf 963870381587300406) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1044942872669577284) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 7231952430489609371686) (lf 3178773) (lf 3178773))) (node (node (lf 101165338640532) (lf 119854284357648) (lf 101165338640532) (lf 101165338640532)) (node (lf 57729796874249) (lf 9298140911126400680014) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 1062977070374420584) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227975) (lf 9002857885863061717048) (lf 3227975) (lf 3227975))) (node (node (lf 6509830173) (lf 9150566928849641881624) (lf 6509830173) (lf 6509830173)) (node (lf 5436465169) (lf 882782499154460684) (lf 5436465169) (lf 5436465169)) (node (lf 7986667575) (lf 111056580591624) (lf 7986667575) (lf 7986667575)) (node (lf 3375481) (lf 8707773037675025088580) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13355901063) (lf 16644595832) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957927) (lf 109963377180726) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402715) (lf 882810542271004722) (lf 8389402715) (lf 8389402715)) (node (lf 2105595) (lf 9003056020057410568204) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 963853888912556048) (lf 14161240211) (lf 14161240211)) (node (lf 1630403) (lf 1135009369001164858) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1062972120894373958) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 9002947947960004640806) (lf 3227941) (lf 3227941))) (node (node (lf 14698373275) (lf 83567179055128) (lf 14698373275) (lf 14698373275)) (node (lf 120410416439435) (lf 9298276025712291807322) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856946281) (lf 1044912086343319560) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277139) (lf 9002920936257845018680) (lf 3277139) (lf 3277139))) (node (node (lf 19596607492) (lf 113260167282716) (lf 19596607492) (lf 19596607492)) (node (lf 123709085573321) (lf 122604942458892) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926620893241) (lf 6124985642184786214924) (lf 70926620893241) (lf 70926620893241)) (node (lf 3539327) (lf 936857580050448454) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2885804043) (lf 963872585778118714) (lf 2885804043) (lf 2885804043)) (node (lf 1405189058732695606) (lf 14630469696) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827035) (lf 882810542673657912) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 7231970434992514236436) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537312389) (lf 524304) (lf 10537312389) (lf 10537312389)) (node (lf 127007486189767) (lf 1008926169741606976) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 1062960575552520266) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440943) (lf 7231970451485188653106) (lf 3440943) (lf 3440943))) (node (node (lf 103914386137229) (lf 138548666662936) (lf 103914386137229) (lf 103914386137229)) (node (lf 614413) (lf 105015977410568) (lf 614413) (lf 614413)) (node (lf 8255332403) (lf 846774590507466760) (lf 8255332403) (lf 8255332403)) (node (lf 3342685) (lf 882808886963765308) (lf 3342685) (lf 3342685))) (node (node (lf 32438747488267) (lf 85769423683612) (lf 32438747488267) (lf 32438747488267)) (node (lf 16309182611) (lf 801722103908155412) (lf 16309182611) (lf 16309182611)) (node (lf 9445854497302812360888) (lf 7748380185467472363532) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 138549404860432) (lf 945870276863344720) (lf 138549404860432) (lf 138549404860432)))))) (node (node (node (node (node (lf 90119) (lf 89620398735384) (lf 1098992666073038928) (lf 90119)) (node (lf 12550758539) (lf 8043681221830785957916) (lf 12550758539) (lf 12550758539)) (node (lf 16443285653) (lf 882786897200971796) (lf 16443285653) (lf 16443285653)) (node (lf 2056315) (lf 801717705391882252) (lf 2056315) (lf 2056315))) (node (node (lf 11476770955) (lf 119857706909760) (lf 11476770955) (lf 11476770955)) (node (lf 16711622809) (lf 113263120072776) (lf 16711622809) (lf 16711622809)) (node (lf 106390194929471083827036192) (lf 101160975851576) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8657969217) (lf 8560136008302017871892) (lf 8657969217) (lf 8657969217))) (node (node (lf 3691175955) (lf 15033171984) (lf 3691175955) (lf 3691175955)) (node (lf 127008023109831) (lf 136347495825472) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820872) (lf 1099000918181838922) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195187) (lf 8707709977384637136946) (lf 3195187) (lf 3195187))) (node (node (lf 846763051944411276) (lf 819738702581776408) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 893009) (lf 111063492804616) (lf 893009) (lf 893009)) (node (lf 16443662515) (lf 882806686598234120) (lf 16443662515) (lf 16443662515)) (node (lf 3490145) (lf 7674737350748855124028) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 89620667170844) (lf 1335443) (lf 1335443)) (node (lf 91277957943849737030778894) (lf 9298275991627431346204) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553951382) (lf 1062972117538930708) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566525) (lf 9002857861673805905932) (lf 8389566525) (lf 8389566525))) (node (node (lf 3154255887) (lf 1008919577168183374) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311931) (lf 14630649946) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 891820491177246788) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 9002947938064399990804) (lf 3178761) (lf 3178761))) (node (node (lf 48932092846101) (lf 109958679560208) (lf 48932092846101) (lf 48932092846101)) (node (lf 57730333745223) (lf 9150593976835685220424) (lf 57730333745223) (lf 57730333745223)) (node (lf 8255266859) (lf 1098993770618060882) (lf 8255266859) (lf 8255266859)) (node (lf 3473729) (lf 1098976173398622258) (lf 3473729) (lf 3473729))) (node (node (lf 1564827) (lf 9150485864056349065240) (lf 1564827) (lf 1564827)) (node (lf 113813078204559) (lf 666609717040283660) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 891820483057057800) (lf 16980549875) (lf 16980549875)) (node (lf 3441009) (lf 1098981670956761148) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221666949) (lf 548928) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 136347495432238) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495359512) (lf 909832139498405930) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1056891) (lf 936825694213242892) (lf 1056891) (lf 1056891))) (node (node (lf 5570207763) (lf 1117015865977405536) (lf 5570207763) (lf 5570207763)) (node (lf 1564859) (lf 9150485880549023481910) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 1098986069003329604) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 7674692302657953431590) (lf 3424537) (lf 3424537))) (node (node (lf 3959660571) (lf 6715317487938654404632) (lf 3959660571) (lf 3959660571)) (node (lf 128107132035271) (lf 981902374027870294) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788193594314408036) (lf 1099008066416705644) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 882806687940509752) (lf 3162443) (lf 3162443))) (node (node (lf 6509830161) (lf 1134990677303492632) (lf 6509830161) (lf 6509830161)) (node (lf 62127843434513) (lf 909832137485139980) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880279) (lf 114355115524104) (lf 16577880279) (lf 16577880279)) (node (lf 3187075) (lf 8707800059272789360708) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852274697) (lf 900819991971561526) (lf 40133852274697) (lf 40133852274697)) (node (lf 135801968418983) (lf 138550679928886) (lf 135801968418983) (lf 135801968418983)) (node (lf 1024097) (lf 936846585403932722) (lf 1024097) (lf 1024097)) (node (lf 2056439) (lf 801722103438393364) (lf 2056439) (lf 2056439))) (node (node (lf 10182728842672787832836) (lf 837755296490422288) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15369576645) (lf 1117002666804314176) (lf 15369576645) (lf 15369576645)) (node (lf 7986798631) (lf 1004417079669555274) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 846770194340085802) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 1116976278525034520) (lf 18143888187405) (lf 18143888187405)) (node (lf 1053955576127045770) (lf 76972189384712) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242064) (lf 882786895388639240) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3473751) (lf 9002947957855609290808) (lf 3473751) (lf 3473751))) (node (node (lf 1324114368627269638) (lf 136349911810076) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15034097864) (lf 1062954524816015372) (lf 15034097864) (lf 15034097864)) (node (lf 113643491687329514818043960) (lf 7674512144379207122956) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 1335312) (lf 8707908146763358076998) (lf 1335312) (lf 1335312))))) (node (node (node (node (lf 548883) (lf 963877532842246168) (lf 1062964968028831826) (lf 548883)) (node (lf 1548459) (lf 8043708243428550230044) (lf 1548459) (lf 1548459)) (node (lf 134154513055892) (lf 909808494965243924) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980599019) (lf 7305739392490930634764) (lf 16980599019) (lf 16980599019))) (node (node (lf 7453250302387237781643) (lf 10939662400) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 67624059232307) (lf 13422690376) (lf 67624059232307) (lf 67624059232307)) (node (lf 140752589668512) (lf 1062950674377728056) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249018081) (lf 7674728321559367811092) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268893319) (lf 100059853537296) (lf 10268893319) (lf 10268893319)) (node (lf 7896134315035445444742) (lf 8043708267617806041160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 1044949469739343952) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 9002893911361545863218) (lf 3359031) (lf 3359031))) (node (node (lf 221199) (lf 900803493190172696) (lf 221199) (lf 221199)) (node (lf 565261) (lf 114355585286152) (lf 565261) (lf 565261)) (node (lf 16846315699) (lf 101160975794184) (lf 16846315699) (lf 16846315699)) (node (lf 3195235) (lf 7674755365147364638780) (lf 3195235) (lf 3195235)))) (node (node (node (lf 872488965) (lf 963877533110681628) (lf 872488965) (lf 872488965)) (node (lf 1378133375436873746) (lf 13422362670) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 66526963769431) (lf 860288695038050342) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067245757) (lf 882782498684698636) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13892706439) (lf 981902379597906006) (lf 13892706439) (lf 13892706439)) (node (lf 1423205656064114716) (lf 136354475212896) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892515) (lf 1004413780731969604) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 8707908119275567382548) (lf 3326217) (lf 3326217))) (node (node (lf 84628054252200188107210772) (lf 113257214492688) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57729796874309) (lf 8043744299713359953998) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 129755190755416) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 7305757431078695960632) (lf 3178821) (lf 3178821))) (node (node (lf 1826967) (lf 927825093638864920) (lf 1826967) (lf 1826967)) (node (lf 8781650092566125297806) (lf 860285394758287372) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135043461982863588) (lf 1062957271447273480) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3539313) (lf 891820484265033796) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4764803079) (lf 15033720928) (lf 4764803079) (lf 4764803079)) (node (lf 65424767508519) (lf 1117005965339246638) (lf 65424767508519) (lf 65424767508519)) (node (lf 120410684874907) (lf 1062954526829281322) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 945832893468000268) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 702645106632753168) (lf 10134659219) (lf 10134659219)) (node (lf 11806492703664705601568) (lf 900822184887844922) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 958565) (lf 945864786217418822) (lf 958565) (lf 958565)) (node (lf 3359007) (lf 882796792335859750) (lf 3359007) (lf 3359007))) (node (node (lf 10537361547) (lf 7895909108658213191704) (lf 10537361547) (lf 10537361547)) (node (lf 127556839325892) (lf 9150593984532266614870) (lf 127556839325892) (lf 127556839325892)) (node (lf 1957999) (lf 846753699786227720) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 7674737348549831868472) (lf 3359055) (lf 3359055))) (node (node (lf 15100813465) (lf 900805692213280796) (lf 15100813465) (lf 15100813465)) (node (lf 7584096337) (lf 936825694683004940) (lf 7584096337) (lf 7584096337)) (node (lf 16577650871) (lf 1062964968028782600) (lf 16577650871) (lf 16577650871)) (node (lf 3441021) (lf 8707908145663846449220) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740205143286557491204) (lf 100066497790006) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653869361651826838) (lf 123157785346106) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846489042972) (lf 1044932977064927282) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 2023647) (lf 7305739396888977145876) (lf 2023647) (lf 2023647))) (node (node (lf 1243008891927830532) (lf 1116978477548142608) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1630279) (lf 113257214492736) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 111063492919370) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 8560199070791429079082) (lf 3162411) (lf 3162411))) (node (node (lf 4093878293) (lf 109961363914776) (lf 4093878293) (lf 4093878293)) (node (lf 663627) (lf 105014500835336) (lf 663627) (lf 663627)) (node (lf 7986913395) (lf 1062930883167813640) (lf 7986913395) (lf 7986913395)) (node (lf 3211609) (lf 1098979471933505592) (lf 3211609) (lf 3211609))) (node (node (lf 1035927981061849222) (lf 7379535384781250838556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512451469747699730) (lf 1098955282677751820) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775554745) (lf 8707529812508821061644) (lf 136905775554745) (lf 136905775554745)) (node (lf 10939269136) (lf 8707800062571324244042) (lf 10939269136) (lf 10939269136))))) (node (node (node (node (lf 1204357) (lf 89620399128600) (lf 1099008059235991640) (lf 1204357)) (node (lf 1941693) (lf 9150548916650155622428) (lf 1941693) (lf 1941693)) (node (lf 48934106587207) (lf 945860935041040404) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 8560117989505461846028) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946263563) (lf 138549404860480) (lf 1946263563) (lf 1946263563)) (node (lf 67623924883483) (lf 13825343566) (lf 67623924883483) (lf 67623924883483)) (node (lf 942183) (lf 909830485197799484) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 891794095985967124) (lf 3195139) (lf 3195139))) (node (node (lf 14429642899) (lf 109955995140112) (lf 14429642899) (lf 14429642899)) (node (lf 1646665) (lf 963880278936961096) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 1098992671106433104) (lf 16712016101) (lf 16712016101)) (node (lf 3277113) (lf 9002920932959310135346) (lf 3277113) (lf 3277113))) (node (node (lf 86441664369572614215221262) (lf 1008889885857677336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100949364644900102929465358) (lf 6376062984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936103172250681444) (lf 882808885621522440) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3178857) (lf 9002920938456868274236) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1409392645) (lf 1335342) (lf 1409392645) (lf 1409392645)) (node (lf 102816619585683) (lf 15033172014) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882073) (lf 105014501244966) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224653501) (lf 7748524300655548481548) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 44531361882121) (lf 1117010366271782998) (lf 44531361882121) (lf 44531361882121)) (node (lf 139100906021021) (lf 138555109113976) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 945863680263340100) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 7674647266661679644710) (lf 3457297) (lf 3457297))) (node (node (lf 828750302635278484) (lf 1117010363385823248) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 57729259970569) (lf 8265123242996786741326) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 134148203995224) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 846777890921480248) (lf 3342661) (lf 3342661))) (node (node (lf 2214830105) (lf 963853890657894424) (lf 2214830105) (lf 2214830105)) (node (lf 5436465225) (lf 860290892316508172) (lf 5436465225) (lf 5436465225)) (node (lf 8121147447) (lf 1044943972181000200) (lf 8121147447) (lf 8121147447)) (node (lf 3309941) (lf 7674755369545411149892) (lf 3309941) (lf 3309941)))) (node (node (node (lf 11208351879) (lf 1597552) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 1117015860944044078) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126021967331803290) (lf 860288695843356722) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 974943) (lf 1062926485121859596) (lf 974943) (lf 974943))) (node (node (lf 12013723795) (lf 83567178874896) (lf 12013723795) (lf 12013723795)) (node (lf 614467) (lf 1116994970222854202) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1044943978019749958) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 936839987864404006) (lf 3522847) (lf 3522847))) (node (node (lf 14698111123) (lf 9297861658262689251352) (lf 14698111123) (lf 14698111123)) (node (lf 6107553867) (lf 9298276023513268551766) (lf 6107553867) (lf 6107553867)) (node (lf 16040943823) (lf 936825693675814920) (lf 16040943823) (lf 16040943823)) (node (lf 3162451) (lf 7674755362948341383224) (lf 3162451) (lf 3162451))) (node (node (lf 1466531) (lf 102265050841116) (lf 1466531) (lf 1466531)) (node (lf 53331750363153) (lf 1004418175020449804) (lf 53331750363153) (lf 53331750363153)) (node (lf 66528306077785) (lf 1062977062656868360) (lf 66528306077785) (lf 66528306077785)) (node (lf 3441023) (lf 8560199086184591867974) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1812045835) (lf 102265520652346) (lf 1812045835) (lf 1812045835)) (node (lf 66524816023607) (lf 13422362688) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 1098976173398679602) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 8560117993903508357140) (lf 2105473) (lf 2105473))) (node (node (lf 86321931657349) (lf 136347495284752) (lf 86321931657349) (lf 86321931657349)) (node (lf 98531217821732469624815622) (lf 1008923970718318656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1044946177043005514) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 7674674294856513683506) (lf 3309867) (lf 3309867))) (node (node (lf 103914386186389) (lf 123155503644696) (lf 103914386186389) (lf 103914386186389)) (node (lf 7315480645) (lf 97862910623752) (lf 7315480645) (lf 7315480645)) (node (lf 7986896979) (lf 828755793682972680) (lf 7986896979) (lf 7986896979)) (node (lf 3244381) (lf 7305793462074738245692) (lf 3244381) (lf 3244381))) (node (node (lf 1908921) (lf 927827290380304412) (lf 1908921) (lf 1908921)) (node (lf 14430134419) (lf 860280997248581652) (lf 14430134419) (lf 14430134419)) (node (lf 136905641238713) (lf 7231871351402665394188) (lf 136905641238713) (lf 136905641238713)) (node (lf 10939662352) (lf 1062960569982320714) (lf 10939662352) (lf 10939662352))))) (node (node (node (node (lf 1204359) (lf 1135014318682636312) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 9298140883638609985564) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038389123694614) (lf 1044940126843371540) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 7674692288364302270476) (lf 2072701) (lf 2072701))) (node (node (lf 10537246859) (lf 1117002669690388552) (lf 10537246859) (lf 10537246859)) (node (lf 9224227824150619963546) (lf 14362214486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 103360469073980) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 8707773011286746021908) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 927851479636181008) (lf 1253401) (lf 1253401)) (node (lf 40136939708425) (lf 981894677446475848) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 1044950575089516626) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 9002947954557074407474) (lf 3350935) (lf 3350935))) (node (node (lf 1564833) (lf 7896107267041817853976) (lf 1564833) (lf 1564833)) (node (lf 114912858300559) (lf 129749620613128) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675407238955417700) (lf 945859281344233480) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3342697) (lf 8707800054874742849596) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630683653) (lf 12214362166) (lf 4630683653) (lf 4630683653)) (node (lf 1089973376620322978) (lf 100059853537326) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426767385) (lf 882810541734133802) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153060609606975676) (lf 7674755338759085572108) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10035389081661512712200) (lf 1008926176385433690) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 532543) (lf 1008906378532094006) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 1062957277017636932) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 7674674288259443916838) (lf 3195157) (lf 3195157))) (node (node (lf 101165808427158) (lf 123152819290128) (lf 101165808427158) (lf 101165808427158)) (node (lf 57730333745161) (lf 1008919573745631310) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 1099005865245966440) (lf 1941613) (lf 1941613)) (node (lf 3260743) (lf 7305793459875714990136) (lf 3260743) (lf 3260743))) (node (node (lf 2214797329) (lf 1008889886931681304) (lf 2214797329) (lf 2214797329)) (node (lf 62127843434569) (lf 1004410478438940684) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130803) (lf 1044946171204288520) (lf 16712130803) (lf 16712130803)) (node (lf 3424633) (lf 9002920942854914785348) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957911) (lf 119858981978166) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510305309) (lf 882803389875388466) (lf 6510305309) (lf 6510305309)) (node (lf 2105591) (lf 6936723450620822208532) (lf 2105591) (lf 2105591))) (node (node (lf 14161436819) (lf 1008889885857349648) (lf 14161436819) (lf 14161436819)) (node (lf 1663171) (lf 9298276008120105762874) (lf 1663171) (lf 1663171)) (node (lf 1099008067021611204) (lf 1098987173548294214) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3260709) (lf 1044926379995103270) (lf 3260709) (lf 3260709))) (node (node (lf 8043618171440365453450) (lf 900803493190025240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129206509461643) (lf 1117015860944175200) (lf 129206509461643) (lf 129206509461643)) (node (lf 70926084186217) (lf 1062926485121237000) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293523) (lf 7748569360841078079544) (lf 3293523) (lf 3293523))) (node (node (lf 19596607492) (lf 117658213859356) (lf 19596607492) (lf 19596607492)) (node (lf 123159329751240) (lf 1044912086343737356) (lf 123159329751240) (lf 123159329751240)) (node (lf 66527500640313) (lf 6789068428839538032652) (lf 66527500640313) (lf 66527500640313)) (node (lf 10939293712) (lf 8560226107782356140102) (lf 10939293712) (lf 10939293712)))) (node (node (node (lf 2885902347) (lf 1008908582051905594) (lf 2885902347) (lf 2885902347)) (node (lf 1405189058262908952) (lf 15033172032) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1827031) (lf 891817741928415288) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 7305757411287486660628) (lf 8658034801) (lf 8658034801))) (node (node (lf 702645114753925252) (lf 13422362640) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 113812943986823) (lf 1135026961187029056) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 1062960569982378058) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 7305757427780161077298) (lf 3457327) (lf 3457327))) (node (node (lf 6936696433977169445004) (lf 7379517368183718068248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7315480589) (lf 107764957872136) (lf 7315480589) (lf 7315480589)) (node (lf 7718199347) (lf 936846584397053960) (lf 7718199347) (lf 7718199347)) (node (lf 3318163) (lf 8560172059089269456956) (lf 3318163) (lf 3318163))) (node (node (lf 58827831894059) (lf 1116978477548437532) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056095482002) (lf 860288693830090772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284664) (lf 747674509863337996) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 10939990040) (lf 8560235120479169036368) (lf 10939990040) (lf 10939990040)))))))
set_option maxRecDepth 524288 in
private def p30389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f2120c1d704810ffe17083fe86270b74189442b88fe10aa214c47f0851109e23f842684d30b24134426d859209b2122c1d7048908fe0eb823e8487075c121420d83aa083218ac2dd06290c4616e8310861b0b74186430f85ba0c3a1b3c2df06cd0da616f8368884711fc211442588fe109222cc47d08b1115623e845488a711f4229445788fa115a246c47b0919122e23d848aa22b0b7488a506788fe419a0c4c1d7031141d61649074a0870114821512789aa16ba892c12f22471e0c363c7c10d8d448607c8138a23f12ac2d747698f121da2388c7c10e2144760a8817e8f6f1b0c3db511b839e04fa88cc15b20b5445e02f834ea22b017c27d8314a227075c309860d04890b9616982e4a043056481051118c2218fa887c11322054436309829a890f11cc243510b8592044413451098f061efe3e087bea20f441c0b781711a91441e6b2816d1a9d441632f86670c75440e23f85cb060210a2880c34f06a60e6c18a50ff85be14ec25d448f88f6073c346848e853b0b1c14e50fd834604da87dc1cf091d1be638f86f889f313e427a8674a1f3072c09b50f78c260a7287ac4e3009e142c037879d0d5b1dfc356504f8ad21bee82786faa1e7029c112429f858e0a7a878c2c70c260a7a877c151030943b620b8446a1d701e410250e9a1d23f2c1958faea1d30cdc18f8fe2a1cf10fc58a50e5886e10c421a8b26a1c3438409581251bbd438670a81231bd5437e86f90e106ea38ca871c33709860b92870c37b21bf39141c68e2a92d325a486ed0dd14b609ec53250dd84ea09e4541496992f625a413b896ca1b7199c86cc65d0c05435e0898426a1ab06640d18138a1a70b1c2c18587053543460408204a19f161420547358efe1cd2866c199034604fa3c8c0c7007a41a437bd06301d51b0e3bf86c28de7136431c85ae8d8b1c7c36246b7871a0e3c6af45b987b6071c34284730aa60b14053828b0f021e143ea87ab0d9e1bec3e986b70f52432c11280bb017a159c2b481fb09ca013403c802f0a4a12fc10286f70de61dfc3dd869f0f221ba4008849d03d2041c2dc81970cb6050c303829ea197154c16280a70445016e33e82cc80af027c02d80570055432626390c780660782862c4cb0a4a01e4842820321871bbc36c50c1a1521a2c33a50bf85ba120423f83148be317c42fc8674a17b049407547058f8e1c127e9c4cf09963f4a0a0c4bb0b46153209ec13d0336050285dc0df07fd09661618258a1330afc84c50b9871a3f0a11cc02b206a08e413650b781120d9285ac153029e0d92859c72121631f5437d50af8d0a11cc2a88399215b15a4855d04f0e9d42a6307860d0975429604483669c97392c7e390a51f6d392e854837906ee392a854cfef072238fa853c6110c8142961bf83771c59428e0448368a14318541fc8454a13f0ae4321509da13a3f1c1c78e4aa13b0e341c98e2ca1371ca43c3c7890f0d42660e482d0a12f11ec247509588fa0b1c30e8674a127011c17641898b22037c1204187830e06640c45091818a03b20efc4c503bd423e274805505ed42360ee908b80da41e636d86a98f921aa234ac6951ed6135c7a384d320e70e347b646a186f2422234acd8f00661a547ac90730d4141de08f806e8d43363c7a3833700661a547ac82d7097a41dc37086a10e6a0b9283bcd8f006641da302c72f05c91806302865f0c011a5684584a509421a5416982d51e8e3d4426d8f6d06ce0e6c39cc3871ec11a568458d8f097a1294250908d1e8e136c7b6836703ba1b6434a8739070e3d8483c839b06563d42846d08b1b1e0cdc846872f0d2a1ce425284a106ce41e41c08f60a11b12f4172508b9b1e12f40448e15005e422c7a382d3066e0b946c780891c2a00bc25e907ca117022470a84db07263db2844c2191c29421e1c58f60a10b00e40f050838c46167a840c3911c291e863dd87a0a0ff18942cf507d8e6a1a8483dc6e103b941e61ca839b1ea2138c02782f4a0ef12f40ee50758b9e0474136507389b60dec7b65071872a0f823a3c7470f8e1b62837c03b09a20772836c58f0c3a090a835c0c701d941a626781e0a0cf173c08e8426a0cb03b4831c6df0d831e8c36050618bda17cc33a505f808a0bb282ec6c90f121f0a82dc61108a9124623d8490a0ab0b7c82a5059a0ae04d407f50578dca06cc09980fea0ab14ec0468366a093186c14d46ed800a1bb2372c0d1019e06ca322c50b20921b9202dc17502f2027c0d980cf00b5190e321865d0c89016e0e980a3005605d40bc805aa057075c81546ed8aea08ca1d7c481075d1a9635286eca0a71bac3a0c77f0e81414632d85690fa6413e3ea87a4a09b1f1c3a3504b8d2a1ce2824c7c70f2d1bbe3e386ee8ebb044c0d9469d8d3a1d723ccc4e305e91a6634c8798a08f142c24b8596a087135c821470b8d3a1c2a39dc6990e75411633d85688dcf1f24373504385b60d2417650418f8e1b92384c709207f1eec379503d89ca142a81dc78520731eac35b5037822e046c0155035823204540155033821e043401550318c22054c22a502f814e02f2167c2bf059d40b60698240a057034c2c38240a053066c0d18184a04f0df41c78f40a04b06740d28184a0470c7419b83331b694086332865d040e0a7a1dbc3c9079a0edc496501f80ae016e02d81b2a03b0a04088813ca03700cc01e80391a91) (ReplayFast.packedGroup 6 0x25ee5598a830cfa16e4048890b038a460a2dccab313ce216c48585b9230e2abc51d897b034229922dccab713ce16e455781cd233116e62dc89e6a34702a405d516da2da0b928cfc5452301461e346914ca2eb08dc0155091829a053c0154a659522116c848485b921645d4559918714762acc4f3885b12162a0c532919ea34340e43694a658aa6029c1628a9110ba216404880a1013e086482380bb0a8a1acc81c8ab721621c9c34690a70c821e641688aa90cce181c0f1827308ea1e3c127912f14c9467e42d89e7039a46648c28ab681ef411c05d85450d6603dc55b519d82a243c28bbca9108ce116c8bb8ab6a337053407a818290b7216c55b8aaf15661a1448581c713ce28ec053855315060f8c240897b012202ec35990390d7242c439387ad0f3242642b481e304e62a8627f81f892f7154c34281c71522061c22d8aa901f240c44bd840507e6190c550853f086244c28bfc65f0cce1902539c20d0439216e2338aae8b732acc342890b038e2a4442d8a3b150645fc243878b0b721cac53982a72279466654884612121465e2e38674a32b0d5c8c9c555072d464630b829d231f162c33a518d8a16462e34c86daa313186c14f517f952240a48bf845d0332072c554897b08622a841f984550cce109a8bfca9108ba4246848818493cf45fc48589e7013606e45488ab308da118c55b8aa90d1a1844320853f147646048c3c687150546163469096a307151451d9181814e154c823514f8556453a880d101017545fe4f38469155d45f605380baa2f7184c8bcc68d0c8145de320861115511ed60fd90ca8ebb11fc3ae47238f6a1c8a07bc74f072e0d541ab8aa90c22452a078c0f701e200aa548cab315220f4c4854a9192162a4415c8a83038a0a8c5599141156e151439387a90cf6159c2a98a3aa2eb0714541517380ce02f28b7c0f9027944c68988566a2bb121c891813095232acc485915d22de2abc3468a9122e30ed42454a9193ce45748b78aaf0d1a0a8c5418a91091545be23489e6a2db1b8c39b40bf80ce10ec05f916ba076121a897d03504dd2a468a187290d721a1c0dd912f013645840548a9907ba2a4403390fb12f545a681780baa2bb2adc4f38a83121628ec55983d30546154c33e854522b9459e088826ca277154489d5165814e45828b1c04301454586167913f0175457e2a9915da286456e8998566a2b342848515157833a06ac09c5155822209ba8a9c2fd097545460828130a29f19f4167514d839a12428a5c15308ad45261f98450a28f15441cb514589f60c4a325c1cb01f206022b5c15d0c3a115a2b2c56b0c9615928a1c1bb22831a1c167513f8d721ca289ec689059d44ee0548396a27340e405e51378f5215a289ac61108ad44ce39587aea26344b424346c98d921ca2897c3b5013602fa896c7870f59448681780bca2031d3c35950f58aaa0892879d02f0ad1438e34e8732a17b06ac09f50afa07602f237cc6f90dad42460a98aa8a11b1a7c36a5083832e1e52823c0bb0ace40be35d87ae8fbb072c89047db85f610a23ecc0df0b22090a2dcc2c70b71015e02180568c0b133430247d785be440211cc2c90471050626c81408fab130482347cd865643d23e5c03321191f2601890bc8f8f131c84147c1899e41fa3ddc3c3215d1eae01a90e28f330b14879405b857e016a3c4c2d50f311dfe01e90688ea700fc84842d1857e0b42111c2c504450d6616b83588e5b071481742f185aa0bc217bc2d505ed096e161825a844b0b141124227858a089a166c2bf05990b2e15f82ca87df0b641f742f385aa0bca17ac2d505e90be616a82f887d70b641f543ed85b20fb21cbc479072d1b4639686d08e571cb439547138e5a1c4a381c72d0e051b2e39686ca8d771cb435d41978f12065a366c7890d991c7e3c487528d731e2435c46c98f121b22008c71f00211b8e38f86e28d5f1c7c357469f8efe1a7a3bdc77f0ef51dce3bf87728ebf1dfc3af47a98f561ea23a8c7ab0ea11bfe3d586fe8ecb1f043b247458f821d123dac7cd0f951e3e3ea878e8d471f5435147638faa1d8a3a7c7d50e9d1c3e3ea870e8f471e8c3da47798f461de23b8c7a30ee11c763d1871c8e2f1e8c38b47778f761dda3a4c7bb0e911c6e3dd871a8d631eec358476f8f921dba3c6c7c70f191a4e3e386928eaf1f1c3ab465b8fb2196a3e9c7dd0cb51e563ed865a8f271f5c32d478f8fa6196a24ec78f09391e363c6849c8daf1e5424e46d58f2612720cbc6d5032d1b4e36981968da31b5c0cb46cf8da2065a351c6cf032d004635180108d3f1a7c008469b8d36004234bc69700211a4e3498010883711dc20d441f88ee107a20cc4770831107623b841c873311e41cc43f185b20fc288cc47d22314436163910ca0b711f482d50fb88f643ea86bc47f21ad43fe0ea90fea1ef0b1c87b50998d124262868c52921a142d616f90b4a16f0b7c85b50bb8b2242ea851c2df214544ae2659084a253073484b506d83ae41b2852c2df2149423e16a908ea1270b6c849505f85b6417a850c47d214141261639048876712041d942ed85b60bb2228c47d08a10dae16f836a86cb0b7c1b2436385be0d8a816c1d720590eb624083ac875712041d543b189020ec2135c2c904d509be164826e84e30b2413842a1858e0a8214dc2c705350a66163829883df074c0f7423d83ae)) (q (ReplayFast.packedGroup 6 0x49c0f88b7899c702440b68b99172a067c0d681390cca069c3389251172210040c08ba10bf6338a928c19f034e105c0c0894e812b02545b7522388f202ac0cb507b818a01bc35586c101d5338e2eb895491ab235413b88d6812f0df46714095862e4924164809503de012c00f907b2446049404b82d519a5025e16382c9012e08f46354097806e031404b5223898a00dc8f2507b806e0c5c66b8d2b024a41ec037849323c5025618b84e1012a335c695907b824a013c16a803700de1a9c82582f7082e347c917840124a231b204ac4ab006e0c5c2629063244641ec02782d5006e1ab4037806d024a025434f80c518d5488e16382c9047d025e04b81dea0c70b1c1648cd3024a318c11f8c6098c703148314c47a4920b1c1648013002a005c0168047008a0ba40f784a909561384278824518c6311c66b8c0918c21314062922303b9311e6238c1f18262dac262832b009e077436c904b20e20bd2623c2c7059209146238b75018a0764911c6e10d86488a91ac5752469311e16a82c705920914106804f24a60da41be8c46a4a706b40cf924d0272494433286710bf631b46358c75067e04942eb89a6a4a3031404b81df249f0784664c4cf1a7d025e36c86e10d261b0c04b80ec98c70b1c1068be117822d94927832b009e0d9c0ef83950db2412c3c44c47981a33246238b8718c60b5403c804f018a492c8f9524f97c22e945e08baf178e2d945d582d5018a013c04081df24971a7c370491f876a06c43399249076219940cf924b05d212441dbc91f076e2c441de8924a49b19ac0d3840108a9492e17681f324920ed41a852498592491e27d805f03dd324664892471a6a176469552478bbe176c69f4c919912322c2eb8c90a48b0b241b18365095200740f752438a5e428a920c4d70692424a91fc01d014548f6095806ea47713140208333247345b40f0523789c60bc291ac5d70b3948ce36f87a30b3128fe51f827912b948c636086df23e548be16382c9245b037c2c88244a45714bc2a652298f42151a001c003000a0814384823495832c1c13c8ac0987b1e942b44c398e061f4a61bc575018a30dc119870d0e0a1b0c3d880eb04f6167261bc27704ea03ac3db859c9867161c11f4c2f854a29d2616c52521d51ac635886dc96df30bc0fb8b6e97e70cd41724b6f987213145b78c330082077c370873505ca0ccc61b4b6f987230f45f98c2d007a077c37086c301d630dc0928b6ea44f27644eb82a713d130f661c86650ce2101c61e8c370bf648962eb885aa44705b4076506381d6418c0ef52218ba60a2290fc32b09c6487602782f6a41300f49044c2fa42230ba8e5c041239548662778312a42b15fc06683eea42306b40cf813e985f30bc16489692422486428d9215186e4874619833516dd487661b82c912d219ac332819f034e101c2d4840117e6425c22a8127243725dc4ba845d12f948661648c2f12d2485e33286710c054856164921394ba25bc13a8a76a4230b246178969241f199433885fea41b1674905c7a30dbd482607592078d821b7c0f04c2d858e0b2406080c5047a30b2902c4cf0aea480e2ce92018f7247fe37181e0a3fb154c2b351d1886e47428fdc2c10c121e3a8fcca77054e29aa8fbc68722c307148b051f58e561f4a8c7c58f231d47ce01e81d8a3e3137482f51ef8cbe10a28f6c19d075d47ae298854ca3d3068c22c51938156464a8f3c113027146ae0e380a92356121a8f2c06f23c741e40f051e182ba187422a51df8d1616a42ff51dd8d1e17fa8edc68f225144fe89f82d0a3b30ad487851d78b9a09c28eac68f212d474e0e383c52345096e2de810b04b5474608285b508351b5e37186d6a397134417250e7a1ce3dc42ed9018a1cf175c2ef8f74a1cb43944e089a3086626d2872d0e521ce2d3a8e3d1c72395473e21d843912a947360b781711bd52c6e8e68b1b085e2c8422e8b2c963728142358b1aa39b10e42168b4908ba2d5a8e3c43b238d472e8e48b19087a267a8e4c42f0862269a8e3c439085a26e206ec5b50bc9036606e80d903654716217894ea3873fdc72b83791f99287e233846908b6287a8e0c3f30845457634081c3087a45728dfc2c702a206ca8dec151053d2d065a08b5f12860f145a14b41a37a0f6c1e38b40a37b25041e18930a2eb042c8ba519d856e467289ec1c92279247e1dc83d10792247a8ddc1cd21dd46e60e290cb0d0e42c439082d0a36f06e433d809b233d46d607980fb005546868d080baa3670fcc21351b189b216ba8d7c04d03d104c60338130a35b119c2368a20a3570e5c3a88784a35309a42e48242a34f034c11e51a5823a10a28ccc1130851293e05480a7149d46461f9866708a9460e17082df08a545de2188b48a2eb16f412c5101827e04f407d9032956f007c07f4ab38da21d52557c65d0cc22aa622b8a99834a0eba367c6c70d9d2a460d2845695071a6424e4a6587e6419a51dc6990e61279e0e6848c92f70b1c8c8490b8d8e1c94168485d8d1a122a42dc90b01ee0f4c559485982a606122dcc20722e90c2e880839681ef2acc51d897b156e16e410c8a911216279c54181c50142024404f885b230e2abc321868910ba2164053855322fa03dc35986b9153242c43d68481044a15a40f1845b22ee13fc554865f0cba19842d385ad02a640c422b835b09760fec27e830b0055) (ReplayFast.packedGroup 6 0x1e341f885250a52112465f92431955313e1638531189d494e37181daa49f0cac910524d8bbe142a924c28d00052eae5d58b4f178d49162718508a47341e48f95235807a00cc5b54b6f851a30fa04acb6f03e6025255ccab904f22b9a83ec0c71a4f0b1c164922f048a161c693407b80f201ec61f8b4f19551b563a086d496e3412c39782e48df314a437c90d0812b02545b89063898a134465d505d895215325b8cb6f012a2dc23a8c7510ecd335e08280dd194f41740974c47a3fa1bec3cc4b71a492311c66b8ca705a601045b88b82988f418c623804103c21b8439a907d05c94886027806ea31b176442d507d863e2e6283dc03d02464792831ccbb16fe138c16480330656013c0f086e10db61ab434c806f0a16047c677c5d312d20a2463e4ce9896216ba669c11f2441311e0208c46999f007c0f74c61858e0b246628c3318b9313e043820c988f0c7491c4c37808248e2609c4a903dd0c2e01a838307220ddc1854b71a0fa1eaa185c4e30656013c36c86e10db6412c35686990f1201bc0368509037e02a42ae830a969f0b1c3e6c53b011a083204ac09505ce2dbc9248095097a135c26e84db0592127c0f782c70942007410684a3003e09145a7804b0f9a34ac66982c7041a304c6288c4f00662dc40ef920b0f8d304e19580331a6a138c16a8b7103be1b64825878d0f1214a4292839506ce33f25b8c57518d52d3e5d08b9d17062e645b88b750a4a0b5427185750f1a1b640ed47cd858e083492487cd17422e745c18b9916e22dd429282d509c60c9c2eb857515072a0c28547cda49219c40d684290f9a30dc19486650ce217ec58c8417169e347c63680330806307c092907a972314943c64b4f8652138c285891fa4ba1e7a3e6ccd718c2337c01985750bae167490581de8d83174c1448c56883f00c40928c62821712a41b340f782da304a04acb6f123e311c176809524a60d2407b8671249206b42148317058e19940cf82c9199e042c20f8b6b17322e5427186c1174210049268b91212e105c06387cd0ba6169411f8b750afe13141f7850b0d321d623e6cb6b018e105c27187c916ea15fc1f787590e760bc41ca9245170e112c4d98b49087a2d123e4c2c7059230ca360c4e30982175c28587970f361d5c3d186c116ea48bc5c88417018e15cc1f746c1898248d220fc2d5123e311c17692530692333c07b83170cd619940cf81a7009e107c5a786c1183e2e9460d8c2909c613042eb850b0f2e412c3c482f7072a105c60b922f17f6425c2ba92630f1a115c28f90a48d83013c18b82c9006233a4092806f0d561b043b887cd0512049464890ed1a3e1f2491780c518d91f3601881250f9a497c9178c6318e933a602783171a5634d42718ce909821e7c2858c3783e232425a7d2530692107c02780f7062e19940cf8401249a425c5a78c3717b234ac67487430f120e549228cef06f608646974ce980620b24357806f02460a246444c378062013c092806f0d4e412c3ab8c371a3e105c0638c7f85ee125c1f74c3789c61e2417b8395082e4914674825b06ae10bc4dd4b4f8ce249240d684290592307c60d8c17082e2d3c2ef828917fd107e0278317058e199416486710ba617ec2d28401047e107c60f8c1b182e2fec2718417019a15fc17b89bd87de26e634e873e883f0c5c018841f1a5626262718713898a46340ef441f8062013c092806f0d561dc48768d1f18c631a2085cb6f249219940cf8cd71706302466980310216425c20f85a520c5107e924924d024a0b2412d85df051231fa12dc9bd08b62702085cb6f2492334c60481250062335c33881ad0852199416485fb19be13042eb89b91312266c2de810b081a0fa4917841f18c21dac3898c3704b5333e48f8c4705da03dc18b92490cd619940cf81a70ce2101c20185fb08aa425c927925719ae334c66f8ccf0982175c2b992610f724976371925aa4af067c3329097034e19ac22a86710bf60b2492b8d2b1a6a346c271857324ba498e260850b0f361e8c930c59708ce11845ad5257833e199484b81a70cd6115433885fb249206b421492571a3e105c5a786650ce217ec164925ca4af013c33286710bf649240d684290592495c6938417169e49761448c90a4b700cc0ef525789c613042eb850b0f2e412c3c482f7072a105c9228ce906ae26f42188b5aa49f067c3329097034e19ac22a86710bf606b42148b831732495c5ca40f78ce249240d68665033e047c09c8407080617ec92e924f173203dc5ca524f862e013c9278d2b0066496a927c033009e01bc35486db249e497e027806f0d4e412c27187cd05ee105c693525d8cca19c42fd925d19a5494e92481f306a102565b78095080e247c62381f3080606b40cf925303e204fa07bc0f71741497666b8cdf01ef175c07b525b83be496683c806ea4a7069c33584550cca494c1be839319de34bc297854d06d218fc01182b901fd495e5d08b910bae495620b8b4ea4a7199433885fb033e425c0d3866b08aa49240d68429059207c46488b4f12d231fc20b8c84969f2d3c22d8b48a4a310dc21e893499c724dc4718431128102565b7891f188e0bb40f9831716de492404a8c1b183e30245b5802f19c604ac0f88bfe99c7013c271806f0d4e412c17b8417182e100461487cd8982175c3e640958ce22dbc92481ad085202545ca8b8319c6))) (q (q (ReplayFast.packedGroup 6 0x472422f80f91415332e23d847f08fa0d0c92a8ccaa52f0e246734ab395660e5a94ad29518230df46085295880e32be1be838f195d4a2e2c3928981a6090a69ec05509d20bd234dc69d0d3533ee88485e897cb2f9469e837b19f52f96944928b17c94a2669e9288a52711fc23e848106ca0d8c01184b107fd34f623e84811a7a42dc5f2529188fa1204046853b06d54a3e2c382429a7b0e4c93e8d3ca51b0f3c4d7528b843234f2391c7230c554a261be8cfaa50f09c414447b781d61edc2cf528588f612041f1473188861dbc3985137a26e0b42896d12d0ad14a0e34382caa26f44dc39352818f461e6a93fc437153942ee17090baa4fb11f4240927b8a5e0d8a93cc68d225149de30e815d053d262e15582a91315451602f9144a4a30a04137524d8666130c9264ce3a4a2338a93ac6d903b917c62a684a90a5a14ac2f89266a4e7132c0ee527189de0c421f8d06b07e21d7e3ab86bc8e1b1d7c386526d93720faa931c5d7088149863088450a40f05ac832d06503c1430e29783669a57165c2a28506994b14ec1b44c6b85b2032c03b869298af138c195804f05e9308e1958fe497f713948d74bf789c60cac2854bd3867a15842844bc184ba09025d2c52503ba2e5686190ea96f3128424f839b06221c6e00e83668e170784157871b0db9167601c80331aa1112e066823524da0782001c003092a076c36c86ef0e0a1672001c23100061c2c36f81d887bf19940cf8baf17b2425c1ef840517a50f7e2688041191203342bf86d90dc21d5c39a925707de0b94225841707020c5c5e38bc1179a0e6c1ef49d78dce1b6a2cec231045e12640058204848b08349389207048a1344020859d03c21b8439a82e5193a1b0619a8b7c8b3b1b04268804105a6025416481e10dc21b0c39a82e50b3a09244eb80c501d6047c5bc82890bee2d3c69587ab17292d3e19983351731275e02084d103c21b8439a82e518360cd45b546c189a201045fd8c5903c21b8436187350d820b923a9c43f14411b060b782c901de31ac08f8c5718460a222cec19f034e1b02122c4d10082067c0d38ba5048a316463a81e10dc21b7c36187a30b3a1b060c18c848b3b1b0462c8bfb02de31645fd819f034e03bc2ce818313b1167608f82c9054e1672360cc59058e067c0d386c10306275a360c16f17f5167613a86c10b41091626880410b3a30a465280c5048a07822cec095058e0b242ce8c03169e2fdc930828d183e29641248bfe8b3b15d42688041012a0b24062875303c21b6437086df0e0a1b0c3d1823301d61674124811f0ba60a2463c4753818a15d426880410ea607825d2c4d100822ebc5d28bb717da03140f085750ea71b6437086df0e0a1b0c3d182350ea60aa42cf5207a4e2083490384d1008208549314c6b81de049c6354c8989a201040f04b7999120cd45bc5263975e2e945d980c503c21b8436180eb024e2f62903d27109a201041068215175e2e94062926317da481c939526389a2010493181e0a4e70b1c16480ed01d6058408f9274a4e308349399270a4eb0aec2d48288a4e708545dd5271980a47cc6498c5d180a031401e8244a4df133c2ba81e1046649b638286d8a4d70ddc5f352638aea1b8436f86c30f461d4c236859ea4c313449305257819a15fc1f84c4f824a01ba611c5f718d60ccc6364c0d801608d25a7cb4f189e30341bb8c22a1bb1cac3e2507f8d06179483ec7c51a4f1cac1684d1f8d060b42642c2c70592296452d82a513a9305e24b823288231a4c35e4229868e14720f3d04103cd0836114820d09a2133c63042458dc21b0c0b780ec841b0834619907f048a10443e48bec882330cc2084245a45e305c1228d1f190a010492b4c858f9234fa122cc850ba6437483e8041058e0b240f086d90dc21d5c361873501d603b4172816124be0914693856d0b0e0fbc21a8d34a1bb010416382c903c21b8436f86c30f4616742b6926304893216020922f059207dc0f086e10d8649ac0b0906b01de4374642526b858e0b2492f823ca4cb12ac251851c97ff07dc5ff4c17a45e305c02082151806078436f87a324d630a42b987c124c949ae16382c90b0e091401180170146067c0d38182a0fb030483e44118b2a48bc208526988ee0fba92bd25703c1499e269851ca0ff30cc5dd907f1809495e2b980c70db21b8436f87570d861e8c1f8906b08ca167a83fd07f042a324a83fc03d245e32d40f086e10d8605bc8354c498ae641fa619c2c70592469a4adc27704f6256a302c545208d083616382c9234e0832224c5d90b39083692b8449174a0b1c164820d186630a2106d22f182e0104169809509ca0b1c1648573047a08fc01184b1041a2fdc62486050f1a1494932c2191845498602081df0dc21cd41728c498666306a224d257008248bc0ef86d90dc21b0c39a844905ca0ccc68d8757018e15cc835846307e1112602081df0dc21cd416984490f562d92224c04103be1b843618449042248bc16382c918923144063858701da498412244498082077c37086c30892349c931c0c101da49860b0925e88931b84361809509ca0b1c16480c701da0584224824524bf005c01180a2889315b42c382d30db21d5c3c683f10a4a14a42248d432486340a92bd22f196a0b645dd809509ca0b1c164823d234e08fc0608023180a15b4258803d041a077c61f86d90eae) (ReplayFast.packedGroup 6 0x102298ec7d92516102a98dc019004a028a98cc2ff00c148fe009923ea61338e41958e54960b066c13749479b8e4c247b042278156089a44ac94b04ee251a402c80904ee201233cc679160921d644a827510e94c5e14f824296c3081c04745418a822d82462c43d087e226a44fc89f118a10ec40d51ad8d060b325b0d1ad16c115068d6854093df0a9c4f74b5396a64c6498b89bea63310f421b8b4ca62f10bc4db531589e60c5297ec5870481422e97e8a8096031a043418b00959b00bc0188dea930f261c13b899895832b345604fdd8066422c0ec4ed3809e01347694db59fba4c5419e83231b694c566e883251fc53f766e38fdd0656400a50dc46908b6286a989c1c9037a070c4a54fb39f66374a988c9e113c611744f452eb88ee4baa987d30f06660cfc6cb530f9efe0cd46d1530d9f463df419b8da0a5574aac6e38fc3063e3f72985cdc71f860cdc801530982463a8a980d1a521c9471e26a929095ab127c98040218042007400981eb206a01824fecb0913fa0aa456a50e5a38e4392983cfa31f120cac6d04239823208e2324d2e10c914c162728ed293f7265c0db89fa95db09ec4b7493f927e0f3c1dd8aeca607134c94853018942156a97fc9cb055628f297ec9e5054a29c297dd1d107d2478297cc40b082616142d752f785c20b6c204411d823a164413852f5866e356a979c7690e51219621989729013202413c8864a5e31c7c39452ef80420c42976c4ab0962156a1fac3f5084d4bae2da91faa5d30fa48e852e7808603fa972c1d303ae09aa948c4eb0a39448e019908b24b53a5e2ac92909d23448c0964d6d9d223a5c18f8d6ca5c70fe495650819eda42047a3411b884e108c08d8310a5c30b8416e84228b23075c170859109754b7e28d8602a57309dc95c4649a06e10a22f5c3f521ad179e2f586490bcd4b761fa8422994f0e4c71745e5994e179296dc11d04e1393672485d91c994b660cc8454959b09ec13a8acca5af068c13842598206096234bc6a90d2d4b562da841ca1d31a142434dd9a1d23762367c43b087a2b9a097c6cf025d1886310878ea5a715c43c652d189d20be2967c03324b60cac027908aa59b047413741e783ce1b621e0c90907822a5a6ebcdd71f9e0c7c7f342b7856e1902914d2290db9408e0cd842880b706ec155805a9fcb3ecc6e98db9063636ba7d9cfe51f660ca47e64fe5863e0cd47f24b5396be27142188b5299f71f641384aef8d0233ea49fcb0107722bba497c92f077224fa6eccdd1204636aa6ddcdbb1bb20c746d852cb87e61022964c5b70206420a963c681038610f424352c58dd61d0484752c386fe0e5a8a8c43722a14b061ee8490a24b449424352bf8dca03fa95ec32b066e3eca95dc5d9202d33ee21c8cfb090d4ae62db85e8a213442424352518f7e1e9a387c70f24a14a9e3138ddaa4a31ef42f2405783a6015a8f1c03323c5112e2bf844a8df30b5c37c4cd7886e335a05fc1bf017d08e625b82388893130422443df841a0f7a337c4c70cdd2f4e25f8bd2861713241854c63807a318a8d5c3c52355311e2a98c46a36f0f4c8db515f8d0e457a8b2c1c522c9493627592a6a44713949265195858a488a8bec0ab23293f7e0e2917c823304647ef514f822249422cec0410b3921660dd914e8f57073442c42d385a61eaa818c47d20614ade03c92b58a4a080a5f9c4cd17e546962e791a4a56713ac2768674a563135c82f42598b6e0962957c3f3255b054c22a52aba5560cc41928faea55736d418c8daaa553068c0cd818086d714cc1b552a78a56134c25d52a589e60c42951c05903654a861e483cd079624fa7efc1eb04dd322e9518c8b1fbe0cac9504c8ba546322c6d483231b594a8e9528fdf25464a82952cc8b1b4d4a8e7ef833d1f594a869508fc49fbf0cc419b831f1fbd4a8619e83251f61322e6458dc9063a36ca645c32f063236da001c09519163134636828d0492000a8f1d1e300d10f7e1ef8bbaa53f463c121480f838204ba406c80d101e12ea94ec1bb038a07044675207885e481a94dc8b70862231294cca57014e250294bc2a513c54a5615289dea523155c25d439981520f1c2a88398a4ff1984334863aa4ab1a2c2fd49c184ee09d44e052078d0203728ffc78b0e5642624dac1251369472623d847f08fa284c22d8a14a0cb101c0c04d47882e4852683c58507fd33ce2c385ae99db00f48324ccb88ca2852657c00105c931c662b87410dc12c9e593879e98ab00f49034c4b807a0782622c03d01d52fe60198bf898771abc3a14bf9809a47925c8cb9124fe25da5c8c42f087a25ca5c5c25d047d2d7626d905e963312fc5c8454188b62d72283c5410a0d19be31185968cc7198c5f28b8b0cde0e4c6138b1917f24a4c6924b1988fe120427284e316312fe623e8481098a2fe461d851f06c5310e01180fe98770b64377878d21d615fc2b9828b18e24a2c6a34c11809a1f2a5fcc039098a49d2337c66325222fe49488be5098a11f4240929306ca0d8c625801d0a3e12a416c90bf188a138c33786d90f1a15cc1c78c55080e310a5c5d27d0cc52c9e26291fe9643034c07f4a3b94760b9258cccdd222a30ea337c03903bd198e6089295195e0df45f28d070cc62c642eb8cf28cc7198c33785fa96332f94679840319da4a5c6658b19067e2e2a58cc47b08fe11f45908b271632)) (q (ReplayFast.packedGroup 6 0x228c458939d116d497616d84ff097a4f3423b8473076a2f6c5cb804520be0d4492e836f19e2490c04490c307f60fcc17f802b1162279c051525d9a3a4fa492e8760a80f412c3ab923727d23342a02c52d0a5e1142a01d3e127d150063718774a7ff14bc25d53fd9a622e7c9e693f308ee11cc2eb844127f749743ba53ed87024fb29fcc61127ef1a3431f53f5807241a2040c47908ea02042948358966f11e423a847708e62d1417d8b36a7e70cf419c8b96897b4fbc26b84db097a0e1c69d83391a614fc602280a2897b4f349f793f1070e136c25e8d3124c61dd437190c7173d4fc69f784d709b60e1c69d526388ee11cc93153ef87020e1c9f6ccc1071208645de53eb87020e1c66053e98ae611d423b83eaa7cf110c027876d20960bca9f2c69d27ad4f8e23b8473024a110c9eb93e18eae1db29efc9b927ad4f763b8873ea7b7020c04483aea46f11e423b9236a7b31dc422153d788ea11dc06383eca7ab08645f753d3a096487a9e8c19b08494f3e02782f2a79b0e245f78219070e35129e5c6ef00fe08140a4869280d34e4416781c100d14f262bf82328a1b177c19f850ca78f49743a153c58d1e43ea9e1c625098e151a9bcc0ab26f1329616485c50ce902360468ca4a77f017c9df51eda3da12329e0c1cf0919407e80f81eea77f13ec18853bd8b9610a29ddc85b10cb10fc43253b9a31e08fa901c4cf24051636236846113c116262c685890ce94ede26d82eca76b160c2c08674a147428c29dc61b0a760a7a87ac0ab21e94ece32a85e8a76317042df84baa75f0b440c987250d8e04c29d6c5530f314ca62a49328a757170c8ef53a98aa20f1c2b3513f838a44fa9d3c5b5086e17a2142c28522a94e962e185faa7470bec3ed81ab076144fe89f80bca5ab041421b92d48d930bec1a84131837e04c228ac6c926ad143e287851499231a1464845158a2a42a29d0c68b0c754e7e32a85689923071c1ed8486899309ec84c40739922216a038c4c90a8d0006039800100e14e76347939b87ba122a9ccc4f70ce94e5e959851c878343540c043bf87824e5c47f83bf12014e5e1ec83c7150d0f061e08a8ea72b07149b34d078826341c20553938aa6289a9c8c1c5059d1bee2a982250df6289a9c7c5530ace1bec1124a278cfe289a9bcc55523264de41124c3988f20b142aa8c3904494e3689f80ba92270714489538b89de1472977c4af25dd4e2607c8182a70f154407753858a6e0d8a9c1c42919c54e062d48642a6b319fc1ea9358a6ff07c4138537d812208729bdc5a924a94de638f8700a2b7073c347849081df1a1c8ad82ca81d303bc00280e8a497013492581d8a6b7068c0d5808e95a3136c2a649f793ee2b441548af2944b0a9c5124c49898e3122264c53f099119e634086789ecf06fc7b343f58b8e0fd2580c67f1601096613c8258a5bb171c96e4bf3806a2fca971c61525c517ae2e385eaa59b173c9664ab388f22aca2f8c4d30be1467e1e9919ea1d34d6c87452a587424a92725c38b06e23842722ce4b1c8a0e0c1c583711c554dde9bb937907060e2c70653799c260e447a153779eca3d2c1c28e18a5370dc47a04e9183863a427dec38f0702384a40dcfbd2536206a7decfbd102610dc4584fbd887a10bc4064e459c8a0dcc1c28fbc9c8b38cc1b68e44823b047483353759f864dce1c78e4689d713ac2ad537185f646929b7c1db241616829b6c6690cda10ac9b5c1a308a938fe1ba8e3e82bf022c227815ea6d319fc66b5355a6aa2c0a9b1d36326ad349e69387aea61f0e2c1b88e40a61b4c3c9865367a6c645029b2cd53063a35727f4c337063e3fa29b1d13326a54d8688c90c2a11b01548465079a0f207628b6cc8909a201048b64fcf898a132c2688fcea6bf15d42cf535d8ae6167a1e4c3c90796230a7e9cfd31b46365c1978d9c9fa73f4c19e83371ef53f4e7bf83311f39260613b89809597013c0268df8899313247e949fb959627ea9adc68522592b961e783cb15c92aee13c8aba93db38641b98f5a912b22544f65313838209ec9ab49fba62627ea489c68312260b4244ac27b11294d6687485052259289e2828568938307240e08812930b2704513827b130921d60e081bb129920164028874a6af1a1c168535595ee10dc4cb480988524392402c80504f620229a9c6870acd4d4618f8e3aa69f1a14898534d887a10fc572509b83921a24243909b22794d2e3d48562a6931a1c2b15347824a39aa9a2c6870ac64d0e8999140a683282421e894ca67f0b7416d834e95bf0b7416d834c95974c4c0e081bb12a1103e06f840e93db27b413a8954944f2704565487590ea20724f9ca27054e0aac4f94a27944e0a9456f52c1839e4b0299ec4d919e54cee473891ca673068c0d5808f20654cde299839d06c5192e0a9864aa1bf437c1be8393071e3ef2489d0dd0bcd23a602a81e891cf239c47482a912254cd60cd90968cf31a0c33c53338c924392473c2a70556239a59fc3bd167d3d9e0e081b711d13d8e7b185d71ecd4cc67b0932fa00e1764801532d8a561532995c1c9090d4ca62a584baa64f216c47e827b11a54b4613b8a28a04723f442d827711f124468118490921f015496848d59222235413d8279121d244648d88e304ea2442992c90d05562392991c199092129562188a54a64310f421b8a5299c7047c671531f81aa) (ReplayFast.packedGroup 6 0xed422c8922863323b48b8847508e60c8c1d388ed02ae0ed418c858528190c661da847522e211cc19188bf117a23b418c8e97076206ac1b88157281a4ef420083fb27d50c660ab847508e60ed426e84d506320d2c58e4371a2e211cc23a8323117a22fc4768157076a0dc41d494090756161474b43a988e60c8c8b8847511da0e9e17d8b36864723b41da832307e6501a191c8ed22e20c8c0d283a923220e9a191c35b11da45c40ab8473076a0c8c23886690b060ec417d83c905be055c25d83fb09ba4faa238c3b511da11c417d83b107e64db2238c47102ae23b449583b506460d6c16f893d09761374492493d8032129c17689249257161422a81a3034e2cd49da492591da055c23883f308aa068c0d38b35276a249426c93ea924b23b41da83b105f60c8c1ad82df22e211cc1e484ba91db45c4458c47708e64fca454c4d90a99228e30a84bb06b6115a37bd1f3007a031437b477588ea11dc57a827b136518762c18585255905760ae861d053917e62e187da897b0b44226d0dd0bc510ae49283d316490e9e0d881ab08e20ed433a842b05ba0c1c1d382fb08e60f241b88614885710ac22683aa8647156418383b086330c64197832319510fee16f84d927fd0dc60ab84d909ba0dc467f836d1981055e1da815709160fec0ab8b59076a197c25e437186e20e0c65644bd991e46ca22cc6610cbe4e8a1fdc47908ee0fec59983d312550fee1fd815716b212f41da885d25ee122c4f3848d155e06640ce835b21420ec423b8459079a0f4c58b88b522a5116623b893908da23b21fdc157076a1984245415787f6055c20443fb82ae17e41da834d05c211642fc8b59097a11dc23983b505f60bf4458861507f23a5c25d835b1551055e22c85f916b212f423b8473076a0b6c0ab877505f60bfc45883fb07f20ba40158e9706ba02b41d7477585b611dc23983f311620fec1fc82e91d2e2a441d8835d1145055e22c85f9062e2d643ba84bd279a11e423b83b511520d140ab8b971a3a4fb466a4157a79a055c3ac86db27d22e4c30cc4cf218d055e23b8473076a11642fc84bd0eea2d649e688a9068a503418b873b0ede110422185d30bb6055c2ac84ed07622d340d583d32705055e23b847311620d1416d86150c320ba423b847311620d1416d831708f20d6c1ae84bb02ae012c17981f71901055e23b847311620b6c0158157214122a616d831708ee11cc6968351173634849f182fb05fe0bf461088b10c2a011ca03845506ba2b0a22cc5f916b212f423c847708e62cc445388a9127a2b941f982e908b20c0430a845095cb24f423c84731152229c23b8b310bf22d6425e83f305d2116418183010c2a11540458ac382ae00aa49ecb5908e611e423b92cb166111661f992dd2382109433385cb034640dc25d836108b117e623c84730bf22c4449e8ac306420cec5c24ac399aa0c945cb493d88e611e42fc8b11127a1dd42778d2d06762e6a49ec47308f217e458884bd0622004c176893c8bf32d642fc83f308ee11cc58a847708e649722fcc47708e617e4931493d927a32e41988b96927b0cec1968b808bf32d641da940d0bf219b433483a523d2109a2fcc3b5281a0c1c16e8b59097a17e430a801905da10222fccb59076a503c0d583af06ba045ca06830905ba1dd425e93cd0bf2348469693e90d3a1ccc49e8b9b0676504a49ec775279a11cc49e8cbd11361334172802d005517e61da940d281e108423881ad0cea06ac1d78113060e0b7483384bd08e6504495089a31586147459290c10bf22b94594922b04ea2c7aa09c4730226268c849905f255e2824492809b17b62e9c0928b66a82311cc1e4540f876a503418382dd16b212f423984270cce171ca0783af06b612ec00c82ed113624f41da940d060e12f421385c30a39503e0d283a708b150362128423035619b41d8540b8d1e45c25a3c47708ea2d1c1e98932991f066c2464b5988ea11dc1da8b59191e502c42e8b4aa8170ed45ac847708ea323c57a8775279a19640c68b4713ce284c15586232689323ea0583b516b2323c17d847908ea503442e8b3ca81b11e4a0583b516b2323c17d847513ce11b45074c8f88f211d44f38c8f0922461432f8661085206ac1d88a0f08da2cf2647c19b0852197c2454b1f8a8a323a49ec7752819248e49e8923163d24f61e683cb12795036696832d1979502e23a940b0796248e1e98922a81711d458f83cd12792d66239847512760f4c5ac540987560eb433681ab08552a461d583ad0cd22a42a03c45108a619a454c461988b206941d646158c2a186425d53fd899e189c9ae53f3926a0f4c5a6431999b20c6465e53ed809e4fa49edc9b905e5498e58a925d879a24d259bcb59163a0f6449d4b358cda0e9421543c98792226a452c4ed0b8e12ea3bac38727e64fb49fe83890ee9228e057802a8eeb0b6c25e93cd076a49742eb92630eda1d5c9f48775081a2f54a03804721262cdca0288a505fe0bec17e88a309761854850845101a2022c01548a5966a429422884530cce068c2134775a79a497493187750dc6175c27f84bd076a229492d8b66914b0b6c022905f06a2229459b83fb07f20fcc59a82ff1d2e4f6c0154b3588f211dc2398b35166247b6347848a966f11e423a9243166e122c330868f23da2cea452c47908ea228c17d83f31149228e23c847708e6)))) (q (q (q (ReplayFast.packedGroup 6 0x20a2855c0a71123071c05d4839812202ea3f8c7f1105232fc23088888fe3224441c91b70fe1413e28d933e9c6712dc25282db05c216bc2044d358cfe037200dc02905b6006c17080ff081534be16f82e124c134ae2a8934e9a37170c9704cfd88724d62677c2dd05c233a60898424998b068c0cd8182997f054c8c14cbba51e1f6406d905a996b072c8df4cab8556489a617cc2f244d327664e843f087225da64eca8d087a25ba649c39b2185323e159911c96c305645b04c8187220de467e452b8a5614b433a4b6396c64dd41c48e2e95bb0c0408ec5cf023928962e291de93fb1a2c30149f193fa28944f882ab15b928961528a2498fb12846744c6181be419a62ec3771ead30fe347914c9877298c4bc82751501306e08b8b36981b19b4330860286bf02b41af4c05955a0f444844bd9a576404a5ddc65f084d2dfe0be92e696df0b7418085eb09752d8e1c0937296b316141fd4b47851a3034102435f86be0eba59ec7d920e92cee04d89d89673044c59bc5c3084d0e5e1cb875108352cd61e991fc9667173c96d4b258256488258fc04d24792c5e936921e958713ec0f8907503dd1b161cd93be8a0f4f6439f449d98764882035c41709c60b542eb857300d6002417b873f20961cec3d18797093a141c2cb410b96f20e6c1768013002a042c18840938ae6480a035c57309c6131c20b85d707de1d643ab86990f6234aa008c125018e0b6401b804f0652105c561849705ee1d0c36286af0022039c049806a958704940638037009e105c1f78ac30ec12bae1cd831095cb0d241f34ad5809e0ca420b93db07d92b0e36286af01ce026c0354aaf872a315a554c1cf02220a0409f42858b8a0a1254ac1b901364602548c55307a6413c8654a2b854a450a507c27526c526b686785ae924b249464e89ad042e34ba4d6c925193a0e4c10a8bd8924b067c0d382a3124a306c0c1816f135a0a8c33582c70cca067c4e589d9212e19044f1853f03921a2484583cf0aa644c24d6c92518360a8c163819f034e060c0b79226927b19ac332863e924b24940078407124a003c49e8d3527fa133c4d5d2530f7124f62018d1a9257134c2a64925871a34bc1c7821917b1242e23f91968c0b19ec302485589461532421c3c726cd10862108314907f2b044e243f1818e315424a83f08fd319fc39287270f7e1ea49cf85e885870b0c08186d087730ee44df83bb13590ee61dc928c8d63067c0d681388d2742ac8be457984320612293c5c50c050a3e21d84868467154c3428c9107b644b2116c1c1121508ae1c483871c6507fe06693c882cf13140ed40c995aa4cb204ec52f06d101ee2888517097501c601c81e10d620272034c069261e3fac1bf8e4680d3401472b83731fed014e25a84a70a99014625484a10a39003e04a8b63058e0af4164892b001e28ac52c8a6910860924129825103ca31f40fb906316fe23ec53881db0066071405393570aa646e434386d90e521c840cb878f0a4e4f2a007c92b00a22eec01c800e80a3084410a8924801f24ac163800f051a30fc3e68213042232ac65f837f1775003e00782c9057a02545b1892b00a631f4649820f042a085c61f8bbb197e0a5403d912b218a1b6437082210d5a014412981e50d26211c0fb8cbb16fe21542af91f500d1014610a8bbb00f60254164883f24962dfa007c2c9057a02545b1892b00a631f4028800f045608b451480711926083c10a8217187e2eec65f81ff099644ac36c878d09ca07dc65d40719256033465a82c90456296c335866505460a341538c3f14ce084c202863c80a709240ec8a2914b61b64820870511f2298c0e280a70aa61a1c02982330012052406481e9032e1b4427387290fa60a3c9c84053814e071424b860b0af207a432d878f0fa6014c3f44051925602545b182bd0592301412280c500f601c4662816718fa09248f98a2914b620fc36c86930e0a014c02888f914c608cc0e285530d0e182c2bc878f0cb61f4c3f4c7210dfe1b449c882910445059e4958c050fd203942fb8c63197503960d6819f059204e4144407192563014062824516c6025416382bd0b2a133c2ba877f0db21b8436f86dd0dde1c1436187a30f4208cc124825304a231f43f480e502c205ac0b381631926083c10b82bb187e32fc30f82950a4a4adc03885990442087c33f90828fd3091403d892b180a031404a82c9023e0a240fb85d319762dfc272924b0e26019c3f4492b858e0b2462e8c61245a08348d3823f196a00e4602856d0f22047c6779202924b2dbc649450989ca1422491c2e307024272476c1c1038a237a45ec4cf24024d72458c4db24551c8e262925b23162fda0f3c1e703b9194e0e781388ac718ac3288562897b054c0e6818288e3029c8d0442b8b86108a1a5c5ab0b4a12ea18cc4ef0619055e2158157076a4fbc18c848d03321004238431988f20c6423a83b508562bac0ab85950ca6063432693c113ce122c4d58a0f0d1e1a3459d8b3906962cf2238c4550cba122a215c31908e611e454a43c987e64dac8d943a982b62b0a1d3c1130647072c09c431986320e9c1da8459064611cc950842a874f0c8c45843718c6622a21a5c27b05560d2c39191ac86470c8c18c868d0cba055c1da8aaf091a0d6c0cc88a908aa10049f5432386462d1a1a5c1570b2a195c0c6864d0ac212f2191c31908ea) (ReplayFast.packedGroup 6 0x22d4453824e82931c84858818f106e088c03f822503ae07540a1829904a61f7c3f682a702920a4c8628d7c84a7075c0e98b330e4242c40c78837044a0b1433e81910f1e139c0ea8143053221644378881102e16dc12982a71afa3c1401980670e25216639090b1031e20dc11181d703aa050c14c824f07b20f1c1ed8859114e21e4364887a914f0a9c1498d7d1e0a02dc2b08e0304323c1a42cc1d703a62ccc0ea81430532226c453887f10da0bec15382930b6e3bfc6be87231e09093e39387a90e521ae441b81d526a6413c7ef418b908a217c0c5883703ae074c0ea867d197e1f9c4268853038a4e4423b85530e521c8485888590286093c14c826b1e1a210242cc8370fce029c16281d703a6433c7dc81968317217c0eb81d3166621146178859031619f465f82cf0e42093e85881d703aa050c14c8837058a1f9c41e88531082432c2a9860905261e3c3cc824f1de930be0eb81d310be32fc62d8c3118f6092441e485990be21140eb81d3166632fc61781bb10b21ca439090b1219f20dc16281d70fce20f442980a70aa6065c1128251049a3bd2617c845197e19f40eb81d3166620dc3f3883d10a620849c88553185e1c8412b91fb1081095e39090b10e520b1405381c50f32095c0cb46c987ba1b22862c033249532fe65f8c2f0556208261bc1d703a630da64dc157193527064e0888b0386201a846c1cb2711420e2bf9249089541f60eb81d303aa0a6c14c866725ad413e29f937c9fab4c6c10e4fb9820209a27d9c1d703a62ccc25c84a7096a12bc885870910353ebe2d486009e1b16c48fd4e338d0a154487991d29823074c6084d2f852a094412990829a574d2489992829a370ffc2064cef838a4d5a65fc84510be0a9c4204cab8a8a12ce0e284b28c0b0f4c3024c3785061c22617c1d703aa0acc4254c11850e146c0fc4adf839a060254ac1e9092e08c2489c01b0b52199c287925491d302248b148db965228242328b1c91971394262850a919319b433085fa9177170427e48b9a55622ec45c832d063636ca463c20f05412306274908c917722e46d383211b5122e6194833b066a3eb2459c2a9150922be70f816d1d0522860de81bb037224621f8c16b07e12146343913690870f4c1dd88da907720ec6cb832b1efd20ee18f831d1b4514560e08515101d12de34484b6906b0c5c1f346938aa61a4c9a9481d8aa62072417c68f07cd20b6334863e903f1a3c96f481d83c6089240ac5c504dd204610891bc901b199c31f48059c620df47dd46978d2e01ba400c55320a11fe613b9098896f47fc99544ad83864492252c3c31a550b8615c82dd8432061a02dc1c7215d00a613d805a803700a400d8d1b10b60b7400d8cef087a200216ec2dd05c2006c212819b25c2197c84b885085b7187c2d7401b85b6006c3fc885085b7201425684b7094a0b6c170842f101a20d420485af1a5e117c460480d900a10b4256880d209e20b2406d2f70b522014216846b11412016256801b05b60b8441784090ff222cc40285a908d622ea402c4ad105e006c3fc88b305c20b6c20484b7094a16bc697845f115d1fe617082db081212dc2528804895b12b400d44b38aa2210a256c2db05c203e4205401b895a12cc459801b24f21fe2259c01b0966205493c8e32896732fc16d82e10812476c2d4883a895b0b6c1708483081212b4218881d003616a465f881f08ba2042256c2e105b6102425b84a5096612b4406843d1172006c2d48cbf117611744574815902a10dc463481d885e10c440e48bf87660f8a11ac57f046905fe0e590fd02fd228682788a0915b43b420b80cd0afe4f841f74899850e04f2446c6870ad121c61e98a949023204421888be812700e40494857835219d2384c5c504d51c1e12481ff0e0e1b9c4444235819a0a3411a870921a1212e0a882988daf132c29186d703c120ee4648461117d20666558c2e85bf470c16f8fb906fe38ba266c4cd1f720df47174805891e4f142d747f9a5ee12dc25291db0b5d0b7e1bb82de899b0dd41c78e4085bf0e44720402985be1fe412382db05ba13346ec81f303ee12dc0148857063e3d1c767824904823c323fcc2df05b60b742668dd903e6215c019831f1d9e22244eb81d885bf0b6c16e8faf05be3f54266837706f23ecc10c8e388fe307bc0fc44cd899a212a3f2c6670cba17fa266c7f105ba0b6c1a784cd023e0c5c0f982dd10ae3b4c019925903b1133616e82db069e146c3fc8805048e0b7416d834f15be1fe427f81f3099a1f941ee83b5062e215c7698fdd0d0e00cc0ec86d90dc24104356806f04f620ec45685530ad21eb43d2871f21620e6444490f48ff30b7416d834f03e607dc266868715be0ed418b82df1b1e3b047a38f591ea23b4c01a84e909a20de41bb81e7182207148c044cd85ba0b6c1a784ff062e1fe43f888711032146c0fb88cb04f6244c7a384cd186d21c616e82db069e1f943fc84ff0fe2071428d8aa9119621c4341827720fa4ae242bc2db05be36ac6de837706f2374c10c8d5a8fcb215c4288adf076a1a143f2932b0fe11f963428adf05ba0b6c1a784ff076a1e1481c87a90ad215942a78553076a0b6c16e82df07c60ecc3f280a5038e02ec1bf83911f71222627488e89053199c31e47f18fe222644448829111922263f888991a5e116c44448299a5e222434684632252)) (q (ReplayFast.packedGroup 6 0x218602e92a290b30dec7c94857a4860da429b864089931e2c39584c8909f02bc015484d82a642321d2c52f09b613bc1a282ed00260054188831306d20e9440b86150cea147434588b09093135c022834505d9171e21191a50b8e0902224c4cf13561122420c04124b2322236ac6d505e920f625784f109de20e6030802a8aab0a0495f42278aaa089a419d097033646ca418c1bf00ce448451348278572061a412d2c51111208e0188c4e89e713cc9cc43fd87fa161c070401b80364ca203dc01b00f50d2e00d834a9037006c45146158036185240bc01b11490ea600d83a8900f006c848450f8036143a401c01b27611ffe00d912e8ffb006c99c45b9803616e2010c01b00411fee00d8e968ff3006c92640f1803603c23fbc01b23691fd600d910080af006c02b47f3803643020a0c01b02811fbe00d90a88fdb006c81a47eb803640ca3f1c01b206d00ae00d802a8977006c25d47e19722216a25ac01b20c214e41a544a78972129c25a84af10351f7e01e920485670acc07f47bda0b60aea3c7c1a710ad1a2633d919e8ca3071416846098aa62232147c1c3051d181e1da89228bf3017c56145bd8c2218ea083c4b9020d108627b842089cf1314625435f839223b214ac08927e1095e2ab835e82170d0c085425582ae3052129c157196509460ab8b8e849f055c687424d82ae319a11cc157179d07f60ab8d1283cb055c672419182ae34220c7c1571a31062e0ab8ccc8287055c68541078b9208e205fc3d7017d040605793188173040405c9279028504064228143106e213c3f3885303920f6c0808553049e4d5c1398fb3107a09d43fc87ff10b63044424842d27562132080c1c7106e154c05381d507b632449a787850a7e40e441c821c817320843f38101020e02e442981b9106e154c8a081430d1a45c412741498d1a429a080c107037220dc053814301721a340eb81d5221a1e3c44781490432190c320917f0b2a181c308888708ea0404431818b0b52224a0c5c88708ea20dc2a982c50cfe4b2424788068203075c0e98b33020230dc135914f110a1f0c4498273100e10dc69a4149837220dc0ea821d0a7e21c404d83d30c9a19fc1288893186e218a084c53f10e1041e0eb81d50286443442082a5108902e6422882103ae07540a1910d01720a9442040b9832202e408384691045041e05c81d703aa050c886810708d22092083c8370292075c0e9818f1d6a062c14a8293106e02e40848473058a079411281070e021bfc0cb82550cb5079605c85f9106d063e0c588370172042410f81fd0b7a063c89e872903ae20dc0f2810908e60b140cb8103049a3bd4129853f03ee3c146be84c50ca2478a129c1d51fa907f641b821f044211cc1628293020e34ba084c1c9037a209a083c6890d0a223a05cc19110da062c41b81d703aa050c886887f03fa20c412981470fc220dc162888b0fea22844618a2b014e47dc394815707b21b3435c819702e602e40818109020e00c434b425381361fd20c8c2570fea095c445883103ae07540a1910d10fe062c41b81d301364c6c6fa8221118606445154101828620dc16281d703a6065c080825284af139c0c7c1d703aa050c886878f0d12063c30483d122c2026c1c982568f1f21dc0a388268ca30f4434491610136095a304c609028e1f8a304c1d703aa050c88687ec89cf20dc27385f9814e11a43f142578392095c41b44e789ce14fc41b85bd039211a412bc257106516f6234882689cf30dc23981d703a62ccc0a18837058a45fc321827104d6453c2ca810104e6270435187210f7a44f444292071125095e2a983cf26cd094e8bf827084a320dc05382c503ae074c6fa8e0304a246820c5c18b04a6222c41888370fea230c86590b31455094e41b81d504a61fbc413888f014e06e434290cb07b61c0485886b90f4a02ec82791fc84a720dc0ea81c908d21f8c41980a70aa6432c1ed870121621ae43d280bb209e4d4a0c5c1d703aa050c8868837104a21fc43b81bd0fda029c440855321960f6c380824f0d7244f40b880ba8287050c0c588cd0ffa225c41b85530d0e09cc0e2819105a1050e4228143038a1f9a0a1c8450cfa062c13981d703aa0b440a186070ca2182414d88810fda06461e9824e8287211433e818b04e60b440fb814305020a1c41e825303221f9a129c149106d064642987210cfa20dc162824f02ae1e3c12b85b70b7a216445b4143908a19f40c5827305a21c840fb88370286064412988530aa620dc053827305a21ca4162824f09ce055c1ec83c70506065c401886710d2040408285f910d5139e41b80a70e421ca416281d703a6093c0ab83d9078e0f6c3c781970b620404138887310ce21a443685b50d9221aa129c83703ae074c3fb87eb0aa62ccc83e8c370fe61fb497587fa8323211433e818b04e60b440a1872903ee06443f382d10e4220dc1628253049e055c12b878e84a720dc05382d10e520b1440b8103032e4654239847702ae22ac46188b5227e1b24033889c832320dc16286590aa61fdc40b80a70206065a0a1c837028605262a988528287075c0ea8143053206440c787212162211433e818b03ee20dc162822504461e3c273814904a616f42da8cbf10c20a4c6be91af13ae1f7a430c861186e220a3efc03303b1094e39090b1031e20dc11181d703aa050c14c87f310fa) (ReplayFast.packedGroup 6 0x3c1e2e584fc822f045c78350b3858e06ca854c5a927410c866cc83211b413b16181802a9c97013c0268ec491830b5446049ed9c9627b2853c4dd05d9174627685d092af22344ab509180c2201a55ccab9134e25fc13b898e958f276c2348a8c95732ae413a827b158d42364cb934d160526a64d4894d08ca2682841c43913353bb62e6826c9a933524776507d8b9a09c2830c19f035a04da783c3f70849295e4b1932114ad17a633f85e88c2f13543178b6885430a8430b8f06a0b3135457c85aea0af19b433085fea09f185c30d807a98c3318483a48178a7a205a81ec617054140de19a833b1e853f563338fd4a06b3d0c2ec8fc8a067200c2fd501f8ce206b440489249fab14f42e64fb98b8207ba59ecb3d20cd396672a85d91cb13ece03583129f1f2efc86f4ccf999e09027c2c5cd0ce938a67149365066e4d42714ce291c620cac6a845c78312171a070c0e100553ce629686170975242e48585cb097523e647e88d304ea23e2692d3091ab52afe55f8d2516053c360e188d69e0f186c25d4f059a6635bc0938dd297b3439c5ec4d49a1c235240938d5a9de338641bd8e109ddb43846a64ce39c2a175c70b45cd8b9a172425d48bd99c622f275ac3a908ad260e2db89829d2f0f3c74b45378a6e19d274bc3d1125d3a46748828e8c6f0cfc1938d528c6318c431b86749a4b09e44cb4d199a4a04ac68c4e039b0a3cb419a8f369baf380c6eb8fab0bb63e8a6ebc5d90bbe3e9a520ca4104ea259a680cd011c3d0c766eb92bd1b5e0c746dc4d0186fa3e3a2fec8030bf920ee41d8d011eed39367268e129c5f395497a8e2e9c073cf479c85d71e6d37d627e87ee9a6b0b5416b8f849a6704ac0918eaa9a4b35940938da09a33048c7424d159b0a4d1c79b4a2b83c6025451582670a5612ea49fc27b127d344e77683751de1343e0d2819d0305342e333865d0bf934262728ec49a033e2c19b8d98847708ec25d4ce790061fca672c63315f1337627c81ee99a7034c0154ccda51e08fc08a8c7e99871fbc31d4cbf900e060a65ac4010849082e11b820b005532ce13b885a994b327442d408b811606ca578c08f00552b06104853c930f1854228483f9582261c41f4ac995e209d45644c7f902a09bc276851c98f718a4313900c98cf19ac22b4c5b8996133c7594c4fa3c21f32622c7e3084930de9ee84408237170c08d49239246216a618c34b136930be515824081273e6470f80931f41309e7fe8f1b1de63e6c11a8fea953b185422b456b8fb215ac85d4923924610e42198a9c88bb11ac22e8a06982b368418f8f889823022c1b44bf19e86049c74744c989924b1a5f5c1cf022204fa5f2cda5016e3e824d9c42f087a26ca5eec39b22292f46027832b17a12f5e260903c97a3048c018806e979f1c1438a4bcba3ae04541ff4bbf86ce0d9429b845490c306cc4038bbe80d701ac430455580d61552279c06b09e50e9603583a4896b01ac25a4bc580d64ee25dfc06b257d14ae035852a975301ac65a4b8f80d64a7a5b4c06b272d1626035858895f301ac9da4ac380d6407a55bc06b19492a2603592b28be301ac2f84a2b80d6463a4f7c06b237d036603580d892f701ac4bd44f980d613e202bc06b00ad1fce03587f293af01ac83049c180d641624dcc06b20ad1b9603586e48ceb01ac33a41b380d606ca4dac8030bfd26ae0358175257d058e0358861062103b6061816301d9262e26182e4929310f457c407182d601c2491ca8d085e2a22476c6db0d324912466c33522d9231e019804d00dd230e194889c917b237c46e842f11c522de0098ab6916b1bbc61648ab90d64f748764845908a11ac22e89e0914f09e491048a5a4623112451c24903fd22862778314913b105c43589b92429225e46382ba911f0a34841487f898a21fa435c417211d1be6267935e8cc700cc45e4481851a1be223fc02307fd11f64478a0c835f0134411412f829604ba0d0c105095901ae0d0806b08fe0df41b79285035d068603581a088f71ab4411406b88fa120493e806b06c5068623d848107c6068223fc47b09020f8c0d08ce7071208645e541af84322f420d4c04f10d506860d0838706f6339a0d0cd0106de3452035c4a1095211f42409293216e0d9444e8015003a0bb485f8317034206a41c38393178a2fc45e88bd7098e0d245f2806b17b906a644e8beb071234541a4866301c610320d0c89d034206a42038181035e34cc6138d2517d6337420b816d239106be0d481a1030206bc23d847f07262f145ee8ba917ae105c09c8b69112e26d244ec89d19860e4c5df489d871a0e3c5f5489788d24722449c5a92209223e4f789f4911b262c4a482a71295222e1dd938690d7105c09280c708861db4825875718fd217e05680af0fed171e2e381170849214e2338461154921164f18465154920862a993448fcf20843f348378db249ca410c86b0172217c15c8845104220dc429486b8fce21ac1e9885290d7214c30f886a910f1c9c3d488858cf6151459a48378d0e02e4151883707a6220e04d91649103170c2ff487f809a21a692d80330db21b8436d90410d5a1a645fd824710d121f61ee93c090f70f7442e48798d0a15a243bc54526c521ce34783af10df0674248486d872647f2435c8370aa602e4151885f108a15149ca48698a16334c03748678aa62142431c7eb0271))) (q (q (ReplayFast.packedGroup 6 0x66484b4a439c3e290c1c78f7aa4c34bcc96a4adb95b62ba2836d06d25593de61be838f1ef1495632f925492d725ac4be82a712d9427684e8a7ea4bb154c9b1525990a62ac287cc35321f20d3a92ac6670cda242a87cc2fd07c5414e8168241021a04e27f4c18721de4a22238c2c508e118162a886049f6b414c4444e298b4e18b4279801a846b3bac7858fb7046a3f026d7d1b713c530e62f791fa9823199c3368671121530162978c1081b7036c120439f8a5e0e7c61c43cf879e30126a8c0f121f125c642d897104f629e235bc6b71b5e0e4c6a8417f81f238a40bf4dbb9b763fa47da832b1fa123062bf88c0a4a703e40bf4337971a0cdc6864e1f9c3a0e0470f51098bb6177c72e4f7d86b61732340c85b14fe09dc53045e18d02442434085e092f725ec7be8ce282c701ac0d98163015a00aa926c7eb00c138c62e691549c53028404f87eb21f1338e4bd8ce28e37034c5c7431d8b86180a187c31d072638a2186c30d061e12a438d4e2f9c5e38c46ae83331aa138c619a833f1c6149268149091830a409484843ab918a363c9248f468163007c0589124815f0ebc1d580af062542be03381c7215e0a3a684c4e31a11492e31486271ee92bb653b8aed10b5492618f8f5093d74c9447e4895912a27ac4a5827913fd44f61c0913ca19f06ac8674e0d9c1a0e3c1c68e189e97216c53f827b12ed3d067a5838d1e813d6e07a817500d600aa7a5cf4b06ea3d6a921c1491a0d48f692f92e6a463169c2d684ba8fff028404f87fea3af0cdc8b64f4186f63d02706cf4b072638327bec209097523168eb88c51b0d305660a8f7ca45b29a45044839811e1ff441c5229a00a0e4c7234f579eca0e4c7094ad79eae0dec7b2498da45207721b6c36d1e964a6c7a14957a17609a2446c88d12ae2674152898c93e727cc56b521586fe3d5a900cd8b024a39ca8fcd16d1e59369e19f8da6a17b13bc1d944b583aa12d27e5c19d2179374e07d87fc8ab719d4544855a9ba31734137432fa616374c6e8832f1b55374e19e83311f95308e8098c231ba5338e8c484ba8b4306648c445398b9a09aa29ac5350a72275a2cdc5a1092a166a355cce31c35111e3558771088d475e19a831b1b1125ce216843b12e547262a9934ea11b188c6c94fbda24a090a367c6cf2119204e4098fbd1e850f3e1e983cf120d0eae3fd83aa96bf4d5c1688b0116bd427653782a715612b5e9008ad705522c2a790c0c5018e3c8259fd1e123ad2a1e8fc8a928d272a2c53b8a2f151e1a4c5434825882e2092303d09d0457181c115499b87a62cfa1b7c36f13364722903c52b1255480e93f8df49c572d840154e239c56388a7f5cffd1de63fac11a8f1a93a3154c2a889d0a32715248c9520193e627fa71fc6330c5a3e124cdc38f1c7d264e4c9842f133547fe33886650bf53f563368fd4a23f127c88f519f84864bb45c7512581ae4492813c62d09f20502293c68f0a4d3846813919f06ea38428fdc52b0a6d47d62998362a1672a3425b8a7681b7036c06b90b3047d47a6138928f0fb210228f1c53306d1475e95682ba8a6f16a445445338a6614da8e9cc7d11514726716837d1f6d2c9e59383d307762402593c909077a2a5a465cb271195470e13d885a881f034c20751bf85921714295505d893e4172719c5f51c6546d6723837d1fd546ce45e83d316a5467e8138e0c9d9711a45064df79d960df46fb45fd8d1617f28cbc68b0c7d46560ce83b29f0b0b247c24f4da2da3d242eb8f4ca327152c87a51918cfe21c28c7c6670cba17ea8c5cea31c8e05ac7cd518387f2261a567c2ab159d43d634590f4a2fb1fec1d851718cbe44a242ac4b110a938ce2f7852b0695082e0ea820a964b0ca459241a1886206821e1c3c31c651a4e1dd8692941f0704507515387b24e4a076c03701d944ee1e3913a88430174210514d8fce00aa27cc1e309f1202e4059332941f154c5074add95ba46921f8c03d07e10f060e583c08b73075c2dc4c5d9ec238541b98f5886db0db41c18c5c86db3d6c1b68f648477055411d5143a4ee42ea89ecfcd070e3f0a386cab114fe0aac4f141ffa4ae1c340ff4eed84da4b943f64a499dda074c1344a4387120e0470e4227a1621d3c113919303f60d5429e489f913e0e041c38f4a939b290c52482a9139944de8b68f428fff4b943ff513394fa116c53f5131856a1f642054abf94f2464c51648c586523cfa44fcf65071a3d0a409cfbd07123832405c89f118a204c21c880a930b261455f512fa2da3d1a896ca7f12ee09d4530423b817208ec14f4c39987206ca892c0db03651b0649286c1001d44867a390931ce9447653f929714dd29a64a88435142908ee104823b053922ce4598a68a1071f8c2134adb854a2b6a367c6cf2106263a06cc40b01b2341a880c9db14ee0aac549490b921619d287ec80326f543d640190330c5a19d2879c1bb05a1438633486409f1336847d1833d1f350b2e34182ca902f199c40b48db9b460c9c6cc432191b60c8419d83251f11236e6ce8f9b06523e1a36bc3931c3513e604a84f885af0b5c36b445d91b61174506845f1645319e0d38c66a19f068c04787eca1830a7c0aa8c2f05350f7e1ef82449f270b243f6802b0366036c1384c3987523042055c0ab187138ae1b98f9286df0e241b783811c55044e08984db212604e285fc3512601) (ReplayFast.packedGroup 6 0xb2440687e704e229440d1819b0356379c0c2855494a3167c40684fd14a13a5e2368ab49c5302b41d84df7815a0f8a11ec2c70479379e3f3923d013e259a571cae313c936c691981da98ab131462a4dafa5924d526bcc6331c512b8e4e589d9128a283c4ea4961881225841ff41a1920e234c0d08902919f234447088cf22be235a525c68d230a18440cf8a8893eb27d42318ae2939f273c2318a4a94af067c84b4a5580423e4a4b3c1791eb5245e52b8a55122e259a52aca5726422952689c85b120e10f44694cfb82de05c46f34bcb8c5a18cc5b44961a63e104a493d24d0055159e33f8566922f10bc21e896091eb216c51b89e3155a464448348eb91ea249c48b915f11d52bc625590bb17952b6e8e48a8094bb12dc52e4acf90aa417426c83fb265a0eca431c09f0142072c07888628b3b215482e859c837b447425b908b037a2762535ca6b14ee0a944ed4a5d92da068453d492d9d2e24b2528c01b0fde164a521c2ff15e121a62628868929f217c17f839b16c21fda497c7d911bb4a2c20445e98a0a159492885e888fb434c8d8432f899a026c41a411d93be026c48140d581aa07dc23e832d042e086408e91db225207348129029030e03d44f7865f0fba0a240f891e8865b0cbc19688dd06660cfc6d448dd865a3f1419a8dc8906b10fc219894e899b10fc21988dc823b04740fb847d169e085c05c905d10aa13342cece332361133610b8213023a03540fb847d261a22cc70f840903120984266868f0bf5133610b8213023a03540fb847d261a22cc70f8409031249dc85d91a5043238bc18b828107c227ac1cd809b099a216c21f894488fb20d406a811d0b3a0d4c4f39100855311f456d82a9159d167641a80d5023a167434791db125e30e44fbc2c7116524be06a859d106a047410b82130d1e17ec2e288c9231e47fc8ed90c1116516762ce811d23a50aa614582a908f920162a8855313ee27441558a508b3b0ed441a80d5023a084c10b82190a7e09cc42a81f125360f7442d84130b3a3f448b681dd0db2410449788b324ee387c93d902d099a20146fb82470bae2fec6d8492fa252073407c90291fd2197c943483583ee0354497868f106a17bc95991fa925f07dc08e8855236220d610b81f122da24bc761804d1b2d035641a81f7148603541438283023a0cbc196853f251a10ec233897c948703540fb883506a614fc143828314b920d641a83e72566035452185f51871290e0fb834f01aa0a0c08e8217042608648c78a4310aa0f8c20982ff017240b4578829b1165290e2e98855082640b45214c679dd235e43918ee494d33e746ce87231f0d10b6534843b085a253a521c59d148522ce40c88b3244d2d8e815818908152bc607e80f5100e2bc2521d16d1f06481477e492f9fa245b47bf8ec31b2e139443440d5925e035410b82191486061c07c8ca516c5290e08e892f01aa085c10c853f04e62d8c63392a12202290a633c85b253610e442749b9815a0eca4cdc307234924be06a83e6925b266c49683bb125d035695c83e3023a07dc10b821901a9056e080839e81ab21541a783a307360bfc17d80b92362102420980d507fe319c26687e1109a04d43fb80fb02b626e2427cab10903241c5568daf146d02b6056884e866f492407e8186823b07dc10b80b90a92152c87e811c82bf482c2cd411d890221740af853f19f6085c05c811d0c6612040fb8c8b1c52003c950833699f709cc95d929a938303e44134155a21a47640aa92fc823b120442e811c82bf07dc2408352823b12040fb81f1042e086440684090826035408e863f252e37d4308860d07fe0c1c9c2836e823b09cc10c848103ee4ae45b184130812085c2cf880d03e215242a580b9042614fc332811d0512062407c910d02be0edc42d929b087244747e9415f81f603e406a885f1382057c1d7411da29e439408e8a6524f60dba08ed0e526020c1c08e4591a5424aea240c5490a96085c05c84810b4e18cc0fb8591091e0a241648e3f1c521fec1a783e08b231644918482d8ff60f822c8d0f907cd120610b8591106a12022c8c48f0d1a4614204880d051218fc0cd861303e233ea240c1f7081215242a5861f042e02e4109821903e20f9c1f1834f21f20e6c00d85910ada12022cfc661105912069318fd122da1b7c6fb88050f4613942cf8f0f1a263efc2408f82a287450c3ec4e1d9ef23872965c45b15ea06844ca5133a2662b4e25b92ca825f24645228af715a6265c57e82c5014e041409752cb955a497451b4e1da2da3872845d08b223a12dc9a785531459203632f880ca5934a749b152c5a6c249ea783c3071e0d4afe27c801a969f003c5a78924a53728bc54788ff253629da077c55301dd29765478a5d11fe0f6c54652bda5762972196c33b065a0ce46d652bb951e0f4c47f52b983ee0d4a95bc1bf26d149b67108d4f119a387211ad26d22da08d2959d16d001d4aae04787e2a5470f8c578c2ff07460e6c578529f89ca079a94dc1c524b929764b78a2f151e29dc5078a5ca52f02e42a592938fde18fa2c7d1a7205a163c8de528d94fe298451b8977141e2ab26fac0b90a9637d2942c7ed04e137d631f86691be90ea6308911920b611443f683a90202430a93ec29b053219749914fd189a2133c2628fd0a4db45b47bd52638b3a32240f084c51009387e14d82990cba)) (q (ReplayFast.packedGroup 6 0x4c1098219051207c409983b505fe2ccc8d2824306222a648c442ff86820ed428f87e7015e09c4121828b05fe1ff21a0c9eb079a4402099c1f10512035426d82170126040484982ed002e16342a6852d0a3e215445881f70026084c10c82e30a7e09cc4328b3322924694121813305de0a2c33b83410ffa23ac2d0888b11de121432980671a9e0df46cd46539392194c4e245a1887e233c2d089c708da254a2d0c5050b4227e432a8d2a91d723ac4e789f522ca026c3a2ca0d0bd311845034341a202216c4f585e913d614142d085650caa1e9c964874512da10fc1a0486590aa417429f82730626246c94d885b10ca4c1a48dc8b324ee346a2c6c68d0c7e4614247858d0cce066c47bd37f051123be7b381b912a9222e477894311ee457c48d47fd9c423b9c5ca8a008bd317a4033843f1ab60df46de4653a6c611b42a989d28bd3271c4a982ab133116862d085050cfe27e42b2929d1a4d168621f85e88b1b1f9c346863f144621743089113081a0f844cd90ba82b306e41e9809b208d0406080828102b10bfe4988e2706e63e5a138d049164e0bfa080c219042605643f380d5020222c417487fd0126073c42a84db0a9a085c29f82730ca6414c2018e1f2782501445983dd0b19056608080d509b6153499688b10126084c10b853f04e6056434791bf1f060e7c4598b27111611b4571415981aa136c080854d0126084c10b828903e2056483389ff166612342d087d882b3084c14482190fce035408088b1042e024c0f882e9219e0564245865f04e22c847c341598fce22c413982e9219e136c2a6853f076a0d0c1ee815911663b9442d825f111610dc519c46d128916362c6888a943f46dc5164a1b954610dc4be497392e63a8a498c9310bae388a508c2e90806284432f908326b6109a508c48b212e0d0c9e84a019d0a1dfc7d349f992ba252c8db899c92e73ff40638e4718aa400a242cee919f62802080c0930d1a085c06a863f10ba199c1a4834303e237d2049c1010b2208642428217030e035410c8101090a217c458821704260f9c20180f9205227e42e98b371422024c4258973150d2846141858e92e7212c7f58973213927e652889d1a00e3e6c3138fbe90bf136c8498826890b04042c8848501aa04041f38213042e086442f88b11a0222cc93b89b9915e4c4242fc0d502020f9c2428217042608643f384db0a7e152417680150aaa09cc0fb885b1efe217c8ec927721aa32941b491b490bf2b1c88e8439037915560fb90fc890b035408083f989b6424a08bc3390676368a080c217043215540c380d509b604042a6852d0aaa21541748117090a22c43f3853f01f203d48a58b43125a0a0c1fc455581aa136c080854d090a045c2e98213042e217c2068555050606222aad049079e22cc2aa485f81aa040408b84db0a9a14fc201940505060a1c1e789e1251915567418f010fbe3e82242c11701aa040445887e709b614fc1da834307c64cb482e83b3034a0a0c1438a9d07f328d422d928c822f0f3c10b8219022e061c08082130d22035426d932d0a9a0e7c45981f711620bfc1f188bf22ae0a2477293710fc1045e08081f710aa035426d854d265a1a444588213042e08643f38273008e100c1cf811701f203d414489b91686419c49687e12369045e26d854d08065014296905d265a22c429f83cf022e0bfa1cfc52d058e412409990c085ff22cc17f4117808e1f9c1f18343117e26e442f823b022e22cc7728b53122e287c2a98dae85ff3dfc42d41338592098429541018fce035426d854903ee0404345903282030f3c10b880d0a92084c10c87e701aa136c29f82730202061c09990d521e2216c47a815b085e097c5b7919884bf29ec5198a9f1422457c4ef415b896e04d623489d88267085c10c8101030e167c40681f703e2152406a84db0a7e09cc14489fb15ba04cc3f08ad323162762099c40d0fce0d0c27e84bb07f21f845364101842e167c40681f703e2187c18b82130fce035429f8273008e100c12f811f050204d409980f901e6435c0ad810106a20e7c163861324ee430481087f705fe23d42428a1b08d2116c4e8936313f10e7e42d8f9311ea10bc50841018b3e20343f383e3068626e40808df50cca0e7a0adc7e7124a3efc1f1815b1371097e06a84db0806011c07182170b3e07dc0f885490c3e084c10c87e70a7e09cc14482c915ba15541d480d31642097c812919d171e19dc57e8b53122e22f48fe87af0e561944965935495fb011c07187e704e63efc1f1810110c206d4097cad3259604bc23a8afc9f7f401c6e386631ff93e4e6ce8fa11bce3b1a5f2cbe51c4d3e4651689d910e223f27c3c56b0819278622d846913c1297e1d783ad0ab20c4a51acaa714fa297c4ba8a0f14693e0e1ee887291172ad4542888b153510b6216922d140a10c44a64f7f9f363e742eb8fa0821b455c45888bf039e479c09c810d1a3522fe45f83e69eb711a44834b43815a1fec1d7493192620f4c1de8b429263250c1dd89309dfb06242064ee988c611b457f4ee59c420df47c84159a31241240cc81a502b209840308f929d8740840154cfb88c227e2536c3cf13f644ca511c68d252522be67d88ae942329b494a8a7a93ff0d0c8d244b391de27fc51184b3142126e63f3834313720f8a6f3c4cf17f12946144906721c922fe1a188be8aab) (q (ReplayFast.packedGroup 6 0x39ac0b68e0a8343433c1364185824e04ac6b5412f83c607e2067d289205a04445d440938202024a02bc1e3012a015a049c09302fe0864109826905ba04bc04980cf034206141da89e6830b1eac0e6885b0a7e1f9c51a8185180a38444f38a1106921aac230837d14363d620d0c12f10aa0b740d092890432024c067902922e209b20d0c219012646ec067c85b04d20b74071812f10aa024c29f87e7079e19e40679289034241d422b928c83432e440d083d106be071c53f40cf8432084c42d905d062e14fc4258151019e136c2698185036a3d341e84269825e024c10c88550a7e15540e690291fd209a217fc2ff10b515561e7885b1e96115e2338a85099225f216ec2dd012509a642d8969264e053c13483d30cfe078c62382fe87a32b4c5168adb14fd04be080812e82ff1f9c0bf42e18cbe3042097c12f01260ed48c383ce853f3d2c1e89326825f024c93c809322de024c42d8b0108ae084c8ce82190a7e0b8407180470806203481290292062109c3f0812f12d22974946412f8fc22494071885b16021f9c137811903c621840da829f025d115e04992790126086422b80f90426086422b8093233a0c5c4069029125e09b44b4913707c61f6c3f0912e88af209c049429f90b62c047a59327029e0a7c62384c914590b86170809286bb071c47e429f92f247244ac42719442118c5ad41bd868e0eca08ed3311ec6176c2ef900a819f2154348932d12f64a22064c46908b62872049c0c90126115c29f8219019e159c47a83cf023a12dc70a8b3b11f9047647a885b0fc2344c21e9371259a25e41f181f304e1033e0648093027a115c064809306420864109853f0fce23d41e7885b219a033c08e8695037a3ce414f411da19a0f3c3f3842f0aaa0c5c7a686ab0806419c08e40cf88ae03240498219042614fc3f388f5079e216c067835d0a32136c2a58dd7265e0d3c459894f07c50d760888093027e06d458083cf0a7e1f9c1098219019e121c3c287a9219a3f2c2c681f9265e07ac1f187f7011e0d744f0458d842614fc27f81f30aca38c454085492312206484d40cfa19a0f3c3f385db0bbe10bc07980fb019e155628c81f30aa9033e1e780cf201639744ff811c8aab4b34718918904bd115e064853f079e23d422b846915c5115e29f80c911ea0f3c42d821301260c5c3f3813d1f9643342aa829908ae06f4217825f0b1a22cc2d085191bad06f60de8f368b4322cc996922b1e6622fc8fc44578192024c09e8213219a155414c80fb01e63f2c29f88f5079e216c10c87e708ae176c2ef842f04be16344598fab1f4214640f98347245620e22c6d10f0bd6006a2aad02d234e43c442a445791ea0f3c42d9023038e115c13b813488af28a48e48a62862b40d47e24301a4560dba067c7e7069e4a8c1a940c98aaa115c08080c9062a086418082130fce07e40f5841311623e1c8338c6105d21f64067802a88af155428c922b062a040406481f308ae14c613582690967197c99a4457a59a3e1a18ac0c90b1a15544b483151dfa0c0218ac10110aa417418b8519125614b429881f3047641244598d151d763cf46f38d848477090411d823e86030404109885b1c3e1682089c34f06a60f7418a40cfa04249dc84b848b033a0f7493d8b60819304042c6855520ba22dc0678457042607e406488b10fae1b24532927a8193078c29f80c90cee197c089848d06a6066c0238b2104d9044e91e83170226387c59080471c3a0c044f540c9a47a417429f9097091606641ee80c90966375c42d44b38fce27ac4598ce305ce0c061808e1088af22dc080905d0fe1033e2c681010aaa215429f8519125648ac29685310b9a07cc22b865f04de09ac0d180cf262d115e9668247212e122c0cc819b069212cc22b89568b9b48ac91e810110aa40b44b48e1f11663cc41be8e0a89670c5c1a384b30acf0c0499344b3a2da1732089c3b507ba044c4f984b31116293c04d8e211c16353c8b0846d02562672089cdd7022627c44468805188e159c3d7872b26262732329c1f3259917367a38f3f1d7a20947a245a19166375a2c6caa9039e155442a8101027a3f2c90890cd0dca090487d865d053a22cc09e813f0fce216c6eb8519125648ac29882191ba5155624785490a96040410c85550d1a14fc3f3885b230a2174511863f0336067c1da85130cce19a43098dd70d56168438d858c8b4310343ec858d84da05c457145558fce25a42e691851446066c1cfc1ed04dd0d0675083731be10c8628981ed03f10c0642d814f0cfe0a9443882ff945a09ec4ac42a593b209ec4a242718cfe0f4c0fc8e4d03c6026c62389ca829f2a0413d8978822f0c0421141018126040410b821901aa136c09991db022d04ce8498186822f024c080821704321f9c06a8187039a085c10c804701f240940c289e722520a240f8814f0686197c52a4113a676239c48a82a511e1043608b8f888203035408084db0126084c10b853f021a1a3c08988b1265a153482e91bf073e22cc9e2868f05da004c0fb92bd274a0c4c19083e10766067484b411381aa136c3f385490aa9043606a810109b60bb400b90930126084c10b87e703ee1634458932d0a9a417442a8133039e044c09c90d50d62455c7d98111153a0ecc829810d04e104ce06a84db042e024c080909305da005c2c6885520ba153499688b103ee) (ReplayFast.packedGroup 6 0x202c4a088df126a2b2448c480b91de02ec0538a4512c64a645648a528f1f1ad481c87bf0e4e2d7c58180dd15ed096e45e8917014e15e481c872704b623bc7a58b5f26a9096e22d89b322ee096a3c3c2b9029a343c5119279117d179e108919c875f209c0a6c407213d012615c8049029a190a0dec1bd075d053602482b9029a0874413840520620234024814d104e101c86f414d83ee05322bcc0bb112223ba0a6c2b9009245fc0f987ff0af2135405c814d0a261fbc3208677013e028428d927912d2179c32488e71d89179e2ca85e708021f8451a45e789fe02e442d83cf0386179c84187e08bcf179c3e187c50f0e1cac24382d114fd15e615c80b9013e02843f587dc829b16a426a851d09de13c4276805100920ae493c814d104e40a44e08407101202e40fb8dd112d228d20a6d2790b220f9c958809f0142135428e84ef09e213b402482b903ee15e43ff814d01f222e455c889e829b33140a681828af313bc27681cb10162882024c2b90172152c2a488f10c6618b402485a324ce4c0c5b484ed0f1e067c2bc45a38b4601ea478c8f1014203f441348f196020ae42a5851111e12c0610c82b90092264406a926709de13c493c83e70a92152c05c90291ba242440e58969102520a632f882890bf2d7442f483d8d06178a0a6c1a5029a20f24c6c4cb13190ade30982b695fb00841444aef9a1618ea55dc55115752bae16491ff05112b7665290b2922339d47568ea90c02463222cc91108b10d5e1ab913a95b71e140c9913895a719548744ac9838210dc2da827b20fd1b9605385530dc921be33d8545275111661ee82fb08b221bc1d848778aa20eec43b4ac7837e019c21f868304f64ebc89f4abb815206fc1dd827b26262aae9b187290d721c7c96180ba92230f7417d86610cda244254ec34724e12a66972826b0b0e12ea2adc5330ab529b6292820494bb4d0c3044a4f990249ac5e34a43899e36c241bd041106d29061c78bb2946b3db41c68f4694573f1c1bd8fb6944719848704a1d943a329c7e64a21a172401250ec38f071a395a508c4d319ce499a506c4ef068e2baa419c3f31066425c33392d8941719d41308bc49403447c93349ff806647924c0c981260a3f8a4fcc307085127ce19a89f293ef10d450b49f586fa3a024f9c31b1b6d27c69a08a0a93c305f491e41c3838623ba4e9c0471321273e33a826319b917a623685e8939b1514313901693574734742816d1c41266e32a8aee9323135c17649838aa64d9a0e4c49f0946333a0e1c1c3039225b2138ca0b140a10dc4a640c9819209c24c0c4e309d23b7a4b9c63b220a480a4abc4e503d1253e7be8fd492972a4c2a28a8e8c9f193c2f149438c2618f6346863c926313cc189491b9ca20e4c8084915916620ea47ac1d300be00aa478c0b90fde465a46dc32d243222e21d4c3a911b5224e6598a628f7b224c9bd4541a3c21ef2260c4c10a81236e4f48469156116764f0859c911f149444748cf87260df47fb47e98a0a1fa22a0c5d70b2d117646d833f06523e2a219c45d0a822c6c2198b5119962d122cec59d08c62a92310c55d0c410d7e1af88ce91df0d7c47781bf123123be1af88cf132d23ae2da898288e306fc23846bf8e761afa473c02307ee420a2e3d1a50b8d233e0e38f0c88ff11fc1b4423d847a30ba446cbbf08a503fe0bb80fe91172a8c2188ab090e34a744a5486585420aea430c9811321214e0b68894883f107c42d45678ace4962403c47308ee11e459846b1842e012233cc639020116764f089e281c3201c070456790a6116c555435d86ba29fa240c951238a255220fc907085e240a1d4c467090103d608e885a80af03d402b42a5854a216a17ecf2d071e382a12fc9731f35056e2a48ce6822f0bf48be40e58ace1092024c04901aa040420384db03ee08643f38187083e152487e811706a203946bc41558d620a2208bc0490202035420087e703ee101c10c8187083e1524918811709b643f413982130a7e0ed41d4828902aa123c42d825f11ea10bc0ad43a9809203541da810108021f9c0fb84070432061c20f854909b643f417481f104e614fc1408e3f0752153c42d859d13ca118c553459d8cfe4b247c8441f8b3a24944fb87c918b22df4650841f1805024e2628cec80df1ab4004806e80931f9c024809323a6152491888050a2607e2024c0490a36485c3f38c0d232622c426d8819080241744c38219080e061c09e853f10c219e41da8ae308c628d2430c1870a4e213e4f0884e906308dc76141a19c2a0e3c7a34049809220c43f391d30a92068442bc513246106863f388310092474c40281f88093146c86d8c0d03f20d3c92385270b8a445c90b87e7232620c410c821306a60f8c1a782fb09b248ac45487e710ae01242058eb52176068242bc353069e1f9c2028a43280a215c4f0870c90af3de493648318126206628d8600902f086418048058b4e18b431992be8b431684564471b834e1c6a08bc5cb022d1ff62ac8f06863b1a3c18e47f783ae334a160c2c11a5d1fc62c38ccc8dab0b5436a47db8cda205a30bc6350c2d1f5e21d8e908f57075c515471b833226aa372c3d910611b2604488568d2309cc5ec467983f2491c1a845cd8a2612ea2d0c27b157516365208a468acf068c0d592aa8aab09a40b8816f1bbd115e00a8c4285bb03f407a802a84d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c7c0808e7a8d83136c6148317067e0ca41768eb11d36004c00c84ef24324a9493385c30fe620bc903463d8c7a11b42338a088c7b3b2c594442b860e10aa2cfc1a5033a06022cbd291217a14722c9d2810b2d0e068bf8a230fe504fe2c982150702217c33582190c7a04fc16392b311661b022c9c3810cca44a2253c665033e12421c0c85f027e003c0488219042a322436f87a307020f9c219c31722d90e06007820d0702345c6328d111932189437c413f833e19942cf84910866129c09f885f0cd6069c201859308aa19ac33286b10c76213a2cfc4a7027e19cc0d88665033e425c2c988e9117d164e0d682c90fba0a22219c665033e425c5ae84a710be24940d6866b0cca069c3388403084e18ec22a90e501f210ca253c13f10be199433881f70bf504fe42f920f012a078c0fc84d7035a067c09f90430cca1244492885f0cd619cc0d881a70ce2100c213845521ca129c2898345076242dc6198593097619ac33982190b3d217e203885f169e218c203800f124a217c19a831b080a19ac0d38455033e199484b81ad0ce2109c463921121ca16a42b348c7835a19c42028427059217dc1448b830fba48fc90c4863862e217e20392b29053492c79e86231e75209e33d8687055919163228bfa902b2a1415c89d89017216c5338277150920160f68e308ed313645e5458f8fce218a14ccd710f0e3a6a0c1c1cb21aa060a09dc1cb01f20a1c14c813a89d7118457a4299821e072c3f38863191d05460a8858f053103fe29a84b5074213aa068c0d101fd1c3e60690f48567034c15991a68bf312a424f8e3f223d022e0e99125011638ac7de426193da0982045c1d3224a0994045802a84c33d9490a8e12847b197c130823c88370f64053812f0df50fde03d8d0a874b02440fd821c86e71024849840c864b4954211425989962fe202fc1230ded015602f8eb900aa3c7c12c8f291b060cf402683251c120cc605b9122864b01541d28f1e84b309641b98f1484b3017c75c8d83009a00cc12c80551e3e0c941988f0f1e4e0fdc03686a7209621ac2018f2287ef360c02a8f1f016e38241d2c219070e3caa1b9c37306623c3a1b9c25909ae0d14849433180aa0e0478f425980aa3c7c1fb83311e2e360c12c8f0f09ae0d1482f83731c110cc61fb8c751b06096478784d7068a417c1768e0900320e942fc425980be3ae40268e6900aa3c7c268833120f609621fbcf151cd200f402a8f1f00be3ae40fb8efb1b06048c19283d1a0f2231a12cc1f71df501561fb8f2b00aa0e34787405580aa3c540858f1707ee0dec79540558ed238248218f2907a21b648258055083639a202ac05f1d720f4436c9041111201543b48e0920863ca437086ad1b061c8c19587870ffe2f4433f85b710461c3c12c476987ee17e61c98f2a8837017c75c84031e4e3c8c193886a87ef0f4436c83f71b060864704841b07c20e542fc8f1502160df478b45f980be3ae48258d3d06523c9a20dcc7718e60d0c1a48f151e52106c3ff43f787ee086470443f7871e3c3a1e8c3d11c1200e40ec43d187a23ca48218c891e1d0f4692d8d8280bf360c1fb81f31e5231dc639805f08363c540f885f9228a3bec35883d11e55106e92d86d9209600cc02792cf0e461e1c62b921f016a02cc33f85b5086e04140cb87ad07264ea20cbc769032e31ac20d405f83e20fdc0f98f291c12086479585611e3e0844770852524b61b64825803318ee31cc77d805f1e2a0b5402792cf0f0e315c9e581bf015204848d0405f80be07cc2fc9145222a0f7479386010fc10fde0f98f2903e23bec6c1925b0db61a641fb47ff898a496c19588ec8f1f13144768c4a8f0f13141958693809e27fa02fc11f03e63ca40e981f11df6360c019925b0dc21ab49278f1500be491c2fc91450222459c35886671e560f44704821504223c24414829b1166027c6a843d18bf21a4c05b83d11e3d1a4e0f98f2924b61b8435692cf1e2a17e48a283171e4e04ac00043f783e63ca4262850d1e4d0f468a28bdd06863c5c1bb8f0e875f1bd438e82ae8607096c02b8303029a28d2181c25b057249e41d780a1013e0f4434980b922fe192484183f700560c0c1f3469380ae096c0a6889e87a3096c15c917f07a1167e108853c87a3015c12d814d009249e44fe90e51e82227c06f83e2875f015c12d814d1c19037e1a7839b06a5015e02b89690572096c9c0405784b6053415c80b90c8616b48bf8119075e07b43f7864107a2028404f80571dda00ac06f840a87a30ae412d917f029a02e4413902901fa09b4418892e875f1ffc814826e86bf17143ff90291029096e10c82b9017201242a58549029a03540fc825b03c649e4358859107ce14fc812880506be19dc42d81c3194a0f4499382ff188e053a1afc2b90b3e01240a680d503f214fc888929709f6322c1d8869284b71a2c81385fc829b0534358885e829b0ae40a68cc50fba053484f83af09ba100482f804924f205841af834304b60f3c3c3425ba13e0ebc2d482b924f210040a68cc522fe109c818809116a622f41e9825a8f0f3a8c8018ffd090f031c049435fa13e0ebc26e905f00920d4484f83af080240c415c814d198a45fc21385a90b2a49e41da87870d9219dc048825b0f1e0d7c24387850f1640e4395880b1122029c51682ff2131202e99384b711f91e3e4778f4b0f1e) (ReplayFast.packedGroup 6 0xdfc5ce40739a722f841bf8cf6801f1ac40019211033e06b409c8c33069219ac0d38073001e225a039c66b0cca18ea01dc1b71ece21c2007c1ad0fba2baa001c8ed048a084c007800301aa08645204003919a418c007803b194201040ee86d90e0a000c1c7820c80073134139809518da000c124828d093208c201dc8cd04e6418c007857500760b5c039403b812a00ec4929223066628ea2bac273119a485a1efc12f01290916007824512320b5e46383de848b23340078095123608341228041027e2f845d78be717da0874272857503f60b5c5d5491b801e2466163809126fa1f3452748cd91da233404a82c7059224645db820d175e07dc5d98249190a296c52c82a70092299a48cc38f001d23c62ed859a91df0b244b4851b242523b600784d100820774370873511da23341c8800f07be2fb45b28bf31249239e04a824911cd23b6007916d042e2e7419a892491cf0b245148a5b14ba298a466c091118f04fc122488f937a4872410ca890c05200634390f28f8f171c8a143ad815a0eb23afc75f1d1205c46f747b7867e208a305c1250062182a3afc16f02da3892327ce2d02d63dea323c1bb1a3d19067c585d71f1917562a98224867b0cf49a245718c8e193a2b0c21909a607cc02485490a7e02e48498991002e15c449e81f70ac21474948885b09da1754346848f27ee184c5c7826b12d215544ed89e507962b8a2eac59107ce22bc4ed89e513b2278c4e588e5038a10e48e44561817215242b8868b0a2215822b8c4d3212614dc918857103ee13bc0cf9061230a407a2b8c5370ed115be1da885b22b616422a3c4bb0fde14ac32040e781ce0e1c72443ef8996223a073c20301ce37b40858e3b1caa151c2038e5d0996100c72886230ae64d743d887b90eae1b8c1f7800503c1151e20b84031ca1039e01e8203021638ec265853f01ce39743bf86d90dbe1b7482587a30f42395431187c70b36126424b85710ade17542a3810b1c760ed45ef8be320a215446ae8693809e0ca417a40e78802246c72a80c7082e357409281a908b611a41f6875f01cd01be01e877f241201bc370420386f6080a305c0c50aea1eda2d9cc1b20ce0902101c2030726390a101c203071a3eea101c2031d3a101c2018ffb1fe2188c3318dbe84070e1c7f6820302c200f43058ffb23e210047fa83431fe236fc7eb80c7024a16ca305c77f0dc21b0c0748ff5024a36fa2d9c1a9082e039c22d875f07d9080e6df8ff5024a0e1c7f6869323e23fec265804519ea33e40518075010e1dfc77786d90dc21b7c36e85250dde1b0c3d187a1040a080c074846d0f8e151c2cd860b0b6619fc400469389960c5c1a18ff51fae049434947f1802e239a251c4ab09451c6e0d2871a83530ca40d445cb8d1a16f211ec66d0479015e1398056866f172c4fc42c181720cda149c293058102be3fd80ae8fdb13543f846c18086259a2fec053159d173605c897a8af30b1c8604133a0be04ca251c4a32305158694b86428a1b3ed469e44f785062892223c68f0c06149c7dc441595b64572208c5190b9906de0db81b90376235a188c1c5104103b6213842509ee0c42061c0c3082203b21bcc12504b10d060b6842c8673071c8b5857886630cec19c8d908243197444b400180023a54090838d1d6504864768d710242000474a84d100820d040ee86d920961ac40008e9507c207cc1ca83311cc23a6c18f8d3c868335c40008e9523ae3ac2198c0011d2a0e6c1bc8ea082433a9c0008e9504320e146f84001824207dc0908d7100020d1474d804f1d5a0c5c73d812b0662316c4ff433191da048400083451d3635c402783491d4e0c5c05b8fdc839307dc09e400183920f9c00092a11d4d07d6850881a800304846b892b11be20cc426b82ed00260d04027804d1d363984277831303ea147420a8e7b0ba63ab4095844700010d060908d71256237c47ee8331816e0f9c75341c983923acc09092b1072637c20e4c121256235c475686c11d4e21744588340824335c4758833103a60724759850d04e6136c0908ea10a5e22c42fe885b0bbe3ab2090c12106fa37c2286c8f11cf50a6619588a6846f013c19590710f11072675881211be223c473d8ead11de04ac2b08299118e3a9a090ceb10a1a131410c8eb30ac23a9c090905f12320c5c1a18e7b119a3a6a090c2191d66158492d86df0e3a1b64377833111e2128c10a8e8b0422398c10c8eb3008a02446158e7b123e028c84f816103a624bc0e481eb0fda00ac6a8823712d604842a28a3d121a0abc1488470925f0154425828d0a8a29d248fc075004629b4145828d0486015248cd05f06863ab4095829891e307c419848ef9d5a3ac473d813d0c02177c09589c48a1b3ac475684c524b60cc436d86990a1a07c473d48ed843237c2466c273114f013c01989ff03ba1f2c39187ff037e1b6433f8cd727a5217e09589fe8663398419888a710be37c48eb8e950686042c5ae8ea106f63aca42fce61114e0cc442f8eb3118e0e4474a48c782160dfc75048a789ca013401981df0db241040f486e10d5a412c74d829906561c8c3ff82f7259e229c95b485f9cc20cc4262885f1d590cc6753833d1cc2013446383311be1231e7538e6109ca08647598863923e2f4a360c101027a39ec095896f066a1b0474a485f90be233474a485f8066077437086ad0d82)) (q (ReplayFast.packedGroup 6 0x151e8bf84fd0a8d1f3641a82708f93396c19f8e568f6f27dc4aa479d87223b6a001c0031041151e001854681ff000c07f408b8006022a387c0030e1d0e0600183808ed3000c3b4432580060c922adc0030ab51d760018a108ea7000c5054735800624c2385c003139d056e001815a8d83000c36046a9800635e233ac003232519ce0018c3882c7000c0b1467180063ef225ac003096914d600185348cd7000c8f14533800614ca332c00323e9036600180d88c63000c3184663800638ca322c0031215185e00186168c57000c82c460380063392035c00300d513ce00184f28a57000c29545f180062da22c4c0030b1116860018af88aeb000c561457180061d72291c0031511129e00185f08943000c3f944918006275a1efc0030ce906ce00181b286f31ac410e434187b6426a058c003233e008c058430d837e45ca16bc1c50aa202a45558cee830b06144a342c999fa14141ea899a858f131494f42bd84f646b2134c6030a2e30c2122c1cf0fe908c61cd830c83a713640e98587267a12ec316863309f108b697f8a2c83bf00f438541b194560e341ba8fee835b30540d683290636365a0d6cf77066a36620d3c1ad1d0e07cc0d68e87036239f40ef90431d06069c74484cb1cbe3594019804d2562212418b8e7f03ba1f2c110c6d920960ef469e41df9bc2069c1c98e88835b06c473e81a71d1235941108e8303be3784895837f0db206b4740904b021608dc73f41df84423a0c6b28033034e3a240d88e7d03be1b640d6904b20be12841bd8e81021642945578e7e835b1b6c34c86e10d5a1b648258d650066069c74484cb036239f41a18e85035a39fa110c1a7070e3a2210fcc57187906c60d3838d1d1106be002888e835b487c927843717ed069e0d38e871aca496c37087350432378435881ad035e0e2474141af9d0e359492d86d920960f841ca8c571cfe042c4fa41ad85a639f20d3c1a71cfa08641c78de0834f1ac45ae8de106fa3a040cfc561116105560238b20827f275452d82ab14cd03de2b8862a812f0ad44a1409589ca1912039c2032031003e8e98100800701cc1ef80970006003c26e905f012a2d9404b8003033e101c0d381810ce206b42008427012a19940cf9097124a003c0d68b6b02720d0204ac097012a1f24001800f080e01cc0d68665033e19c42009097084e249409c90e50ba604dc60f812501ee229209bc033067e232a04bc09702aa2e8416381af1a8604dc292852318a21f34681413780e634fc92d86db0d321b84356809509ca0b1c5e9813f17da0dfc68181370f9a314209bc095026e01cc69f8033009a4a7c110821f1a2e496c36c904117f6412c00182bd1a06042c66f82d50f0e4b3c62b93cb020606fc559413f812a01340398d3f027e00043db892482ab04dc04b807302aa2e6401981af1a72077436f87a300e6188c1c986f917c231b409f922f0819055604b815503622d940d7839317390836116880e836300cc04a804d09ca04dc03982c9124a47fc19f85d70a161e7414486ad20ed055609f8073059247fc0aa41af801e4edc001413780e6131466440f7818a031c6344097812e199452b40978006011c0228073001e06b40cf81a7124a04e48ff8181012e03264f891cf0ea6254204bc003008a249403991ff0ce206b40cf80470272003c872842707e6069c0c080970b220f9c07b409780e62fb45f085d7019101ce03983b5001e19940cf84910b2101ce0fb81af033e069c0d88181035a04dc04b853f000619ac1638665059219c410684010c7617fc15d8072841b06b40cf81b1026e06bc0d381810076025c29f800309ae13fc007866b058e19941648671041a249484b842721ca10b485485a50a220aec459823b04d2239c62c420d836210320dbc6230cc506c600184d7001e424a04bc1af001e000c0d88bcd1a22085c2b088b1012d06c60078665033e425c1f341af8006003c958406d8b4221844d8400f841a003c001806d171a06c43398345036d01b6036800f046206bc10c8d10835f000c0cf820d00da04fc0d68139035e249433883450852025428d8b53009a0c5c1e98fdc84630834492806d027e0c5c04a8259025604945ff420d812a078c0fc806d027e48d418b80950592083446585d302a9083600781af079e3432036c6b1001e01b45e6820d012a2f9c1188be109ca218a118c06d062e07dc5d9921111dd01b61068095009a0c5c01786b1046207dc12280b700da1aa436d82d7225634e216bc095009a448a122c20d001e08c40fb8095009a0c5c68684e510d108c6106800f0d62025402681af062e000c33981b107be0d141d88925125a344464184cb10bd08360078b8d16ca1ac41c58b9c836f0ec449681af801e129a039c969116631e2007c073042a06dc0d7800f0ce2000c1a482c926f60a220dbc003035e01cc007834905920a2400182c7033e069c8ff9065057506be001834907bd01ce358800306860d2418b892500060b1c33981b10cca067c039813f043a1f3484b88be80e702540398d3917320de460f4073a46a025427281df0e261b64370904b0d5a01cc21b908f170606bc6044073a46a025427287130bae13145fc8b6b17421f246318b74801f000c0d68349062e0b1c0cf811f027204fc358800f043a1f340db8072801f067c00181ad0272101c00741b7812a13145fc8b65170e) (ReplayFast.packedGroup 6 0x48ac97786a88f3707f4301879b02c2101c5c0925b10bd1e6e0b084070db241343cd8cad10420e6c0b084d9192648ac93d8405223120d6358882187263302301c1610c061d262038ca88c070584301873d880e094a301c1610eb61d2426a87f50e861b8c8958cc10e7a32b4915862d0c7218cc05c852316b20fec962839d0c051fd63d98b808e931d6c3a487b18f6233023a4c75b197a48dc39f87790e7a1fd4656473d8e7a1d243cd47f582c2136423a84732456187c31c8c9502e211ba322c3e707c249e41ce864514091ec665e92370e861b8c25f90848f3702041bf8c41042633023adc40702c108e691b87b3173507f60b081fd174e08e42038bbc847321845e1875b0f362f5417181fd174e08e40b0847908ea11dc8e5872f209a1d5c92b83eb07da2ec424c800b25162d8c1ac91e120ce2f241cd8b2e8eb71d6c5ed479b83fa2e9c3b0c40502c115fe2bf80cd24d107f60fe8bbd08ee11cc1c68be90f361dc45ed8761088603540938bb48f3707f45de86df09a2312a3b7c52f0ed224aa3b0c1fd177a1d6e19a8b668d370ccc4c541fd82c211dc239840117aa2f6c9eb87590ede07f45e4837b17d22d9c09293e3088a0c5c19f85d317c61da450041fd97b61d6c11c418f8a5a12420b0c8710ec2063c5d3869b17d205840fe8bdb06f62f243adc10b1786141c5b3418f90e21a6c3b08be902c207f40c7875b17aa15cc9f48bdb0eae188c3d884c124822f8a3b0c69b0ec21e6c698837b19e22e5c0fe81610216335423c87d5a78e315a3cdc7610f36063c9fd87d48f37063c3b08835170a05840fe869b02162e241bd8b9e8ec31d840fe816120861a6c69d8c211a5a0dec67c810b19b21df65cd850788ee11cc09283290a0e1eca3b0c1fd02c2410c34d818f0efa1e6c3fa8d3b27d2239c3b047f582c207f4821877d0f36063c2b9847508ee1fd44108b1719a920861f4833f10911fd60b081fd0d36063c08593e90eb21dbc3ea8cf106f634c23eac47708e6232a3cdc18f0ae61a6c5cd8b97173e175c9f487570f6219ba3bec1610efa412c201879a8f6711e423b93ce8f3707f40b090430d3611dc5c98d231a42487c668810b06f633aa3bec16103fa410c36c875b1726496c690475b8806058634d877d0f361d6c1c687b30d36063c23a847311d205840be8ca30c4e11bc4108c888eb71df43ea818f11de1d6c3fa48ef8d3623b61c68c248efb21c45de818f0d3633041bd8cad0c4611d4239877d08de058447484128efb063c34d8cc10faa1df4473c6e321911f563ea8b808feb1a6c1c68d308fab1a6c1c68b9e8f670dd467f479b90e21a6c1c68be88eef022404387f4806b00d401f8b6c8eb711dc2398bf3024a0cd439841fd8d3607f43ad838d04a51d6e34d81fd031e21c411c875b04aa188c3bb84d7049e050c3cd82508eef417c3bb8251049e188c3cd81428eef0c5c23c847708e60d140a18251031604949f3475b90e208e434d81fd031e188c23a8473080606449f4837b0eb607943bb808908de05848b1479b8bae11dc239833f08821dc43b7879b0f661f52438c8710d3623361c981fc9197175c19f8440918f135c278851c917f470432f8832914b0734956865d212d12ce21284b3084521c61c98870911f11e423b890e90e31a6c698869b10e22e7a41ac47708e60c9c41a48718d360e3c660887119b6063c23c847708e60ca402782f30e7e1dc422084430bae049469d9241184921c634d838f1982042c434c37d19fd218e1f98b0e909311e423b88630e7e21a44248cd890d311dc23985d7246e1104a018cd090c711dc239869d0ee24fa422085d71a41217e1a1834719792126179804f173520d62eb8c37246d1fd6620877b810232b23a3c37d17111a6e10b82130d6208640c787f50e8e136c176802d0ef62eb434d8bc88ef7063c23a847306fa325c834862702e21b843bd846e8e8f084c41a8bbd00721d1a41ac2171092217c0b8837517911fd610b86b10432063c3fa883507c20e6c10b884910be05c45de8bc310c345b418d8bda9093212442fcc95071e2ee2424c47508e6189c237877d0dc64fd46448bbc906b08e41c782528feb08640c7815708ea11cc26d82ed212600b43fa8c9b115e189c237906910431b8c3be47f589b60bb400a809d07ce4fe44584747988232b434dc74720d1113e3478880831f1fd46a293d5031e314c3fa82131a89063e1be8d05174620d43fa8d45031e113c26984db16f235046dd882119c1113e03c837d1a0a2e8c2278cc70d36338440787430dc641ba34dcba3106a1fd46a2818f19260e6c00e927123ae3502227c37d1a0a2e8c01788350fea35140c7847908ee11cc9db83f90216005400c800119c2027486182d5009e1a6c694844f03ea34dc27081250d260ca4283469ba7ae031c34d48358fea1ac46a247478e8e0202410d3c7246d1fd63fa838d198d203e23c8477009e0c7c17947f5974600cc26587f517de49d40c790431a8211e48258c5719c2042c1bd8d048feb2e8c23c84770fea3384027912b0db2412c17983291a6d1fd60c7810b06fe3412341c249152919c64f786708b1f33bc9788398830703e40c143c1838a4e32191c0f90781043e07c83230782043c2c746479bb2191c19989f28c8f191c19483271b59191e6d38fb0889b1a0c22686468fe7183c3178a728e1707b40f587ef0e15))) (q (q (ReplayFast.packedGroup 6 0x417c06640ed82c200142038401183234742838b92800b03340b083e901da001426e840720be307418b846f172d00160768005197103b600280ed032a07f46038507170107f607687590e7603340b084dd03fa410c82f8317047107f6076819504aa141c12841958eb21cec0028161080e1fd41948b8081db001423c847508ee4f5c2bf83ed07d6002406084970ada0be43a1873f0d4a1dc40768327032a0ca40b08407170106560668c0704aa410c61040ed819a058423b8473088203b4603825517fa410c61085df16da300497e8bc1048e06365fd8bf481db0584203825318be40ac076928a800b11e423a8477032a0c6c0fe83ed07d600140c641fd88f211dc3ac869d0e761ccc17882f3092632ba0cac1fd0e5e412c0ca41fd88ea11dc0fe83ed07d6001424a82e5063e2e5a0fec7590e7606564078b96831b002424a8b7105e5055e34e857e823720cc32f860281db058423c847508ee11cc20291e120ce2d1459783dd16250336066838f03f90336197816105b6033418b840703fa11cc200811b02ae03b409e824f031a43948338195130a32320cac33f064e2e140858746831b033416d8161080e03b409e81fd065e055c08d8401031a065483383a7067e2db44298b7a874f30844298c8c831b033416d8161080e03b409e81fd065e055c08d840108ea11dc89481812552197c213818d16921dd464640ed83fa033416d832f02ae046c1d380ec82af055c0a143a7874e093e128833f049d0e9e0b08401032a419c1d3865f0793425c0e78288874f419c86b8288832b0c5c0c68b9b06520df466c823119f1063618b833f064e2e14118874682af2e5c696837d065633c40858cd481db046c0b082db09ba10040fe847508ee11cc0768b450bfa4b8c81885ae81db09cc08d82db02c21374066831705da00640098401080e07f423a8473031a199c2c082e101da2d6c0ab83a7030e26ec379843f0c3903b622a845103460d6c076415788ea11cc0ab8a18831b046c16d816109ba033418b82ed00320054200840703fa165432b8475031a0654326847321ae109c21181a325520f245ad89bb143210fc0b685e48793115444683070c29055e04d893a82370b6c0668317065e07f408d82db02c2137406683170b520bb400c801508020cbc20381fd0bde17d4339815707e22cdc954884f166e068c1e48615085622321f8c47708e62d445a6861d0a8a34ec19f8b9e82af05842d4840123da47548ed81990336109c0ab845323c2150408588b308ba327a08dc16109ba169417680190802436c1f884a9023647b418e91d523b60f840cc881b02ad046e2548537130e0d6c08d88068a6f11d42398aa487e3058426e85a905da0064200840708ea11cc1a5880300061a3c552847708e6478495683c9167e427450a816d034d0cbe0b082db019a0c5c1f8899100320cbc2f985ed0b4a14cc03d432f819a0c5c16d81fd07e2264400c801502c213742008537080e11dc466810b03ee14740288325027a0da430e90e5114a292c1978b5708da285a30ec3931a6114de29788b10a6e1da21f8c61d02c20b6c20381fd08ea10041be8c0f192e0fc4675461d83fa0e4c10b886885b703340fe861d197a0b6c32c8645042e3302322c6450fce17da322c1f3186a13bc654888f0c8a1d0a2fbc16109aa0c5c28e85f70be617b42998c308cb3058418b80b902822082322c6e32255050626a852f0ede48ac2f981410c5a148a30ec0cd19720cfc5c046038cba0f220abc47508ee284c04d8932819b07f4066883502ad17f650a809b1269055e30181fd08ea11dc239815716262c54490809b140a06060a98ade82af180c0668c070f3607f40b0847908ea11dc0ab816d1406281c415837d072632b4660835b09b248ac31986110c89055e066879b03fa11e42398157030217f45884181819a1e6c30181fd08f211d40e6818102a62c3c2fec39b05b70df46564157819a180c0fe816108f211d40ab9279039a06040d28153161e17f44104157819a32a430192a903fa058423c847508e62c74588889b0c3a054c0ab84d909aa1ec20abc337103503363cd860302c211e423a847708e6137406682db0cb2055c58e8b11162a226c30e815310361fec0c083072329055e95481610686055a32cc0cd255211e423a8477039a06040a9865906860f7489491ef165d19660b0847508ee2c4c2008bbb22510b6e06692a902c211d423b810b05b607340c090b502a60f7465a8b1285b7033408592a902c2055e65a8187054607f40ab865908ee11cc1c98b4d126a4e5457b40cd82c207f442483430692033420082db16da2e145c993df04710b6e16d846f19aa171e9f18cd088df1ecc283873f27ca347216dc16109ba11d423b8473183a302c6108c190f662c5c39f856d0ee21de4220846f0ba60b6a066c1fd109207f41a1816108f211d423b8473080205b45b68c19183a302c0668ad517fa030494785c723c22d141ee8b2e9093058426e847508ee0bb42008017003221240b68b6d183230740668bfd0b0e4a3c12091e120ce2c4a066c47908ea033456a8c0b02160df4607484982c2137423c847508ee11cc5018a09140a281c45f83070216261a3cdc60304a61e6c0a1473d8e7a09423cdc25104aa058439ed3e308020642301c1610e7a07f40b084070f3620840b084d90c06101c1be8cad0736) (ReplayFast.packedGroup 6 0x436a149c28722b60f8440f88990a36206488d840708420d3a07bc67b05261efc07b85e30fa219549a542938cf61e9c3e7856284bb0b9c661425b85de0d420ebc03d03ad0956204858912c1094e33385c30e69094631b8e3b065235720dbd0051b8e3ff40db9006849f0ec40d5842884730ff42d7420b87be185433541fd899a238c21a893683af35b40eb833506523a320f2cf6d072638520ebcd67063635a20e8c85b13c610bc4ef40d79d260e4c6f140b18c7202c415a928b226102c62c382b5047e02c404282670c6a18bc3a981d103f102c626e8587056a090c00b81d70ff60bb411f87d920ce007c98a81d106a2085426e8587056a090c00b81d70ff632ec011836b05da16a418b8635016206d411f87d920ce007c98a81d1048e035c94580cf076a0f8c241848f03ca2e2c0fe820b047209361be83931b8108e611c837d07263a7c0088fd884730df41c98ff28417233c0fec1fd041639041bd8e568417082c6a988251ab1082e565820b0dd61d0435688231bca21ac6f4420b92ae222471d41fd9bba352c6ff8dfd035237e20f2d067262a153c336826f03c607940fe820b04530e4c778420b9ed23d4c6c981a91cf107f67b68e1506fe3d620f2c2ff264e029c3cc87010d7202ec05e809b128a04ac46741d18b0e0ad411f928b09ba18d431780cf03ae07943fd80b103a20d242d485f083a318d4245901d03a107962c382b5047e18bc31a84ff251608540678ab70ea6185c1a4813d10ba1f6483382a30076079448b819516a622f41e98a5c83cb48a414f83871ed9033e15c85ad0b52161c0fe9025030e40ac94580cf080a101c81890670606061c07e919d056e08a400e9025019e288c8bf927903ae07c40fb820b041212ec1b4830503ca0b7a114c1d71061082e0eb8afd09fa082c25d421ba07632420fec5e725161f640a6840a83cb03e487241978432270412d4195a6aa264c2188948800b00140cb4191800a11c20c7c0050c4106360028292831700141614163800a46820b0c0050f25050e00286d281ff001435140f1800a1b42076c0050cb5033600287d2818300143ca40858c6a18bc1ef40838fee3bb2035ca871096440201fc09f0d8100d626a85a1097500160028035019a0e3410c8d30800b00d40b08cb909ba00d400280cd19aa050c0408cb8806b00fc042803500d6058423b847309a2020c1288b9b01822dec09381570ba6312ca0084448183020c01f81f7173500fe01a806b007e1a6c39b86e30986312a042c005170a020e01a806b066a04940fe406b806a0014066816100d632a426e905f062e2e1420085c680d701ac5c0806b04a600d406681610062021465e84ef0182086407f87e71982310493986d9010641342fb877a818305840ab8252810b0cfc92d8083806a049423b84730dc21dcc221406b806a03340b084dd0102065418b873c806b00140668161006a01ac12a8c0718161374040c34320bd01ae01a80cd00d602043ad877717021d3401986e303b10206066817922c501ae01a8081019a03043f38083010a05d403580f0810b00d406080cd22c6020e0668161010602240428571080a043c23a847708e6114c5098b45212e1a342368b4a81830334060809f08ad0306060923d0199030604080cd02fa02e43604081800a1d240b0403582c200d420280810d6223b2040cb6d066a0014605825508f211dc0608081161903065b68335006a11e423a8863000a302c12a808187360dd460740358102306401a8b6d01820cd461080ed025607dc60040c181022db401a8c19066603b4060812b180103060b0847508ee0b4c39790410eae0fb42bf80c117fa4bf4123825d0319055e26a821a8103055c19a91cb0e5e1d5c826816102c61354040811f019a010c002847908ea11dc3f3818f0322062c1f683eb0afe13bc00580c1093215b4126871b16fe0d6425d928b0a7607920c7c16102c613540408157066a047c002847708e6472c39787330eae1dc422085d3031e334410dc4ef0451063e23a847707da0fac060856d019a05849738049224d058e0408157066a047c91d80cd0086058423c847508ee34848e5871b0e5e41343ab83ed07d615fc00580c1093231bc5bf92e706b24a2c83690a319f1055e91d8005173609445c28347000a03340b087e7173609445c284ef02ae28349528b8906ee2e7c10d8855031d055e00e8162810348ec0fe8317066a09445c98b9b000a03340b08b8504720074044808724322e245b99067010240ac3a5815716ed08e60028b8509de1f9c0b084d5019a010c0b18a0d24322a743f18b370746165a0b1c7e722c6017400f804302ea05e40b141fd88ee11cc39891ca81db11dc239844308ea11dc3b687710eae1ccc1f5849505c90016177800501da07f412786470472412c39782f317260b4c69042f38ec2093c01a81fd01da0bbc323823920961cbc17284c31a5a1df4610424f81da32e40b08005049e32da16dc6b100a7014c31c821b01721fe2029c05320ba063a10dc7690c5a12420fec16103fa161406682f905b6086c05c87f9031e12a4276905d06e218b41ef418f8ff21354933818f09750b6e16d8b9f05b634c417981fc85f307f416d86b11a622e7c179c7610a0e30920fec2db000a07f216dc0ed000a05841c68cb71972093e5c084050a0e301a0fec0cd0432348a0cac16109ba)) (q (ReplayFast.packedGroup 6 0x1c47b08c5d070a067c7a34071800a3dac00081a0805f38540028f6b1eda42040009086800b321c0388f6d00f202dc099855f0aba07941a18f51046e385401784e3009e0b5425f925b259e1c8c3c386d9016602d4825921f0b6a041400287c30182037429092d2846f01e405b81e506863d4402782d500e20ed47b68c8701220844771803324b64b3c3c385250db206fc82593cb18ae487c054810502c5079603c816b862e44ba099c079062e44bc05b807906861ffc7a840b780e21ce47b6407980e23db434a80791ec20e2c70a838320be3d1a03cc0711eda072c760925b016e3d1c185837700f102de038869520be079203ccf510d8a3d62038d0890d6204cc7b08695016e084c10b8ee31e6e13141c2807900e24482099c695098a08dc358925b20be0fe43708e1505ca1b0c10982171dc63cdc099807902d601c4074806713b508de7a381cb1d821ac492d86d920961a847ac86c5046e3d420e5c1e3154106ce89782e5024a45b46c3417b842e38320bbc17702f606ca0c8c51b0a4d05160e5823b230a066c88181450d621f9c2d687ef22f202c42d4848f023611640c889690512094e70690b71e8108ee8c2819b2206072c0a2885d06860c9a0e5d1850336440c3f3848f24f2046c22c86b108ae22dc1b281cb0b5a101491887ef084e45e4336820f0a79072e8c2819b22061f9c42e868d08b21ac4661910505ce10a454e84de832341d42e7937e828b1f9c34686b104ba104a093c1cb01f2479a016c8fd150228b41198a7e800300b4572868f0692135c0fb82ed0032144461884b100020d2426b82ed003220b2000c349005a144400083e1005a2b94347834909ae0bb40fb90931102006461884b1002e4754206819910360ffa000c34909ae00b42888ae523b600041768019208616a425a8491209e0aec10e40ef8d1616f2016c34909ae0bb400a83e7012e0d2426b82ed003207dc00a904321260f9c122802d076a0f84993812713d603bc486409780a21474525918507c20da40ce8596805b0d2426b926500a20004176801520860f9c0c882a314e600b48bd85ae805b07dc1a484d70002410c02882ed002a06441518a7321260f9c1f08127003209141da80972202216c0168945158e2762016c4d720860d2484982ed002a0f9c1f08127032207dc28e84f1000201441518a73012e440400c824509de1384932802d002e026c0a28241259a4eec4d5419186920f9c26b926500a200041768015208606442d7861722f629ca0f3c7cd0f6e09c20c8c1f70692135c28e84f12086424c176801507ce0f840938019048a00ec27784ed09c24a449328051000200b400b83b509fe069404d81450482090c13780970356165c1b490950cee35244ac897905f246020a2c3b50a7225a46ef8d4d021638646f98e0f1c02031437b804f0996079c16a926f218a040c0a28190834b27644e589e50303071452e40ef921223f4479854501dd049e28e84a903022b7c1b481a50b2d00060fb8349065e049c1a484d721260b9411d805300020bb41ac802d002e2b4402883e70ba647742e28241240a07647328e671ac21b843568b2484770d2426b82ed00320d6400984ef2432147425d85c3105e14aa093c36b04760d2426b82ed06b2014c00b909315a2129c02885d311320f9c8ee85c50482094c19a87df0216049c6ea43359af6049c6c04253a3e61b84361837101d108ee1a4832f06ea135c1a4821305da00641ac87f900a600b40098ad1094e4174028852d042e0f9c2e992050266477434785c504a615e411d88b31dfe3c0c19a8ef486eb0d2426b805305da006400a909306d6129c085821707ce048c0998245128a0dc6236897c86d70d2419743598692014c93285bf10aa18341f391dd0cf24fda19ac03d24722c92199c37b1b850cae19584630e890cae2f48b22864f1004259431f908626bc1de88e081d73a947b28dcb1db63c7401882490246031407586bd20821c1460b91ae85f325e42a2897c8217365417c82e5063e3cf40b783271eba042c7aa83351c36061c4ed839306563dd41998f72866b410c5ae8f730c8620a41958a92864f0c9c5ae837b1ee90c7e17c83351ee6410c70d831f20860ccc36b8f74866b0be419a8f5524b61b648258236866b042c7ae8215064f0df470d4009a4121b84004847a863f0df47ae42f985ca0d241a18f731eaa3dbc092878685e70ca443540cd8e060332172c2f31bbe0b941c78e6c85cb0b9417982f91bbd0b961798ddf05ca0c7c73b8333064d014e02985a710a90cce26d922b065f085c2b0431f85ca4edc00a8d6305e6377c92d86d920960c7c193c37d1ce10c7e6b1831f1ce6042c8618aaf1cdd0b9618f8e731ac610cc73683491cee131418b831f1ce60d241a18e771cde39d417288a685e708641798e6d071a39e2179c2f31ce208641bd8e7885e70c7c73990431cee042c0448e6f05e60d941ca87d51ac50bce18f8e73021639bc8218e77065e47c45ae80011cf2188c73a8601064e175c59685cb05e50cbe18f8e73021639bc8218e77062e358c027832f072a4f1c3c4432f81120c7c739829502a639d46b1810b1cde410c73b8bbf08020b94000431f8712377c10c83871cf10c163f3849f0952201217cc3931cf10bce1f385911ce50b962eb872285bf17b4299803485a7065c8bf42c38b1a256c51f42b7a09e) (ReplayFast.packedGroup 6 0x3fc03f90b10baa09d41e98687166a2214304854314da139437a86f10e3a1b9c34c82af17f6142c0b2843502590ebe34383d30d661c843d28fdf27222cd4442809b075e30b20c6c3d3014e1a1c2a981c519de4d8c8dc83c1227e214439287210a86019c38890b10baa139404a850b22ea1e5c0c688b487ab038c0488186877736747ce833f1f110ec6358805287530ca424e886a8013132c092800924e50e9e3ed8fd50ba10e263589376870b07049308d1e8397072c7ef43838556097211bc1b9013608da1bad0b1074a088a1a7c5510d0a46aa199c3d3264d08361a2816283eb235441f83c700d906160c283d707b226fa0c2c8e107aa237a0becd191a2905e605c865f09da00d4406416389de499a0a8c0b90d51052e276926681cf482c89540ad81ce396a052c1f70ca502362e190d9255d01ce1e68ac6807f313c046402183e2027c0be80b90d8201cc01f817d017205d401083e307ce146c0a8818511760d3c17381f50acd0086039809f007e05f405c817901f2010c8cd82dd051237dc0104073813e05f405c817901f2010c8ed90970cbe197410891bd00e60a2494286c10f8e2372039c043013e05f405c8179212e197c01f80ad07c20d0c3248317080e197410891bd24f208640fb867723b60ed40ba80f90122038c139828908064a1452a82dd111a2efc94480a5009615b40a5807302c61314684820d0c82175c4538da4841b34d46338a830a5214947ca416390b23ea2039c09112d6216c21b816300e6189c551416392d6216c21b820d0a02058a106c37516a9058e4b5816300e6189c50d885a82c7058c10683510666376a1a8c5d7148508361ba8545254d058e01991230e260f0421b84eb15f5052e1398981029636847d1887f1d91052e4b58163041a28b457d82c5020a052a106c3c1041a041449c4163939a0dd2056d1db013e05f405c817901f2010c8cd86c105ba0a24056802082a30b4c9bd403f807e07dc4f3817d017203e413981510506027c3608351217e36d456e415181f20a242e9803f03ee279c0be80b9013e1b041a88a69042208640a89381150e42740b1896a807f05f40fb80b9070600fc1a8438393ce16420b1c43b1b69052e57f891d16122bcc56c814b037e02a41e3816286f346a48aa4221844209ba1baca81054e29c21b8d0cd0ae90dae25885d10a650d96873869100090d6e30b80c086b3186c560435387b642aa16bc3bb05ad000e2e08002822f127c08b40418c360102077c5a901dd0c160588cf2819f065c06742bd83820af2013c0270fe1036e25c84a281870a04182408b8116036a03bc077018503d630080f4831f157c0c74335895e17e2197c68b15dd09461288d24822f12ac08b415b8a96056a086c3b502190c9e10a884c8643221434487a5012242c43da821c863743342e6430b87ba279a180c1970c850be609282e4854b133c265900c84e3470c4be42559d9a22247d642338466324427f82550f01097605381c50d0e4e4452e872109fe0956858881d03f1072e2a986b30d7242c43d685d5039615a211dca81238625e211bc55307a6029c34480bb0d721eb430485690cfe2c2a110d10b0b924a22104c8931501069610e837924cd03f651692d110b5037e44a84691309025e0dd81c511c9006604b80df01fa03ec13980470086004c00c820911b6170c8ef81a523ba0ea2104c2732426171427b81a523ba18f20d2c5ab02830c043034019812e037c07d82730032005c00983e107ce1a3c10481f30a22145c61885570282484c2e28ab70e1217fc30d928e8283037c1f082730032025c00983e70412144434785171862155c07e80470282084c10b91bf00a6056c2968579089e1cd445981ac8283004c139820903e603f407d80470086069204bc0df01f609cc0238043002a004c57682210282437c06f8013002a010c02380fb01fa4c9c11083e715da025c717822b81360a9204bc05109a6025c495414187ce0f8407e80fb008e010c00c80150736191c0f981a50282084c10b852f1926027493b93f912562452110caed12d2181c1b7809d14ca236a06fc04700861ac4303827301f6004c02180470d62037c4b4832101fa005411083dd21be0d94532811303e60692110c043008e03ec358801304e6037c1f1896926e21f8450e40df8a360d4c10483e301be437a104c44703f1069600c90df0456181c70681a507c20f9c104839d0d6e088428885170d1e30c429982df06b6170c12a422180764c9c17f8067014e251404d80bb0d721eb442d915312f1069686f83551c1a181c11584ff0076146c99382ff12d2287496687e107ba415410e82a310b61774110809b0349088605380bb22ca1acc3a78abe8413006400a921315da0f841f385110b8a145c34782088417006400a801305b908261ce820a8083082414d4039808200e471641e586f6357a0d0c6b107cd067e8538600830b23242ab8559069505ae89e8a20826716943fd84908183499489340b79bae180442d40b5913216bc2f581d0816704ac2ed824904fe1c5438c87050d5a1bb458f4079899e176c906861880e3251c0c29200805f0c6c6a390e3239500166c7802f000a3dac03892b11e8e00bc10c907280e305ac0388f6d000a3dac265831700660d241a281f31ec23d4476981dd0f9608847604071843200be01786b1005e085c0028f6b1c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x406c8d9800901d504ce01a81f701fe0ec40d8803509aa13bc099802f03ee009412b81f3097607262c383d683630db40449376826700d4277801d114202941d884d50a3a03fc177802f03ee13fc0368133071106167a18f650722384c099c08906d901b603681f511aa20fc2a880a907321eec3a789850f4a15a433b848a81f7122c246865f160900d601a83b50be6122c28d8591006902be0fb80ae806b17cc2f687e703ee1444134853301f600d41d8802f0266101c0c2821521bd061628d84070be617b43f381f70a2209a429983b1043a48f48ed83e7036104ce2d487e70a3607dc26a807107c20f9c09991db209e0aec459817c81fb010445940fb8a2217b42f981f703aa14d41344035806a119c01785ed03ee477c4be403583ee00bc28d803501f6268c15189bf132e237c0c2825d12c503ee8f6821501f6146c1f040fb8a220ec42f987e70002437c1ce82de806b03ec01a80fd03ee502c28883b1005e13540e491db128a25f44b6838312b1072605c8380806b00d40fb851103e617b401784d503922a6447c41c9806a07cc28d802f11f214d40fb84d518fe1c240d191890fd903f601a851103e6146c01785ed03ee135461d8c7f0e122a640d187ed0a6a462201ac1f70a3600bc002828f006a0cec4d283d311b100d60fb8511076217b40178035133223844b280a723be271c33e83c1007602442a784b5043900ee053865107820dd439040358a3600bc27f8035131e23644af81c510cd00d601784ff006a153c07e885123b600ea07ec0350a9e02e428d83b1005e13fc46b895d01fa08740fd85352196168c85883ed133903f60fb828f000a4ac41d5903707420f8201ac1f70a3602e428883b10bda17cc01784d509420b7c25a803506b20874958896b1c0503ee01789bf076216a44e188df03860c844b140af851e0be4002402f83ee04f407d81c901f202bc288802f080a2ce491f8312805f00bc33481c909aa03ec05781f3050a40ac3f38211042a03f4099829c81fb19a43f384d5080e456c45c8133080a17b42f984070ab60edc11a402f8392101426a80fb015e07cc28883b1050a40ac0fb90cd0fce03e410882a11f9617b42f98407023e0b7c25083b3042a0a748ad88b9076e0aa401780fd1d8d0a769e283e4839303ec26a81f301f202bc10887e703ee014428e926501821da430b8e3109da13bc7e5902b2332123c20281c907ca23a42cb41c98fce45f41db892307bd02be0fb84d5039203ec277851d027a17b42f987e70696169420290fb0a662ce41f380af063107260fb813d06d603ec20383b103e6072414e8ecd0f3a37ea1ddc0510c1e124214ec29d01f60eea14ec1f7219a03e407d87e703e6030414283fd09220fdc14e436b81f607dc0f1836b027a433407c83d101820a141fb83fd8cd240ac3f388970a220ec410e853506950fde0fb80c10a2217cc7e587e705be0ecc1f043d181f60dac1ddc48f07cd0dae0fb813d080e0d1e1d88606853b14441d885f3080e19a416f8e4483930ed49e0859081f7072420380fa84b300cc1e840fd81fa36646be87071b3d03f6725825910823e0207dc7e709aa03f428987ef0762072407d80f90b4e48c4511829d0a7a23a410e429d842243fc86f40fb83ee4334107851b09aa0c140e4821503ee07cc8858fcb01fa101431a862f0a4618e43f380f301f648c41dd834719d20dac41c42098b6e0fc207ec51b039203e43f381f709aa144c8668cf301fa083c43240fd83ee13540e4851b219a03e42d790a1109e072428d84d501f207dc8668cf303e60a742d790a1080a442c9e08485076a0d1c01782092046097407e429d8b5e22cc2c1829c805f001479a8ef51e5a00bc79743f1907a437468f43ef8b6a11321f6c7a520890fae0c38cc51a1e102c1a280610172011465f43df9e363bcc7fe900507de3e6a1ebc53912d10f160548551215a451a19cc0a9078a0ce21ddc2150c0d08de46a8895107e08dc16141aba24e31f48ac413983560674024860703ee07cc10a8139113e45fc13780de875f24b485281b0866b36a40918e8e8647154c33f856882870a3c3588d93028600041c68d86851f0a3c0008d8707620e346c9428f80a6050e6c5812d870e364a086c2b522f504060e383d7051e2b6c3eb40d5a5d24ab2049c10d0775003e358810101aa101c5ae83b109b2050c3f3812d01260a1c2008323001e1aa431c85490b220c9445781d104bd003e0498287001d024e08080930bea19ca049c10101aa10040a1812d14a210042038b5d076213642c8825f1d46400c72383051e4205b4049429184be22bc064418d804608f20b2c9db0872278a0a1c3e7025b04b48f6885d001d04b610b86b101720f84080812d20ba198c007412d8a92123c2d492310512156419a40ff89ae0d149c54099813216a408085a90fce032c15c91968197183c30683f6813316a484f40958d0e063413a80950e4e4e4408281c5057e029c0a1829101310256053868707a640e437f87a9061a1cb42ea8b350c12150c04a4099831a0ebc06587630d6a0262065c18d0d0e1b1c3b2809920721ae439387ad025a4e4204cc2bf038a029c08283af01fe01fc85885d50e9e09d41e9830d1fbe1cb404c812b00c605948d786eb0dd240fc10290d1093644ec34f850d019610620b2c5bb09d21072096c2bf038a029c082818d075e) (ReplayFast.packedGroup 6 0x1860fb800500b202e401784d5006a04ca02ec009000207dc02e8005006a00bc4b4806103ee017400280350762135428e84e1005e00240ab81f3048e2bb40eb8fe524e61b64820838d1b5646bc767406183ee017400280350762135428e84ed00b200bc00483b503e6165427f80e112d208ec135928b22f6216c0e18f4b15a6178202ec035005e01844b4805d006a13540f981f7010d018602e8069006a13540f981f700c2021e63f819b230a0302034c03524f20302030c06903ee00bc0048143006a055c1da859509fe101c46280610252021c5958ae710a2154c526408783ee00240a18129006a055c20388c500a2016405c83b509aa165427f8437010e2b842028324810f0fc4104865510a22b12034c1f7005e002401a81570b2a13fc057806100020eaa030c98f134e25fc43a820880bb00d426a851d09da014402c80b9005e00240ab81f70b2a13fc367930121ca20241928405080233144fd8061015e231402e89a680c34c044b4405980b2018400483490d62085450e4061805e07dc01a81f300d24b34043896900c200bc0fb806900120d240a180a305ca04944cb845b08160fcc4ca40a3805e07dc4f0817a810f00240fb803503e601a496683490d6200bc051883f010d028e0048061005e070c0fb803503e601a496683490d620a8c1da84ff14ba0b0c043c2151c1901a603082a300120ed401a802f09fe01a40ca8b53038601b652e891680d300d4034800900c20a8c01783b5038601b484d8f4a80db018401780351e9600d426a830500120ed40f981f70b2a13fc0368b0721d2154c523406d8bc216c42da85b704d62af2034c061054600241da8035005e07dc27f8005032a2d4c94187270f52182448b4061806a1354182800903e600bc0fb82150a620ec44b480590692383202cc03506b500fe4b688d312b209744bc402b8b0a449a012c7e7246100261d8802502d60094017802b076200fc02b885d001200d49f8829f24510096017802b076200fc02b803510ba07cc0fb8025080e016496680de80b346cc03881b0804b00bc01583b1004a00fc01a805110ba0d3417787e10fce00d40f9802f03ee13fc96681bb00d900fe0fb8143113e07dc00280350056217400481f3005e03fc01f8401281a109449681a3177e2b5a01fc40705ca0494018840123663d7c7a783a91d7d0096017802b10ba070c1d887e7006a07dc0128005113e03fc203885726020182012c3b10fce016401280690c0e0874200803e80d300240128367076200ac3f38059144605e4017805710ba135401a81f303ee458c14a816b0376037c09c90e5022e2a62012c3b100561f9c02c8a23005e015c42e8009006a00948b180a3247e011406f8139075e02940de8a5e804b00bc01580570762181c0348407010e009202cc4d5006a07cc01781f7060a0f5a015c7e7030a00d402c84d501ee00ac18285af041e0aec1fa81a3207903de0fb8143000a038435880f7024a0b94203889e81ef016401a802f01ee255423689c881ef00ac0fb8059006a135418282a303e600bc2ca84ff02ee19fc0e485e30f8a1cac165899d0a8a03da0e4c5b104d623aa0bbc953136e0fbc4cc40e1806a0302030c03509aa1474277802f03ee165427f8005015e050c04489a7131e0176104897e80b300d4060803509aa00ac182800903e6016402e80ff08020ba420392a90b3e01843f380e080bb08540154059805608543f3834d0056002402c81c902ee017416e41c9806a13544d6405980b20b742cf41bb806a13540dd834d00a24a44170824e837713bc17d851c805700ac05c8185806a00bc0fb84d5026707cc029ccf318fa0f5a015c0350056014c1a680c080a707dc01a84d509de1474358889f0057014c004803509aa100407f80b9008a04cc9588407198a343c0f983eb00c2066411c802a8267011400480a280a70d1c2038401076207dc10e8187007e021c0348261004b07dc0128052810f22bc1c3875e80a700d401781f7112a02940f980fb090100966a4807107163c12004c0530012009401a802f03ee135404381f303921042043c087026600bc029834d0802101c004803503ee135412b80eb030a486c02b81b19e9611a44a2418580e224fc5a040eb895200941b08986810f00bc004803503ee13fc42e89e703e603ec11b4053806a0304011802509aa00d493281f300a2002401781f700a617c4309824307ad014e0178009006a185c26a81f300a200940fb89690a7240843f64009801207dc017814302660094011801500a60d34200808680a700244f3885d03ee04cc002802f0286022401a84d50b2a13fc28e84ed00a602bc4a6898f134e26a40dd83f1238216d44cf4053880a014a044c33b06523d3a029c133001207dc0178143004a008c00a8087069a014c0d8408789060014203848b05ca19840928e29063e3d3c0d48f5e801307dc0178143000a00d400480eb0112075404390e5080e1ac4172812507722b5a043c089010e04cc012803509aa061420092dd08461ac41d341d581d602240fb8133069a014c1b6418589aa0144200832481d70024099801503ee03ac1a680530b220612075c1f70286001401784d5080e0bb417286b1024a0ee47ab400983ee001409980250046005401a802f09aa38a41d68257238e1fec0f980890d620c5c1a685850b0e050c203832505ca)) (q (ReplayFast.packedGroup 6 0x2480482150726392201ec00b007a101c803403d808600f2029c0e70cdd010e0078215245100f62ca800b01ea00260238069080600f400481f71f961f9c0798047124e100c07c93c109ae010c718811101d60de415a884e808700240fb8407008e100c07c8043023e40b42b680531b1637346b98dc51b66176c45583171321014e030806d00f20ca4029407980f23f82029c05300f23b72036c0792001018675f8f5f01123d3c029c41709d206bc1d44043a782047c885805300d201846c58089008501860308d731dba3adc7688ed50bb60ca4456406180c237147ed90011e320ca4059406180da176c0308d7f1e220ca487693dd05e501b66e6805511863f82034c3451321018612485db11462f3c13f40539dae00147fe8f1b049207fc530845f13a9010e75f80051ebe3bdc44e8f4e801307dc0218215008e100c1518217041e1f9c02981c30012146c4c840098012135c27f80ff00c2108c62280e5064a44141b0856680c32d4c036819480a7034407d848b13ce217415981208087100c01ec009042e06da01cc88b12f9008620380f48017002c77582110c0e003600582131dd5002e0058fc7001a085c7bd400d80163f1c007800d1f92008430f80391f8a0c540af81668073008400680390c3e3f246d4815f0c3100e60068fc9099e002c7e3800f1e86174c0f981db0dbe1c7436c90410042187c358821902c638b412a817104ee0ac2010c00b1f8e008410c8e2c804300347e484cf00163f1c00793f50db21b7c37787a3004243ac24c8039062a189c2cc4039801a3f249fa86d90dde0084875851f001624ac7e34021801a3f240058fc7001e3d0c1468f0b0d6200842e9831520ba499a010c28b27ea1b7c38b87a310aa08fc123827d054e166a006c00b1f8e00347168021007200ac7e281670db21bbc875851f115100e60158fc502ce1b7c38e861f02e20aba010c00d0072002c7e3800f1e8600ac7e281670dbe1c7436c904109b20a8c05c828b051a3c2c2c3928b1d1e193c1b7814107f6187c319862d09e60ac427c806104ee0952006c00b04323f1a005cda9010e38b405280530066132c0108f4303ba1b6437790d100d214941008553040a01f403a800d000e1b7c38e87052082412c01e80871c5a010c658882700163c2c06980af0182125c0f48ecd26f2089447a90b1043e3eb2060c0330996077436f87a30db24104021878d01823f1400487c11f9103064ab84e31d9a23d47d640af848e40ac057400b840a01f4005800704022d1c1178683049615f40668224815f00cc26581dd0dbe1e8c0628fc8804300f40198053099600847e4802b1f8a496c36c904103e23b345fd824720563c2c22584051f81008601e80871c5a008401980530a4a41a436c86ef040a01d48b140878066014c2658ba480d300cc0298525099607744c686d90dde30b471682150c523dea01ec0530a4a132c747803d00d23d0c19a81e10db21bbc102800b241101a66d48e8f00a601a47e2925b0db21bbc6168e2d014a3a3c26580530c5205bc0ef406984e6014c29284cb09fe00247e4877f0db21b7c36e86ef0e3a1e8461682011c5a08547bd86252786077c156855302d22142029c28b015e0304029808701b23f2474780691e85021e057828b234e02bc06980871c5a010c0608fc900a63d0c14592890ada041c04f8b2102220de422481f31f8903163128f431f9223c47e14053815e021c716828b018a034c0298281234d031674780c11f9202bc043828b018a03663ec8fc0818b1dfc36f87a31c5a312405240c1815e0a2c265802b2516161c7e28e8f007a03047a18b8b047e3b3412381dd0db241045fd8da8818302bc145928b1d1e021c71680a502de02bc145928b1d1e00ac7e284e70dc21b0c13980e917e23f0a057c0871c5a3c2c14680a5842a3dea043c53f010d028e272833f10fd021e048860680d30cd43c840619f5a3f14645898880bb0ef48d14059866608ea02bc0010d62499c42e905c8093204c7088049062e0f841cd83aa809338343588e0d1026384429783e1072a0e6c02b892b07ce1a341ce87e70eba148c309821705fa0124535405780ae0e3c7078e171a9a31c464440579c22204c6c38f4907c24f1c1ca839b18ae3cfa029c02125cd00d64ec894504ea2752017c0c50d2d00ae01a802b00120174358805902ae4b74893802f22fe108a017c02b006a07dc01781f3259a25a420280608057015c01a802f0fc20174004805306921ac402c802f09aa00d40f981f7005601a4298923d12d23832034ccf322f64a2a015c05d0d620164004803503e607dc034819b091200ac137866d22fe18aa015c00900d2122402e8349081616141ee80530d6200d42e8802b1a0e199492f90de805700d402e86b100b205240154069801201741a484d5006a461497c406180ba0c5c8b68009069207cc0fb81431d7a06cc12c4053801201741a4805900c207340298d0f097a0362029c4d5006a07cc0048157005e016403081cd0582017493c83490d6202e40fb81750356014c7a0406180ae01743588059005e002401a83b503ee13fc0ca8b530d0e22f448b8a91074a1a1c05381ca80af07dc002805d0d6201640178009006a0ed4030806922f6015c4fd84ff04763d2c874855305fd01a602c805d0d6201848bf81f7000a00d40f9802f12d209ac1378115251d) (ReplayFast.packedGroup 6 0x256201fc85b001e0bfc993841b047500ae00b83f90005007e3588017003e00ac2a484d9001e0ec404e8009002e18cc84b819b1492123c4b48219009100ae8e9800923b613642a6852d002e47ac10b829b1166003c42a82db0d62417401580d9248e07bc009801d05da0294021402b801e002442a91d305b6149a00fc407007d005e015801704822154004801f0056005c12084ab001e01040e78370808300ac00b92fd031249e4028401f8056005c120858b09564bf400780090d62477493381f8802f01040f980090082007c015800f088e1ac400b93b7003e304c0e9840e8083034c007802b03120364206402b8d62003c00480410a4e016c015805300c207b4038804709b603d499684890f5501c6004800f0082149c01581cf039a016c0298213042e018442a8219081e090c93b832b090a38bc986932510b605c4039894480c30024020805b001e149c029821700e2016c0f6801a80a7161c8d881d30952006a015c009001e0104293802b0b0e46148d8402b80124614030800f0012016c13281e30082149c42a802b001e085c10c885b016e014c88089eb045a032c04d80a70df62792015c02b0ce10186007800917d6016c13380410a4e046410b806110aa01c630693f680c3003c10c83f900c20cb432383e10746022c00c804880c3003c576804880b7003c004804103f101462048155081901060078033001e499c0a5805109e209bc0cd9185125500ae10b8d0e801b0f6c02d8c9080130034015800f0082180426986b107ce002440b4041801a010410c86b107ce085c109905d0056003c0d280f4801b068400640538d56442472c400d8056003c2a4854b001a1a2c05c400d8d621644004800d00a6058c45c916c80a71ac42c8802b00c100260d080090342136c023800f0d62424c09e807112fa119c4bb400980560b8c0238009001e103402987e5042e465a029c04705c60024109800f0006216c08e820d042e1f1a015c00f09b200ac358859107ce022406d81970c7208640299093080222bc064825e80a7036c35883e70b2200ac0068053191645b206dc08923a5032609e80c881131ac41f38591005613640078c0d042e086404488552456036c849803f0802061c45791b50b6604f421640db89b200ac0078c0d0d620f9c044881681b300ac0fc40d1858a029c07840cd93b6118c54540b5944602d2065c3cd07962422062c7e7019503063f382b681731f9c4da40b58fce151a059c7e712e502be3f3870a814b1f9c12240a38fce41f204ec7e70e1d025e3f38cc281271f9c4a740898fce19d2043c7e71f0901f63f3891280371f9c00d407b8fce01ea03cc7e70a1d01be3f387fa80db1f9c3f740698fce1faa02fceab02da395a02ac055089d016620a92c680ab00ac18e4053842e0542026c09b00b9011e1da804710ba0102023c6b1076a003c020804d008e04f402991ed00b2001419892ba80a7136c99686b1008222c41da805710e60efa026c4db0d620bb2020c6b10b21000e02686b100062d7430f800f0082136c80d8faf10b6152402980051222076436f87a300d2176402a805f1ba901a680a86f91e49014e7d7885b027a187c64e885d230a066c524896905ca042c2eb84cf1b22182c77c4003809a003c02087e700a61f9482b868b0006056a029c0010d622d74026800f2606052c318818710ba164403888af027a2512026c6b116ba003c020804d00022b4410b818701fa02da026c6b116ba085c0c3804d0b2222bc47289e913ca1ac42c8800f13b2272c12e88b302ba2112026c6b116ba085c0c3800f0082013445789e511ca2764109927d139622cc12e404d96ba061c007853f009a0f3448488fd11ca27ac4798097220e154c19e404d830e276c47f91010aaa441c5f281a7099e048c03740418d6200fe2008b5d005600fc31c81970b52216c020885d0b22097c4578164808300fc2d3862d08021f9c26d93b707ce0f8400a91850ff606640ce8455013a1aa41d9403f96ba003c02683b515a204f410b8041030e22cc0be803e809b013426d8213116200ac2008b5d001e085c0c3847d0b5e036c02993c11166024c0be89a880a7061c2c88291184e22bc05a404d916200ac2008b5d001e47b486d859108a2085c0c389b8807b0a1c44c804d0a3600f2026c04d008e04f2026c991033d010e41d921323f100ee9a185648067149c2e2802b23b9008603381008013002401086b10c850086004800b0066274c01040338086101c007840300a607dc63d80331dba3b5c76c8ed50ae613043dc86e324b635ca019c407001e010c201805318f6101c0fb80430806014c007827313a20a943218069009a00cc86386df0db61e8c34c806d067e04dc1638509125219fc2a9803b15d101b680593fd1ffd01a66e68dc91b8a15cc1a84053801e3e847cf8ec71f32131c311857303ee3e847bf8f9d0126164c5eb404383e2101c021805310b5010e2e980688013002c021800880d3231c08e4053880e07cc300404383e2101c0f980f4807b101c3004009801600f420380431dba00240298601244a3b62029c00900863b642038edd0bae003c76d84031daa15cc10a80531bf5010e02180690bae085c09b8403042a355c6e28dcb0ae6014a034c043080e0024036811d00d101b60518dcc80d3101c02181371b99010e20380090086018600780f48087))) (q (q (ReplayFast.packedGroup 6 0x9c2d685a9091e21743469279080e417c20090970332416c0008aed000e00141728125129a118c4d04001800600041f08013073600b402b8047067e011402c4013800609440228393008e3dc2007c0270b5a16a4247868d24f2003c0fb810d003a417c8538401212e0a24009801520ce066400f905b0e6a033412883931846018c0f3401d804e07dc00785a70b5a21741f0806f0b52123c93c828903e201440588215041e02145998093003a0332028c0270b52123c0f892790512003c0fb885d07c216b42d3868d22f2052405a806d07361ff457890df247a102a013c0030d1a18ec306860f004e01ec3de40278d1a425c0ce819b10ba01f41ee863b0c1a183c321810d24fe44142de848f24f20854107807f004e25840008081073607e447b856b00a1009e3469097033a066c0cc885d220a10a41838309004e0e6c04b808f229a0bac86f407f83e201fc044842906122cf40f74089a28a02061d9836908fe115c206407f893e0cdc27d837308fe0eca03ec68d0c76183430785bd091e217493c83e106c6051403e896100020d0c17380b3012e01fc0f881ed12d208a41b2885a80ff497c91e8d1a80f321b41a94077887e1fa2038c8f7060501ae55885451559018e04d81fc808f001c19f8004805f0494017402da3e200b2022c22b264d001e00380031b25001e0388d910996011c6c5806b1b0e018c6bb83931a9a01140028077080e137485382e50102100418b8c4b1b1236343c786d905aa138c20b855f0dde412c58c82f7211e0bc42bd8577000e02ac95a4077800a01c46c884cb0a7e365484685d726dd01c60238d8b00d600046c340638422018a023c06b1b0e011c096406b80d60e3410c8d9280d70e3c6a640638726353202dc37d1fb101663e4837b1c81015e12681e51aa900b610180ad06fa3fe200dc85b0036408c13b809b13a9007618790df0462181a006c8fd003a27640dc800d072a2a04038809b005a016c0358a84805b01e400ec01d150a00b48ed846714fd00b6006839510b601c4016810f12da003454088fd225219748a592ad06aa02243a8913a805b23f4540800d078e043c4b68a7f258e1e0c3b2843d069e0d541ca807102a60224229401d91fa043c4b681bf001a000c540927914fe00b4342801d10b610f41a784a506fe0ce200ec07d2151003654088fd07a629e400d800d273a29fc2348467150a2054021400d80a6003408793c500ad003600688fd00a62a1454091db00ed003647e8a7712da019c5408a7f0876003200dc01b14ee216c54088fd145a029c8a986e50f5a25b435c810f13b206e404d80ba8037006c540885b0cfe29e447e8317011625b40df827900b229fc22c8a7b0b6a28b416280a70aa602948fe83230a06140404e80bd00c601fc00e86fd0dfe1d9407691d125aa14842bd86d480ff029c16281050b6a06fc2868bfb25aa1ba43b3876b0eca40fc37f80d102c2088c03f8521052e081204ec6b5013a1aca052c7a70f4a02763b290b10139016642d801b14f2022c4b6827912d20c5c13992c70f061e043b290b100b229ec04ed2d50a1a0076540801d11f9016654088fd259a078c00ed3ad1459006e53c801b10b602744b680b714fe28b4963878520721e0485887830eca23f40df805900c61e2c5408a79014a19fc42380a70aa60d4c3cc80b90316040c00e84ac81730c5c53c8a5b0a1a4b549b88a7a816f29e442d801b013a25b405288fd07ba000c0029005051207dc0f88dc7048e400c76b8065106e2fea052c43d086e29fc22c8a7a813b006c045c10f10fa01e609a8a7e8037216c54088fd14ee01e44b6810f003606e44ec40798a0a19fc21f80790f5e1f149d98a2680f31aec365830d032604c200dc10f13b2216c53b801b150219fc47e809b00f22a042a2848f1509006e540801b14fd02261f483f323a229ea03cd181145901de50f89d880e323f45408a7d14f20d5c3a787a500e221bc542407191fa29f45408a7906ae116c53f87550d7649e402089d880d702a43024061842a0522006c00d014e28b2016c02d14ed016e02d805310b5016e00188fd0d1a43ec4b68a810c2245e402d8a7910f629dc3728a2c80b71a3487d896d023629ec21b85b5020a49e447e80a9078e15448c28199226a15041aa83e9072d00b65408a7f00a6216c21c85050059015e4ec8a7f08d62a12029c0030b521a2c88293a10bf61834307807a809b16a4345863b00f20cba021c0430b52003c32140438b521a2c062863e808306e4026403f84f60e1201bc283032100ae007821c803f18b43f9401d806e01da00dc35d0591005e1ed821b1121000e004802b09fe007c00786b1042e084c01f87e520ae00cc8ee868f0af216fc2e0801b00062a3c53b8a2f11fe4aec54381808007005c01584d30d62007c01f800f0006113c02092190826007405291db116d010600b802b09a61ac40208003a126000a020c03f001e007c8ee85c10b7e006c109868f042e00cc82b87e50af206b48ed88b2807f00ac35881f3002e003c9338163029609ac01f905d00ae0eac2478968807f00ac3588017042e216c10984ff0a7e2a3c53b8a2f11fe0104188402b8d62085c0048213002e007c00780b70056180442d8041007e2fac0fc92470c8d01065478a2f11fe01ac33f810924f2276a01fc01f001e180442d803f000a10fc46989790836) (ReplayFast.packedGroup 6 0x2e002801900460034004885b003a005c05385530016071c342846907264e3c8e4936303c6074413992cd0035007623489ca802f1a142a980a706a60f0400b86b90bbe1eb443c4009800e002404c80268017002c00c8551000e003400281c70046132400e8cfd12de02444e0846913b5002e1ca83e3000e00140e38019004600940a68099001600841a78377094900960038009004a009e077859c804b0064011800d000a071c42d801d00420d3c1bf84a48043001400c8023001a216c00e839507c61a14010837d0789008627f85df04b6163a00ec0a90d0a0f0400b85df0785001e0028469003a008400380250032003467787270f521ca435c8023000a1a1403c4007800a001c23389e8800f009c1518006804f003400281c70032008c1a091410e521ae401284670e5a04ac4be4025804a0012003c005000e00962338a3c800f09cc006800500321a1405384670ace09c40038a930a36023401c82328043159c193864a80330f3c0068005004a00644bc800508d2279415c81828033006442d800500120084077802588ce2ad2010c00508b62a9a00cc4c90009001e486817f12fa02fc1ea8020800b00ac1398aad0046241c00681c5000a2a340128977000e0a8c016885b0a0a05fc51b89e3014e182404d9168800f00145468907001a07145568687059e1c9c3d4800700a6009c42d4007955a0014012897707ce008c0048ab100d611b42308f9f13c62a9410a864a800b241c00681c5155a1a1c00282cf0e4e1ea40038ab1110a28da003c00d120e07145568687000a0b3c39486cd005609cc004800705720ad44f18a6f0136051c0b9804d01c604f47a54007955a0034343802b04e6008c48380431e9605fc51b888313c50016483800d038a00ac1398aad00460a8c00380430d023d2c866817f027a28dc88e8019005e001487881eb0b71001e151806b0e1a42740158273001205fc4bb8f4b225a001c06085c51a6646f408c820b040e020a017c13d0222030c110914f0cbe19b40fc84ff0a322974151831a805b0a8c021870d02764272015ca37005e241c556800d19de1ca435c802d004646e47ef81fb012200ac483806b01360ae44f1402f920e2ab40068cef0e4e1ea4343802323fa28da016caad0046241c51b8553001a071467788510e4213fc858812f0f31009e8a98a36804b28dc4838a8d155a008c0068ac710b6014c0074007801a2ab448381bf023e001c7a5912d004a1acc81c90b10e4e450415180430e1a28dc2a9879903c60d7a012c00d120e2ab4011872d146d008e1e983cf076a008c4f388e480470004236890c803f000400acaa910150046a058001002a00448ed89ea802300342a981c5002215148db9363006e476c01a4011801a00042e9897d006e299c13a8a0f23720b5c00884591535005600686870002154c00a80a727224e548fb87290a8a026c1bf871f13d244ec61f83dd15350056469890d038215144c1400f801a1a1c00793c50ba615bc00681c5014e1a1c2a983e7050e00549ca918102b20a8c0489253003b27a423389e2802b00f41c6800a801f029c2a9800f0026164400a894b215e01aa00ac00d0b2200549ca8a8d0546119c0218a928027003c0538553000200340098015152646dc8ed89da802b0f64186902f26a5004e00686870002003c2e980a71296019c1ec830d227e1acc13990b100aa432c008c545012a2a8a007c05312fa119c8db897723b62512002d0cd21ed000642e83b524f2123c01385a90b5a000443d9185000606d40cd800504e625a4993804512e2003c31780b10a62292413681e30cda0bfc11386b300b9003e24780270b5200144b48273230a066c00185ad22f245fc1cf806c800b00048c28199004e000c0a2887b091e49e4002800f00221014009925f042a490a009c0270002051493c848f0d1a21ec00191850332004420285a90792066c2d690df0026008c683861102920d840588025010e13d40514013800221ec013800321be07dc50e814524f2123c8c281990022101418b83670952044c35b804b1f9e45b44ff812501ad0046205923d08ae3e3a007c0270b52000424780050d1a0f240fb91850332000c43d85ad0b4e217424183430802416c0078215144602bc05a400f88020d0c20381f70006003c0088eab00be403c243901280230e4c0568d5b1c9e37ac71c84bf06f62b340638e41177e19941b18075004608f4131851f1c0e23046ff400f88020d0c203824700060c5c0078011072637a46f2882503e23772008c1f70b2a3abc74c8d6f098a0a62007c401068607dc00183170b5a003c0088e3d1ca606a46af4011848e00446dc8dcf049a209433282631ae90046092801300221e1c80840139fce016c6318bbf0cca0634789400f86860c5c1c98247015a003c6ac8d5306f620946aa8d4b266e02ba007c3b50062003c71b82d906f638d45df866500ea008c11e82631c0a2b2c017400f8062049425f82472442138c35386af209641043cf837b0d262fec9229379145a0b5c4684005800a001c013800f080e0b9409291850332100482d848f24f225142318974801f0004001887b04a6018402440018d1a003c0008003002601247a0821502921b22009c0270002000c086931d0d1a425c0cd800f0b4e16b442e83e100de16a4247896915da14c483a8a49228a0eec3234001801e)) (q (ReplayFast.packedGroup 5 0x2772008c5d30012001c0028001001e008c008897d13d2007c40087290d72004e04d8fdf147900460048a33001e0014001800908da004443e89dc802300240038005003a0b5a007c00900360012004c003000a0c2c004400b838a0b4439287bf0eca1b1c21b810522a24e9c01f91d10a2a013c032850105ea1afc8354009800a043c000800912fa003c54d4009821e00240058a970a8a004a005c00b000e32ac005867d000e0714087800910b6053c16687250eca11845538005021e25e4894811b0cba035454f400b800a043c001800100162a5c54d8545002600445184013800e2a5c01181c512e24d8c2a98a30801700140878001001625f4007c00500022ad40038abb05ae216c13982750066299a005c2a7000e0a8c002810f00060004005896b14e22aec16b885b04ea004401b8a28801700140e691290cba002a001c00f000a000400c800310b64f140098a3c801f000c42d8019000a00040038015001e11b44e540158006002442d4013800e004c00240038ba6001c00c8023038a0014000800315262b1c282897d021e00841168553002a2142010c0050002000c00c8a930a0a00640038023000a00040e28a5d1479000e00c80070046071400180210a0a151401d40218032001c0018a2f0d0e221c9c840038ba6001c00c8023038a001400082ab0006276c0878aed1296497451740038556001c00c8023038a00140008ac70a0a000c087822d0aa6214400ec27304ee2fac4ea40038546001c00c8003038a0c844ac4019951e006442d801d12f201cc003401d800a043c00dc9e500023a5a00cc005278a00140008ab5001227941558007151e25e4033867d038a28e405393910e521ae4a0580bc8013476c0024007800a00044868009000a476c0034017a5820a4a003c0050002243400388d3021e002623688e4800f216c48480050002243433d811f0006003499382bf0012001c47289eb005211943928721120a1efc08d8903086e16d49d380dd031e3e92003c009000a0034000890d039a44a432e8007054e23ec005c81121dd001e006885b057a047c993800d10b6242401180068013047c993800d10b6242401182a3057a001c42d8005001a0a8c15e87250eca000448688e505761194482811b25f6240a003c07711fe001408788d3038200044868909061621dc4804005800e002400288e48013001c7ad4005800e0014004809908ce2432004c85b000e0024469801900460014264800c801300640038023000a00348b7812704e6107c25b40078032008c002800d000e002442d84c90016006c04880a1013e005c4ac80690fb9006e15c8301019e0b4c4e0902900e1) (q (ReplayFast.packedGroup 2 0x1c0078023002627a2005c0112386216c0078687000e00240018317000a002c00a40178e521ae4003800900060014000801713d201049ce8a9a802f000c002868f0e4e1ea4003800f001211b4437939b13b9004600180050002004442d868f0032005c4be40198022216c0048a33278a001200ac9df08b2) (ReplayFast.packedGroup 1 0x34005800f0d0e001c0088009000600140008cef2722470c13a8037027d002e0078011000e005c42d80131576002a009c7290d7211b400280010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30389 : (runProg 6 (evenMask 217) (s30389,get4 s30389 0) p30389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h46 h68 h82 h84 h86 h88 h90 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4068 u26 26) u90 90),Z7822,(R u1 Z3 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z5147 u96 96),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u106 Z2170 106),Z6123,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3121 u108 108),Z6959,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4502 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z1428 84),(R (R (R (R Z5539 u26 26) u90 90) u96 96) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6459,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z7120,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z512,(R (R (R Z4818 u26 26) u72 72) u90 90),Z512,Z512⟩,⟨Z1799,(R (R Z5747 u96 96) u120 120),Z1799,Z1799⟩,⟨Z2652,Z6624,Z2652,Z2652⟩,⟨Z3542,Z7581,Z3542,Z3542⟩⟩,⟨⟨(R Z719 u110 110),Z4983,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u46 (R u38 Z1935 38) 46),(R Z5991 u68 68),(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨(R u113 Z2940 113),(R (R Z6813 u68 68) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3758,Z7695,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4134 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,Z5188,Z1142,Z1142⟩,⟨Z2235,Z6159,Z2235,Z2235⟩,⟨Z3182,(R Z6987 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u86 Z290 86),Z4588,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1499,(R (R Z5575 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u113 Z2526 113),Z6522,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,Z7151,Z3326,Z3326⟩⟩,⟨⟨Z573,(R Z4862 u72 72),Z573,Z573⟩,⟨Z1823,Z5781,Z1823,Z1823⟩,⟨(R u49 Z2705 49),Z6663,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3614,(R Z7618 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z746 79),Z5016,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2009,(R Z6026 u68 68),Z2009,Z2009⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z6834 u68 68) u108 108),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3813,Z7717,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4374 u26 26) u90 90),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1285 u90 90),(R Z5441 u87 87),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2263 u42 42),Z6311,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3227 u110 110),(R Z7011 u108 108),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z406,Z4704,Z406,Z406⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5605 u96 96) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z6563,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z7338 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4899 u72 72),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1839,Z5833,Z1839,Z1839⟩,⟨Z2755,Z6707,Z2755,Z2755⟩,⟨Z3649,Z7644,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z764 15),Z5052,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2037,Z6066,Z2037,Z2037⟩,⟨(R u127 Z3049 127),(R Z6861 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3861,Z7748,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4422,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1371,(R (R Z5517 u26 26) u90 90),Z1371,Z1371⟩,⟨(R u46 (R u38 Z2356 38) 46),Z6414,(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u127 Z3250 127),Z7067,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z455,(R (R Z4748 u72 72) u120 120),Z455,Z455⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5711 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6599,Z2594,Z2594⟩,⟨Z3495,Z7422,Z3495,Z3495⟩⟩,⟨⟨Z671,(R Z4960 u87 87),Z671,Z671⟩,⟨Z1917,Z5871,Z1917,Z1917⟩,⟨Z2871,(R Z6735 u68 68),Z2871,Z2871⟩,⟨Z3706,(R Z7668 u108 108),Z3706,Z3706⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R Z5110 u26 26) u90 90),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),Z6090,(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨Z3092,Z6890,Z3092,Z3092⟩,⟨Z3959,Z7781,Z3959,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4080 u96 96),Z7830,(R u1 Z9 1)⟩,⟨(R u86 Z1058 86),Z5153,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6134,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u63 Z3128 63),Z6970,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4536 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5545 u26 26) u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2500,(R Z6474 u108 108),Z2500,Z2500⟩,⟨(R u63 Z3274 63),Z7126,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z529 15),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1809,(R (R Z5751 u96 96) u120 120),Z1809,Z1809⟩,⟨(R Z2670 u20 20),Z6631,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3557,Z7587,Z3557,Z3557⟩⟩,⟨⟨(R Z723 u110 110),Z4989,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u46 (R u38 Z1939 38) 46),(R Z5999 u68 68),(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨(R u113 Z2952 113),(R Z6820 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3763,(R Z7700 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4148 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1235,Z1235⟩,⟨(R Z2240 u108 108),Z6166,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u46 Z3197 46),Z6992,(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u15 Z309 15),Z4636,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1510,(R (R Z5579 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u113 Z2530 113),Z6535,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z7164 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z583,(R Z4867 u72 72),Z583,Z583⟩,⟨Z1827,Z5785,Z1827,Z1827⟩,⟨(R u49 Z2719 49),Z6671,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,Z7631,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z750 79),Z5020,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2019,Z6032,Z2019,Z2019⟩,⟨(R u106 Z3003 106),(R Z6841 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3829,Z7730,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4382 u26 26) u90 90),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1343,(R (R Z5463 u87 87) u96 96),Z1343,Z1343⟩,⟨Z2295,Z6326,Z2295,Z2295⟩,⟨(R u63 Z3233 63),Z7019,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4720,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5630,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z6570,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,(R Z7348 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z630 15),Z4909,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1856,Z5855,Z1856,Z1856⟩,⟨(R u86 Z2788 86),(R Z6713 u68 68),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3665,Z7649,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z768 15),Z5056,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z2041 38),Z6071,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3057 127),(R Z6866 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3868,Z7753,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4438,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1388,(R (R (R Z5521 u26 26) u90 90) u96 96),Z1388,Z1388⟩,⟨(R u46 (R u38 Z2363 38) 46),Z6426,(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨(R u127 Z3254 127),Z7106,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4757 u72 72) u96 96),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u106 Z1753 106),(R Z5716 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2610 49),Z6606,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3501,Z7441,Z3501,Z3501⟩⟩,⟨⟨Z683,(R (R Z4966 u26 26) u90 90),Z683,Z683⟩,⟨(R Z1922 u102 102),(R Z5956 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2884 u24 24),(R Z6739 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3722,Z7676,Z3722,Z3722⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R Z5114 u26 26) u90 90),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2083,Z6095,Z2083,Z2083⟩,⟨Z3096,Z6895,Z3096,Z3096⟩,⟨(R (R (R Z3995 u26 26) u72 72) u90 90),Z7795,(R (R (R Z3995 u26 26) u72 72) u90 90),(R (R (R Z3995 u26 26) u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4104,Z7840,(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5170,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6140,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3153 127),Z6974,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z247,(R (R Z4544 u96 96) u120 120),Z247,Z247⟩,⟨Z1455,(R (R Z5549 u26 26) u90 90),Z1455,Z1455⟩,⟨(R Z2505 u108 108),Z6490,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7132 u108 108),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4836 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1814,Z5764,Z1814,Z1814⟩,⟨(R u84 Z2682 84),Z6646,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3575,Z7598,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z734 15),(R Z5004 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1943 38),(R Z6006 u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2958 113),(R Z6826 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3769,(R Z7707 u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4174,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1257 u17 17) u26 26),(R (R (R Z5423 u26 26) u87 87) u90 90),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2249,Z6251,Z2249,Z2249⟩,⟨Z3212,Z6998,Z3212,Z3212⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4678,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5583 u26 26) u90 90),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2534 113),Z6541,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,Z7171,Z3375,Z3375⟩⟩,⟨⟨Z590,(R Z4881 u72 72),Z590,Z590⟩,⟨Z1831,Z5824,Z1831,Z1831⟩,⟨(R u113 Z2733 113),(R Z6683 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3633,Z7635,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z754 79),Z5034,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2028,Z6051,Z2028,Z2028⟩,⟨Z3018,(R Z6847 u68 68),Z3018,Z3018⟩,⟨Z3842,Z7738,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4408 u26 26) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1355,(R Z5487 u87 87),Z1355,Z1355⟩,⟨(R Z2342 u110 110),Z6346,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3238 63),Z7024,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4736 u72 72) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1631 u24 24),(R Z5655 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6579,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3463,Z7363,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z647 79),Z4917,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5859,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u63 Z2814 63),(R Z6721 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3684,(R Z7655 u108 108),Z3684,Z3684⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5094 u87 87),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u38 Z2045 38),Z6076,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3068,(R (R Z6875 u68 68) u108 108),Z3068,Z3068⟩,⟨Z3877,Z7767,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4460 u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1393,(R (R (R Z5529 u26 26) u90 90) u120 120),Z1393,Z1393⟩,⟨Z2401,Z6444,Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z7110,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z486,(R Z4767 u72 72),Z486,Z486⟩,⟨Z1786,(R Z5730 u96 96),Z1786,Z1786⟩,⟨(R u113 Z2624 113),(R Z6611 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3519,Z7467,Z3519,Z3519⟩⟩,⟨⟨(R u46 Z691 46),(R (R Z4971 u26 26) u90 90),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u38 Z1927 38),(R Z5970 u68 68),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2917 49),(R Z6747 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3729,Z7685,Z3729,Z3729⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5135 u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2108 u42 42),Z6100,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3106,Z6900,Z3106,Z3106⟩,⟨(R (R Z4008 u72 72) u96 96),Z7805,(R (R Z4008 u72 72) u96 96),(R (R Z4008 u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4112 u120 120),Z7852,(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5183,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2211,Z6147,Z2211,Z2211⟩,⟨(R u127 Z3164 127),Z6980,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4552 u96 96),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1494,(R (R Z5564 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u49 Z2518 49),Z6506,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z7143,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4855 u72 72) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1819,Z5777,Z1819,Z1819⟩,⟨(R u84 Z2689 84),Z6651,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3586,Z7612,Z3586,Z3586⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5009 u96 96) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2002,(R Z6018 u68 68),Z2002,Z2002⟩,⟨(R Z2987 u26 26),(R Z6830 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3794,Z7712,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4328 u87 87) u96 96),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1277,(R (R (R (R Z5428 u26 26) u87 87) u90 90) u120 120),Z1277,Z1277⟩,⟨Z2259,Z6282,Z2259,Z2259⟩,⟨Z3221,(R Z7004 u108 108),Z3221,Z3221⟩⟩,⟨⟨(R Z374 u24 24),Z4688,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u86 Z1546 86),(R Z5598 u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2538 113),(R Z6551 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,Z7331,Z3397,Z3397⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4893 u72 72),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1835,(R Z5829 u120 120),Z1835,Z1835⟩,⟨(R u113 Z2744 113),Z6702,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,Z7640,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z760 15),Z5045,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z2032 38),Z6059,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3031 63),(R Z6854 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3849,(R Z7743 u108 108),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4414 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1364,(R (R Z5509 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2347,Z6406,Z2347,Z2347⟩,⟨(R u63 Z3244 63),(R Z7030 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4741 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5662 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),Z6591,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,Z7380,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4952 u26 26) u87 87) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1897,(R Z5863 u120 120),Z1897,Z1897⟩,⟨(R u127 Z2849 127),(R Z6725 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3699,(R Z7662 u108 108),Z3699,Z3699⟩⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R Z5104 u26 26) u90 90) u96 96),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2049,(R Z6082 u108 108),Z2049,Z2049⟩,⟨Z3086,(R Z6882 u68 68),Z3086,Z3086⟩,⟨Z3884,Z7774,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4474,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1404,(R (R (R Z5534 u26 26) u90 90) u96 96),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6450,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),Z7116,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u106 Z498 106),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1791,(R Z5741 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z6619,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,Z7575,Z3525,Z3525⟩⟩,⟨⟨Z708,(R (R (R Z4976 u26 26) u90 90) u120 120),Z708,Z708⟩,⟨(R u38 Z1931 38),(R Z5982 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2927 49),(R Z6782 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3746,Z7689,Z3746,Z3746⟩⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z5143 u96 96),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u106 Z2115 106),Z6112,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3115,Z6923,Z3115,Z3115⟩,⟨(R (R Z4040 u72 72) u120 120),Z7815,(R (R Z4040 u72 72) u120 120),(R (R Z4040 u72 72) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4070,(R Z7824 u108 108),(R u1 Z4 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5149,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2171 106),Z6126,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3122 u108 108),Z6960,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z4506,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1429 84),(R (R (R Z5540 u26 26) u90 90) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2454,Z6466,Z2454,Z2454⟩,⟨(R u63 Z3271 63),Z7121,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1800,(R Z5748 u96 96),Z1800,Z1800⟩,⟨Z2658,Z6626,Z2658,Z2658⟩,⟨Z3543,(R Z7583 u108 108),Z3543,Z3543⟩⟩,⟨⟨(R Z720 u110 110),Z4985,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u38 Z1936 38),(R Z5994 u68 68),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2943 113),(R Z6817 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3760,Z7696,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4138,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),(R Z5190 u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2236 u108 108),Z6162,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u46 Z3194 46),Z6989,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4626,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1500,(R (R Z5576 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u113 Z2527 113),Z6527,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R Z7153 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z579,(R Z4863 u72 72),Z579,Z579⟩,⟨Z1824,Z5782,Z1824,Z1824⟩,⟨(R u49 Z2706 49),Z6667,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3615,Z7622,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z747 79),Z5017,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2010,(R Z6027 u68 68),Z2010,Z2010⟩,⟨Z2992,(R Z6836 u68 68),Z2992,Z2992⟩,⟨Z3823,(R Z7724 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4375 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1286 u90 90),(R (R Z5443 u87 87) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2264 u42 42),Z6312,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3228 u110 110),Z7013,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4710 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5613,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z6564,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,Z7343,Z3418,Z3418⟩⟩,⟨⟨Z618,(R (R Z4901 u72 72) u120 120),Z618,Z618⟩,⟨Z1845,(R Z5835 u120 120),Z1845,Z1845⟩,⟨(R u38 Z2765 38),Z6710,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3651,Z7645,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z765 15),Z5053,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2038,Z6067,Z2038,Z2038⟩,⟨(R u127 Z3050 127),(R Z6862 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3863,(R Z7749 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z146,(R Z4426 u96 96),Z146,Z146⟩,⟨Z1376,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1376,Z1376⟩,⟨(R u46 (R u38 Z2357 38) 46),Z6418,(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u127 Z3251 127),Z7081,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z459,(R Z4749 u72 72),Z459,Z459⟩,⟨Z1712,(R Z5712 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z6602,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,(R Z7429 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z676,(R Z4962 u87 87),Z676,Z676⟩,⟨(R Z1918 u102 102),Z5915,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2881 u24 24),(R Z6736 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3716,Z7670,Z3716,Z3716⟩⟩,⟨⟨Z917,(R (R Z5111 u26 26) u90 90),Z917,Z917⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),Z6091,(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨Z3093,Z6891,Z3093,Z3093⟩,⟨(R Z3978 u72 72),(R Z7788 u108 108),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4082,Z7831,(R u1 Z12 1)⟩,⟨Z1069,Z5155,Z1069,Z1069⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6135,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u63 Z3137 63),Z6971,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4538 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1447,(R (R Z5546 u26 26) u90 90),Z1447,Z1447⟩,⟨(R (R Z2501 u108 108) u110 110),Z6482,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨(R u127 Z3291 127),Z7127,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1810,(R Z5752 u96 96),Z1810,Z1810⟩,⟨(R Z2671 u20 20),(R Z6635 u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3559,Z7590,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z726 15),(R Z4991 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1940 38),(R Z6000 u68 68),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2953 113),(R Z6822 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3764,Z7702,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4150,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1247,(R (R (R Z5419 u26 26) u87 87) u90 90),Z1247,Z1247⟩,⟨Z2241,Z6167,Z2241,Z2241⟩,⟨Z3199,Z6993,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z320 15),(R Z4638 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1516,(R (R Z5580 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z6538,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,(R Z7165 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z585,(R Z4877 u72 72),Z585,Z585⟩,⟨Z1828,(R Z5786 u120 120),Z1828,Z1828⟩,⟨(R u113 Z2727 113),(R Z6678 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,Z7632,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z751 79),Z5031,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2024,Z6042,Z2024,Z2024⟩,⟨(R u106 Z3005 106),(R (R Z6843 u68 68) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3830,Z7731,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4384 u26 26) u90 90),Z88,Z88⟩,⟨Z1345,(R Z5468 u87 87),Z1345,Z1345⟩,⟨(R u46 Z2300 46),Z6328,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u63 Z3234 63),Z7020,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4724 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1628 u24 24),Z5648,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6572,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3439,Z7354,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z634 15),(R Z4910 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1865 u108 108),Z5856,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u86 Z2797 86),(R Z6715 u68 68),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3666,Z7650,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5088 u26 26) u87 87) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z2042 38),Z6072,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z3061 127),(R Z6867 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3874,(R Z7760 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z163,Z4446,Z163,Z163⟩,⟨Z1389,(R (R Z5522 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u46 Z2364 46),(R Z6430 u108 108),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u127 Z3256 127),Z7107,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4758 u72 72),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u106 Z1758 106),(R Z5727 u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2621 113),Z6607,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,Z7446,Z3505,Z3505⟩⟩,⟨⟨Z688,(R (R Z4967 u26 26) u90 90),Z688,Z688⟩,⟨Z1923,(R Z5958 u68 68),Z1923,Z1923⟩,⟨(R Z2885 u24 24),(R Z6741 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3724,(R Z7679 u108 108),Z3724,Z3724⟩⟩,⟨⟨(R u84 Z951 84),(R Z5116 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2104 u42 42),Z6096,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3097,(R Z6896 u108 108),Z3097,Z3097⟩,⟨(R Z3998 u72 72),(R Z7798 u108 108),(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4106,(R Z7846 u108 108),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5178,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6142,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3154 127),Z6975,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z249,(R Z4546 u96 96),Z249,Z249⟩,⟨Z1464,(R (R Z5550 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u49 Z2509 49),Z6494,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,Z7135,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4838 u72 72) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1815,Z5774,Z1815,Z1815⟩,⟨(R u84 Z2683 84),Z6647,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3579,Z7603,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z735 15),(R Z5006 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u46 (R u38 Z1944 38) 46),(R Z6007 u68 68),(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨Z2961,(R Z6827 u68 68),Z2961,Z2961⟩,⟨Z3773,Z7709,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4178 u120 120),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R (R Z5425 u26 26) u87 87) u90 90),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2250,Z6254,Z2250,Z2250⟩,⟨Z3214,Z6999,Z3214,Z3214⟩⟩,⟨⟨Z354,Z4680,Z354,Z354⟩,⟨(R u86 Z1534 86),(R (R (R Z5584 u26 26) u90 90) u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2535 113),Z6543,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,Z7172,Z3392,Z3392⟩⟩,⟨⟨Z594,(R Z4889 u72 72),Z594,Z594⟩,⟨Z1832,(R Z5825 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2738 113),(R Z6684 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,Z7636,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z757 79),Z5042,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,Z6054,Z2029,Z2029⟩,⟨(R u63 Z3019 63),(R Z6849 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3843,Z7739,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4410 u26 26) u90 90) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1356,(R Z5495 u87 87),Z1356,Z1356⟩,⟨(R Z2343 u110 110),Z6347,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3239 63),Z7025,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4737 u26 26) u72 72) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5659 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2568 113),(R Z6582 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3464,(R Z7365 u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z648 79),(R Z4918 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5860 u120 120),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u63 Z2815 63),(R Z6722 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3686,Z7658,Z3686,Z3686⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5100 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2046 38),Z6078,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3071,(R (R Z6876 u68 68) u108 108),Z3071,Z3071⟩,⟨Z3880,Z7768,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4462,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1394,(R (R Z5530 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6445,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),Z7111,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u106 Z489 106),(R (R (R (R Z4799 u26 26) u72 72) u87 87) u90 90),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1787,(R Z5731 u96 96),Z1787,Z1787⟩,⟨(R u113 Z2632 113),(R Z6612 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R Z7469 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z692,(R (R Z4973 u26 26) u90 90),Z692,Z692⟩,⟨(R u38 Z1928 38),(R Z5971 u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2920 49),(R Z6772 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3730,Z7686,Z3730,Z3730⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z5136,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 Z2110 106),Z6106,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3108,Z6920,Z3108,Z3108⟩,⟨(R Z4026 u72 72),Z7806,(R Z4026 u72 72),(R Z4026 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1122 86),(R Z5184 u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2212,(R Z6150 u108 108),Z2212,Z2212⟩,⟨(R u127 Z3165 127),Z6981,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4574,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1495,(R (R Z5565 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u49 Z2519 49),Z6507,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3323,Z7144,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4857 u72 72) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1820,Z5778,Z1820,Z1820⟩,⟨(R u84 Z2693 84),(R Z6654 u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3601,(R Z7613 u108 108),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z743 79),(R Z5010 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2004,(R Z6019 u68 68),Z2004,Z2004⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6831 u68 68),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3797,(R Z7713 u108 108),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4364 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1280,(R (R (R Z5429 u26 26) u87 87) u90 90),Z1280,Z1280⟩,⟨Z2260,Z6288,Z2260,Z2260⟩,⟨(R Z3224 u110 110),Z7006,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z377 u24 24),Z4692,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5600 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2540 113),Z6558,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3399,Z7332,Z3399,Z3399⟩⟩,⟨⟨(R Z614 u108 108),(R Z4894 u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1836,Z5830,Z1836,Z1836⟩,⟨(R u113 Z2745 113),Z6703,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3644,Z7641,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z761 15),Z5047,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z2033 38),Z6062,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3035 63),(R Z6855 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3854,Z7745,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4415 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1366,(R (R (R Z5510 u26 26) u90 90) u96 96),Z1366,Z1366⟩,⟨(R u46 (R u38 Z2350 38) 46),Z6407,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R u63 Z3247 63),Z7034,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4743 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5671,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),Z6595,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,Z7381,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z659 79),(R Z4953 u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1911,Z5864,Z1911,Z1911⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6726 u68 68) u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3701,Z7665,Z3701,Z3701⟩⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z5105 u26 26) u90 90),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2050,(R Z6083 u108 108),Z2050,Z2050⟩,⟨Z3087,(R Z6883 u68 68),Z3087,Z3087⟩,⟨Z3885,Z7776,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4482,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1413,(R (R (R Z5536 u26 26) u90 90) u96 96),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6451,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),Z7117,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u106 Z500 106),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1796,(R Z5742 u96 96),Z1796,Z1796⟩,⟨(R u113 Z2636 113),Z6620,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,Z7577,Z3536,Z3536⟩⟩,⟨⟨Z709,(R (R Z4977 u26 26) u90 90),Z709,Z709⟩,⟨(R u46 (R u38 Z1932 38) 46),(R Z5983 u68 68),(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R u49 Z2929 49),(R Z6806 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3747,Z7690,Z3747,Z3747⟩⟩,⟨⟨Z1023,(R Z5144 u96 96),Z1023,Z1023⟩,⟨(R u106 Z2116 106),Z6118,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3118 u108 108),Z6925,(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨(R Z4042 u72 72),Z7816,(R Z4042 u72 72),(R Z4042 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4072,(R Z7825 u108 108),(R u1 Z5 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5151,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u106 Z2172 106),Z6130,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3123 u108 108),Z6962,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4530 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1430,(R (R (R Z5541 u26 26) u90 90) u96 96),Z1430,Z1430⟩,⟨(R u46 Z2467 46),Z6470,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u63 Z3272 63),(R Z7123 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1801,(R Z5749 u96 96),Z1801,Z1801⟩,⟨Z2664,Z6627,Z2664,Z2664⟩,⟨Z3553,Z7585,Z3553,Z3553⟩⟩,⟨⟨(R Z721 u110 110),Z4987,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u38 Z1937 38),(R Z5995 u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2946 113),(R Z6818 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3761,Z7697,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4142,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),(R Z5191 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2237 u108 108),Z6163,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3195,Z6990,Z3195,Z3195⟩⟩,⟨⟨Z300,Z4630,Z300,Z300⟩,⟨Z1503,(R (R Z5577 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u113 Z2528 113),Z6530,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,Z7156,Z3328,Z3328⟩⟩,⟨⟨Z580,(R Z4864 u72 72),Z580,Z580⟩,⟨Z1825,(R Z5783 u120 120),Z1825,Z1825⟩,⟨(R u49 Z2707 49),Z6668,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3616,(R Z7624 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z748 79),(R Z5018 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2015,Z6030,Z2015,Z2015⟩,⟨(R u106 Z2994 106),(R Z6838 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3826,(R Z7725 u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4378 u26 26) u90 90) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1287,(R (R Z5460 u87 87) u96 96),Z1287,Z1287⟩,⟨(R Z2265 u42 42),Z6316,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R Z3229 u110 110),Z7014,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u1 Z414 1),Z4714,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5614 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6566,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3420,Z7344,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4907 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1847,Z5853,Z1847,Z1847⟩,⟨(R u38 Z2767 38),Z6711,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3654,Z7646,Z3654,Z3654⟩⟩,⟨⟨(R u15 Z766 15),(R Z5054 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2039,Z6068,Z2039,Z2039⟩,⟨(R u127 Z3051 127),(R Z6863 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3864,Z7751,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z152,(R Z4428 u96 96),Z152,Z152⟩,⟨Z1381,(R (R Z5519 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u46 Z2358 46),Z6422,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u127 Z3252 127),Z7098,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4754 u26 26) u72 72) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1736 u42 42),(R Z5713 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2598 49),Z6603,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,Z7435,Z3498,Z3498⟩⟩,⟨⟨Z677,(R (R Z4963 u87 87) u120 120),Z677,Z677⟩,⟨(R Z1919 u102 102),(R Z5954 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2882 u24 24),(R Z6737 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3719,Z7671,Z3719,Z3719⟩⟩,⟨⟨Z934,(R (R (R Z5112 u26 26) u90 90) u120 120),Z934,Z934⟩,⟨(R (R Z2081 u72 72) u120 120),Z6092,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z3094,Z6892,Z3094,Z3094⟩,⟨(R (R Z3992 u72 72) u87 87),(R Z7789 u108 108),(R (R Z3992 u72 72) u87 87),(R (R Z3992 u72 72) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4098,Z7832,(R u1 Z14 1)⟩,⟨(R Z1075 u87 87),Z5156,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6138,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3151 127),Z6972,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4540 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1452,(R (R Z5547 u26 26) u90 90),Z1452,Z1452⟩,⟨(R (R Z2502 u108 108) u110 110),Z6483,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R u127 Z3293 127),Z7128,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1812,Z5762,Z1812,Z1812⟩,⟨(R Z2673 u20 20),Z6642,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3560,(R Z7592 u108 108),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z730 15),Z5001,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u46 (R u38 Z1941 38) 46),(R Z6002 u68 68),(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨(R u113 Z2955 113),(R Z6823 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3765,Z7704,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z35,Z4152,Z35,Z35⟩,⟨Z1254,(R (R (R (R Z5420 u26 26) u87 87) u90 90) u96 96),Z1254,Z1254⟩,⟨Z2247,Z6242,Z2247,Z2247⟩,⟨Z3208,Z6994,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z341 79),Z4644,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z5581 u26 26) u90 90) u120 120),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2532 113),Z6539,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R Z7166 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z587,(R Z4879 u72 72),Z587,Z587⟩,⟨Z1829,Z5788,Z1829,Z1829⟩,⟨(R u113 Z2731 113),(R Z6679 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,Z7633,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z752 79),Z5032,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2025,Z6043,Z2025,Z2025⟩,⟨(R u106 Z3008 106),(R Z6845 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3831,Z7734,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4398 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1349,(R Z5471 u87 87),Z1349,Z1349⟩,⟨Z2338,Z6338,Z2338,Z2338⟩,⟨(R u63 Z3235 63),Z7021,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4726 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1629,(R Z5650 u120 120),Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z6575,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7355,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z645 79),Z4911,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5857 u120 120),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6719 u68 68),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3670,Z7651,Z3670,Z3670⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5091 u87 87) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z2043 38),Z6074,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3062 127),(R Z6868 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3875,(R Z7761 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4454,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1390,(R (R Z5526 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u46 (R u38 Z2368 38) 46),Z6438,(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u127 Z3257 127),Z7108,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4762 u72 72),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1761 u102 102),(R Z5728 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2622 113),Z6608,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3506,Z7452,Z3506,Z3506⟩⟩,⟨⟨(R u46 Z689 46),(R (R (R Z4968 u26 26) u90 90) u96 96),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u38 Z1925 38),(R Z5959 u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2912,(R (R Z6743 u68 68) u108 108),Z2912,Z2912⟩,⟨Z3725,(R Z7680 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u84 Z952 84),Z5125,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2105 u42 42),Z6098,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3099,Z6898,Z3099,Z3099⟩,⟨(R Z4002 u72 72),Z7800,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4108,(R Z7847 u108 108),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5179,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2189,Z6143,Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R Z6977 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4548 u96 96),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1465,(R (R Z5562 u26 26) u90 90),Z1465,Z1465⟩,⟨(R u49 Z2511 49),Z6495,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,Z7136,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z550 79),(R Z4848 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1817,Z5775,Z1817,Z1817⟩,⟨Z2687,Z6648,Z2687,Z2687⟩,⟨Z3581,Z7604,Z3581,Z3581⟩⟩,⟨⟨(R u15 Z737 15),(R Z5007 u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1977,(R (R Z6010 u68 68) u108 108),Z1977,Z1977⟩,⟨Z2965,(R Z6828 u68 68),Z2965,Z2965⟩,⟨Z3774,Z7710,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4184,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R (R Z5426 u26 26) u87 87) u90 90),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2251,Z6255,Z2251,Z2251⟩,⟨Z3216,Z7001,Z3216,Z3216⟩⟩,⟨⟨Z364,(R Z4682 u120 120),Z364,Z364⟩,⟨(R u86 Z1535 86),(R (R (R Z5585 u26 26) u90 90) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2536 113),Z6546,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,Z7321,Z3394,Z3394⟩⟩,⟨⟨Z603,(R Z4890 u72 72),Z603,Z603⟩,⟨Z1833,Z5826,Z1833,Z1833⟩,⟨(R u113 Z2739 113),(R Z6686 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,Z7637,Z3639,Z3639⟩⟩,⟨⟨Z758,Z5043,Z758,Z758⟩,⟨Z2030,Z6055,Z2030,Z2030⟩,⟨(R u63 Z3024 63),(R (R Z6851 u68 68) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3847,Z7740,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4411 u26 26) u90 90) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1357,(R Z5497 u87 87),Z1357,Z1357⟩,⟨(R Z2344 u110 110),Z6348,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3241 63),(R Z7028 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4738 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5660 u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6583 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,Z7377,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z656 79),Z4919,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1871,(R Z5861 u120 120),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z6723 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3688,Z7659,Z3688,Z3688⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5102 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2047,Z6079,Z2047,Z2047⟩,⟨Z3083,(R (R Z6877 u68 68) u108 108),Z3083,Z3083⟩,⟨Z3881,(R Z7771 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z194,Z4464,Z194,Z194⟩,⟨Z1400,(R (R Z5531 u26 26) u90 90),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6446,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7113 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4803 u72 72) u87 87),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1788,(R Z5738 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2633 113),Z6617,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3522,Z7567,Z3522,Z3522⟩⟩,⟨⟨Z702,(R (R Z4974 u26 26) u90 90),Z702,Z702⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z5978 u68 68),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u49 Z2921 49),(R Z6777 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3732,Z7687,Z3732,Z3732⟩⟩,⟨⟨(R u84 Z1005 84),(R Z5138 u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u106 Z2112 106),Z6107,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3110,Z6921,Z3110,Z3110⟩,⟨(R Z4034 u72 72),(R Z7809 u108 108),(R Z4034 u72 72),(R Z4034 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5185,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2214,(R Z6151 u108 108),Z2214,Z2214⟩,⟨(R u127 Z3166 127),Z6982,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4578 u120 120),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1496,(R (R Z5573 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6514 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3324,Z7149,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4858 u72 72) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1821,Z5779,Z1821,Z1821⟩,⟨(R Z2694 u120 120),(R Z6655 u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3602,Z7616,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z744 79),(R Z5011 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2006,(R Z6022 u68 68),Z2006,Z2006⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6832 u68 68),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3799,Z7715,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4370 u26 26) u90 90),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1282 u90 90),(R (R (R Z5430 u26 26) u87 87) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2261,Z6290,Z2261,Z2261⟩,⟨Z3225,Z7007,Z3225,Z3225⟩⟩,⟨⟨(R Z378 u24 24),Z4694,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1553,(R Z5602 u96 96),Z1553,Z1553⟩,⟨Z2541,Z6559,Z2541,Z2541⟩,⟨Z3412,Z7333,Z3412,Z3412⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4895 u72 72) u120 120),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1837,Z5831,Z1837,Z1837⟩,⟨Z2750,Z6704,Z2750,Z2750⟩,⟨Z3645,Z7642,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z762 15),Z5049,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z2034 38),Z6063,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3037 63),(R (R Z6858 u68 68) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3858,Z7746,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4416 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1369,(R (R Z5511 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u46 Z2351 46),Z6410,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u127 Z3248 127),Z7035,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4745 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5706 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6596,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,Z7382,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4955 u87 87) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1912,Z5868,Z1912,Z1912⟩,⟨Z2860,(R Z6728 u68 68),Z2860,Z2860⟩,⟨Z3703,Z7666,Z3703,Z3703⟩⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z5107 u26 26) u90 90),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2061,(R Z6084 u108 108),Z2061,Z2061⟩,⟨Z3090,Z6885,Z3090,Z3090⟩,⟨Z3886,(R Z7777 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4490,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R Z5537 u26 26) u90 90) u96 96),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6454,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z7118,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1797,(R Z5743 u96 96),Z1797,Z1797⟩,⟨Z2645,Z6622,Z2645,Z2645⟩,⟨Z3539,Z7578,Z3539,Z3539⟩⟩,⟨⟨Z714,(R (R Z4978 u26 26) u90 90),Z714,Z714⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z5986 u68 68),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u49 Z2930 49),(R Z6807 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3749,(R Z7692 u108 108),Z3749,Z3749⟩⟩,⟨⟨Z1037,(R (R Z5145 u96 96) u120 120),Z1037,Z1037⟩,⟨(R u106 Z2119 106),Z6119,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3119,Z6926,Z3119,Z3119⟩,⟨(R Z4046 u72 72),(R Z7818 u108 108),(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4078 u96 96),(R Z7826 u108 108),(R u1 Z8 1)⟩,⟨(R u86 Z1057 86),Z5152,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2182 106),Z6131,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3124,(R Z6966 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z226 65),(R Z4534 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1440 84),(R (R Z5543 u26 26) u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2479,(R Z6473 u108 108),Z2479,Z2479⟩,⟨(R u63 Z3273 63),Z7125,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4822 u26 26) u72 72) u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1808,(R (R Z5750 u96 96) u120 120),Z1808,Z1808⟩,⟨Z2668,Z6628,Z2668,Z2668⟩,⟨Z3555,Z7586,Z3555,Z3555⟩⟩,⟨⟨(R Z722 u110 110),(R Z4988 u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u46 (R u38 Z1938 38) 46),(R Z5998 u68 68),(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨(R u113 Z2947 113),(R Z6819 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3762,Z7698,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4146 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1155,Z5192,Z1155,Z1155⟩,⟨(R Z2238 u108 108),Z6164,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u46 Z3196 46),Z6991,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u15 Z308 15),Z4634,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1504,(R (R (R Z5578 u26 26) u90 90) u120 120),Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z6534,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,Z7157,Z3351,Z3351⟩⟩,⟨⟨Z581,(R (R Z4865 u72 72) u120 120),Z581,Z581⟩,⟨Z1826,Z5784,Z1826,Z1826⟩,⟨(R u49 Z2718 49),Z6670,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3617,(R Z7626 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z749 79),Z5019,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2016,Z6031,Z2016,Z2016⟩,⟨(R u106 Z2997 106),(R Z6839 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3828,(R Z7726 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4379 u26 26) u90 90) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R (R Z5462 u87 87) u96 96),Z1341,Z1341⟩,⟨(R Z2266 u42 42),Z6318,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3232 63),(R Z7017 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4716,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5615,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6567,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,Z7346,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z621 15),Z4908,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1850,(R Z5854 u120 120),Z1850,Z1850⟩,⟨(R Z2775 u22 22),Z6712,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3661,(R Z7647 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z767 15),(R Z5055 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2040,Z6070,Z2040,Z2040⟩,⟨(R u127 Z3056 127),(R (R Z6864 u68 68) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3866,Z7752,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z159,Z4430,Z159,Z159⟩,⟨Z1382,(R (R Z5520 u26 26) u90 90),Z1382,Z1382⟩,⟨(R u46 (R u38 Z2362 38) 46),Z6423,(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨(R u127 Z3253 127),(R Z7102 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4756 u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u106 Z1752 106),(R Z5715 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2609 49),Z6604,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3500,(R Z7439 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z682,(R Z4964 u87 87),Z682,Z682⟩,⟨(R Z1920 u102 102),(R Z5955 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2883 u24 24),(R Z6738 u68 68),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3721,Z7672,Z3721,Z3721⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5113 u26 26) u90 90),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6094,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z3095,Z6894,Z3095,Z3095⟩,⟨(R (R (R Z3994 u26 26) u72 72) u90 90),Z7794,(R (R (R Z3994 u26 26) u72 72) u90 90),(R (R (R Z3994 u26 26) u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4100,(R Z7835 u108 108),(R u1 Z16 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5167,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6139,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3152 127),Z6973,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z244,(R (R Z4542 u96 96) u120 120),Z244,Z244⟩,⟨Z1454,(R (R (R Z5548 u26 26) u90 90) u120 120),Z1454,Z1454⟩,⟨(R (R Z2503 u108 108) u110 110),Z6487,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u127 Z3296 127),Z7130,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4827 u72 72) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1813,Z5763,Z1813,Z1813⟩,⟨Z2681,Z6643,Z2681,Z2681⟩,⟨Z3572,Z7596,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z732 15),(R Z5002 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u46 (R u38 Z1942 38) 46),(R Z6003 u68 68),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u113 Z2956 113),(R (R Z6824 u68 68) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3767,Z7705,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4168,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R (R Z5421 u26 26) u87 87) u90 90),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2248,Z6246,Z2248,Z2248⟩,⟨Z3210,(R Z6996 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z344 79),Z4676,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5582 u26 26) u90 90),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2533 113),Z6540,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,Z7170,Z3359,Z3359⟩⟩,⟨⟨Z588,(R (R Z4880 u72 72) u120 120),Z588,Z588⟩,⟨Z1830,Z5823,Z1830,Z1830⟩,⟨(R u113 Z2732 113),(R Z6682 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,Z7634,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z753 79),(R Z5033 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2027,Z6050,Z2027,Z2027⟩,⟨(R Z3013 u90 90),(R Z6846 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3832,(R Z7736 u108 108),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4406 u26 26) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1350,(R Z5486 u87 87),Z1350,Z1350⟩,⟨Z2339,Z6342,Z2339,Z2339⟩,⟨(R u63 Z3237 63),(R Z7022 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4733 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1630 u24 24),(R Z5653 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6578,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3460,(R Z7357 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z646 79),Z4915,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5858,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2806,(R Z6720 u68 68),Z2806,Z2806⟩,⟨Z3680,Z7653,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z791 79),(R Z5092 u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z2044 38),Z6075,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3063 127),(R Z6872 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3876,Z7766,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4458 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1392,(R (R Z5528 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u46 (R Z2371 u42 42) 46),Z6439,(R u46 (R Z2371 u42 42) 46),(R u46 (R Z2371 u42 42) 46)⟩,⟨(R u127 Z3258 127),Z7109,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4766 u72 72),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1765,(R (R Z5729 u96 96) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R Z6610 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,Z7465,Z3517,Z3517⟩⟩,⟨⟨(R u46 Z690 46),(R (R Z4969 u26 26) u90 90),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u46 (R u38 Z1926 38) 46),(R Z5966 u68 68),(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R u49 Z2914 49),(R Z6746 u68 68),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3726,(R Z7681 u108 108),Z3726,Z3726⟩⟩,⟨⟨(R Z969 u87 87),Z5128,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2107 u42 42),Z6099,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3101,Z6899,Z3101,Z3101⟩,⟨(R (R Z4006 u72 72) u96 96),Z7801,(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4110 u120 120),(R Z7848 u108 108),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5181,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2191,Z6146,Z2191,Z2191⟩,⟨(R u127 Z3163 127),Z6979,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4550 u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1467,(R (R (R Z5563 u26 26) u90 90) u120 120),Z1467,Z1467⟩,⟨(R u49 Z2515 49),Z6503,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,(R Z7140 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4849 u72 72) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1818,(R Z5776 u120 120),Z1818,Z1818⟩,⟨(R u84 Z2688 84),Z6650,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3585,Z7611,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z741 15),(R Z5008 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2001,(R (R Z6011 u68 68) u108 108),Z2001,Z2001⟩,⟨(R Z2986 u42 42),(R Z6829 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3793,Z7711,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4314 u26 26) u87 87) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1273,(R (R (R Z5427 u26 26) u87 87) u90 90),Z1273,Z1273⟩,⟨Z2252,(R Z6274 u108 108),Z2252,Z2252⟩,⟨Z3218,Z7003,Z3218,Z3218⟩⟩,⟨⟨Z366,Z4686,Z366,Z366⟩,⟨Z1536,(R (R Z5586 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u113 Z2537 113),Z6547,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z7325,Z3395,Z3395⟩⟩,⟨⟨(R Z612 u68 68),(R Z4892 u72 72),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1834,Z5828,Z1834,Z1834⟩,⟨(R u113 Z2743 113),(R Z6687 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,(R Z7638 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z759 15),(R Z5044 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z2031 38),Z6058,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u63 Z3025 63),(R Z6853 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3848,Z7741,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4412 u26 26) u90 90) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1361,(R Z5504 u87 87),Z1361,Z1361⟩,⟨(R Z2345 u110 110),Z6402,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3242 63),(R Z7029 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4740 u72 72) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5661 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),Z6590,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3467,(R Z7378 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z657 79),Z4920,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1873 38),Z5862,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2846 127),(R Z6724 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3697,Z7660,Z3697,Z3697⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5103 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2048,Z6080,Z2048,Z2048⟩,⟨Z3085,(R Z6881 u68 68),Z3085,Z3085⟩,⟨Z3883,Z7773,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4470 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1401,(R (R (R Z5532 u26 26) u90 90) u96 96),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6447,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,Z7115,Z3264,Z3264⟩⟩,⟨⟨Z496,(R (R Z4811 u72 72) u87 87),Z496,Z496⟩,⟨Z1789,(R Z5739 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2634 113),Z6618,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,Z7571,Z3524,Z3524⟩⟩,⟨⟨Z703,(R (R Z4975 u26 26) u90 90),Z703,Z703⟩,⟨(R u38 Z1930 38),(R Z5979 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2926 49),(R Z6781 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3745,Z7688,Z3745,Z3745⟩⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z5140 u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u106 Z2113 106),Z6110,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3112,Z6922,Z3112,Z3112⟩,⟨(R (R Z4038 u72 72) u120 120),(R Z7810 u108 108),(R (R Z4038 u72 72) u120 120),(R (R Z4038 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,Z5186,Z1141,Z1141⟩,⟨Z2215,Z6158,Z2215,Z2215⟩,⟨Z3177,Z6985,Z3177,Z3177⟩⟩,⟨⟨(R u86 Z281 86),Z4582,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1497,(R (R (R Z5574 u26 26) u90 90) u120 120),Z1497,Z1497⟩,⟨(R u113 Z2525 113),(R Z6515 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,Z7150,Z3325,Z3325⟩⟩,⟨⟨Z565,(R Z4860 u72 72),Z565,Z565⟩,⟨Z1822,(R Z5780 u120 120),Z1822,Z1822⟩,⟨Z2700,Z6662,Z2700,Z2700⟩,⟨Z3613,Z7617,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z745 79),Z5015,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2007,(R Z6023 u68 68),Z2007,Z2007⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6833 u68 68),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3800,Z7716,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4371 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1283 u90 90),(R (R Z5432 u87 87) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2262,Z6310,Z2262,Z2262⟩,⟨(R Z3226 u110 110),Z7009,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z379 u24 24),Z4696,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5604 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z6562,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3413,Z7336,Z3413,Z3413⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z4898 u72 72) u120 120),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1838,(R Z5832 u120 120),Z1838,Z1838⟩,⟨Z2753,Z6706,Z2753,Z2753⟩,⟨Z3647,Z7643,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z763 15),(R Z5051 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2036,Z6064,Z2036,Z2036⟩,⟨(R u127 Z3045 127),(R Z6860 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3860,Z7747,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4418 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1370,(R (R Z5516 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u46 Z2352 46),Z6411,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u127 Z3249 127),Z7057,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4747 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5707,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2593 u82 82),Z6598,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3493,(R Z7389 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z669,(R Z4956 u87 87),Z669,Z669⟩,⟨Z1913,(R Z5869 u120 120),Z1913,Z1913⟩,⟨Z2870,(R Z6729 u68 68),Z2870,Z2870⟩,⟨Z3704,Z7667,Z3704,Z3704⟩⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R Z5109 u26 26) u90 90),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6089,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3091,Z6889,Z3091,Z3091⟩,⟨(R Z3895 u72 72),Z7779,(R Z3895 u72 72),(R Z3895 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4498,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5538 u26 26) u90 90) u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6458,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z7119,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z506 u90 90),(R (R (R Z4816 u26 26) u72 72) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1798,(R Z5746 u96 96),Z1798,Z1798⟩,⟨Z2647,Z6623,Z2647,Z2647⟩,⟨Z3540,Z7579,Z3540,Z3540⟩⟩,⟨⟨Z718,Z4981,Z718,Z718⟩,⟨(R u38 Z1934 38),(R Z5990 u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2932 49),(R Z6811 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3756,Z7694,Z3756,Z3756⟩⟩,⟨⟨Z1038,(R Z5146 u96 96),Z1038,Z1038⟩,⟨Z2135,Z6122,Z2135,Z2135⟩,⟨(R Z3120 u108 108),(R Z6927 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨(R (R Z4066 u26 26) u90 90),Z7820,(R (R Z4066 u26 26) u90 90),(R (R Z4066 u26 26) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30389 ok30389)
