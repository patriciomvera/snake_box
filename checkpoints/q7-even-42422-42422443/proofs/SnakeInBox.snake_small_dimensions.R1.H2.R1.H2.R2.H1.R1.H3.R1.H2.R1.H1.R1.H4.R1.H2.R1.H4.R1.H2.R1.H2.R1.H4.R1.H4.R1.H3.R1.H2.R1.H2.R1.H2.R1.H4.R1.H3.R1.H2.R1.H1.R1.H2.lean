import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s15475 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 846753699786424332) (lf 155653) (lf 155653)) (lf 11289920813158002606098) (lf 7047258149) (lf 3277173)) (node (node (lf 10035172900632860393480) (lf 882798990016725028) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 16980091037) (lf 7852679219) (lf 1135014319756378152)) (node (node (lf 85837127663781805736230924) (lf 107758045659192) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1843407) (lf 114852675792889672121417788) (lf 1008926176385433690)) (node (node (lf 3825541159) (lf 1098993765584666706) (lf 3825541159) (lf 3825541159)) (lf 53332555817045) (lf 3211559) (lf 8043645202929371578414))) (node (node (node (lf 1409392645) (lf 7748479264659274694668) (lf 1409392645) (lf 1409392645)) (lf 16376021140) (lf 16577781959) (lf 3408255)) (node (node (lf 10537312403) (lf 1098981670956531748) (lf 10537312403) (lf 10537312403)) (lf 1153027620231151776) (lf 16980582645) (lf 1080971124630487086)) (node (node (lf 188431) (lf 882808886963765308) (lf 188431) (lf 188431)) (lf 48933972369429) (lf 2023663) (lf 1080956277062172688)) (node (lf 1053944578863022218) (lf 16980353243) (lf 3522875) (lf 1004410478170505224))) (node (node (node (lf 11208351879) (lf 801722100888141844) (lf 11208351879) (lf 11208351879)) (lf 1531963) (lf 1117024664621465828) (lf 113262784528400)) (node (node (lf 1499287) (lf 134148204101668) (lf 1499287) (lf 1499287)) (lf 6912925767) (lf 16577650871) (lf 963877535123947578)) (node (node (lf 6509830173) (lf 8560181070686570725444) (lf 6509830173) (lf 6509830173)) (lf 9003002017000365523092) (lf 17249050865) (lf 864793387331960848)) (node (lf 4093943821) (lf 1827035) (lf 3490127) (lf 105014501408806))) (node (node (node (lf 11476885643) (lf 7748515297854340235284) (lf 11476885643) (lf 11476885643)) (lf 68723839311931) (lf 7449927759) (lf 954870333855924252)) (node (node (lf 3959660571) (lf 9003001993354556440618) (lf 3959660571) (lf 3959660571)) (lf 1663051) (lf 2056315) (lf 981897981551394894)) (node (node (lf 1368103) (lf 945864779305205830) (lf 1368103) (lf 1368103)) (lf 66526963769431) (lf 3277077) (lf 8043735265026314502172)) (node (lf 532527) (lf 1876163) (lf 3375457) (lf 882780298319003656)))) (node (node (node (node (lf 1204357) (lf 1044912086343516172) (lf 1204357) (lf 1204357)) (lf 16308953267) (lf 6778560549) (lf 3375481)) (node (node (lf 5570256915) (lf 93465736462372) (lf 5570256915) (lf 5570256915)) (lf 516151) (lf 16443662547) (lf 878304193596047406)) (node (node (lf 103914654638221) (lf 111056580591672) (lf 103914654638221) (lf 103914654638221)) (lf 1728595) (lf 1153060609606779068) (lf 1080987068958376032)) (node (node (lf 7046897705) (lf 120953527566424) (lf 7046897705) (lf 7046897705)) (lf 51133398294557) (lf 3457327) (lf 9298023799943902789678))) (node (node (node (lf 4630683653) (lf 882782498684698636) (lf 4630683653) (lf 4630683653)) (lf 93696104730989123407855638) (lf 66528037642343) (lf 3539327)) (node (node (lf 10537312389) (lf 1044942872669356068) (lf 10537312389) (lf 10537312389)) (lf 565315) (lf 16980549845) (lf 1135014320159031342)) (node (node (lf 1319055) (lf 7453376421863937851452) (lf 1319055) (lf 1319055)) (lf 46734814781461) (lf 9445859000902036996286) (lf 837765192095219728)) (node (lf 352269) (lf 16980386013) (lf 3547567) (lf 1004410478438940684))) (node (node (node (lf 13356032135) (lf 765693307761541140) (lf 13356032135) (lf 13356032135)) (lf 94905178124558541550665754) (lf 1117024664621449384) (lf 123158389325840)) (node (node (lf 12282159239) (lf 882796792335859750) (lf 12282159239) (lf 12282159239)) (lf 1035945575395639430) (lf 66528305946681) (lf 1135014320964337722)) (node (node (lf 12953329821) (lf 909834884116725828) (lf 12953329821) (lf 12953329821)) (lf 48934106587159) (lf 17249018081) (lf 963875879145439248)) (node (lf 1433647) (lf 12987084341976450695256) (lf 3293523) (lf 122608700719172))) (node (node (node (lf 10537246859) (lf 9002902902068126203924) (lf 10537246859) (lf 10537246859)) (lf 4362575901) (lf 16175194319) (lf 1080971123422527516)) (node (node (lf 10537361547) (lf 7231970451485188653106) (lf 10537361547) (lf 10537361547)) (lf 1613965) (lf 8389615675) (lf 1135020368882270286)) (node (node (lf 88859811120682653817520134) (lf 1044943972181147718) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8120901717) (lf 3490077) (lf 9298140883638609985564)) (node (lf 4362461201) (lf 1892547) (lf 3490145) (lf 74774038741000)))) (node (node (node (node (lf 1204359) (lf 765688906225369100) (lf 1204359) (lf 1204359)) (lf 8929061901273685835922) (lf 134155989721284) (lf 3219847)) (node (node (lf 12013707411) (lf 5906038820) (lf 12013707411) (lf 12013707411)) (lf 1564855) (lf 9224480056519836713138) (lf 878307492130979886)) (node (node (lf 8117414157133615939732) (lf 1098993765584617528) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102158438020455122562727954) (lf 2105595) (lf 1135039060579942512)) (node (lf 15570641032) (lf 68725987057693) (lf 3326259) (lf 8855392024062220468288))) (node (node (node (lf 13221568645) (lf 8560181039900245147660) (lf 13221568645) (lf 13221568645)) (lf 1107989974220062870) (lf 8121032745) (lf 107212852920336)) (node (node (lf 14295408773) (lf 108858899480612) (lf 14295408773) (lf 14295408773)) (lf 1630403) (lf 8121147507) (lf 963877534855512118)) (node (node (lf 1269903) (lf 909830484728037436) (lf 1269903) (lf 1269903)) (lf 64327403610181) (lf 8658067553) (lf 963865983540641808)) (node (lf 7315365931) (lf 14832803997) (lf 3342661) (lf 122608700391460))) (node (node (node (lf 11342520453) (lf 882786895388934164) (lf 11342520453) (lf 11342520453)) (lf 7010609527555859234970) (lf 16040943787) (lf 138551552344080)) (node (node (lf 10805747849) (lf 846770195682263082) (lf 10805747849) (lf 10805747849)) (lf 7047159879) (lf 113643749955258445145505848) (lf 981891934036115520)) (node (node (lf 15101075617) (lf 9002956971651933814852) (lf 15101075617) (lf 15101075617)) (lf 999917328870719638) (lf 17248821441) (lf 1116998268757737488)) (node (lf 131403384971431) (lf 12987084341976450662432) (lf 3424599) (lf 14966161496))) (node (node (node (lf 5301739535) (lf 990873288056700948) (lf 5301739535) (lf 5301739535)) (lf 12953559227) (lf 16040714415) (lf 878304193193394216)) (node (node (lf 12550627467) (lf 882803389405626418) (lf 12550627467) (lf 12550627467)) (lf 61028197556295) (lf 16846315739) (lf 1080980471888609364)) (node (node (lf 100617059360903) (lf 990900776921169990) (lf 100617059360903) (lf 100617059360903)) (lf 104576584825608357357961242) (lf 3473695) (lf 8855301938875533361192)) (node (lf 335889) (lf 1990851) (lf 3195235) (lf 846751503984590856)))) (node (node (node (node (lf 1597579) (lf 7305712370893166362636) (lf 1597579) (lf 1597579)) (lf 16443220117) (lf 15638257863) (lf 3506557)) (node (node (lf 1243008891726479364) (lf 103359999082532) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 4362543137) (lf 68727597867093) (lf 963877534318641198)) (node (node (lf 270359) (lf 1098999263142838328) (lf 270359) (lf 270359)) (lf 1744981) (lf 2105535) (lf 864776894657298448)) (node (lf 129205167055019) (lf 123709890977949) (lf 3211577) (lf 8265123246295321624660))) (node (node (node (lf 9597689991) (lf 8560280119092047478796) (lf 9597689991) (lf 9597689991)) (lf 66524816023593) (lf 136905372803301) (lf 107214597963792)) (node (node (lf 14295474325) (lf 127550328864804) (lf 14295474325) (lf 14295474325)) (lf 15369674949) (lf 16712130803) (lf 1135014320695902262)) (node (node (lf 8191210140627507527822) (lf 103361341489212) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 64327135043605) (lf 8658034753) (lf 1116988373152940048)) (node (lf 892965) (lf 778331) (lf 3293515) (lf 122610311200804))) (node (node (node (lf 10403029131) (lf 1098959680723943444) (lf 10403029131) (lf 10403029131)) (lf 9224227823600260169882) (lf 1957999) (lf 878301993364799516)) (node (node (lf 10067542152) (lf 945849386142416938) (lf 10067542152) (lf 10067542152)) (lf 5973254153) (lf 140754200477940) (lf 1116999922857476160)) (node (node (lf 1368227) (lf 1098986069003272260) (lf 1368227) (lf 1368227)) (lf 53332287348821) (lf 3318163) (lf 1080981565829988368)) (node (lf 1071961176664260750) (lf 942183) (lf 3359067) (lf 630578717038575624))) (node (node (node (lf 11745222795) (lf 91265370996772) (lf 11745222795) (lf 11745222795)) (lf 139100906021021) (lf 16175194345) (lf 963877533915988008)) (node (node (lf 1286173) (lf 9002956961756329164850) (lf 1286173) (lf 1286173)) (lf 12322920488879339945998) (lf 68727329366077) (lf 1008923977362178134)) (node (node (lf 8486322024707295297670) (lf 1098989367538155594) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9224371956933029675162) (lf 3260709) (lf 7084387489496965791790)) (node (lf 925713) (lf 1876069) (lf 3211625) (lf 74774039166984))))) (node (node (node (node (node (lf 155655) (lf 882782497342259212) (lf 155655) (lf 155655)) (lf 11289920815357025861650) (lf 7315693637) (lf 3309941)) (node (node (lf 1204243) (lf 891806189405683748) (lf 1204243) (lf 1204243)) (lf 1135012671898730652) (lf 7718199347) (lf 819750800632234030)) (node (node (lf 86322065875085) (lf 990899676335603768) (lf 86322065875085) (lf 86322065875085)) (lf 1974479) (lf 139104664395965) (lf 1080983770423492698)) (node (node (lf 57728185999399) (lf 8560280157574954451026) (lf 57728185999399) (lf 57728185999399)) (lf 68725987057755) (lf 3326247) (lf 8265006131814288850990))) (node (node (node (lf 2483134469) (lf 846753701665669132) (lf 2483134469) (lf 2483134469)) (lf 16376103060) (lf 16577781927) (lf 3441023)) (node (node (lf 1220755) (lf 891820483057057828) (lf 1220755) (lf 1220755)) (lf 1153027620231151776) (lf 16712114405) (lf 1116988376039227438)) (node (node (lf 86441664369572614215221262) (lf 8117450201319434911804) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 51132995625029) (lf 2023615) (lf 1116985074618007568)) (node (lf 8633913991695749628042) (lf 14832853149) (lf 3350935) (lf 1004411577682149384))) (node (node (node (lf 13355835527) (lf 81369766330388) (lf 13355835527) (lf 13355835527)) (lf 33539064487979) (lf 1080992019110461608) (lf 116561319460880)) (node (node (lf 1761431) (lf 765703202024013862) (lf 1761431) (lf 1761431)) (lf 1035945575865442498) (lf 2039929) (lf 1008913531397734458)) (node (node (lf 6509830161) (lf 891820485607211076) (lf 6509830161) (lf 6509830161)) (lf 1761367) (lf 17249050849) (lf 1080966172666970128)) (node (lf 7315365925) (lf 1827031) (lf 3162451) (lf 105014769844266))) (node (node (node (lf 13624500363) (lf 882786896731209748) (lf 13624500363) (lf 13624500363)) (lf 4094124061) (lf 7449731119) (lf 963877533110681628)) (node (node (lf 6107144219) (lf 1044928579286925354) (lf 6107144219) (lf 6107144219)) (lf 58829979639883) (lf 8389615731) (lf 1008919579315667022)) (node (node (lf 88858040197222780681601030) (lf 8560235114981610897478) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8120901719) (lf 3293461) (lf 8265096193911231774748)) (node (lf 385041) (lf 1876131) (lf 3408225) (lf 891787497707962376)))) (node (node (node (node (lf 1335429) (lf 76973061996556) (lf 1335429) (lf 1335429)) (lf 12550824083) (lf 16443580645) (lf 3424633)) (node (node (lf 5570453523) (lf 882803388063301668) (lf 5570453523) (lf 5570453523)) (lf 516143) (lf 16577880243) (lf 864786790262095907)) (node (node (lf 103914386137229) (lf 115454627168312) (lf 103914386137229) (lf 103914386137229)) (lf 50033618231379) (lf 1056879) (lf 1117015865977405536)) (node (node (lf 128104447402121) (lf 1098999263142838360) (lf 128104447402121) (lf 128104447402121)) (lf 68725718605853) (lf 3506479) (lf 9150666020136072118318))) (node (node (node (lf 4630814725) (lf 8560172032700990390284) (lf 4630814725) (lf 4630814725)) (lf 855784546461073558) (lf 66528037642341) (lf 107214866432035)) (node (node (lf 1286293) (lf 107759387836452) (lf 1286293) (lf 1286293)) (lf 614467) (lf 16443547861) (lf 878304194132918326)) (node (node (lf 1564833) (lf 8117459208518689669180) (lf 1564833) (lf 1564833)) (lf 64327135158293) (lf 2105473) (lf 864786790262095888)) (node (lf 892971) (lf 15101304989) (lf 3178821) (lf 1004411577950584844))) (node (node (node (lf 1122313) (lf 7231925398996240449556) (lf 1122313) (lf 1122313)) (lf 94905178124558541550600218) (lf 1925227) (lf 131952334995472)) (node (node (lf 14429642887) (lf 945847187119161382) (lf 14429642887) (lf 14429642887)) (lf 5973270597) (lf 66527500640313) (lf 927848738507571264)) (node (node (lf 15100813469) (lf 9002920942854914785348) (lf 15100813469) (lf 15100813469)) (lf 103367511432038939215151126) (lf 17249018049) (lf 981890277923356688)) (node (lf 3154468903) (lf 12986944728738600517664) (lf 3342675) (lf 122608834773062))) (node (node (node (lf 10537246853) (lf 909808494495481876) (lf 10537246853) (lf 10537246853)) (lf 8389140541) (lf 16175194287) (lf 1116999920441557020)) (node (node (lf 12550643867) (lf 7748479285549995622450) (lf 12550643867) (lf 12550643867)) (lf 1810573) (lf 8255135803) (lf 963886881576763476)) (node (node (lf 100617059377319) (lf 108858899628102) (lf 100617059377319) (lf 100617059377319)) (lf 8120967257) (lf 3522845) (lf 9298167905236374257692)) (node (lf 7583834159) (lf 1892515) (lf 3514795) (lf 7305658325498614562824)))) (node (node (node (node (lf 1335431) (lf 6936741460621285212172) (lf 1335431) (lf 1335431)) (lf 12685041813) (lf 7047274567) (lf 3375485)) (node (node (lf 14161240211) (lf 7248216100) (lf 14161240211) (lf 14161240211)) (lf 1564847) (lf 2007157) (lf 927848737299611694)) (node (node (lf 8117414155484147122316) (lf 120952453791800) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 133605092925651) (lf 2105591) (lf 1135043458626453624)) (node (lf 1400875) (lf 68725718556701) (lf 3424567) (lf 8855401031261475225664))) (node (node (node (lf 10000375941) (lf 891789699281633292) (lf 10000375941) (lf 10000375941)) (lf 9076653868811560468630) (lf 108807751488355205487820840) (lf 107213658325008)) (node (node (lf 1745045) (lf 111056580591652) (lf 1745045) (lf 1745045)) (lf 1663171) (lf 8121147479) (lf 981891933365026870)) (node (node (lf 1237135) (lf 945859281747066940) (lf 1237135) (lf 1237135)) (lf 48933972254741) (lf 8658067521) (lf 981880382318559248)) (node (lf 7315218445) (lf 16980353181) (lf 3424585) (lf 108864469516324))) (node (node (node (lf 92368171745412) (lf 945837291111645204) (lf 92368171745412) (lf 92368171745412)) (lf 9224227824150620029098) (lf 16846250155) (lf 878294296783290396)) (node (node (lf 87970997764232) (lf 882798991359115306) (lf 87970997764232) (lf 87970997764232)) (lf 5973270537) (lf 136905775554793) (lf 1008913531800387648)) (node (node (lf 303139) (lf 990899676335767620) (lf 303139) (lf 303139)) (lf 1108007568553951382) (lf 3162371) (lf 1135012667535654928)) (node (lf 131403384971407) (lf 1153045214564941984) (lf 3473751) (lf 134148203937855))) (node (node (node (lf 5301723147) (lf 1098959680724205588) (lf 5301723147) (lf 5301723147)) (lf 139101174472891) (lf 8855513644349823500462) (lf 878307491728326696)) (node (node (lf 14698111115) (lf 9002893911361545863218) (lf 14698111115) (lf 14698111115)) (lf 43435743043599) (lf 16846119099) (lf 1117009268907638868)) (node (node (lf 8486322024707362447522) (lf 9003002008747719229510) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 104576584825608357357895706) (lf 3490079) (lf 9150449844055423057960)) (node (lf 925737) (lf 1990819) (lf 3309923) (lf 882780301003620360)))) (node (node (node (node (lf 1597587) (lf 801717705391882252) (lf 1597587) (lf 1597587)) (lf 12617924756) (lf 15638257831) (lf 3539325)) (node (node (lf 1243039678521843730) (lf 990895278289027108) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 8657575993) (lf 13724918087124272316500) (lf 981891932828155950)) (node (node (lf 270351) (lf 7305793462074738245692) (lf 270351) (lf 270351)) (lf 51133264076883) (lf 2056439) (lf 1080949679992307728)) (node (lf 837765199679471754) (lf 14832853205) (lf 3359035) (lf 9298140914424935563348))) (node (node (node (lf 10134560903) (lf 1044912086612508684) (lf 10134560903) (lf 10134560903)) (lf 1405158271937331240) (lf 132506789388457) (lf 107214866432016)) (node (node (lf 5838921751) (lf 7248478244) (lf 5838921751) (lf 5838921751)) (lf 1026937276495052932) (lf 16712130791) (lf 878307492936286266)) (node (node (lf 1318945) (lf 1044938474891575356) (lf 1318945) (lf 1318945)) (lf 134705007206549) (lf 8657969249) (lf 1135002771930857488)) (node (lf 499725) (lf 778327) (lf 3359055) (lf 127556167467044))) (node (node (node (lf 11476770955) (lf 7231970434992514236436) (lf 11476770955) (lf 11476770955)) (lf 1548349) (lf 7584211023) (lf 878304192388087836)) (node (node (lf 10738647176) (lf 990885382684606506) (lf 10738647176) (lf 10738647176)) (lf 7046995977) (lf 136905708437736) (lf 1135014321366990912)) (node (node (lf 1400995) (lf 990899677409542212) (lf 1400995) (lf 1400995)) (lf 5973401685) (lf 3350935) (lf 1080987063388209168)) (node (lf 1071961176664227982) (lf 106994141370981130044981282) (lf 3391835) (lf 630578721870413832))) (node (node (node (lf 11745222791) (lf 91266713174052) (lf 11745222791) (lf 11745222791)) (lf 12953559197) (lf 140753663541480) (lf 981891932425502760)) (node (node (lf 85837127663781805736280084) (lf 9003001997752602951730) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12322920488879339913230) (lf 114852675792889672658419804) (lf 1080981571400237142)) (node (node (lf 1384489) (lf 9003002010946742485066) (lf 1384489) (lf 1384489)) (lf 9224371956933029609626) (lf 3309861) (lf 7600923345159537033262)) (node (lf 4362412049) (lf 7315726437) (lf 3285391) (lf 1044909887589253128))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 891789696731217932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12550856883) (lf 7315693605) (lf 3342709)) (node (node (lf 3422724115) (lf 93464394285092) (lf 3422724115) (lf 3422724115)) (lf 532543) (lf 16577896691) (lf 878301994572759086)) (node (node (lf 103914386186381) (lf 1098986069003108408) (lf 103914386186381) (lf 103914386186381)) (lf 1974497) (lf 1153060609606975708) (lf 1117012567442522202)) (node (node (lf 3825541157) (lf 990907373990936658) (lf 3825541157) (lf 3825541157)) (lf 53332555816989) (lf 3359023) (lf 8855301942174068244526))) (node (node (node (lf 4630618117) (lf 846753703007846412) (lf 4630618117) (lf 4630618117)) (lf 1499191) (lf 15503777959) (lf 3473791)) (node (node (lf 14295408787) (lf 945863679390810148) (lf 14295408787) (lf 14295408787)) (lf 140750441922720) (lf 16712114389) (lf 1116999921649516590)) (node (node (lf 1319067) (lf 882808888305942588) (lf 1319067) (lf 1319067)) (lf 51132995624981) (lf 1958111) (lf 1134999473395925008)) (node (lf 352293) (lf 139103053766813) (lf 3506497) (lf 122604674023432))) (node (node (node (lf 11208417415) (lf 81371108507668) (lf 11208417415) (lf 11208417415)) (lf 94902964506261946789871642) (lf 1117020816129425576) (lf 117660831105040)) (node (node (lf 12282159251) (lf 91265371144230) (lf 12282159251) (lf 12282159251)) (lf 963883583311200390) (lf 66528440393785) (lf 1080971125435793466)) (node (node (lf 6510092321) (lf 9002902928456405270596) (lf 6510092321) (lf 6510092321)) (lf 48934106587207) (lf 17249050817) (lf 927847081589604368)) (node (lf 7315169293) (lf 1827023) (lf 3227987) (lf 1004411581708681284))) (node (node (node (lf 1155085) (lf 882786898073387028) (lf 1155085) (lf 1155085)) (lf 8389107771) (lf 16175194347) (lf 981891931620196380)) (node (node (lf 6107389979) (lf 882803388063350834) (lf 6107389979) (lf 6107389979)) (lf 12175328519691862294538) (lf 8389615723) (lf 1080977173353726030)) (node (node (lf 88859811120685952419553314) (lf 9002956972751445442630) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 6510288981) (lf 3326229) (lf 9298113862040845713436)) (node (lf 925743) (lf 1925351) (lf 3440993) (lf 74772696563720)))) (node (node (node (node (lf 1597573) (lf 1098955282677268492) (lf 1597573) (lf 1597573)) (lf 16308986035) (lf 15638241477) (lf 3449251)) (node (node (lf 10134659219) (lf 891810587452260388) (lf 10134659219) (lf 10134659219)) (lf 1581247) (lf 16846315699) (lf 864786796906020910)) (node (node (lf 121508719730829) (lf 990907372917112888) (lf 121508719730829) (lf 121508719730829)) (lf 63228026216531) (lf 1007727) (lf 1135030264486920288)) (node (node (lf 11342758024) (lf 1099005860212703320) (lf 11342758024) (lf 11342758024)) (lf 68725987057749) (lf 3162419) (lf 8855301946572114755638))) (node (node (node (lf 9463472261) (lf 882782500026875916) (lf 9463472261) (lf 9463472261)) (lf 1107989974220161190) (lf 8121032805) (lf 116561319460899)) (node (node (lf 14295474325) (lf 108857557303332) (lf 14295474325) (lf 14295474325)) (lf 680003) (lf 9298276040563618513108) (lf 927848737836482614)) (node (node (lf 1826977) (lf 891816087560699964) (lf 1826977) (lf 1826977)) (lf 51133264076869) (lf 8658067577) (lf 927837185984806928)) (node (lf 2885984269) (lf 139103322218653) (lf 3260741) (lf 122604942458892))) (node (node (node (lf 2751602697) (lf 7305712375291212873748) (lf 2751602697) (lf 2751602697)) (lf 103916399648939) (lf 8255266891) (lf 131954482479120)) (node (node (lf 14429905047) (lf 1098969576328855590) (lf 14429905047) (lf 14429905047)) (lf 7047012421) (lf 113643749955258445950943320) (lf 954870336271843392)) (node (node (lf 1581217) (lf 945863679793578052) (lf 1581217) (lf 1581217)) (lf 103367511432038939215052822) (lf 17248952545) (lf 1008911876090232848)) (node (lf 91277957943849737030778894) (lf 106390194929471084095537184) (lf 3359063) (lf 122608834936902))) (node (node (node (lf 85771370446980) (lf 945837291514511380) (lf 85771370446980) (lf 85771370446980)) (lf 68723839311901) (lf 16040943791) (lf 1135014318951071772)) (node (node (lf 14698127515) (lf 7305793456577180106802) (lf 14698127515) (lf 14698127515)) (lf 120959836651660) (lf 16980599003) (lf 981901280086278228)) (node (node (lf 96218610196615) (lf 1098987168514900038) (lf 96218610196615) (lf 96218610196615)) (lf 51133398278219) (lf 3359007) (lf 7084333443002902364200)) (node (lf 7583686673) (lf 1990891) (lf 3539297) (lf 765686710691774472)))) (node (node (node (node (lf 1597575) (lf 765688909715030028) (lf 1597575) (lf 1597575)) (lf 16443220147) (lf 6912794663) (lf 3391869)) (node (node (lf 7748434236364146507923) (lf 882808885621522468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1581121) (lf 68727597867123) (lf 954858789453594670)) (node (node (lf 8117414157133615890572) (lf 127550328864824) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 133605361361107) (lf 2105583) (lf 756690501989793808)) (node (lf 3959808043) (lf 15101305051) (lf 3522871) (lf 8855446067257749012544))) (node (node (node (lf 13221666949) (lf 1044912086343942156) (lf 13221666949) (lf 13221666949)) (lf 66524816023607) (lf 136905372803303) (lf 95668450738192)) (node (node (lf 10537312389) (lf 115454627168292) (lf 10537312389) (lf 10537312389)) (lf 1728707) (lf 8121147447) (lf 1008913531129298998)) (node (node (lf 1564823) (lf 9002956967253887303740) (lf 1564823) (lf 1564823)) (lf 64327403610133) (lf 8658034801) (lf 1008901980485435408)) (node (lf 499749) (lf 9298167940976811344028) (lf 3162443) (lf 122608834625572))) (node (node (node (lf 5033517067) (lf 81369766494228) (lf 5033517067) (lf 5033517067)) (lf 9224227824150620029082) (lf 15772246187) (lf 783715955829489692)) (node (node (lf 87970997764232) (lf 891806190613872682) (lf 87970997764232) (lf 87970997764232)) (lf 7047012361) (lf 141303956283625) (lf 1080969474624847936)) (node (node (lf 319523) (lf 1044942872669519940) (lf 319523) (lf 319523)) (lf 1108007568553853078) (lf 3219847) (lf 1080977167783411728)) (node (lf 855780147877691534) (lf 843877) (lf 3490135) (lf 122610311331932))) (node (node (node (lf 5301723143) (lf 990873289130475540) (lf 5301723143) (lf 5301723143)) (lf 12685107357) (lf 62129856946281) (lf 927848736896958504)) (node (node (lf 14698373275) (lf 7748524321546269409330) (lf 14698373275) (lf 14698373275)) (lf 61028197556239) (lf 68727732019293) (lf 1135023667417153620)) (node (node (lf 8486285992611741450374) (lf 1044943972449714246) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9224371956933029675210) (lf 3178789) (lf 9298239969427482083368)) (node (lf 532497) (lf 1597603) (lf 3342691) (lf 891787500258377736)))) (node (node (node (node (lf 7158066364012550996100) (lf 76973062160396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16376103090) (lf 16040911047) (lf 3359103)) (node (node (lf 1243039678052057092) (lf 1044938474622779428) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 96718788228421268288241696) (lf 16712114419) (lf 1008913530592428078)) (node (node (lf 221207) (lf 7453367414664683094076) (lf 221207) (lf 221207)) (lf 48933972369477) (lf 2056431) (lf 783718697226534928)) (node (lf 1053944579064422562) (lf 139103053766869) (lf 3391803) (lf 9298167936022699835476))) (node (node (node (lf 11208302727) (lf 1098955282677858316) (lf 11208302727) (lf 11208302727)) (lf 11511308769138242404392) (lf 136904835899561) (lf 105564055535632)) (node (node (lf 1237139) (lf 134148203937828) (lf 1237139) (lf 1237139)) (lf 1630279) (lf 16712130775) (lf 927848738104918074)) (node (node (lf 2214830097) (lf 891820484265033796) (lf 2214830097) (lf 2214830097)) (lf 990909030104334484) (lf 8657838145) (lf 864791188308672528)) (node (lf 892989) (lf 778319) (lf 3440975) (lf 12818677796))) (node (node (node (lf 13624254603) (lf 7748479269057321205780) (lf 13624254603) (lf 13624254603)) (lf 4362575931) (lf 7584210991) (lf 878307490923020316)) (node (node (lf 10738630792) (lf 1044928579018358826) (lf 10738630792) (lf 10738630792)) (lf 7047159817) (lf 140754200477928) (lf 954876383787122766)) (node (node (lf 1466531) (lf 9003002007648207601732) (lf 1466531) (lf 1466531)) (lf 66526426882133) (lf 3457297) (lf 1117024657037197328)) (node (lf 8781505959233624260750) (lf 1892581) (lf 3490139) (lf 765686706262540296))) (node (node (node (lf 13892968591) (lf 93462246801444) (lf 13892968591) (lf 13892968591)) (lf 16980123837) (lf 1990771) (lf 1008913530189774888)) (node (node (lf 85837127663781805736280076) (lf 103359999082552) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16040714439) (lf 114852675792889672658419772) (lf 1117010368419266646)) (node (node (lf 2751782949) (lf 990907372917162066) (lf 2751782949) (lf 2751782949)) (lf 9224371956382669815962) (lf 3326245) (lf 7822284274044454305838)) (node (lf 7583834129) (lf 7852597349) (lf 3482023) (lf 765688905285795852))))) (node (node (node (node (node (lf 1106053) (lf 76971719819276) (lf 1106053) (lf 1106053)) (lf 12282388627) (lf 7852564549) (lf 3252619)) (node (node (lf 5570207763) (lf 1044928579017981988) (lf 5570207763) (lf 5570207763)) (lf 516155) (lf 16846332147) (lf 837765199141748782)) (node (node (lf 88521223348365) (lf 108857557303352) (lf 88521223348365) (lf 88521223348365)) (lf 16107962574) (lf 1153060609606975676) (lf 1135026965952036954)) (node (node (lf 57728185999397) (lf 9003002015344788996178) (lf 57728185999397) (lf 57728185999397)) (lf 68725718605909) (lf 3408175) (lf 9150449847353957941294))) (node (node (node (lf 2483200005) (lf 7305793435686459179020) (lf 2483200005) (lf 2483200005)) (lf 31339772796967) (lf 1908841) (lf 3506559)) (node (node (lf 10537312403) (lf 107758045659172) (lf 10537312403) (lf 10537312403)) (lf 1597507) (lf 16980549861) (lf 1135002774548742190)) (node (node (lf 1319063) (lf 9002893916859104002108) (lf 1319063) (lf 1319063)) (lf 64327135158341) (lf 1958079) (lf 819750793317302288)) (node (lf 499755) (lf 15101305045) (lf 3522881) (lf 860278797688422412))) (node (node (node (lf 13355901063) (lf 747678907909849108) (lf 13355901063) (lf 13355901063)) (lf 94905178124558541550665770) (lf 1117024664621465768) (lf 119859854393360)) (node (node (lf 14429642899) (lf 846767995316830246) (lf 14429642899) (lf 14429642899)) (lf 1035941177349128326) (lf 66528306077753) (lf 1116999922454822970)) (node (node (lf 1319069) (lf 909834882774548548) (lf 1319069) (lf 1319069)) (lf 65426915254355) (lf 17249018097) (lf 954868679756480528)) (node (lf 7315365901) (lf 1843297) (lf 3277139) (lf 122608700555332))) (node (node (node (lf 1946296333) (lf 9002893894868871446548) (lf 1946296333) (lf 1946296333)) (lf 68723570860061) (lf 16175194343) (lf 1008913529384468508)) (node (node (lf 10537361555) (lf 97862440910898) (lf 10537361555) (lf 10537361555)) (lf 1810629) (lf 8389615707) (lf 1117005970372755534)) (node (node (lf 88859811084653856798556166) (lf 990900775847395398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 66526963769429) (lf 3391773) (lf 8265123215508996046876)) (node (lf 7583686697) (lf 1990887) (lf 3473761) (lf 1044909887320260616)))) (node (node (node (node (lf 1138823) (lf 747674511205515276) (lf 1138823) (lf 1138823)) (lf 16308920467) (lf 16443547845) (lf 3187075)) (node (node (lf 10403094675) (lf 103358120001572) (lf 10403094675) (lf 10403094675)) (lf 1564859) (lf 16309182643) (lf 864786790463569966)) (node (node (lf 8117288054694580748428) (lf 1044950569250865208) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 102158438002440724053245970) (lf 115457138689183988937637950) (lf 1117024662070427760)) (node (node (lf 15570641062) (lf 134148204101720) (lf 15570641062) (lf 15570641062)) (lf 53332555767837) (lf 3195187) (lf 8855365002464456196160))) (node (node (node (lf 10000343173) (lf 891789697939456012) (lf 10000343173) (lf 10000343173)) (lf 1107989974220161174) (lf 8121098345) (lf 123158389325859)) (node (node (lf 1220741) (lf 1044943972181000228) (lf 1220741) (lf 1220741)) (lf 1614019) (lf 2023543) (lf 954870335600754742)) (node (node (lf 1269911) (lf 7748542341442337062972) (lf 1269911) (lf 1269911)) (lf 51133264076821) (lf 8658067569) (lf 954858784151683088)) (node (lf 7315218469) (lf 16980353237) (lf 3293509) (lf 105014500835364))) (node (node (node (lf 11342520455) (lf 7748434233061047418900) (lf 11342520455) (lf 11342520455)) (lf 103916399583387) (lf 7181262891) (lf 136352529055760)) (node (node (lf 10134659209) (lf 93464394399786) (lf 10134659209) (lf 10134659209)) (lf 4765294601) (lf 113643749955258445950812216) (lf 963877535526600768)) (node (node (lf 1843361) (lf 945863681135755332) (lf 1843361) (lf 1843361)) (lf 1108007568553951430) (lf 17248952513) (lf 1080969471201902608)) (node (lf 96218744414351) (lf 12987084341976450695200) (lf 3408215) (lf 1098993765584617535))) (node (node (node (lf 3154255887) (lf 9002956945263654748180) (lf 3154255887) (lf 3154255887)) (lf 8389107741) (lf 16040911023) (lf 878301994170105896)) (node (node (lf 14698111123) (lf 7748515314347014651954) (lf 14698111123) (lf 14698111123)) (lf 1695823) (lf 16980598971) (lf 1008922877850550356)) (node (node (lf 127005338443943) (lf 8560280150977884684358) (lf 127005338443943) (lf 127005338443943)) (lf 104576584825608357357961290) (lf 3408159) (lf 8855220874082240544808)) (node (lf 532521) (lf 1925315) (lf 3162467) (lf 8117414143935113560072)))) (node (node (node (node (lf 1335435) (lf 7231925394598193938444) (lf 1335435) (lf 1335435)) (lf 16443138197) (lf 16040927463) (lf 3416479)) (node (node (lf 1220629) (lf 891816085010481188) (lf 1220629) (lf 1220629)) (lf 4362575929) (lf 68727597867109) (lf 954870335063883822)) (node (node (lf 270363) (lf 134148203937848) (lf 270363) (lf 270363)) (lf 133605361377491) (lf 2105567) (lf 783712100156669968)) (node (lf 102816082649227) (lf 139103322218715) (lf 3178809) (lf 9150666030031676768320))) (node (node (node (lf 4765048839) (lf 76973062422540) (lf 4765048839) (lf 4765048839)) (lf 66524279136297) (lf 136904835915945) (lf 107214061027344)) (node (node (lf 117108525670533) (lf 120952453791780) (lf 117108525670533) (lf 117108525670533)) (lf 11953940565910645915652) (lf 7986667575) (lf 1080971125167358006)) (node (node (lf 1826967) (lf 990895278289256508) (lf 1826967) (lf 1826967)) (lf 51132995510293) (lf 8658034785) (lf 1080959575597105168)) (node (lf 303117) (lf 794719) (lf 3244363) (lf 12818513956))) (node (node (node (lf 9597722763) (lf 1044916484390191124) (lf 9597722763) (lf 9597722763)) (lf 9224227824150619963546) (lf 8389533805) (lf 878297595318222876)) (node (node (lf 10738647188) (lf 891806191956049962) (lf 10738647188) (lf 10738647188)) (lf 7047159877) (lf 1153058410315284712) (lf 1080971125838446656)) (node (node (lf 417827) (lf 107759388000324) (lf 417827) (lf 417827)) (lf 9076798001593970114710) (lf 3285391) (lf 1080980466318344208)) (node (lf 1071961176664260774) (lf 942181) (lf 3539287) (lf 1099005860212703295))) (node (node (node (lf 5301985295) (lf 846767993437601828) (lf 5301985295) (lf 5301985295)) (lf 16980091067) (lf 7584194665) (lf 954870334661230632)) (node (node (lf 8043618171440365453450) (lf 9002902918560800620594) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12322848423038629232654) (lf 68727329366109) (lf 981902379597906006)) (node (node (lf 8486322021408760414342) (lf 9002956974950468698186) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8191345281055680184474) (lf 3195173) (lf 7084369475098456277038)) (node (lf 925761) (lf 8929278100447367282850) (lf 3178857) (lf 990866690986934280)))) (node (node (node (node (lf 4630585349) (lf 7305757406889440149516) (lf 4630585349) (lf 4630585349)) (lf 134153036513428) (lf 16040911015) (lf 3383707)) (node (node (lf 1243039678521843716) (lf 103361341259812) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 106115624304800) (lf 16443662549) (lf 1080959579020197934)) (node (node (lf 221199) (lf 7748515319844572790844) (lf 221199) (lf 221199)) (lf 64327403610195) (lf 2056415) (lf 864783491727163408)) (node (lf 1053937981793255562) (lf 121510733455517) (lf 3506491) (lf 9298167939321234718810))) (node (node (node (lf 13355786375) (lf 765693303332306964) (lf 13355786375) (lf 13355786375)) (lf 1405189058262908968) (lf 136905372803241) (lf 107215269134352)) (node (node (lf 1237127) (lf 127550597431332) (lf 1237127) (lf 1237127)) (lf 5839118407) (lf 16712130743) (lf 954870335869190202)) (node (node (lf 4362346525) (lf 8117459212916736180292) (lf 4362346525) (lf 4362346525)) (lf 1098995421161226388) (lf 17249050873) (lf 1080963973643681808)) (node (lf 892941) (lf 1843423) (lf 3457359) (lf 860280998456541222))) (node (node (node (lf 11476787339) (lf 9002857866071852417044) (lf 11476787339) (lf 11476787339)) (lf 35738222026781) (lf 7449960527) (lf 927848736091652124)) (node (node (lf 1946378251) (lf 93465736839210) (lf 1946378251) (lf 1946378251)) (lf 1477237858288320520) (lf 140754200461544) (lf 963883583041880142)) (node (node (lf 10773348921001831055364) (lf 1044942872938086468) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 6510288983) (lf 3178773) (lf 7084333436405832597532)) (node (lf 385065) (lf 1925349) (lf 3318163) (lf 846751500763168776))) (node (node (node (lf 927837190347636870) (lf 846770192460890148) (lf 927837190347636870) (lf 927837190347636870)) (lf 139101174472861) (lf 7852679251) (lf 1116999921246863400)) (node (node (lf 85837127663780156267462668) (lf 945863679390810168) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 8781650092016033906830) (lf 114852675792889672658288700) (lf 1135024766928781398)) (node (node (lf 31338833174565) (lf 1044950569250914386) (lf 31338833174565) (lf 31338833174565)) (lf 1810525) (lf 3162407) (lf 7896071250339426730030)) (node (lf 1466419) (lf 7047258181) (lf 3178869) (lf 76969572335628))))))
set_option maxRecDepth 524288 in
private def p15475 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x272e1af82bf096e02ec17d461b818208ba2b5c56b0c350dee076837a86e7139c1b949bf828e02b408749b3938a03f24d5c0e101f926462b480fc90cf116c15f82e485bf0afc16f48618072014a314c46b03b1189e23881d88c4b053c1e945ad8836278a2abc5570b59188e273834c8c4318042f142a5851a0a922d7c5af0aa5029605280d68c3f17bc2f046178292270201cc039007604e230ac14d13811846034801c8b53139c2d4460f88d6075a08ac1590229041e01981068adb0edc2b6411989660462306c29113bd181e1b389e68bfb0cd443345eb8a6e272a2efc1ef10c117761dc89ee8b530ee44df43cf825626aa123c02d136505a61db83ce82ab05540b4416582aa05920b3c15502cd058e0aa8162839b0a1c123415f851607320a9c15302bd080e0ab8202856f0a144c8429d850a0a72154c2a9056d0c3e156830e86e70ee41b942f9877a0be21b7c3b906dd169e2d485a68b4316a42d045958b521652091c5eb024515a62f585688b8317ac2e045a38bd617722bec5a30af916462d185908b93177c2e445bf8bfa16fa2c4c5fd0b11174630685d08b6718342d946018c2e18522edc6170bb5167630b859c8bdf187c2f745d98c3e17622e6c61f0b9916ee30f85ba8b37187c2cd45fb8bf618022dbc6070b6d166630885988ae7183c2b940058c1e00122e1c60f0b85143e312850e8c3b18a428745f58c42143a2f9c6270a1d17c6311850e8bdf187428743db8be20f6a2b9c5ef07b515c62fa83da8aa717cc1ed41238ae6048a1b8c571024500162a98004848b0a1c1224249850e0922125c28704950d361dc837086970eec1a542fb87760d3217bc3bd05ed0b961de82fa85570aac1724311855a0c421e6c3b707990f261db83c887970edc1e549f7828a27da15dc2af05750a960a882a493c705644f149d1878627424edc40d115526b615489ac937300fc4dc44df850e137a278c3c109e126a614989a893470e944d141d78526075a0eec29303b90bfe1e282fe8337056c0cd419f82b6067a0cec15b03390dd61e08374845b0a441164231852208c2119c29104650966147825884a70a3c1294251851e09420bbc15902ed05e60ac81788343056c0d042c985620b221abc3c306ad0d561e1835486a70f0c1a9422b852208aa117c291045d08460ae82108347056c0d142c785620b1a161c2b105850b1615882c4869f0f0c1a7435187860d4214fc28d053d0f4e1df83d286fb0f041be437987820de21bbc3c106ed0dee1e0837a87eb056c4ed432d87ea0cb22c6c1490b1915be2b781228bab17ac2ea45938c1a164a301c6030935280e235847a8c0716bc3014a0182920a8a4ffc14d054527f603d8079003927ee1f4801502e927e614884bf018208ba4fbc3b70a7a0f32430c1f103e61d3a19ac9f7063e0cd4198886093ef27dc195832710c527de4368339129927d609f825f01c203ea08cc537077627bc18585d90bb6187c30b85e10b9e272c08c834a93e705042f680fb0ad716a42b549f183ea07dc39049ef81ca13ac185837087a30edc1e842bb80620aea4f6c41b088927ae233846507ed27a614880c10455279e0a0838f076e14dc4e584cd13cb1794305c60d0c1525461db8141071e0f32433c86712b20c844a848a5856a0abc19f485f90be24d41948926822b150408a842307ed0cb61f4801502ed0956147825486370cb4191831b114d0cb645a832d1149278e01e81768847108c20f85288403055c10049e1828e034a08ac5410229277e060823085430ac420c82c682e7056420d817284fb0a340a6827d0541095e147825693bb0a3c277825693b7115403181a083b70a4c0ed49d9851a052414f49d793ae204c0d5882493af06f40d38814933b06ec4ce49d588de11b41fb42a58aa20a924e9c51b0a2213724e8c0c306a50356092812f01a916be2ef85ae939f049409780da8ac7177c2b149cd8b6215962d18564934310944d049cb86ce0f324e4c55102a20a8a2c6c27f0a8a0a8a06ec60f0b19036606c812701b908a61448228818f0f0c06389c7803a039c09c45858c3e16124e2c5e30acf185c2b349c38186036a0bac15902e926860ac89a093830a3415249bf81c60dca278c4f1062a0de24dec5a50bd317ac2f449bb8182053406d44df89d60394124411588ca14a2089c113024a045226dc4df0a26136a4dcc3e107ba0b1a4dbc14701ad041e0368103020e04e24dac2cd120126ce084806c9363072c46749af81a2033c09c49ad880e00a419c82b68adb050409183cd0ada187c2f045618af217ec2b044d389a6135429449ab8252049c0ed8521046126a623581da8fb31f640dc81b70fb51f663ec81bf0fd1023e02d806c811b023c046813883b30a4c0ec45f9878a11c417f45838182034a2adc55b0b0516d630785b48b8f030c09c45578aae171a2aac5550bf116062c086110b1d16e6308858083ab0a4c0ea45598ab216e24d3c803081a20222bfc60f0afd157615782ba8197179c064c5fd0ab9031e06380cb0039031606480c50039269605f80bd00390a8e14682a2934713b40768378934301240bb499f8b36187c30948c1837206dc0d28814900f22ec0df8806901b23040df880c933b06fc4cdc1a911a126664cc831b065a23fa4ccc9010646242a4cbc159002a0fa40bc49958a32145c4c9c041008a04e24c8c1450539) (q (ReplayFast.packedGroup 6 0xb2c3f14a7785a60b6445142fd85fa01241634a6f917e28ec3f447e58fca229c16788ac942722ac0c687e9059e22c417e8049054127c628a8521094610f426b49bd859629ba4dac24f00c227ba14ec5a7053922860a28764913b04cc4d2889b80b60752447c1290212023c0ea4775857e0bea3b8c3a90a0905d60a2836b02e9074e16a82db128506264fb89bd056d05d629e8a13056d0246175850480770f841ef851d0a2a062404881bd035626e444e888f10fe102c02d8507033e07440e98771007606f40d5887f07be26e402d819f03a221dc0c0840b1142147428a850702e91dc64ff81f703f2115c3a9476586d61c563b283d08b5f05ac30644f78bd20f22268c4b509a105d63ba84f702e915c62d789ac88ef00fc150422383ea07c43b8417585d6226a083c0eb04a902460c483e107be227c2b88175034e26e4444805b033e074c0e8803b831a00b4293852504460874048801d0076041a0bac189113e15c444982970a2a27fc28e8507034e22240ba887b030211dc3b84571881622fa23bc51503e626d438a418987be145421389ff0ae211dc0de81ab1372223c43f805b0312067c0e8818f13e21dc22b8c51513fe109c1ef889f1372224c0d38189052e222402d819f03a2063c2b84a75859a22aa539c03f058d29c617e8a6094df1c944584a3b85aa22c24dcc9b9037a06ec40549b9900206fc44f472585fa26e20bac3df07ba05d238ac1f90e4a09bc38a417583a205d4007819e936b27c450085718ee2113e0fc871e855b0ab42b843fd87fa113a09ac02902691efe29687be901320244da4127828228ea05bc127016d04661b0811894a705045294a5b870a296a012c0250551283e0a680d28bd70edc2f5424984ce09224e1c141141d15160a789c2856f14f415b427d8a8a09f24d1c3c1134529b6005800d13d5061e1ff802b030d1efe1b387be94d7016c02b81d894d305a450282e486f303b41bc4a678a42147424889ea94cb0fa41f0844094c704bc093810e94c310741634043808604e2529c385079915461b08a5282a305442a883d294bf016c0d04a5d8a96185252dc0e314a929660a080fa94af050c5204a55828203f2508c13f1421294e29b8a349453170c18749b3810e15822bdc5371365158e213847a813315ec2b180988f6f042c514409d810e0c8404e444b81ba055c2b9820308961eda4f2c1d902f1061e0c381528f4f016c0cf45718116120c2b8479d86da1e9a3cdc4cd0c1617c23b2c9e509a115961e183c5146d01d62b282a880e70efc1e087650f360e143ce400580e601d40024a3f947e0efc1e2830694a302ac1da4a3f8a4a145c23d4a37807e0b121d6c543075a28fa3b0c3830ec11f0e0ac818e8f7f0edc1c684990bd6279426747bb8a8e13723dbc2410341059e01b81668f6713b41ba47af81da0df22d8c4c1146d155e2ab82a88b0316e42bb43d581ba15d20b2c5b10aea054c1eb83d5040216040b245b18afe03742d847a78116120c1884571840616442b845b182ca0f6410045658b62159404e4785864e126a227c4c7093504d619482a8825704ac0dc813482e7078c0fa8784825704ac3dd87a70f5e1ecc16887b6826b1e9c22781a50f8504ae14887a7052605cc09a812b0316036a227c28f05220a4c0ce844f03351ebe1488293084a01240bc444f87ca003c0bc42ab807e0b2202ac055089e0aaa3d3c7af0f7e1ebc52887a68f7f06943df4a51851e0a4c527c05b03351586013809d0ac2054a3e0c49b0bf615e23d3c7c1038a1e9a01ac0350ab9293605980d694970a1c27485ee9493220416688829433056c0ac81d6891b153c30a448b8a8e10fc23d4489891a122a107c4e90a0102561078095091208822e9c0771431142e03885d30b9a16fc2f082e50a1628f2523c14d053d18462988610948b152426c4a438a9228fa124c0e109d20922520c531070605a251fc14b07a528f60a183d0941709bc0ca8a0a94770e4407e42078a962702062c0c5003a081c11749b38282038c1c289b3079920260df81b9101128e60df81b90ffd207640e81b7112526d645f81b71075201e40381b9036e20da48ac915136a241a51bc0cd06ad28d625984ce9467186c060821301ad28c62a789c093b309ec4ec4a2f851e03ac09c49dd8a76115c27383830a0102c605d80b0889309e44ee4447888e0f74224417180f605c40ed4a2d805a01b205fc471017d28ae51580fa940b16fc2f3462181860d52308c3cd0c4213fa1bbc2b505660dda05fc07d03b502de1d8812f017e02f44df80b70c2102c625b8228814b029406d80d901622692052c04f00a22694052801c8b7b28142de4a279382144c28a8a26945715a42cf4a29806601b2118c16b03ae075429082308ab30b9417c84130ab20aaa513c16b03b608c60998230944b109402482c88c4f01f43134a2388e20c1a510c62107990d262d180e309ce048c1a4834c943f17442f24a1d8b9a17841e84a0981c2282250dc0e701d20072504c2671411277607589dc9433118c17c448b891614a250bc149142b153c1514a138b4a17a41e845598ab2154a508c0e104be03f2507c3910a6205a2506c54513fd282e0708a0989d2092a2e3c3c30b8d02a605480a10039281e0ca824a940b174417d40b780d602dc08749ef83aa076c23681a093cf04cc06949df80ee0b92279c4f306f9) (ReplayFast.packedGroup 6 0x1d044e185e50bc217442dd85ef05f2139c170874b01ea0df41848315062e1d1c3a4836710f9073625a84690e8a01dc29b83b708ce119431e863f07ee0a2c235851d08b2271412b8741032a13a428785f50b1216740af81cd0496089c08b80e50ede1d2c1bc87468adb0d8405d856c8f0f282c07087870b3e06fc4c848458722282c3c3859f037e15a42c0478784de282c4cf820e8e73211439c81f50f0d21160f181e10ea113c607a84f08adb0e14071856c907f20fc0d588448fff0e443ff8126938f006403687dc8f2b050c3b7419d88a206723adc79503ea1d6a4e2c265020e1d02278c39b09e121260d5887e903b28e440e46d583720694424410784ea08340834379873e0de226bc4d70c9607d436a44d783ee07e431e43d187a21b5c0fa864c87a307dc0fc863e86ab0afc1e88a0513bd004e23384690a42091406184d706aa27ac00982c6937f02cc06c49bd8146034a4d1c27b139109de13b878388ca1474106878291bf0c5c4d1425781d609d412b478384ae094c078819e84af119428e825504ae0574106819f003227aa089c3b102251c7e0ac815d04591c7622887a68c43092413380e11455105e20b84408b2714b424c84ce8b1712745224379862a0de22c3c9a5138d15163108a730a89137605d87748163182c05884931469129e28a8521094d135e15a82b1069d123e0ae82b5091e0fda1e7ca2702d60f3a268c5c110cd131611a84d0896f0e541ba44a7893a135a058c4b70176147429085d10b2602c2104c2090c35124645782cf11510c4e03885bc81630d2c058830903fe1242122c31313a1028615e8a688123237c3c4403b848a07d404880a1007611ac182876c848b00ec23580a101220c1409dc76d03c61e0a062c3630b790246050803b08d6031409d81e103ea0244050803b08d61c744f8873882770244050803b08d61c7421d813b03c627c43a8413b8a2a148426e878681d3145429084dc8123028401d846b012203160f8871e812303140a281e103ea14dc1db80a1007611ac1ef83dd0a3a145422c85210e3a10ec0c8818f009e05e41b5861b07a207fc10285e10bc60674394860104ba05d4074873b094e02443df40e98b3613a452581cd098a06ac27e40c58a6e028401d846908d60f8c1f083dd08b2148438e843b137a078c3a2819100ee063c027805102c205e4062836b0c3607fc1028741032a057c2c585870bd216741e883c9022e04ec0a0837f048a1c6412d80ab01d204424dec43b0a6e0f7c1ee872b0ef60644038818f0096013c0bc889d0c3601941028882936b0984274849909fd0dee2f485c1079225442e983810e320b841bd874a935701fc09c405f80be067a447c88f149125d603b85bd817616f22b5c4e701c613fc2b580fa91bf1e1c24c877c9183288410745bd857e12dc2de488f834a06e446f4883833a1efe46087be8edb1d341d2c1e10e690dee1d2837a846708cc38e871f83de077c395471d84661c740f0871e846707c40fa81e30ed90336066823290fb02ec1a5483b913627ba408c5150a42135a407c9f302d11ffe4e283cc8fbb1f743ff81a510211f760db81a910f91e360f281f90e7116f62de82e48e430e4413681888b03050413189aa89571cfc0fa878c88e714ec1e8440d82420b921fcc2db05aa228a15cc4ab057100ee1f1803b111e0f7c1fc8471118205cc441872087f300ec3ee888f02f60f7c1fc83dd08e607240dc88c1036e0744407818f081a20b4015883b14e620cc0b3858102a520ee0c7840d105a20ec3ec496b859e20ca4abc02b02a520ee16c88068fb720ec3ed82d51065223e050888e8ff71fec4af82cf12e9223e28a888f02e522760a1836b07a2032e065808082cf10540b3488f88e20c1c0a78a7a910709c40ce480b876226fa392c4470ff21fd416587f2888f111c4a182d312ad111e16782d912d5040652e844681ff03fc08b81008e4306d417ec1b9036e2092050c5150c2900ee28a861500760bf43ee87bf02e611c40e8818f08ee202c390403b80760bf43ee802d07c2149c29281730e4a062c39b888f113a04e403c89fd145a028406b488183ee07e43a3472582e6063c0e889b50e4a220444149a783ee07e43a84881859a0ba444047dd8a2a1e2e30a822285fb1f7417e44118f16078c3ae42fd8a2a18541ee8223031a0644213840d0fb20bf439082cf0822284a3eec3df07ba269c15289bd031a0644206830705fa11c43ee49bd854a288c22749a787be0f74111818d0322103417e89a70fbb1e9c3ee49a787ba0bf420681d10fb905ce0b981f703f2079439548b1808a05da3eec7dd11020b3c441480b900e109c45847bf8f7e202a458c9bd059610460df89a685730ae42084881910222aa441c883035622c24edc05913b529ee18382eb07a529e645581bf10051c8640285df837e22c2227c72103f207940f9871c8447088c2ef81f7089d22060d588808ecb14dc3b249b5936a22fa524c8bb03562212443ca49110d29be3ee8a6f0356221c16a8882901722240d4880a936b06ac443489b80f2226a3eec7e903561f723dfc1bf03561ff23b7c4b50f7d1cde09889b503a91c863b7872103be1cda3b7c1e303e21dba0b9c1730e9e078439b42238446177c39047718a3a14543b84a75917e29d44584a77849a297a4edc10500d926f64ed89bd11751f963f28a770fc2))) (q (ReplayFast.packedGroup 6 0x86406b40f388320b0a077c0f301dd0fce20c82aa87c70f8c1f984ac891f103c2ae800b07ed03be077801c81eb03d4279448787420dd2242c05b00390806241820088f3012423c447d932605e2237c829105e0b3441a43f988de0fe42484479884a0b1a237c7e70fc20b343f1446588d626a423281d688cf21944ad8325129d119603c81a088a3106c0bb4447933e092a216c52d09d228244cf84fe883b121c2428528882f139c1c384fa816b029c05a89fc848b09b4122440d897612e41fb44058a96185a1f5c4bf0b5d0f4629d8a3c81e328940ed847101e10eb62a483d280d702ac035414b943200744fe803d03b501ae035814b0756298c06b41dd82b207721bdc2b3055e0bb204cc0270132054a04ac3f10129040e2ea85c1018902561f980950039027e08181f5013d040e081874686f307d43ae410383ee1d5a04fc8810f2101ae04f83ab060a052c1e983ad0a920ba403540bd934e1e5a035c51500d201ac055810301ae044409980bd018209d41bc89a502b60fac0ac83e303ba11041064379856a0f841f8833d042212b4110434986b61bca19cc4b306c61dd2081c12f0206035a04fc3051346088a04dc409065226ca000c09f0002026a042c087010a23ba08cc38102310be620482f8865f118c4ef432b87720d22189c8c902fe229a12bc1b104ad071e37d870306161bc20d8c313038e06c40e187fc86270c4c40081af10250c4e0e28312862f00fc53043158bfa0cd4199831d10dd07060e08814862706cc0e3887e86130c84197898685f7214442c832710a50be620183ff117d0b9620084050812257a170c2e106720ca448842e1920a0cac47f42bd86c60da4375429d90060b3c40242778436140c110425793362092122c0e3070a2962114c49906ce0e34308421f806e0552089c0b90225083624781908197032c0b442098a6e12cc1b08714839b050c3b2419d8a72228208dc391118104564a987f7059e259a083c4470ff103c620e82c281bf035406f870a81ab0dac06a40df86be1bf206ac3630df1016602c80570271004e009851501aa11ac3c540d58026145430a8232818b12cc15f840d05f502c6228819e814329bc0d281b911c6235c16a87ec8027004c06281f703ea1d7429085150c2a05cc2d7873f096a08d429c84710eaa02c401d84d707a22754237851d08b203542a2875906c60282062c5150c2a03144d38521002605cc0fc84710e8a02c4237803b082e1514217874905860d8c15f8968818b02c429080130a2a18540b985af0f2e12ac3a7817308e21e3c038846f08b214842a280c50f250356134825d0e36041c3a140b18a2a18540098a2302e502862de84dd02360a742eb4091934a26f400e40138a2a185401d852108d6119c23280130e72024438f80b103c20282058c03b08ca119c290871f08d602c4050c379014102c6290871f08ca119c01d81e30c7e028610483f68123024423585150c2a1194233846908b2028414281f503c20b8429c872706f21cb431a8731096a0fdc1de83630176137405885d70b9a17c42ca8609045228d40ff849314ce035439d84e70b261ccc18a872e81ab124c3b840a188d611a422c80a10e561ddc3bd877f00e20312050c46908b2078c3a2873d0e9201dc062409188ce11a42908544802711ac28a86150076149c28e85250a42024439c80130c1a03541bc80a081ab1484293851d0a4a078c0f0863f0143082408a401388ca119c23585150c2a00ec00982f906f202840fa82e10c6a0fdc13b872904ba05d2050c5150c2a11ac009837908ca119c01d868d07ee09dc3bc846b0eee12d414482f90e5611a43bd80710a6e0edc22c852106d628f406a85e1018616ec2f782e509d60af43c0831706ad004e232846708d6145430a803b03c607843b6863d0c7e1cf41fb82770e8212d4234874500ee119c232863f0c7a0fdc29b83b70516147422c852106d625d43a480c300261d1c1bd85f309d61d2c46f83170e320d5c0a0838f01410356395877b06261dda05bc1b911a10246232846708d6145430a803b0a421ce40e683790122082438f83f68123145430a846b0e72073417c80b7007611ac23384650a2a18541bc84790f860fdc3c1825b08fa095c39c853708d211641b580d506120b84395877b0d1e1a2c3c487770ebe02443be814300ce28f40388391096a1ffc30886070af6178406f84e5085a16ec2ac40d5807611ac12b84690a2a1854290824509e2035417080f081ab02cc01d846b04ae145430a837908ca119c234852101aa056c1fb824509e203c40fa873b0e2e1cc41b0872081e314dc395877b0eee1d7c3bf878100e20a242b640d5807611ac12b851d041a096407880d5145a1f7205bc5150c2a11ac01d8739039a0de417c846508ce11640ce850f016611e43e183f7093e087c0a387c30166119c23580b701a6123e0278179031d087e141899d043e275c24782eb05d20d02189c3130efd143e29b83b706120b8439587890eee1de43be8143096a292c1c685e10bd50c2628781f5028a0c22287c72b0f121ddc3ca877c86f31a440fa8636841b1194233803b02ba08341fb8a6d138d0c2639d87270ede1cba17cc73503ea04ea170c1f5046a1c9a0e6c46508ce11ac234803b0a3a1164290828b03c6078431f813b0ea618f43a283f7076e14dc03b82090e7a12d40e68719108a) (q (ReplayFast.packedGroup 6 0xdc20a8155044e085c47843cf855e1c5216fc2b3056a1bb416f837701da0dd437a81250a220f4c0f843a194ba09ca1cbc4dd04e5041e15782b10fca06e4083422b840a08b4115851b09e1059625f8164843f105410f4335855e0ad419a895910e60ca44c043518d7216c437f434784fa09ce06585ea841f0d1c1a640c381860d42093c39705bd032e065848b041e09cc0934341825228c2139c54f08d600641f7850f04e628c2093c12713b207e4334427382520d02107c0cb091609cc107422f829a03042ca822e83770ac415a83bb077a06ec36f435185620ad41a8420f891a049c07c8019001a01b41bf81f900ce0acc15a871104de0e8438180f5041d0e8609e80e301fa159c2f18a57054a1c22139c27d0195098e35a85b10df1049e093864904c60eac31842638032003407c806d139209c4107c01907de083a093c9d900320fbc006806d024e083e0d087be824f049c326854f041e178c4ff89d90c6209cc4e18650841f276431881270c9a083c15a82b301ea191c071837f0ace180452a82630ca214c427381bf0a01098e1398a0c841f096c17d412793b218c40a0837f0a7605a42f085e30bb21804093864f0a96083c31d826304b627fa131c2b5056603d432389dd0ca209cc26e420f8a760dfc15a8263041e19441d083af0c8e190c2ee83530c89083e22b820e83e718e42d88644824f151431d82870a760dfc4ec86310282182432081690bc618042b385e90bc2116c1de81f30c660f3c31c8127096a19442f983a109d6191a2a2c53b06fe276431881410c1219040b485e908b60ef42f881f30c660f3c2a286388be30ad415980f50c8e139c13e86508b6705245184581855e0ac415a896f12820c8c4b1448b8196276400c800d00da0dea233c6590b62198a151c51105450d060d081d885bf0acc15a87b283e307c41c983910ddd07c6330838d0ccd032e31f80cb08d61b5a0ddc0c306a1032e38b83050da60acc15781bb0c7e1824365865d05da019400c800d056a01b407c80ed0da2032c36d80ad0d9a033c1c0810b03e2119c43a8329130902b615782b5015a0cf20f8c14300e20f2c2f380c9010206f402582810be1032e07686d10cba019430486cb028601c415782b50a620e0c27380cb00960134339848b0db207c40de85f10c2208a4085849306821b320f8c2af056225c4167895a83770dfc30486cb0c7e1c5c18286d3028601c40f883b307460ec436d86d10d9a14c452084e70bca16cc2c080cb05be1b640dd82288b0307c438b863f0b02013424586728b030ecc36d83050da618fc0a183a30da229042f1860109ce14c41d886cd0db2126411481bd082d07c61bf81f085bf197430486cb056a151c501842705be160232ec2b506d60d7c36c858186a61b3a0f8c65d0c121b2c31f8717060a1b4c0a1807100320abc00682b105660ad4036806703e2122c36c8537113a05a42f185670b021aec07a86d114b606f44b5882c83e318fc0f886728e2f18fc36bc1f90dad1c56059833c8d2318241834399873203b2347c14f075913b6133820e890f0acc15a84ed090d1a2e1d180ec8c1311c4304450b857e272c1af850a8c130ac4159807d05fd045615782b5120624341938918819f0c142ea80cf0bea04543044665895a181e15782b50c0d1826055858c8c0f25f44a98327131517f615a83528beb0ad41b2836906b61c2c1a986f88b1b0abc15a897d12a60ca4438411581da045438083870e1a19242c681f50da50456076838d07021c1c32381f50b1a1b42067c3050baa0acc15a8667019e0e341c0866d0f661992067c5d5060a199c1b282af05620ad42fa83030cbe25f44b3811506520afc4388663019e0d422fac3050cce17541b282af12a503b607683768be30abc158892312560b3c3f745eb8c7e078c34845d783ea078431b45d587ce19822e7c2b10566116422d82ff0db90f9e1f385cd8d9a16b60fa864287cf285c0b1c64303f21bc2037c2b1056601bc038816287bb1abc2d886ea82c71b742fc869682230f741f3843502c5029e05381108557051c517403f855616b401f45bd84c208a22d6c30308f100fe260803f0b5a04a4099856580a600bc06b4559944a02fc51b42ab844613042b280bf13420aac2ac45658982159401f8a3708f216b409881290526218401780c301ad16be1d783408b5b02fc53081da8983113c246823288430bf44dc42ab88421304155459d80b226aa2cac513138116260f881f50ee515ee3a881ef0e450fee1d3833c85f306e44dc42e585ca0be445583fb11510de65358a2c817b02f44d38378890b056c01f82b1005a12122b6c9b1118915660a68a33148d0d4e06184bd06a515262a08a028a8b0a2425a85f28a73096c0da89b8819b13040664529829a160a206c439081914960c585ad13f21112290c4bf0c19147650e89ca8a1f09c44ff448989120842093c59b072203845048267041e06cc09344f388120092278c12f04a909e6277854304f2142226ec54b13fd0bee2a789fe85c30b8417d42018116080221bc437087a0fda26bc90112160ca442a44bb897624f21efc3e507be11020eec15b03b9059621f87ba82c727ac23d400382ca15d4001857f02c50f0e26b87b881e70f0c1e280f289af06e43ea44bb92da0c9c4b044ab805600a4420449f8a9e11ea248c3870bb910662ed85ce8587) (ReplayFast.packedGroup 6 0x8c15a8005024603f404d8037026b037418e833111d6217410b893481fb04d437984dd04e6097c13686bf01fa1bd209ac3590e161374139825f04da1b0c07e870c824717d437540fd89de14fc250850681bb0abc15a83210666247a002c0c306fe0acc15a800501ba1be437b814101ea0e7436086ff09d2092429882670c42166c04b8613114a124c27f40dd800a0d7c06e409b855e0ac415a809a81bb0e6c380409b923e0d1448d40058046001404d870b0dc6182434e84dd04e60c0c0f5870881370014061802301360d7c36f86450c1207a434c402185620ad440f83451041001618c80c300460dfc1d780050042026e139835f09ba1bf2010c35f0dfe09b429e814101c6203c0b480970bc6229430084930051001607182a7055e0ac438586f90c5e1c342738397050a04fc136809b01ba15a42d1832b01f603f41a682f30042021c44b891b000a16ac27940dd84da14cc30c82f90a0102761dc81230ade17cc2ed820e81370ac415982b512520d14497408b819609cc26e86a4810b117437240758d8203d437b402989ce14cc27f402380ea00a401180b30426030c375808505620ad41b182cb111a23d440c88f7081211fc3018024810b0abc15882b511de0d14476407580460884452802907e2006c03a821104e2173203ac2b1056a16c406086eb01ae053c01bc35f0ddd008e0148219042a0abc15a803700ea0d14045888b102e212c4728023010a02742af85c3061e0f5c0c28560811700dc1658075855e0ac4476888d109a12ac2048135139a027201bc2af05620ad447782cb11e900a615a8029063a0ccc01b8219042a213a01bc02906620c7415782b5062a084c47c4029855e0ad4014831504260abc15a88ef063e23ca014c2af056a086410a884b064223ba013c0290006130c1f883e1006e009c2568503030d009e1578037114e22ec20182b5116a022c01483190676210c0138074806f00a44038065037213c2014c0dd055e00a44538037013608640da8920806f0abc159894712a60ad44a6836d02fe0ac449e8003002a0fa43ce82df0b960cf42ad8591006e08044648225046a032c0bc402980320fbc15782b3056a00a445988b5116e022c241836d06360c442e585c50b2216dc101805504820684442402982aa026c10c81b5005224da0aac003098607fc0838167043206d4015840905660ad449981551261059e1f883e100320abc15a833d043612b41408a2d06f5037615788911202102401580dc81370abc15a81810b1a0c9419b894c80530abc15a893306462482001c02900060abc15a88911202242c48b840909060c9c24d86050afa026c0bd85448053000c0148167043223f20b3c1b5112100a600182b51216120c0458891055e240420482b1120e041c00c82a709ae00a42fe84a50dd618fc0ef89570cee15d4160818b0afe112c462856d02cd077e0f781df0be100a615780030562245400182b51216120c0458891055e240420482b1120e041c00c82a70a9605ec0c58957118a15d420a81a50896233a013c2af0052009c4534187913206f445d40dd855e0acc15a890112162424489899901b9060615782b3056a218c19e886b10da21c41b6832305bd055649b80dd8aae1e72001c00301ba06140c0887881bb000c0bd822c813710244ab400380320fbc15a809b0006032c11e819f0b2e037410088b5034a2362001c09b062607fc08381f703c2000c0aa823f065a062c0c3423f81360ad445a82010b1e166411f400385620ad400188b50bba22b2001c4090056000c4ab4155856a21e4465840904020f544ab409b844a089c0aa80cb03ea026c319415580320fbc4cb819f10f20694461409b844e0c4c0aa8107056a07dc14b83d90316233443c88cb118e026c10c884687b30ac429d832d80320fbc15a8409034a255c2ba857701ba15541ec897f11ba022c241832c87b300641f782b1056a0b34219896111aa0f64045832d834209041014313820e005400c82a7055e0fa415882b5127a2534453808b090605fc1898225044e232419681790316032c4aa81a503ee104c20088d30866112c2fb4313855e05fc45382b5129a0ac449e81ff020e08042c785b90aaa166410f823d1192061c0c58955082610040fb8432830f19fc4fc866e82ff0abc0c288a682ab061c0aa817f045b27ec0f780ca82ff055424082af056a0c4c203822d044e05fc45a82010b2218143c2422d830a21e20aac1870902124c0ff82b50cfe136c1168155080e109c43c88cb12ae0c9c3e04427820e0f841f4852482ab041c1f082af07d20552116c1ff02c2089c33784bf0459061e0c38107055e0ac415a817b084e24f44a689550316232411385dd8bd60802213c17b030e12040838407084e0c9c24d85ff0c0a03742be8201044e255c43c818b1171109e0bd810705620ad44b088b512fe00ac0c58153119615d4113857f043d061e240849303fe0abc15882b5043a061c4b082cd12990ff629d88a6830f124c21384db0bba0ac432e8327059a0ff445686050afa061a32ec10700320abc45381b71052042c516463f855e0ac448a45f181961a5a2f5c58f0b72087a2eec335114a1bca2cac0b3067d152e1f083e9088915160838015001a014a29dc8ad059a22e2287c2af05620ad425d82cd12fe0c9c4c644f185d620da245c3050e21055629288c8806f)))) (q (q (ReplayFast.packedGroup 6 0x7d4139404d848200641f78381009a0ecc0d0800511b622dc0d78988809b0e0402581190a6e0c0c27583b90a820a1c00282b1056a037c026865f0cc616c432c817f0196195c231811a82ff14dc4fb85e50bc2182c2f784c508b2158a06fc38101ca13ac0258005017617842f1859b0ace037c065825f142206a412540df87020014025811904fa09cc12f8189046a02740f480de82ef012c00082b1056a05dc37887090e0604641c086fb0b621adc1a38005046a09740c4417783ee0d1a0bac30b10f9055625984b507b9046e2f781548193116c23186a080470ac415a84b3096a008a025c04b0e1e03240bb80ca81931a94025870f03da193a040c0050791012e0ba870b00021bcc00282b3056a012c07a84870d8e1c4c2988081074619ac0a0895104ce03842f0811b0ffe166c0d98a08810305d4385804b090e1c4c00086f3071a00141f883e10cc9012e0bf81750e160004379870507020c0c3738005055e0acc17680650c9e01c40a183cb0bce0324040804b020d05fe0bf834703ea193a0bfc17500020fc41f084ad076a02ac00086f3000a0cd20bbc1fd0c9d05d600086f307e20f840bb84ad0e2605d438283990cd60e4c1ca80050c0d05de093870502eb0c0437380010de6001415882b501861bf415f830b12c100060ba8000824317842dd85e50ba204820bac2af056a12a405985ae82430ce415f812105ed02ee29b8a5281170a1c1458688804f0ac415a84b30175000615782b501660fec0138001011605dc2eb826b07de07d40fb864d0c9e05d411a863902d627a4102846482fb0acc15a85ef1496139c34480f50d3505de045802704e6053414f817704e61234065825b04f609c4298817d0cd21a8436283910f0d05f600284730bc61804298845703ca195c344839109d905de139848d01960504523827b0cae05a60f2866881171944045813f819609cc354848d015b07b4388408b83ea1942000c0010e26030c37f84b3004e1a040598431015a19b409f823904e60534045416788c60d5209fc141041102b605980c30dfe12cc0a3808b8d0210c400a800d0ca2014c0e68583046e1ae2000c027018602cc0568147027e000433c867f0cf612cc273808a82ab17841e4408b8a620edc0028015001a0ac415980530c66160c51e866f0bc20a2428585ef0cea11640fa82ff04e604cc50740018002022c13981fb0c9d022e14a861704f6153c045400187c20fa42188445000208e411b80cb04e627ec30b85130a9e183435b81e70d09000607c80b3063227640008272810f12d43584001828a0ad44878857010e00040ce82090abe12c451440ad804e02b4329866b0186198c0aa8431028a08e410441558ca6032c1398657029a079c5188668815b09bc056408b8116079c38740ad8166009c1c88141000a00641f782af05660ad419f84930c22139c01b81a1033e03d406587050cf608e4390402781660abc15a870d015a199c19f826f000a009c3338019001a192403680671046085440d40ad876202b20a8c13502aa001407e842f0f3504fe1cf80ec827b16cc139413585620ad425984b504c5048e1dd83b90ded038e15882b50d5a16c436f40df85620ad40f940d58a6e001415882b5099e154405dc4b506a1027615882b50d0a16c434c404d85620ad425984b508cd00de002888e80471bdc2d886b280430b342664005818601340108037000a013434786ef06b6008a026c09d009a008a01bc3c701be008c1ac83c7004200da011c005055e0ad401187150dd5027615a8005079d008e0118663000a0fc41f082b3056a0c641b286f902a2053c1e98273075a14ac2888543027e1bf41ba86ff095a1bdc136839309320c242b54023804602740028a4302460d6c0028a43013a00da011c09d009a008a04ec0050159008e011806b0df101361b18348800b0bac00240238dd60d9c37e400580460d7c06a809d00460d0c00281ff01be17d42a386ef13f20ec41cd86b50cce1c0405d80e3009a05541dd83030dc6192415f813d00e20dc42df832f14061a72026c34301be005415783e9001a0ac421f867d02ee0c0c32480530dc601343f282bf02fa1faa06ac0d502690556142828b01961a7209ac09d00460d7c38441138e0203d436140d5813a0354089869d03da1922089c09d0d2103f622d845d0dc6182434e40dd83fa07b4065827314ba1a9206ac35f004502760118005075207fc1d3835b06c60dfc37986f507560e544fc80fd01aa1abc182830101c6139c14480bb0c861bc436e813d0a5e01c422d809c8047030c01186f9060a1bec04dc64503fa07b404d402380460d94375402380420e9c06f400581860014011866307621bac1d585f480470014011813501ba044c333802106c219aa089c023000a04d41d880dd82aa059c08980dd006d05560aa8359076619820aac3b30ccd044e0aa811306b20d74385411382aa198408986f282cf1c341ac86f482ab1374135827282270d8408986ee826b0e9c1d580fd86b6198206ac35b0dd9008615782b5094a1652002c0050186008406a409b81961a62010c3a7057900160618023000a008404d83a70dd5026e06e809b139209ca06ec2af056a037407e891f11d2216c18f8217124d026e13683a90dfd008600280230042272413482728043008c010809b05960ac40db889681fb0ad409a40058186) (q (ReplayFast.packedGroup 6 0x1bb41c18097077214b42f084e7009a037c2f784630d2e032c13a846108be178c300862d07e20f8425682a705620bc417a80e10052040c025852d000218b41538497092a15cc2d582a9004a007c44e864281c30abc1588945123613e44a1402981c209ac01440e1892e12542b840c980020ad415980370d7e03d437683b900961bd429680050dde0e0c04b85e109ce013406f85ef0bc6159c2ec83f107c212b407c85a9076a032206fc285051617c2064c001056a0acc01b86bf01ea1bb417183830c5a012c15382af056211841788463127e25cc34b8497092a032c2b982450b5626b204bc5370791020600282b312f101c60cf844880df0ac415a86c10b621aaa01bc06f00d600da037c03700de01c4139863103fa0c14334407180de0a540658657060a05a201bc03700de012c03886670002198424c81f10a5a13a40408265045213fc08b8446810301bc02580710cce000433080fb0196065432b403780e2000404b80ed006e1bbc380838701c100de04b80ed00e201bc0258001000a00dc2ea86ed0706020435780e504f609ca01bc0ed009601c429684e907e20f840008037095a0904002801b00320fbc24c838d01f602040658211034623ec470824301f9025e1bf804b00e214b42748287000200141d180810192013437786af076e025a064c37f0746037c025807105620ad407080c9095e0d3a064c37f01920edc29684e9050e001408d40c981f609cc065849906fe14b4274800505620acc15a84590232021417f813307920d5c2f185130c0213fc12d8a00810b03240428692823303ec139814906fe13a408c825b1429046624c852d000a03f627f84f70c3103ee27481450b790396130823503110386038804b093213a41f883e1000200dc25682af056204d438083b901ca03841a6837301f61c2418186e301fa0bc44a28329020702ac43440fd8a5a13a414385ef0c2626d409e40fb893214b40a840e1826a126429684e9050e17642d186130be626d427f80fd04e6096c17d870881bf0204038804b000a037c07086f9026a1c0435a817508321242070c0710096020406f849909d20fc41f08001006e12b415782b504ca08a40a280ab04e609ec42f40df8246012c038852d09d20a1c0008005009a1bbc3578097812e1b7427b85a50be6118c34b80cb04c2037a040c04b00e214b427482870002001415882b50b62048c040804d0dde1bb407280970dba13dc2cf85a50be6118c34b80cb04c20adc11c824b0cee064c1184097800a182418186970c861bc41e8845d0c3d020615882b50b62048c02580710a5a13a41f883e1000200dc25682870566126404086f9026a1c04248830b0b4625dc4b285f305e203f437183030e110206038804b09320ac415a85b1044a14b427480810dee0394132822909fe051430980cb0b36281c04e408180e2012c132811909d208a40a1864680e301bc01b804b00020ac415a86f50cda01c42d886ff00d61c3408c868b0e0d01c601b806f0cda03ec070803700de19b4038804b004e000437a8287076e14dc0818707070202042f085ef025e1ba43048096825f118c354825d0195038601b806f0cda1a2c0704103806e01bc345866c81c300dc037866d01c203ee035870c81c300dc38383b90d7201bc33680710096009c00086f5050e14dc1c080810bc217b42f780970b4e032c06fc235056d025e08186a8810314dc040407185660ad427084eb0f5e1c1a037c06f006e04bc139804b00e21c340a080050a6e0a1c00086f501be0f342f085ed0b4e055427082b3056a13ac383837d024a025c12d829e812f01bc01b804b050e000437a80df00e21c340a080050a6e0f342f1856701c20fc41f084ad01f6025c19a412f809600dc03780710e1a05040028537050e000437a80df079a17842f685a702aa138415982b509d61c1c1be812f024a178c2b389f5012e035a0aac59b0a6e0edc01380e1050e17bc08186a90196097c15b8235049608e435c819304621a02081c46308ba1ba4181871080e3012c01b806f020601c429a848a82070acc15a84e109d612dc3834071806e01bc03883010dd101c601b806f091600dc0378651077a012c01b806f004e0a1c22d85f30b8201c406188670dfd037e013800505620acc15a837f07120e3c383870d06ee0dd41808305025e146c27086e90e220d5c1de845b0a6a1bfc08185f280df03e4143804b00020ac415982b509d214b406f837f03e20e2c1c983050dda013432186f106ee0dd4180812f0262146c36e806f0b9e0d5c1de85f309a21baa06fc1550376037c00086dd009a012c29681770d2e000406f85ad019505de274828708c618742d08a0a82ab037c00080ff8c120c0c34b864303da1bc206fc00107e20f8401b84ad0096037c13384990a5a13a427f86130b3609240ff822081bf00041f883e1006e12b4274804b0a5a099c24c842d09fe18642b4809701fe00140d688bc806f121c01b83a90a86189205dc06b0cbd019618586de809b012c00082b1056a055201bc0370c8e07d406581e30d3500de0bb824100320fbc02680cb034600da026c04d03ea1922026c001009a037c03280050096000433080bb0bc6159c2f0859b070a0d1c12f89f509be025c0ff827680cb00140258001009a037c33080bb0bc6159c1c282af05660bb40328a11068d037e1f3864304fe) (ReplayFast.packedGroup 6 0x1a8c0a68a310d3e14d400f801b02b2115c27e86130b360924010887b044e224a010c01f0d460534518869f0a6a006c00a868704fa1a9c274845709fa184c2cd802100470574055827b0435008600a86870caa0694504401f84b60054343815d043a086c13e86a704ce195420280b907c5006e00d827d0d4d006e52e849302ba1a8c24c8695003302cc110401582ba056c1388251024a0a8c129400d84aa094422987a6800b00c4029400387120e4c1c7879e800300040f281f903ee032c31b4001803e05ec00680190002130c00283f100360abc15982b50bfa000c10880f5002a242c4488901087e102401581530df6071c38185790632129418685fb0936245a001c00109860014001801911cd005600280190c7d00360008005002a0034010810702ca014a010c021000214841588019000a0f8415783e9122a062c2214021800a041a00fc0050a89006600083a1000a003400a8019003e0c14012401f8bae182414d82990002130c15a8023003e0374372835307d6008200fc6090002001415a86410c9219341a983eb08e6191400f8638804b07d40fb864c8047175c0008547087e280a010c0050d6e1c2428e86fa803f287c4e5401980a6041a000c02301f2007c00083b300320a0406740198042007c00c83ef060e1824038804c8047001400c800d00da201a010c0c30042008c00f81270096000415a830107520c1436e80bb0dc21b945328389085e260a011c021003e049c00083010dba01943704021803e049c000802107520c140e38a6502c6012c2178581057e026a010c01f006e012c0008019001a008415f86eb00de1b041d483050c8a09e453286fb0cc601b4217838900ce20e2010c2b5056200144b0401f806e012c15882b3056a007c010802700461b2438680f50e0e030c37f830b060a1c44532842f057e258a011c04b000a0fc41f08001095a007c24c898f004e007c01b82b3056a00941c38113004a007c1c384f50726012c24c852d00420ef41f883e1000212b401b8005060a299401480230e06116c21787d70f3500a615982b501ea0e6432d4025804a00141f883e1000212b400f804b09321f4c040802100520bc429683bd018601d427384ff00aa184c2f784b3010d01d60108037057e01be15982b500e9015600283f107c20004256801f009612643e98081004200a4178852d077a13fc30980770bdd00a600282af05620ad425d4025803e012c24c83f107c200042568024804f012c002801f01120e3404b85e500aa032c013850d05620ad401485b10bc216ec2e88021018a07d4322402780960014044801f071a025c29b80270bc618041f883e1000212b427f802509f501560258537000a007c044838d012e1794305802707e20f8400084ad078e00a403b84cd00aa0a1411285e9004200dc15982b500de03d41028085076a09d410e4085877a0abc15882b3056a25744b9898712f623ec1ff841305e2055c156844d0be501be0a2800500de059c344405580520014025801f01120e3404b85e50c16015403b859280ab09cc01480050096007c044838d012e179430580270a6e0fc41f08001095a00dc03b84cd00aa27ec042818311990216338827104550156014807704e605ec246805480ef0ac415a85b1006e012c25784b30d82081430d40558052089411d804b0a6e001400f8089071a025c2f2860b004e133401082ef010a00a411285e10b7616142f483bd07e20f8400084ad05660ad42cb85990afe16d404580f5013a05f42f980770ba60cbc2738055043e057a04ec2b505161f3c34d830b0139022e01b804b054e18ac04586c50be610ac21484e509c60f6a014c0050096007c044838d012e1794305803700521aac25a8593046a032c1398689091a07943624029800a012c00f8089071a025c2f2860b005212d4056859280530ad415980f50d660fc41f08001095a009c02585370112007c002838d012e178c3008029082d0226013804b000a007c15a82b3006e1b2407a87070702025c2f2860b01aa0ac405686b90b620222056c23504e609c452340278096007c24c82b5056600dc36480f50e0e0e0400083c707e20f8425682af0562194404485b10d72009c263811514a20b82044c021003e0fc41f08001095a001415782b1056a1bfc15f84ba804f009c0e68235027d008600f804b0042126404486e88043008400f83f107c200042568005055e0c0c532850f12b1022630486a9060602b4328404d806e1b1434481ed0c7500a627384ff004b00140e188bc8043008400f80370096001415982b50dd21af4371852d01ea0edc1c680970dc217942f085e30bd2139c2e8860b0bb2180420b84ff04b6009407184b306160d2c08e8622804b14b40028289096a13342f9859308ea08d437282fb04e5008600f83f107c20004256804b000a0c1418086e514ca1ba421784991319007e000801f01fe1b7200fc01f00020c140b1401f80021bd415980370d7e0fc41f084ad055e03243308275003e00844a5891d09f22522010c01f000a012c00086f5056a0acc01b86bf01ea1bb43778383012e17842dd85d906e6047c17b84e706de02241dc852d009a037c2f7846108be1794305862d054e008424b84950aa61724090830e8043012c00086f50a5a01340028020803f000437780c90cc2001402586f5056a0acc01b86bf01ea))) (q (q (ReplayFast.packedGroup 6 0x9640c887bf005a0162014c00d0a92003424680288063001c021402983220034235800b009e01440c7816f039e00a403b80810392005415c8031050601c44054031839200540cc8197049e024c0184081801606440278051031e073c03b800d08d600a40b781c9002a0c0c23c80810506051c038810f05ce0152040c00b00ee072400a824d0332065c12782210126020402a40778392005414980a901a20234055824f00c201dc07b4029839200541bc8109005101ce03980ba80ab015404581b70122209c168882a812700dc04a409185ae0242045c08b11460b44454408b85ae0b2c457406783920054535809700cd00761278105050500360e48015001600340c78191054a05bc0b6807d01160a9418387bf03920054149800b04e20fd42fc85590c2a053402885c70a26018400e809313a1022e01689db0c2a053404540a78daa20fa006c191014e0034404880709b60b5c013840f094a0aea05dc1a107da0842006c0a70322072400a800b005a063c0b6800d021a0424347807d01d200a2006c1c9002a00341bc40a7817a029c05bc809103a132c40340a7802606440e48015001600b41bc8a6b00ea0424008806b005201f603e8306814b0d9c04f406d8b8e289201dc75b03ee00ea013c02714f1019631384790141006e1fc81b90035015623781b707f901263138306807707e43a6403380da003c18182c6804304a409980a301a5007e28c852708f5006e3fd81d30fe60b343fa400d8076004c25380548017002c00680210176007c02d8049006606f4032801b0fbd019601080bb006606f40624033801a012405d801f00b6008400580330fd2006e00d80a5107500ce01080bb05d200cc455401b8262006c51640498176007c174805b0042003400581cf03a2012444a80a700661f7a024c00d0176007c0e781d105d2016c010800b037a22ac05387e900670b640194043802201d2019c021030d007e0108033003d008602481b9036a069446881b7104a003402180b7017e019401087f080cb11dc032404380b6002c0e781d10086029e016803d014d01260068049017e06d40dc893b034a23440db882500b60ba449282cd05b624b43f88317090a28b40ed80e700370bac00d40b785d22492053ca2d028e00a2024c1b9036a0694468800d039e24ec0db882500b60a4c00582e9124a0b3416d892d0fe20124512802d145a01c40a385c6803700b409480a7003502960168a2d006e02da019c1a7037a2222006c033001a02944dc87df018b0ba444a82d9113102960dc81b7104a010e3f882e9124a008616c8938801b0084021805b033628b4075800d005a0314005804f006e051c02c40439372008401981b9148e05cc02187a707ca0ba4181892514e6019649682cb1271010e01982fc804300cc00f8021006706d40d381bd0066222201cc43f0a8e274c0b280a502f100ce062853900b6066c0de81b50f7a00cc516802d01d600340a3819b01d6002c01c820b003900ce29c805b03361e9c1f281bd036a1ef4005818d018e00cc036803701d6278402180648067001c019858302f1031e29c805b03361e9c1f28125001a051c0478007040a05e2062c23305f6113a061c025018201b202cc28f0416016400e40c1806e26da05dc539084102be09489e6813b0a44060809c8147028c057801a808b150c1d483d280870114020809c8007000c021408980060222014c003005102e6001859c816f000c15540b58006122202cc00300b102ce001847c815b000c43040a9800626ba01cc003007102960018422811b000c046409d800604e2039c24d040a2792001c07300061eb40df87d080e702741658a3f00e60f1423b80030f561f3403983c508ee07143da409d814a1ec400187a9038a1f22001c00305d60f0a039ca3f014a03cc039809d0f95029600182e70785027651f80f30f460b643e24003826e000c0968a4c80e701cc3d282cf0f8d01ce16982cb0f41000e039800306fe147c09b8517025a0b0c28440738a2e147c1bf85050007027400180a500e5000e1df83c1000602a41c083870ed502a61e083bf00061da41c68766814b02741df83c1014a1d843b140a5877e0f041c8838b0f31027609680ab026e035a04dc4a3093a00c204bc109011d011e25e84d8804b00940f28014804b011c2468024808f011c3254091859620c2023c1e30029010e023804280c7018c22a819e8117145c28a8161025604e44ca80c1006e29ac0bc40898836056420584d509a61074229803080030004088408780021032042c001086d0206000848e80ef000407740758002052a038c001143501be00080b480cf00040484065800202a202ac00113a9013600080a48097000406340378002269200ec001003900c600083f680571e34208402380462032014c001052629ac2c38a2c804f06dc0dc882c804706dc0dc883c803700040e4801513f9005e25c858a8017002c0ae80ab0435002e00581a7034a008a005c15b002e002c03681b10036056c0e08888804b00540f081e30c79008e00a815902b621fc0e58876802b00540128023060e05640ad860e804b01f423881dc8047005450c815902b60754094851507a60bac0ad87be802b005434681f50c6900860d280b6803f212444f401b82b6095a00ac15d02b200544f48682802b29740118655002a1a1c13e86a709d2) (ReplayFast.packedGroup 5 0x171c1f9400f8036004c000800d02e60a34005802d13b6053413d8a2d00ba015c2e383f3001d003600d8173051a00040a689bb139e003200dc01b0002007c0c589a9026604a405180d6803f007c000843b01b2201c013c7d9137e0b6401a8026803f000400d800b087e004c53587b701b1006e182801b000210fc2468031100d006e000843f0036123439c801f0016042c016802500d2030200fc02d011e00a4447401b891a0c1400f8001087e1ce400d836b111d007e0058a4f04ea0004174808f0606001c1508004803b00041ef8882802b110420582208007000c3ec400d831a106c05940058fca06e43924003804e0b3c0068027059e0a740dc88328003000400284c080030004002800b002a00ac016801f009e000c447801d0065000e012805b012e00dc00140398f6e030a001c303000500ce00a8005002611ec24f854d00631ce41b5801a8057005424680310056201a018c0150002001400ec18f007a0072015c015000a1ce4014c36b060a006a00ec18f0f76148c01c4015800a005452e8172802b001400a80b700550056002800102e6002c13d8a2d000a00040b9814d001600b44ed8057013a01741528013041a063c212800f85fe0c1a001c9db0171000600a801f004a001400580290a8e000423d8469032208cc00e87bf014229c4003800f13b600cc0a48002803b001438e80b1003a003c5384029800a0054009849f032208ca00dc13b03ea0e9200ac0050029000e00182c900fe012a00ac191089d00360db85de800b003400a801b000a11ac0188053005a1efa00dc00500820a940244015802a001400d860e802b0014020801b03ae0054009401b800a019200ac1c9002a081c09481d503b2107c236809b10210016014801b14ba004c018800d007e014c002802d00a900c600780308053006c0058029045e084c29440298052006c006800b00b61edc1388a0f015e297c41d83e51161006e020801b00860164235800d03b601ec01f805080b3010c01e800d008600fc00d8051800a0152021c01b005320243ec82dd100d007640480290fb1006e0208a030a8211ac00682930016016c00e8051008605c400d4051848e00b405640438016010402d846b0f6e010c05781da80370ba4005830300360b1c162847907ca29dc0664043801a0ba44d0801a805300a416a87db03722012020c00d044500a60db81bf101228ec3ec400d801a010401483410c51010600680290c1e18a403c862708d605ec0e48015001601045018541050603e4037802100a21efc053847900ea0ba404182e5013229d40d5888680830034014860f0c52010409981290262072400a8a030a22)) (q (ReplayFast.packedGroup 4 0x88a001c48d001600040028233001a00243df84390a8e10d42358293004a003c4d4808909b2011c04384bf01e2066422889e30006001c008855d016a0062007c129026601ec2b280da801b002c00080050466002440e800f100e00342648023081627b2007c5890af50036005800504660a4c39b89a9025204cc06d80d7005e02b2004c46b14d61edc061802d01b100160028001001210f40068807001e02fc0c5802701b1003e00287bf00122974000800d003600940058307029e011403582830332005c042400580160004006800f031605b406c87b700b629ac174862714c20012007c18d113600b401c40098012006c00782a5017a053c0068001100e20742648023081602f4009802508820da420d809f03b601e4026400f801a006c000800f002a053400e87bf001a0634000801b00160f7c1838271039e0a4c1fa81a10bf20184036401d801600541388013001a006c00083df00fa297c0ec4015801a006c0008015001f062c00740158012006c01d80bd0036201c4df80a4801f02fc18340098026003400d8001001600240c5837903ae09d41ef8a5e801329ac3db818d0042106c0b5816d03b2019c00480730029003600d8173054a006c0b98a5d0002003400d8173051a002c009800f0f7e018c0a683df003a0c1c02f824f05fe) (ReplayFast.packedGroup 0 0x400280030202)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15475 : (runProg 6 (evenMask 217) (s15475,get4 s15475 0) p15475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h72 h76 h82 h88 h90 h92 h100 h102 h104 h108 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15475 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6906 u82 82),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1259 u26 26),(R u49 Z2545 49),Z3847⟩,⟨⟨(R Z375 u40 40),(R Z7192 u82 82),(R Z375 u40 40),(R Z375 u40 40)⟩,(R u90 Z1545 90),(R u49 Z2921 49),Z4252⟩,⟨⟨Z697,(R (R Z7647 u92 92) u108 108),Z697,Z697⟩,(R u104 (R u102 Z2058 102) 104),Z3201,Z4696⟩,⟨⟨(R u24 Z975 24),(R Z7836 u108 108),(R u24 Z975 24),(R u24 Z975 24)⟩,Z2349,Z3500,Z5459⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6986,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R u113 Z2634 113),Z3882⟩,⟨⟨(R u76 Z486 76),(R Z7247 u82 82),(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1655 u92 92),(R u90 Z3004 90),Z4360⟩,⟨⟨(R u15 Z735 15),(R Z7692 u108 108),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2140,(R u127 Z3257 127),(R Z4781 u72 72)⟩,⟨(R Z1074 u86 86),(R u102 Z2382 102),Z3596,Z5992⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7040 u82 82),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1447,(R Z2694 u100 100),(R Z4020 u72 72)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z7292 u82 82) u118 118),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u36 Z1773 36),(R u127 Z3063 127),Z4492⟩,⟨⟨(R u15 Z762 15),Z7738,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2187,(R u127 Z3292 127),(R Z4838 u72 72)⟩,⟨(R u22 Z1093 22),(R u127 (R u79 Z2443 79) 127),Z3686,(R Z6286 u118 118)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7131,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1504,(R u63 Z2823 63),Z4164⟩,⟨⟨(R u15 Z621 15),Z7485,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1871,Z3124,Z4632⟩,⟨⟨Z917,(R Z7782 u108 108),Z917,Z917⟩,Z2248,Z3417,Z5173⟩,⟨(R u24 (R u22 Z1184 22) 24),(R u113 Z2528 113),Z3758,(R Z6754 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6914 u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u90 Z1265 90),(R u49 Z2551 49),Z3858⟩,⟨⟨(R u1 Z424 1),(R (R Z7200 u82 82) u118 118),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u63 (R u15 Z1572 15) 63),(R u113 Z2946 113),Z4324⟩,⟨⟨Z711,(R (R Z7662 u92 92) u108 108),Z711,Z711⟩,Z2083,(R Z3227 u118 118),Z4712⟩,⟨⟨(R u24 Z988 24),(R (R Z7844 u108 108) u118 118),(R u24 Z988 24),(R u24 Z988 24)⟩,Z2355,Z3540,Z5463⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6996 u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1364,Z2652,Z3886⟩,⟨⟨(R u76 Z496 76),(R Z7254 u82 82),(R u76 Z496 76),(R u76 Z496 76)⟩,(R u49 (R u1 Z1669 1) 49),(R u90 Z3010 90),Z4368⟩,⟨⟨(R u79 Z744 79),Z7697,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2145,(R u127 Z3263 127),(R Z4801 u72 72)⟩,⟨(R u24 (R u22 Z1079 22) 24),(R u102 Z2388 102),Z3620,Z6064⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7080 u118 118),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1470,(R Z2699 u100 100),(R Z4036 u72 72)⟩,⟨⟨(R u79 Z555 79),(R Z7357 u108 108),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1815 u100 100),Z3087,Z4512⟩,⟨⟨(R u79 Z787 79),(R Z7746 u118 118),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2193,(R u127 Z3296 127),(R Z4853 u72 72)⟩,⟨Z1129,(R Z2475 u40 40),Z3704,(R Z6564 u118 118)⟩⟩,⟨⟨⟨(R u102 Z282 102),Z7144,(R u102 Z282 102),(R u102 Z282 102)⟩,(R u22 Z1514 22),(R u127 Z2840 127),Z4180⟩,⟨⟨(R u79 Z646 79),Z7578,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u104 (R u102 Z1963 102) 104),(R u63 Z3128 63),Z4648⟩,⟨⟨Z941,(R Z7788 u108 108),Z941,Z941⟩,(R u36 Z2256 36),Z3456,Z5186⟩,⟨(R u24 Z1190 24),(R u113 Z2532 113),Z3762,(R (R Z6762 u82 82) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6934 u92 92),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1287,(R (R Z2593 u82 82) u118 118),Z3868⟩,⟨⟨(R u65 Z440 65),(R (R (R Z7233 u82 82) u92 92) u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u127 (R u79 Z1598 79) 127),Z2961,Z4328⟩,⟨⟨Z720,(R Z7677 u92 92),Z720,Z720⟩,Z2108,(R u127 Z3248 127),Z4728⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z2364,Z3561,Z5735⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7006,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1392 u92 92),(R u36 Z2667 36),(R Z3980 u72 72)⟩,⟨⟨(R u76 Z500 76),(R (R Z7263 u82 82) u118 118),(R u76 Z500 76),(R u76 Z500 76)⟩,(R u113 (R u65 Z1701 65) 113),(R u63 Z3019 63),Z4448⟩,⟨⟨(R u79 Z748 79),(R Z7707 u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2150,(R u63 Z3267 63),(R Z4807 u72 72)⟩,⟨(R u22 Z1085 22),(R u102 Z2392 102),Z3641,(R Z6196 u82 82)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z7108 u92 92),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1494,(R u113 Z2739 113),(R Z4048 u72 72)⟩,⟨⟨(R u76 Z602 76),(R Z7442 u118 118),(R u76 Z602 76),(R u76 Z602 76)⟩,(R u36 Z1826 36),Z3096,Z4536⟩,⟨⟨(R u79 Z794 79),Z7758,(R u79 Z794 79),(R u79 Z794 79)⟩,(R Z2237 u108 108),(R u127 Z3300 127),(R Z4857 u72 72)⟩,⟨Z1168,(R Z2479 u40 40),Z3719,(R (R Z6684 u108 108) u118 118)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z7163 u108 108),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u90 Z1527 90),(R u127 Z2852 127),Z4208⟩,⟨⟨(R u79 Z658 79),(R Z7592 u108 108),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1989,(R u127 Z3162 127),Z4664⟩,⟨⟨Z960,(R Z7792 u118 118),Z960,Z960⟩,Z2318,Z3464,Z5265⟩,⟨(R u24 (R u22 Z1194 22) 24),(R u113 Z2537 113),Z3767,(R Z6837 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6962,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u90 Z1333 90),(R u113 Z2623 113),Z3878⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z7243 u82 82) u108 108),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,(R u24 Z1623 24),Z2977,Z4348⟩,⟨⟨(R u15 Z727 15),(R Z7684 u92 92),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2136,(R u127 Z3252 127),(R Z4757 u72 72)⟩,⟨Z1064,Z2378,Z3582,Z5843⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7031,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1412,Z2684,(R Z4000 u72 72)⟩,⟨⟨(R u90 Z504 90),(R (R Z7284 u82 82) u108 108),(R u90 Z504 90),(R u90 Z504 90)⟩,(R u102 Z1755 102),(R u127 Z3045 127),Z4468⟩,⟨⟨(R u79 Z757 79),(R (R Z7725 u108 108) u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2156,(R u63 Z3271 63),(R Z4811 u72 72)⟩,⟨(R u24 (R u22 Z1089 22) 24),(R u63 (R u15 Z2417 15) 63),Z3668,(R Z6220 u82 82)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7117 u92 92),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1499,Z2806,Z4140⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z7474 u108 108),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u36 Z1833 36),(R (R Z3120 u92 92) u108 108),Z4548⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7762 u108 108),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2243,Z3326,(R Z4891 u72 72)⟩,⟨(R Z1179 u88 88),(R u49 Z2515 49),Z3733,(R Z6714 u82 82)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z7183 u82 82) u108 108),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1536,(R u104 Z2891 104),Z4232⟩,⟨⟨Z671,Z7622,Z671,Z671⟩,(R Z2001 u40 40),Z3195,Z4680⟩,⟨⟨Z969,(R Z7811 u108 108),Z969,Z969⟩,Z2344,Z3493,Z5443⟩,⟨(R u24 (R u22 Z1198 22) 24),Z2541,Z3794,(R (R Z6876 u108 108) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6907 u82 82),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1260 u26 26),(R u49 Z2547 49),Z3848⟩,⟨⟨Z406,(R Z7193 u82 82),Z406,Z406⟩,(R Z1550 u86 86),(R u49 Z2932 49),Z4318⟩,⟨⟨Z702,(R Z7648 u92 92),Z702,Z702⟩,(R u104 (R u102 Z2059 102) 104),Z3222,Z4700⟩,⟨⟨Z979,Z7837,Z979,Z979⟩,Z2351,Z3506,Z5460⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6987 u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R u113 Z2635 113),Z3883⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z7248 u82 82),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,(R Z1656 u88 88),(R u90 Z3006 90),Z4362⟩,⟨⟨(R u15 Z741 15),Z7693,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2141,(R u127 Z3259 127),(R Z4782 u72 72)⟩,⟨Z1075,(R u102 Z2383 102),Z3613,Z5996⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7048 u82 82) u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1452,(R Z2696 u100 100),(R Z4024 u72 72)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z7302 u108 108),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R Z1812 u100 100),Z3071,Z4500⟩,⟨⟨(R u15 Z767 15),(R Z7739 u118 118),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2189,(R u127 Z3293 127),(R Z4846 u72 72)⟩,⟨(R u22 Z1094 22),(R u127 (R u79 Z2446 79) 127),Z3697,(R Z6342 u118 118)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7132 u108 108),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u22 Z1508 22),(R u63 Z2826 63),Z4168⟩,⟨⟨(R u15 Z622 15),(R Z7486 u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1885,(R u63 Z3125 63),Z4636⟩,⟨⟨Z938,Z7784,Z938,Z938⟩,(R u36 Z2250 36),Z3418,Z5174⟩,⟨(R u24 (R u22 Z1185 22) 24),(R u113 Z2529 113),Z3759,(R Z6755 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6915 u82 82) u118 118),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u90 Z1267 90),(R u113 Z2569 113),Z3860⟩,⟨⟨(R u1 Z426 1),(R Z7217 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u63 (R u15 Z1573 15) 63),(R u113 Z2953 113),Z4325⟩,⟨⟨Z714,(R (R Z7673 u92 92) u108 108),Z714,Z714⟩,Z2084,(R u63 Z3234 63),Z4716⟩,⟨⟨Z1006,(R Z7845 u108 108),Z1006,Z1006⟩,Z2358,Z3542,Z5506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6998,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1388 u92 92),Z2658,Z3926⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R (R Z7255 u82 82) u118 118),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,(R u49 (R u1 Z1678 1) 49),(R u90 Z3011 90),Z4424⟩,⟨⟨(R u79 Z745 79),Z7701,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2146,Z3264,(R Z4802 u72 72)⟩,⟨(R u24 (R u22 Z1080 22) 24),(R u102 Z2389 102),Z3632,Z6068⟩⟩,⟨⟨⟨Z141,Z7097,Z141,Z141⟩,Z1471,Z2700,(R Z4038 u72 72)⟩,⟨⟨(R u79 Z556 79),(R Z7383 u108 108),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u36 Z1820 36),Z3091,Z4524⟩,⟨⟨(R u79 Z788 79),Z7747,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2212,(R u127 Z3297 127),(R Z4854 u72 72)⟩,⟨(R u24 Z1130 24),(R Z2476 u40 40),Z3706,(R Z6584 u108 108)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z7147 u108 108),(R u102 Z291 102),(R u102 Z291 102)⟩,(R u22 Z1515 22),(R u127 Z2841 127),Z4184⟩,⟨⟨(R u79 Z647 79),Z7582,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u104 (R u102 Z1965 102) 104),(R u63 Z3140 63),Z4652⟩,⟨⟨Z948,(R (R Z7789 u108 108) u118 118),Z948,Z948⟩,(R u36 Z2259 36),Z3458,Z5189⟩,⟨(R u24 Z1191 24),(R u113 Z2533 113),Z3763,Z6770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6935,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u90 Z1320 90),(R u49 Z2597 49),Z3873⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u127 (R u79 Z1599 79) 127),Z2965,Z4340⟩,⟨⟨Z722,(R (R Z7678 u92 92) u108 108),Z722,Z722⟩,Z2112,(R u127 Z3249 127),Z4732⟩,⟨Z1023,Z2367,Z3575,Z5740⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7007 u118 118),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1393,Z2669,(R Z3984 u72 72)⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R (R Z7267 u82 82) u108 108),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,(R u113 (R u65 Z1704 65) 113),(R u63 Z3024 63),Z4452⟩,⟨⟨(R u79 Z751 79),(R Z7718 u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2151,(R u63 Z3268 63),(R Z4808 u72 72)⟩,⟨(R u22 Z1086 22),(R u102 Z2394 102),Z3654,(R Z6198 u82 82)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z7112 u92 92),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,Z1495,(R u113 Z2744 113),Z4124⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R Z7448 u108 108),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,(R u36 Z1827 36),Z3099,Z4540⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7759 u108 108),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R Z2238 u108 108),Z3317,(R Z4858 u72 72)⟩,⟨Z1171,(R Z2503 u108 108),Z3721,(R Z6685 u108 108)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z7166 u108 108),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1530,Z2855,Z4212⟩,⟨⟨(R u79 Z659 79),Z7596,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1990,(R u127 Z3166 127),Z4668⟩,⟨⟨Z965,Z7793,Z965,Z965⟩,Z2319,Z3465,Z5266⟩,⟨(R u24 (R u22 Z1195 22) 24),(R u113 Z2538 113),Z3773,(R Z6846 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6966 u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R u113 Z2624 113),Z3879⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z7244 u82 82),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,(R u24 Z1624 24),(R Z2989 u26 26),Z4352⟩,⟨⟨(R u15 Z728 15),Z7688,(R u15 Z728 15),(R u15 Z728 15)⟩,Z2137,(R u127 Z3253 127),(R Z4765 u72 72)⟩,⟨(R Z1070 u86 86),(R u102 Z2379 102),Z3589,Z5846⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7034 u118 118),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1415 u12 12) u26 26),Z2686,(R Z4004 u72 72)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z7285 u82 82) u108 108) u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1762 u100 100),(R u127 Z3049 127),Z4472⟩,⟨⟨Z758,(R Z7730 u118 118),Z758,Z758⟩,Z2181,(R u63 Z3272 63),(R Z4812 u72 72)⟩,⟨(R u24 (R u22 Z1090 22) 24),(R u63 (R u15 Z2420 15) 63),Z3680,(R Z6222 u82 82)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7118,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1500,(R u63 Z2814 63),Z4144⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z7479 u108 108),(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R u36 Z1834 36),(R (R Z3121 u92 92) u108 108),Z4552⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7764 u118 118),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u36 Z2244 36),Z3328,(R Z4898 u72 72)⟩,⟨(R Z1180 u88 88),(R u49 Z2524 49),Z3735,(R Z6729 u118 118)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R Z7186 u82 82) u118 118),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u90 Z1538 90),(R (R Z2907 u88 88) u118 118),Z4236⟩,⟨⟨Z694,Z7629,Z694,Z694⟩,(R Z2002 u40 40),Z3198,Z4684⟩,⟨⟨Z970,Z7814,Z970,Z970⟩,Z2345,Z3495,Z5456⟩,⟨(R u24 Z1199 24),(R u49 Z2542 49),Z3823,(R Z6881 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6908 u82 82),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u90 Z1262 90),(R u49 Z2548 49),Z3849⟩,⟨⟨(R u1 Z414 1),(R (R Z7197 u82 82) u108 108),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u63 (R u15 Z1563 15) 63),(R u113 Z2940 113),Z4320⟩,⟨⟨Z705,(R Z7651 u92 92),Z705,Z705⟩,(R u104 (R u102 Z2070 102) 104),(R Z3224 u118 118),Z4704⟩,⟨⟨(R u24 Z981 24),(R Z7838 u118 118),(R u24 Z981 24),(R u24 Z981 24)⟩,Z2352,Z3536,Z5461⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6990 u118 118),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1341,(R u113 Z2636 113),Z3884⟩,⟨⟨(R u76 Z489 76),(R Z7251 u82 82),(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1657 u88 88) u92 92),(R u90 Z3007 90),Z4364⟩,⟨⟨(R u79 Z742 79),(R Z7695 u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2143,(R u127 Z3260 127),(R Z4783 u72 72)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z2384,Z3618,(R Z6012 u108 108)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7051 u82 82) u118 118),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1468,(R Z2697 u100 100),(R Z4028 u72 72)⟩,⟨⟨(R u79 Z550 79),(R (R Z7338 u92 92) u108 108),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1813 u100 100),Z3075,Z4504⟩,⟨⟨(R u15 Z768 15),Z7740,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2191,(R u127 Z3294 127),(R Z4851 u72 72)⟩,⟨(R u22 Z1095 22),(R u127 (R u79 Z2447 79) 127),Z3701,Z6536⟩⟩,⟨⟨⟨Z247,(R Z7135 u118 118),Z247,Z247⟩,(R u22 Z1509 22),(R u127 Z2834 127),Z4172⟩,⟨⟨(R u15 Z634 15),(R Z7568 u92 92),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z1896 u38 38),(R u63 Z3126 63),Z4640⟩,⟨⟨Z939,Z7786,Z939,Z939⟩,(R u36 Z2253 36),Z3420,Z5177⟩,⟨(R u24 (R u22 Z1186 22) 24),(R u113 Z2530 113),Z3760,(R (R Z6759 u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6916 u82 82),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u90 Z1268 90),(R u113 Z2570 113),Z3861⟩,⟨⟨(R u65 Z434 65),(R Z7218 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u127 (R u79 Z1589 79) 127),(R u113 Z2956 113),Z4326⟩,⟨⟨Z717,(R Z7674 u92 92),Z717,Z717⟩,Z2095,(R u63 Z3238 63),Z4720⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z7847 u108 108),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,Z2360,Z3553,Z5605⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6999 u118 118),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1389 u92 92),(R u36 Z2661 36),Z3946⟩,⟨⟨(R u76 Z498 76),(R (R Z7260 u82 82) u108 108),(R u76 Z498 76),(R u76 Z498 76)⟩,(R u49 (R u1 Z1679 1) 49),Z3012,Z4440⟩,⟨⟨(R u79 Z746 79),(R Z7703 u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2147,(R u63 Z3265 63),(R Z4805 u72 72)⟩,⟨(R u22 Z1082 22),Z2390,Z3637,(R Z6084 u108 108)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z7098,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1478,(R u49 Z2717 49),(R Z4040 u72 72)⟩,⟨⟨(R u79 Z557 79),(R Z7391 u108 108),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u36 Z1821 36),Z3092,Z4528⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z7754 u108 108),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z2214,(R u127 Z3298 127),(R Z4855 u72 72)⟩,⟨Z1155,Z2477,Z3716,(R Z6596 u118 118)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),(R Z7158 u108 108),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,Z1516,(R u127 Z2847 127),Z4188⟩,⟨⟨(R u79 Z648 79),Z7588,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R u102 Z1975 102) u118 118),(R u127 Z3153 127),Z4656⟩,⟨⟨Z949,(R Z7790 u108 108),Z949,Z949⟩,Z2300,Z3460,Z5211⟩,⟨(R u24 Z1192 24),(R u113 Z2534 113),Z3764,(R Z6791 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6944 u118 118),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u90 Z1321 90),(R u49 Z2610 49),Z3874⟩,⟨⟨Z455,(R Z7238 u82 82),Z455,Z455⟩,Z1606,Z2966,Z4342⟩,⟨⟨Z723,(R (R Z7679 u92 92) u108 108),Z723,Z723⟩,Z2115,(R u127 Z3250 127),(R Z4751 u72 72)⟩,⟨(R u22 Z1025 22),(R u102 Z2376 102),Z3579,Z5747⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7028 u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1401,Z2678,(R Z3990 u72 72)⟩,⟨⟨(R u90 Z502 90),(R (R Z7278 u82 82) u108 108),(R u90 Z502 90),(R u90 Z502 90)⟩,(R u113 (R u65 Z1705 65) 113),(R u63 Z3025 63),Z4456⟩,⟨⟨(R u79 Z752 79),Z7722,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2152,(R u63 Z3269 63),(R Z4809 u72 72)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z2397,Z3661,(R Z6200 u82 82)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7113 u92 92) u108 108),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1496,(R u113 Z2745 113),Z4130⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z7456 u108 108),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u36 Z1828 36),Z3108,Z4542⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7760 u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2240 u108 108),Z3320,(R Z4880 u72 72)⟩,⟨(R Z1176 u88 88),(R u49 Z2509 49),Z3722,(R Z6696 u118 118)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z7168 u118 118),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u90 Z1532 90),Z2860,Z4224⟩,⟨⟨(R u79 Z660 79),Z7599,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1993,Z3185,Z4672⟩,⟨⟨Z966,(R Z7794 u118 118),Z966,Z966⟩,Z2342,Z3488,Z5311⟩,⟨(R u24 (R u22 Z1196 22) 24),(R u113 Z2539 113),Z3774,(R Z6854 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6980 u92 92) u118 118),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R u113 Z2632 113),Z3880⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z7245 u82 82),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,Z1629,(R u90 Z2995 90),Z4356⟩,⟨⟨(R u15 Z731 15),Z7689,(R u15 Z731 15),(R u15 Z731 15)⟩,Z2138,(R u127 Z3254 127),(R Z4769 u72 72)⟩,⟨(R Z1071 u86 86),Z2380,Z3591,Z5849⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7036 u118 118),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1416 u26 26),Z2688,(R Z4006 u72 72)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z7286 u82 82) u108 108),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1765,(R u127 Z3050 127),Z4484⟩,⟨⟨(R u15 Z760 15),(R Z7736 u108 108),(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2184 u108 108),(R u63 Z3274 63),(R Z4827 u72 72)⟩,⟨(R u24 (R u22 Z1091 22) 24),(R u63 (R u15 Z2421 15) 63),Z3683,(R (R Z6226 u82 82) u118 118)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7122,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u22 Z1502 22),(R u63 Z2815 63),Z4148⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z7480 u108 108),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,(R u36 Z1838 36),(R (R Z3122 u92 92) u108 108),Z4624⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7765,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2245,Z3395,(R Z4901 u72 72)⟩,⟨Z1181,(R u113 Z2525 113),Z3739,(R Z6749 u82 82)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z7190 u82 82) u92 92),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u90 Z1539 90),Z2912,Z4240⟩,⟨⟨Z695,(R (R Z7638 u92 92) u108 108),Z695,Z695⟩,(R u104 Z2009 104),Z3199,Z4688⟩,⟨⟨(R u24 Z971 24),(R Z7833 u108 108),(R u24 Z971 24),(R u24 Z971 24)⟩,Z2347,Z3496,Z5457⟩,⟨(R u24 Z1202 24),(R u49 Z2543 49),Z3830,(R Z6902 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6912 u82 82) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u90 Z1264 90),(R u49 Z2549 49),Z3854⟩,⟨⟨(R u1 Z415 1),(R Z7199 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u63 (R u15 Z1569 15) 63),(R u113 Z2943 113),Z4322⟩,⟨⟨Z708,(R (R Z7655 u92 92) u108 108),Z708,Z708⟩,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R Z3225 u118 118),Z4708⟩,⟨⟨Z985,Z7839,Z985,Z985⟩,Z2354,Z3538,Z5462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6992,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1343,Z2647,Z3885⟩,⟨⟨(R u90 Z491 90),(R (R Z7252 u82 82) u108 108),(R u90 Z491 90),(R u90 Z491 90)⟩,Z1659,(R u90 Z3009 90),Z4366⟩,⟨⟨(R u79 Z743 79),Z7696,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2144,(R u127 Z3261 127),(R Z4800 u72 72)⟩,⟨(R u24 (R u22 Z1078 22) 24),(R u102 Z2385 102),Z3619,Z6038⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7063 u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1469,(R Z2698 u100 100),(R Z4032 u72 72)⟩,⟨⟨(R u79 Z551 79),(R Z7348 u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1814 u100 100),Z3086,Z4508⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z7743 u108 108),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,Z2192,(R u127 Z3295 127),(R Z4852 u72 72)⟩,⟨(R u22 Z1096 22),Z2454,Z3703,(R Z6552 u108 108)⟩⟩,⟨⟨⟨(R u22 Z261 22),Z7136,(R u22 Z261 22),(R u22 Z261 22)⟩,Z1510,(R u127 Z2837 127),Z4176⟩,⟨⟨(R u79 Z645 79),(R (R Z7573 u92 92) u108 108),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u104 (R u102 Z1961 102) 104),(R u63 Z3127 63),Z4644⟩,⟨⟨Z940,(R Z7787 u108 108),Z940,Z940⟩,Z2254,Z3452,Z5183⟩,⟨(R u24 Z1189 24),(R u113 Z2531 113),Z3761,(R Z6761 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6930 u118 118),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u90 Z1271 90),(R u113 Z2575 113),Z3866⟩,⟨⟨(R u65 Z437 65),(R (R Z7227 u82 82) u92 92),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u127 (R u79 Z1595 79) 127),(R u113 Z2958 113),Z4327⟩,⟨⟨Z719,(R Z7675 u92 92),Z719,Z719⟩,Z2107,(R u63 Z3247 63),Z4724⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z7848 u108 108) u118 118),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,Z2361,Z3555,Z5729⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7004 u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1390 u92 92),(R u36 Z2664 36),Z3958⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z7262 u82 82),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,(R u113 (R u65 Z1695 65) 113),Z3018,Z4444⟩,⟨⟨(R u79 Z747 79),Z7706,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2149,(R u63 Z3266 63),(R Z4806 u72 72)⟩,⟨(R u22 Z1083 22),(R u102 Z2391 102),Z3639,(R Z6170 u82 82)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z7101,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1481,(R u49 Z2719 49),(R Z4044 u72 72)⟩,⟨⟨(R u76 Z593 76),(R (R Z7429 u92 92) u108 108),(R u76 Z593 76),(R u76 Z593 76)⟩,(R u36 Z1822 36),Z3094,Z4532⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z7757 u118 118),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,(R Z2236 u108 108),(R u127 Z3299 127),(R Z4856 u72 72)⟩,⟨Z1167,(R Z2478 u40 40),Z3718,Z6669⟩⟩,⟨⟨⟨(R u15 Z308 15),Z7162,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u22 Z1520 22),(R u127 Z2850 127),Z4204⟩,⟨⟨(R u79 Z657 79),Z7591,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1977,(R u127 Z3154 127),Z4660⟩,⟨⟨Z950,Z7791,Z950,Z950⟩,Z2316,Z3462,Z5219⟩,⟨(R u24 (R u22 Z1193 22) 24),(R u113 Z2535 113),Z3765,Z6835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6961,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u90 Z1324 90),(R u113 Z2621 113),Z3875⟩,⟨⟨Z459,(R Z7239 u82 82),Z459,Z459⟩,(R u24 Z1617 24),Z2976,Z4344⟩,⟨⟨(R u15 Z726 15),(R (R Z7681 u92 92) u108 108),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2121,(R u127 Z3251 127),(R Z4753 u72 72)⟩,⟨Z1063,Z2377,Z3581,Z5750⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7029 u108 108) u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1403,Z2682,(R Z3992 u72 72)⟩,⟨⟨Z503,(R (R Z7283 u82 82) u108 108),Z503,Z503⟩,(R Z1737 u38 38),(R u63 Z3037 63),Z4460⟩,⟨⟨(R u79 Z753 79),(R Z7723 u108 108),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2154,(R u63 Z3270 63),(R Z4810 u72 72)⟩,⟨(R u24 (R u22 Z1088 22) 24),(R u63 (R u15 Z2411 15) 63),Z3665,(R (R Z6214 u82 82) u108 108)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7115 u92 92),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1497,(R u22 Z2768 22),Z4132⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z7459 u118 118),(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,(R u36 Z1832 36),(R Z3119 u92 92),Z4544⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7761 u108 108) u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2241,Z3324,(R Z4886 u72 72)⟩,⟨(R Z1177 u88 88),(R u49 Z2511 49),Z3724,Z6705⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z7177 u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u90 Z1533 90),(R u24 Z2872 24),Z4228⟩,⟨⟨Z669,Z7604,Z669,Z669⟩,(R Z1999 u40 40),Z3194,Z4676⟩,⟨⟨Z967,Z7807,Z967,Z967⟩,Z2343,Z3489,Z5432⟩,⟨(R u24 (R u22 Z1197 22) 24),(R u113 Z2540 113),Z3793,(R Z6874 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6983,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u90 Z1337 90) u92 92),(R u113 Z2633 113),Z3881⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z7246 u82 82) u118 118),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,(R (R Z1653 u88 88) u92 92),(R u90 Z3001 90),Z4358⟩,⟨⟨(R u15 Z732 15),Z7691,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2139,(R u127 Z3255 127),(R Z4773 u72 72)⟩,⟨(R Z1072 u86 86),Z2381,Z3595,Z5865⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7038 u82 82),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1418 u12 12) u26 26),Z2691,(R Z4008 u72 72)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z7290 u82 82) u118 118),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u36 Z1770 36),(R u127 Z3051 127),Z4488⟩,⟨⟨(R u15 Z761 15),Z7737,(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2186 u108 108),(R u127 Z3291 127),(R Z4835 u72 72)⟩,⟨(R u24 (R u22 Z1092 22) 24),(R u127 (R u79 Z2437 79) 127),Z3684,Z6234⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7127,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1503,(R u63 Z2820 63),Z4160⟩,⟨⟨(R u15 Z620 15),(R (R Z7481 u108 108) u118 118),(R u15 Z620 15),(R u15 Z620 15)⟩,(R (R u36 Z1843 36) u40 40),(R (R Z3123 u92 92) u108 108),Z4628⟩,⟨⟨(R Z888 u26 26),(R Z7766 u118 118),(R Z888 u26 26),(R Z888 u26 26)⟩,(R u36 Z2247 36),Z3412,Z5091⟩,⟨(R u24 (R u22 Z1183 22) 24),(R u113 Z2526 113),Z3756,(R Z6753 u82 82)⟩⟩,⟨⟨⟨(R Z349 u72 72),(R Z7191 u82 82),(R Z349 u72 72),(R Z349 u72 72)⟩,Z1542,(R u49 Z2920 49),Z4248⟩,⟨⟨Z696,(R Z7646 u92 92),Z696,Z696⟩,Z2029,Z3200,Z4692⟩,⟨⟨Z972,(R Z7834 u108 108),Z972,Z972⟩,Z2348,Z3498,Z5458⟩,⟨Z1235,(R u49 Z2544 49),Z3842,(R (R Z6905 u82 82) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15475 ok15475)
