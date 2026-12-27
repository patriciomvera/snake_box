import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s38835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 8117450174931155845132) (lf 57349)) (node (lf 6509830161) (lf 1080983770423492698) (lf 6509830161) (lf 6509830161)) (node (lf 7047028805) (lf 7600869300864496861228) (lf 7047028805) (lf 7047028805)) (node (lf 7449976939) (lf 1062926485121916940) (lf 7449976939) (lf 7449976939))) (node (node (lf 900799099506311300) (lf 3473755) (lf 909808495569223700) (lf 900799099506311300)) (node (lf 59927477723149) (lf 837748700628860944) (lf 59927477723149) (lf 59927477723149)) (node (lf 1080987069697294480) (lf 1008901980485681198) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175194349) (lf 111057050353724) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784716) (lf 981874338628845584) (lf 8707773023381373927466) (lf 1224996691971784716)) (node (lf 64325524299797) (lf 98961147199512) (lf 64325524299797) (lf 64325524299797)) (node (lf 794649) (lf 1135007169977614390) (lf 794649) (lf 794649)) (node (lf 8121032761) (lf 7453115184498247565320) (lf 8121032761) (lf 8121032761))) (node (node (lf 1946378259) (lf 1116987276527599660) (lf 1098993765584617532) (lf 1946378259)) (node (lf 33539064504349) (lf 9150359765465805717532) (lf 33539064504349) (lf 33539064504349)) (node (lf 778327) (lf 1135039055815114828) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 8707745983091911983112) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3277107) (lf 1062926485121990668) (lf 1335435)) (node (lf 1368103) (lf 819734300642705424) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 8043681230626878980140) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722662989) (lf 1004418175557320724) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13624369291) (lf 3211625) (lf 801731997163995174) (lf 13624369291)) (node (lf 16040452263) (lf 8265069165716397735952) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 8264961099116549947444) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846332147) (lf 990899676537126980) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 109964249595928) (lf 7748515314347014651954) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 102259682131992) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 8265105217603160948794) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 6272640657369000624136) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 1008905283517022260) (lf 945863680867319876) (lf 33537051025429)) (node (lf 1515681) (lf 9150395794262824747036) (lf 1515681) (lf 1515681)) (node (lf 13060808272824844976194) (lf 8855446081551400173658) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249018081) (lf 6124985642184786214924) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 765693307493105684) (lf 13221568645)) (node (lf 860217) (lf 8264843985735028801552) (lf 860217) (lf 860217)) (node (lf 51132458639373) (lf 8265105209906579554348) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063399416036) (lf 91266445205542) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720907) (lf 3408249) (lf 7453367402570055188518) (lf 86321394720907)) (node (lf 131953073684624) (lf 85767007469592) (lf 131953073684624) (lf 131953073684624)) (node (lf 958533) (lf 1008905279020564532) (lf 958533) (lf 958533)) (node (lf 136905641320629) (lf 990902975072010314) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1946361877) (lf 138551552344088) (lf 101162049568824) (lf 1946361877)) (node (lf 1107986125593821334) (lf 123151745384472) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725987057755) (lf 9298086864632337252424) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852565098911132447113276) (lf 8707628889501600137224) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121506572181645) (lf 1080966176089964602) (lf 8707809069770579001418) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 963856087936237596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 74773166522376) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 7453232280287582666764) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 882786895388966932) (lf 11208417415)) (node (lf 129205167055019) (lf 783705505100316688) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714383) (lf 8043591159733843034158) (lf 16040714383) (lf 16040714383)) (node (lf 16040943823) (lf 1004410480989077554) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 3441023) (lf 801734199140040746) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 1008900880973791256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999917328870719638) (lf 9298167918430513791028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 1062970465587028060) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691175943) (lf 810742501865848876) (lf 9003002001051137835064) (lf 3691175943)) (node (lf 1531963) (lf 1117012562409111576) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 981897974504865868) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 8117396129536604045320) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 963883583041880142) (lf 1319067) (lf 1319067)) (node (lf 118210990497927) (lf 9298140883638609985564) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 1004384090159480844) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 9002812825677532119052) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 891789699013197836) (lf 155659)) (node (lf 1319057) (lf 1080987066810892384) (lf 1319057) (lf 1319057)) (node (lf 13490512069) (lf 8855247897879028072492) (lf 13490512069) (lf 13490512069)) (node (lf 7181262891) (lf 1004396185324437524) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3375457) (lf 8707809040083765051412) (lf 1138699)) (node (lf 15906218125) (lf 7896107262643771342864) (lf 15906218125) (lf 15906218125)) (node (lf 7718264915) (lf 8855364992568851546158) (lf 7718264915) (lf 7718264915)) (node (lf 1974509) (lf 6979838012) (lf 1974509) (lf 1974509))) (node (node (lf 9731956873) (lf 1116999919636250640) (lf 1098971775352242218) (lf 9731956873)) (node (lf 134702322573461) (lf 1008905279020367896) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120967241) (lf 9150666024534118629430) (lf 8120967241) (lf 8120967241)) (node (lf 140754200477940) (lf 8707493781512778776584) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6107389979) (lf 819750800632234030) (lf 134148204068924) (lf 6107389979)) (node (lf 68723570860061) (lf 783712102170083356) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 8265123242996786741326) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 8707754990291166740488) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 6789149498030877360148) (lf 7158066364012550996100)) (node (lf 6912663591) (lf 927820693310210064) (lf 6912663591) (lf 6912663591)) (node (lf 1053962173398212802) (lf 9298059827641410191404) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68726792233005) (lf 122605479460884) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 15944059559947) (lf 3342701) (lf 8707664934791293583398) (lf 15944059559947)) (node (lf 131403384971407) (lf 8265123208911926280208) (lf 131403384971407) (lf 131403384971407)) (node (lf 680005) (lf 7379535397975390371892) (lf 680005) (lf 680005)) (node (lf 16577880243) (lf 1062957271447494724) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 113262784528408) (lf 9002893911361545863218) (lf 12013707411)) (node (lf 101717107957911) (lf 1135009369000722456) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 9150666026733141884986) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 7231871349203642138632) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 1135006070465912884) (lf 8707854102468317904964) (lf 51129237020685)) (node (lf 581699) (lf 7379535384781250838556) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 9298240000213807661152) (lf 1876163) (lf 1876163)) (node (lf 2105569) (lf 666609714691473420) (lf 2105569) (lf 2105569)))) (node (node (node (lf 882786900221427845) (lf 3342661) (lf 7231925398996240449556) (lf 882786900221427845)) (node (lf 1400875) (lf 6715389541134645952528) (lf 1400875) (lf 1400875)) (node (lf 12249052438445024641036) (lf 8855419034664868462636) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135037413930598572) (lf 1004400584847409194) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95118293049477) (lf 3506553) (lf 8707745999584586399782) (lf 95118293049477)) (node (lf 63225878454323) (lf 1008892084880637976) (lf 63225878454323) (lf 63225878454323)) (node (lf 6241689621) (lf 7896134304032744914996) (lf 6241689621) (lf 6241689621)) (node (lf 136905641205941) (lf 1062972121162809418) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516339626131) (lf 819744752848519196) (lf 7453367412465659838520) (lf 99516339626131)) (node (lf 3825655833) (lf 981897974504865816) (lf 3825655833) (lf 3825655833)) (node (lf 6241869853) (lf 9150548940839411433544) (lf 6241869853) (lf 6241869853)) (node (lf 139105067180253) (lf 7305712368694143107080) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489084556) (lf 963880284506996808) (lf 1098989367538286666) (lf 990879889489084556)) (node (lf 47834058006599) (lf 1116978477548535836) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 1004411577682149384) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 6789167508031340363788) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3490127) (lf 81370840268820) (lf 1122313)) (node (lf 8633913990596238000266) (lf 9297942718657935556624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893181585) (lf 819750794793762862) (lf 13893181585) (lf 13893181585)) (node (lf 16040714415) (lf 882806686598291512) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 89619861536784) (lf 828755796904312874) (lf 11745222795)) (node (lf 3825639475) (lf 810743593928343576) (lf 3825639475) (lf 3825639475)) (node (lf 794711) (lf 837769591349788726) (lf 794711) (lf 794711)) (node (lf 16712130775) (lf 134148204068959) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 900814488306475052) (lf 909834881834975292) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1135030259721961496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 1135020364117164108) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 882780298319200264) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 1135020368882270286) (lf 1269911) (lf 1269911)) (node (lf 8486466157489772093634) (lf 9150666010240467468316) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911015) (lf 828739303625916428) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 8117396131735627300876) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 8707773006888699510796) (lf 1204357)) (node (lf 1400995) (lf 1117024659922944112) (lf 1400995) (lf 1400995)) (node (lf 110514207752328) (lf 819749695282135084) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906726059) (lf 81370236289044) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033517067) (lf 3490145) (lf 9003001981259928535060) (lf 5033517067)) (node (lf 11142112669538808283150) (lf 9298059812248247402512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618214931) (lf 9150593962542034059310) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 134148203995196) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715085) (lf 94568939094040) (lf 828760194950823986) (lf 10805715085)) (node (lf 1098979476296319124) (lf 837769590141796376) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691900407449786056728) (lf 8855337977568157040698) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 140754200461496) (lf 666607515668217864) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14698127515) (lf 1008901984982138926) (lf 8707755023276515573828) (lf 14698127515)) (node (lf 68723570745373) (lf 9150368772665060474908) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821469) (lf 9150593980134220103758) (lf 17248821469) (lf 17248821469)) (node (lf 8658034801) (lf 8707773004689676255240) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 7748380189865518874644) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1080943082922508304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 1008900880974053420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824868412175078228012) (lf 801731999512805414) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42333143965709) (lf 3441009) (lf 8117396146029278461990) (lf 42333143965709)) (node (lf 16174669997) (lf 9298167898639304491024) (lf 16174669997) (lf 16174669997)) (node (lf 7852499027) (lf 900818886621462580) (lf 7852499027) (lf 7852499027)) (node (lf 2007157) (lf 945864779774967878) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 119859854393368) (lf 945853785262669874) (lf 12013756563)) (node (lf 135802102669463) (lf 981894675969933336) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675210) (lf 1008916274136842312) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 747672311913824264) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280084) (lf 1008906383028650038) (lf 9003074065242245660740) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 7600959364060951412764) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 630578720997998600) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 666609717644263436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 9002812830075578630164) (lf 4764803079)) (node (lf 32438747488267) (lf 7895981161854204739600) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 9298167914032467279916) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 909820589593149482) (lf 7584211047) (lf 7584211047))) (node (node (lf 774704907479523466) (lf 3391869) (lf 909818391173873702) (lf 774704907479523466)) (node (lf 11289920815357093109778) (lf 810742494416699416) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 5839151175) (lf 9298086853637220974644) (lf 5839151175) (lf 5839151175)) (node (lf 1135043461982863540) (lf 1004423677276291154) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 98966516703378) (lf 963859940924637212) (lf 8707746009480191049784) (lf 98966516703378)) (node (lf 8120639541) (lf 1135020364117164056) (lf 8120639541) (lf 8120639541)) (node (lf 6510321741) (lf 9150566955237920948296) (lf 6510321741) (lf 6510321741)) (node (lf 139104664527069) (lf 801715507442368520) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270351) (lf 113260637044812) (lf 1062964968028962898) (lf 270351)) (node (lf 98530627489893313900199942) (lf 8265069172313467502620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958565) (lf 990866691188293640) (lf 958565) (lf 958565)) (node (lf 3457297) (lf 7453250294686092181516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1677860873) (lf 3342675) (lf 7748515297854340235284) (lf 1677860873)) (node (lf 3020251149) (lf 7896017190651223769104) (lf 3020251149) (lf 3020251149)) (node (lf 16175079625) (lf 8264979110216524578862) (lf 16175079625) (lf 16175079625)) (node (lf 70926084186217) (lf 1004413779926663224) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 783715955024183312) (lf 93465468174378) (lf 13892968591)) (node (lf 3557187605) (lf 95662612267032) (lf 3557187605) (lf 3557187605)) (node (lf 6510272585) (lf 8855337975369133785142) (lf 6510272585) (lf 6510272585)) (node (lf 16577781975) (lf 5460866824533992112136) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 927848737165393964) (lf 1062957271447273532) (lf 1677910037)) (node (lf 138001260109979) (lf 6641602571436743295004) (lf 138001260109979) (lf 138001260109979)) (node (lf 123160135155868) (lf 1117010363385823308) (lf 123160135155868) (lf 123160135155868)) (node (lf 115457138689183988937637950) (lf 990866690986704904) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826967) (lf 1008923977362178134) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 783720898263105580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 1004411577950584844) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359007) (lf 909804095509331980) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 9002956940865608237068) (lf 1204359)) (node (lf 827437) (lf 702640708586242064) (lf 827437) (lf 827437)) (node (lf 99739700883462732043010058) (lf 8264979109117012951084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250155) (lf 1004411578487455764) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 3195235) (lf 6567806593440074252326) (lf 13624254603)) (node (lf 11745452199) (lf 1080943082922934288) (lf 11745452199) (lf 11745452199)) (node (lf 133605092909203) (lf 7379517383576880857140) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332435) (lf 909834883244310596) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187977) (lf 98966985670680) (lf 1062947375842558002) (lf 1187977)) (node (lf 1499191) (lf 1080963973643681816) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1008908577555447866) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 8117233999950018412552) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 819754099167117364) (lf 909834883848290372) (lf 14698111115)) (node (lf 11658900734476825231388) (lf 7600869292068403839004) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 942181) (lf 9150593984532266614870) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 990866691792273416) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 172037) (lf 3244349) (lf 6567806583544469602324) (lf 172037)) (node (lf 860199) (lf 6641530507245635469328) (lf 860199) (lf 860199)) (node (lf 59929625469003) (lf 8043708252224643252268) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104127639725) (lf 1004410480183771174) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81000834017446539126980612) (lf 3539313) (lf 990883183661121574) (lf 81000834017446539126980612)) (node (lf 1417361) (lf 783712100156669976) (lf 1417361) (lf 1417361)) (node (lf 7852417045) (lf 9298059832039456702516) (lf 7852417045) (lf 7852417045)) (node (lf 8121131061) (lf 1062972120894373958) (lf 8121131061) (lf 8121131061))) (node (node (lf 1220629) (lf 131954482479128) (lf 1098976173398753330) (lf 1220629)) (node (lf 828762948696850582) (lf 1135017065582231576) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956382669815962) (lf 7896134315027861192776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 765686707470549000) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 1135007172595253302) (lf 990900776652734534) (lf 121506572230797)) (node (lf 5167980613) (lf 8855337961075482624028) (lf 5167980613) (lf 5167980613)) (node (lf 1925283) (lf 1004393985495842824) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 6567788564747913576460) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 8117396136133673811988) (lf 11208302727)) (node (lf 10994736881380184383498) (lf 9150359758868735950864) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16040714443) (lf 6715425586424339398702) (lf 16040714443) (lf 16040714443)) (node (lf 16175194347) (lf 1098971775352168490) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973575) (lf 3539325) (lf 1062940778773151782) (lf 1140973575)) (node (lf 133603213615283) (lf 94563100622872) (lf 133603213615283) (lf 133603213615283)) (node (lf 118211661586583) (lf 8265123228703135580212) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1062972121699680338) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1116982328255512604) (lf 909828286778523704) (lf 1237015)) (node (lf 136901614297269) (lf 1117010363385823256) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555702301) (lf 9150666034429723279432) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606910172) (lf 7231952413996934955016) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 188431) (lf 131952334995532) (lf 1098999263142936668) (lf 188431)) (node (lf 118211393167559) (lf 8043744272225569259548) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 1062972116733624328) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 9002776796880513089548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760533807327459983364) (lf 3473751) (lf 9002893894868871446548) (lf 79791760533807327459983364)) (node (lf 59926403964941) (lf 9150395787665754980368) (lf 59926403964941) (lf 59926403964941)) (node (lf 131956429406408) (lf 9150485876150976970798) (lf 131956429406408) (lf 131956429406408)) (node (lf 1657395039200723052) (lf 1062972119954849848) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 18143082815497) (lf 89619861962768) (lf 882798992432857130) (lf 18143082815497)) (node (lf 3825639445) (lf 1080959575597105176) (lf 3825639445) (lf 3825639445)) (node (lf 5839069209) (lf 963870381587398710) (lf 5839069209) (lf 5839069209)) (node (lf 2039929) (lf 6789032397843495747592) (lf 2039929) (lf 2039929))) (node (node (lf 3825410069) (lf 981891932693938220) (lf 111057654333500) (lf 3825410069)) (node (lf 137451504287898) (lf 7895981168451274506268) (lf 137451504287898) (lf 137451504287898)) (node (lf 138553499295900) (lf 1080987063388209228) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105567) (lf 7305793433487435923464) (lf 2105567) (lf 2105567))) (node (node (lf 2214830097) (lf 1117010368419266646) (lf 2214830097) (lf 2214830097)) (node (lf 40136939708425) (lf 6715425585324827770924) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 990868890211549196) (lf 7584161865) (lf 7584161865)) (node (lf 3522847) (lf 1098955282677465100) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 882782499758440460) (lf 90117)) (node (lf 10805813393) (lf 1117012565295038554) (lf 10805813393) (lf 10805813393)) (node (lf 4899512329) (lf 7896017206044386557996) (lf 4899512329) (lf 4899512329)) (node (lf 8255283307) (lf 1098955282677751820) (lf 8255283307) (lf 8255283307))) (node (node (lf 109960357789828) (lf 3490139) (lf 8707773011286746021908) (lf 109960357789828)) (node (lf 11611234445) (lf 8264979093723850162192) (lf 11611234445) (lf 11611234445)) (node (lf 131956429357200) (lf 1080959575597350958) (lf 131956429357200) (lf 131956429357200)) (node (lf 1974511) (lf 115455096930364) (lf 1974511) (lf 1974511))) (node (node (lf 1224996691971784712) (lf 1008895936393117712) (lf 9002920928561263624234) (lf 1224996691971784712)) (node (lf 7852171285) (lf 927840484519739416) (lf 7852171285) (lf 7852171285)) (node (lf 991305) (lf 8855446061760190873654) (lf 991305) (lf 991305)) (node (lf 113643749955258445950943288) (lf 7748263089678137262088) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959660571) (lf 1116987273641484332) (lf 120953259130940) (lf 3959660571)) (node (lf 68723570860085) (lf 9297933718055750565916) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 1135043453861691468) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 9002893888271801679880) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597579) (lf 3326259) (lf 1098955282677825548) (lf 1597579)) (node (lf 3691372583) (lf 837748699420622864) (lf 3691372583) (lf 3691372583)) (node (lf 120410416439435) (lf 8265042159511796252716) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 990873288258060308) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 3178861) (lf 7231925408891845099558) (lf 13624500363)) (node (lf 16040452239) (lf 8265105194513416765456) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970752647314) (lf 8855256909476329340980) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662547) (lf 1004423676336767044) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 10939367448) (lf 8117450195821876772914) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 963872580610506776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 8855446063959214129210) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 6567788562548890320904) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537051025421) (lf 1080962877555081268) (lf 8707809066472044118084) (lf 33537051025421)) (node (lf 2105529) (lf 9297969746852769595420) (lf 2105529) (lf 2105529)) (node (lf 1892581) (lf 9150593986731289870426) (lf 1892581) (lf 1892581)) (node (lf 2105593) (lf 6272559594774731063308) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 8707628896098669903892) (lf 10000375941)) (node (lf 860169) (lf 9150287701274697891856) (lf 860169) (lf 860169)) (node (lf 59928551661581) (lf 8855401020266358947884) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167084) (lf 1062972118746890278) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95118293049483) (lf 3424633) (lf 7748515307749944885286) (lf 95118293049483)) (node (lf 1466419) (lf 927827290380009496) (lf 1466419) (lf 1466419)) (node (lf 565269) (lf 1080962874132234292) (lf 565269) (lf 565269)) (node (lf 139104664576181) (lf 1004423676739420234) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3556974613) (lf 774708756574732316) (lf 1062950674377441336) (lf 3556974613)) (node (lf 1515577) (lf 131948912148504) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 8043744296414825070664) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 6789203534629336137736) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 720662262378037388) (lf 1116994973108994106) (lf 990902975675990090) (lf 720662262378037388)) (node (lf 1026930679425286276) (lf 981870486714155036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852597349) (lf 882780300131205128) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 8117315066942334484492) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 891794094777925652) (lf 13355901063)) (node (lf 6862972516324592599178) (lf 8264925050528321617936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092016033906830) (lf 8264952088618760306734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 909824987639660594) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 3473791) (lf 9002812842170206535722) (lf 9731956871)) (node (lf 8929061900174174208146) (lf 1080958476085461016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553951382) (lf 9150666023434607001652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 1098999263142862940) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 819749701120606252) (lf 1062950674377801784) (lf 5838921751)) (node (lf 33539064487979) (lf 1135026961187029016) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718491165) (lf 1008919572671742028) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 828737105206640648) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 1080977171206242382) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 8855446047466539712540) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798663) (lf 747674510333100044) (lf 7986798663) (lf 7986798663)) (node (lf 3490073) (lf 828739301277106188) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 9518817189505810874372) (lf 3244331) (lf 7748542315054057996300) (lf 9518817189505810874372)) (node (lf 15100813457) (lf 1117015863829921888) (lf 15100813457) (lf 15100813457)) (node (lf 110514274869385) (lf 9150395803058917769260) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 1004400583371014164) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3408225) (lf 9002956945263654748180) (lf 2885787659)) (node (lf 129753983303820) (lf 8043681215233716191248) (lf 129753983303820) (lf 129753983303820)) (node (lf 6107586579) (lf 9150512897748741242926) (lf 6107586579) (lf 6107586579)) (node (lf 2105585) (lf 6980100156) (lf 2105585) (lf 2105585))) (node (node (lf 1187983) (lf 1134996725959720976) (lf 9003074050948594499626) (lf 1187983)) (node (lf 134702591025301) (lf 1080962874132037656) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510157849) (lf 9298276005921082507318) (lf 6510157849) (lf 6510157849)) (node (lf 1153058410315284664) (lf 6124985639985762959368) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361555) (lf 837765199141748782) (lf 1099008059235991612) (lf 10537361555)) (node (lf 33538661785629) (lf 7600842270470639566876) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 8855419053356566134862) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 9002902895471056437256) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1089541) (lf 3506487) (lf 747678906030800916) (lf 1089541)) (node (lf 819750800901554310) (lf 963849490866044944) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981897982089117834) (lf 927836086473424940) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016824881924623630630956) (lf 1062930883168428052) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 42332338626571) (lf 3285391) (lf 9002812839971183280166) (lf 42332338626571)) (node (lf 1071952929991475342) (lf 9298140877041540218896) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 958547) (lf 837768491838160948) (lf 958547) (lf 958547)) (node (lf 16846315731) (lf 1098986069003329604) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 117658683621400) (lf 7748542335944778924082) (lf 14161191059)) (node (lf 135802102669491) (lf 109956263641112) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 927851479636213832) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 7453232278088559411208) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 837769597188259894) (lf 9003002007648207601732) (lf 51131384569877)) (node (lf 614467) (lf 837755297698627612) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 9298276029010826690656) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 7231790286609372577804) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3162439) (lf 7305712375291212873748) (lf 1105927)) (node (lf 32438747504683) (lf 7379472327789397770256) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249124496039062568972) (lf 9298140892434703007788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1135039063399366828) (lf 122606955495466) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 9002893904764476096550) (lf 6346382602072256233604)) (node (lf 32439284424723) (lf 1080949679992307736) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852498965) (lf 8265069185507607035956) (lf 7852498965) (lf 7852498965)) (node (lf 139104664461493) (lf 1098989367538212938) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626117) (lf 837759151358033948) (lf 7748515317645549535288) (lf 99516339626117)) (node (lf 8120639543) (lf 1008919572671741976) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605901) (lf 9298122893429356281928) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719085) (lf 7453286321284087955464) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990878240020267148) (lf 1008916278633300040) (lf 9003074068540780544074) (lf 990878240020267148)) (node (lf 56630687948871) (lf 1134992876326453276) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 909801897895477256) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 765688906493804556) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3539279) (lf 1062930883168141332) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 7379508356586416799760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16175079631) (lf 8264961095818015064110) (lf 16175079631) (lf 16175079631)) (node (lf 8855513644349823500462) (lf 882806688410271800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 107212047581200) (lf 8707691958588081111082) (lf 13892706443)) (node (lf 4094074931) (lf 819750793317302296) (lf 4094074931) (lf 4094074931)) (node (lf 712777) (lf 7896044233139708969014) (lf 712777) (lf 712777)) (node (lf 16712130743) (lf 134155384815720) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 900827139401121836) (lf 945863679390810172) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 1117024657037197336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 981902372551442508) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 891787497708158984) (lf 1007711) (lf 1007711))) (node (node (lf 1269903) (lf 981902377450422358) (lf 1269903) (lf 1269903)) (node (lf 7896134315035445444742) (lf 9298275991627431346204) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 882782499154460684) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 828739304229896204) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 9002920912068589207564) (lf 1335429)) (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 8264961094718503436332) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 882786897200971796) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3514795) (lf 1062930883168501780) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 927820693310636048) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63227757748243) (lf 9298167915131978907694) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679219) (lf 134155384815676) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715085) (lf 94562496643096) (lf 9002839868166017318962) (lf 10805715085)) (node (lf 1098979476296319124) (lf 100060658843672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 9150485882748046737466) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 7231790284410349322248) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 1080959579020197934) (lf 9002902928456405270596) (lf 12550627475)) (node (lf 11658617006051033448476) (lf 6715425576528734748700) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101304993) (lf 9150666037728258162766) (lf 15101304993) (lf 15101304993)) (node (lf 8658034785) (lf 945830695518486536) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409392645) (lf 3440955) (lf 747678908983590932) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1116971880478343184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 1080958476085723180) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016824881924623227781164) (lf 1004403883113906214) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 42334217707533) (lf 3457393) (lf 828753597881057318) (lf 42334217707533)) (node (lf 1433745) (lf 9150666003643397701648) (lf 1433745) (lf 1433745)) (node (lf 6241804309) (lf 8265042163909842763828) (lf 6241804309) (lf 6241804309)) (node (lf 68727329415221) (lf 1004418178912763974) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161240211) (lf 123156241842200) (lf 990889781536456754) (lf 14161240211)) (node (lf 100617327796375) (lf 1008916274136809496) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 1080973869248512072) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084797) (lf 8707610875103090622472) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736280076) (lf 1080963977066709046) (lf 909835983359918150) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 7896107269240841109532) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 666607518017028104) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 8707529812508821061644) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 828743699323617300) (lf 4765048839)) (node (lf 58827831894059) (lf 8043555114444149587984) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339945998) (lf 9150666019036560490540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211023) (lf 1004423674591936554) (lf 7584211023) (lf 7584211023))) (node (node (lf 774704907278172292) (lf 3416479) (lf 945847188192903206) (lf 774704907278172292)) (node (lf 102816619602099) (lf 819749693805658136) (lf 102816619602099) (lf 102816619602099)) (node (lf 5839052823) (lf 8265105214304626065460) (lf 5839052823) (lf 5839052823)) (node (lf 1117027414004498612) (lf 115455701016658) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 98966046916740) (lf 963877533110681628) (lf 9002893914660080746552) (lf 98966046916740)) (node (lf 66524279119897) (lf 981902372551442456) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389402717) (lf 8855446071655795523656) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 8707664918298619166728) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778273) (lf 117660831105100) (lf 1098993765584797778) (lf 778273)) (node (lf 98531217785703672605851654) (lf 8855364982673246896156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827461) (lf 1004423672310235144) (lf 827461) (lf 827461)) (node (lf 3490065) (lf 8117333081340843999244) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 8117450179329202356244) (lf 40133852274697)) (node (lf 7315234859) (lf 8043591143241168617488) (lf 7315234859) (lf 7315234859)) (node (lf 15101141137) (lf 900815588086579246) (lf 15101141137) (lf 15101141137)) (node (lf 13577380161132323242088) (lf 945857083193573432) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 810737552788455440) (lf 1062942977796046890) (lf 7600842263877932630150)) (node (lf 7852171315) (lf 927837185984806936) (lf 7852171315) (lf 7852171315)) (node (lf 8120967255) (lf 9150485880549023481910) (lf 8120967255) (lf 8120967255)) (node (lf 16577781943) (lf 6124949611188743929864) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214797333) (lf 963864889196724268) (lf 1098986069003108412) (lf 2214797333)) (node (lf 138001260044443) (lf 7379472334386467536924) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232520860) (lf 1008926169741606988) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 74773770502152) (lf 2105595) (lf 2105595))) (node (node (lf 1826959) (lf 1080981569252753494) (lf 1826959) (lf 1826959)) (node (lf 1646665) (lf 7600842279266732589100) (lf 1646665) (lf 1646665)) (node (lf 7584161895) (lf 909804096918732812) (lf 7584161895) (lf 7584161895)) (node (lf 3440927) (lf 990868890009960460) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 990868890815528972) (lf 1335431)) (node (lf 434181) (lf 774698303697911824) (lf 434181) (lf 434181)) (node (lf 99740291179273090748661770) (lf 900814488574951468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 909808494965243924) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3309923) (lf 765703200144965670) (lf 11476787339)) (node (lf 11745452175) (lf 1116971880478769168) (lf 11745452175) (lf 11745452175)) (node (lf 133605361344659) (lf 819754093328646196) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255332403) (lf 1004413780731969604) (lf 8255332403) (lf 8255332403))) (node (node (lf 1319057) (lf 100066497314840) (lf 1098976173398392882) (lf 1319057)) (node (lf 31339772796967) (lf 1116992771199516696) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1116994970222952506) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 666607518621007880) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 837768497676632116) (lf 8707773037675025088580) (lf 14698373275)) (node (lf 516155) (lf 7896017197248293535772) (lf 516155) (lf 516155)) (node (lf 876647) (lf 9298167937122211463254) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 1062924286098735112) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 565253) (lf 3277117) (lf 6789167512429386874900) (lf 565253)) (node (lf 7046897703) (lf 7379400270195359711248) (lf 7046897703) (lf 7046897703)) (node (lf 51132458688525) (lf 8265069181109560524844) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104396091621) (lf 1004411579695415334) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000834017453136398098442) (lf 3277173) (lf 91266444918822) (lf 81000834017453136398098442)) (node (lf 1974445) (lf 810733698323546136) (lf 1974445) (lf 1974445)) (node (lf 761925) (lf 927840484519936052) (lf 761925) (lf 761925)) (node (lf 8389566517) (lf 1098987168514957382) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004465171) (lf 136350381572120) (lf 9003074055346641010738) (lf 29139004465171)) (node (lf 1107986675685277862) (lf 113254932774936) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810525) (lf 8043708267617806041160) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 7231889363602151653384) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521223348365) (lf 102265520750650) (lf 1062958370959196230) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 9150485866255372320796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 801715506838388744) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 6789149493632830849036) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 828743702276407316) (lf 13355786375)) (node (lf 129205167038635) (lf 9297933711458680799248) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197967) (lf 7379508373079091216430) (lf 13893197967) (lf 13893197967)) (node (lf 16175194343) (lf 1099000916034355242) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3359103) (lf 1098969576328986662) (lf 3154255887)) (node (lf 102816619585683) (lf 927836086473162776) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164759) (lf 9150566944242804670516) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147479) (lf 1098993765584724050) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 1116999920441557020) (lf 8707773031077955321912) (lf 3691192343)) (node (lf 16711622839) (lf 1135024762163740696) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 9298239987019668127816) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703836) (lf 7305739390291907379208) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 516111) (lf 136350381572172) (lf 9003074078436385194076) (lf 516111)) (node (lf 127007486189767) (lf 8265105201110486532124) (lf 127007486189767) (lf 127007486189767)) (node (lf 134156258156740) (lf 1098953083654496264) (lf 134156258156740) (lf 134156258156740)) (node (lf 3375385) (lf 801717703512834060) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110510650499207) (lf 3227993) (lf 891794097059708948) (lf 110510650499207)) (node (lf 4094009357) (lf 9297969740255699828752) (lf 4094009357) (lf 4094009357)) (node (lf 123159128375440) (lf 9298059828740921819182) (lf 123159128375440) (lf 123159128375440)) (node (lf 1657395039200723048) (lf 1099000916973879352) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10035172900632860393480) (lf 927831143100301328) (lf 8707746001783609655338) (lf 10035172900632860393480)) (node (lf 7852204085) (lf 1116988373152940056) (lf 7852204085) (lf 7852204085)) (node (lf 8120885273) (lf 1008906378532192310) (lf 8120885273) (lf 8120885273)) (node (lf 8121131113) (lf 630578718649188360) (lf 8121131113) (lf 8121131113))) (node (node (lf 3825410057) (lf 1008900885470511148) (lf 1062960569982206012) (lf 3825410057)) (node (lf 137451504222362) (lf 8043555121041219354652) (lf 137451504222362) (lf 137451504222362)) (node (lf 1826911) (lf 1117015860944044108) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 7453367386077380771848) (lf 2056439) (lf 2056439))) (node (node (lf 6509830173) (lf 1135024764781297750) (lf 6509830173) (lf 6509830173)) (node (lf 7047028807) (lf 6862999537914772619308) (lf 7047028807) (lf 7047028807)) (node (lf 8121032777) (lf 1004423672578670604) (lf 8121032777) (lf 8121032777)) (node (lf 3178789) (lf 7305793435686459179020) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 8707745985290935238668) (lf 155653)) (node (lf 1319069) (lf 1117012567442522202) (lf 1319069) (lf 1319069)) (node (lf 57729259970569) (lf 8043591158634331406380) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 1004393986301149204) (lf 7315742795) (lf 7315742795))) (node (node (lf 109960827576454) (lf 3178845) (lf 8117513229723985657876) (lf 109960827576454)) (node (lf 15906218155) (lf 900799095412162576) (lf 15906218155) (lf 15906218155)) (node (lf 1728595) (lf 1116988373153185838) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 122609640030268) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971768328) (lf 1080953530431176720) (lf 8707854088174666743850) (lf 1224996691971768328)) (node (lf 101716973740181) (lf 963869282075574296) (lf 101716973740181) (lf 101716973740181)) (node (lf 598041) (lf 9150593966940080570422) (lf 598041) (lf 598041)) (node (lf 136905775554745) (lf 8117197971152999383048) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107144219) (lf 1135001675037114412) (lf 1062970465587003452) (lf 6107144219)) (node (lf 33539064438813) (lf 6641611578635998052380) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843423) (lf 8043744299713359953998) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 7748524298456525225992) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3359031) (lf 9003074034455920082956) (lf 1335443)) (node (lf 3154436103) (lf 900799095143333904) (lf 3154436103) (lf 3154436103)) (node (lf 129206509461643) (lf 8855337969871575646252) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930605) (lf 1004423673115541524) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 7453286337776762372134) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 9150548910053085855760) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 9150404814656219037748) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 107759119622212) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 5100822552) (lf 882803390479368242) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 1008908577555300376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 9150593969139103825978) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 6789149491433807593480) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537319477261) (lf 1116991671687995444) (lf 9002956971651933814852) (lf 33537319477261)) (node (lf 17181376672) (lf 7379517370382741323804) (lf 17181376672) (lf 17181376672)) (node (lf 1925349) (lf 9298167939321234718810) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 6567707499954620760076) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 6789203541226405904404) (lf 13221601413)) (node (lf 7046897673) (lf 6420241635954756255760) (lf 7046897673) (lf 7046897673)) (node (lf 59929625468941) (lf 9150548925446248644652) (lf 59929625468941) (lf 59929625468941)) (node (lf 1080994218402152620) (lf 1098969576328912934) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86321394720901) (lf 3449251) (lf 8117450189224807006246) (lf 86321394720901)) (node (lf 32439284441139) (lf 963856087935844376) (lf 32439284441139) (lf 32439284441139)) (node (lf 958485) (lf 1116991671688069172) (lf 958485) (lf 958485)) (node (lf 139104933028069) (lf 111057654505546) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3557007381) (lf 783715955829489692) (lf 1098979471933276216) (lf 3557007381)) (node (lf 3825655861) (lf 136347495530520) (lf 3825655861) (lf 3825655861)) (node (lf 6241869901) (lf 8265105225299742343240) (lf 6241869901) (lf 6241869901)) (node (lf 139105067245805) (lf 801715504489578504) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117288054694580748428) (lf 1135009371618508858) (lf 8707854105766852788298) (lf 8117288054694580748428)) (node (lf 125357547602052) (lf 1008892084881031196) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258181) (lf 1004410478170505224) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 747674510937079820) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 909808493555843092) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 8855220860888101011472) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101190345) (lf 8855247898978539700270) (lf 15101190345) (lf 15101190345)) (node (lf 16040911055) (lf 1062972119552196658) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 3539327) (lf 828755793951522858) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 1116987273641295896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553853078) (lf 9298239976024551850036) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130803) (lf 1099000919389798492) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 837764099630121004) (lf 1098979471933636664) (lf 12282159251)) (node (lf 33539064422427) (lf 1080987063388209176) (lf 33539064422427) (lf 33539064422427)) (node (lf 105181121531399715726917660) (lf 1080977167783411788) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1056863) (lf 8707691939896383438856) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 1080977173353726030) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 9150593952646429409308) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 1004393985764278284) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 7231952416195958210572) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 8117477196528920117260) (lf 1106053)) (node (lf 1843361) (lf 1117015865977405536) (lf 1843361) (lf 1843361)) (node (lf 13490512009) (lf 9297969755648862617644) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 828743701672427540) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033271307) (lf 3440993) (lf 990873288862040084) (lf 5033271307)) (node (lf 1433647) (lf 8265042144118633463824) (lf 1433647) (lf 1433647)) (node (lf 7718199315) (lf 8855401021365870575662) (lf 7718199315) (lf 7718199315)) (node (lf 1990771) (lf 129749620613180) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 89620666875928) (lf 828760191998033970) (lf 9731940489)) (node (lf 101167217918100) (lf 1116991671687872536) (lf 101167217918100) (lf 101167217918100)) (node (lf 8120967193) (lf 900822185156345914) (lf 8120967193) (lf 8120967193)) (node (lf 136905708437688) (lf 6567707497755597504520) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10537361547) (lf 95668450983982) (lf 7453376426261984362564) (lf 10537361547)) (node (lf 68723570810925) (lf 8264925057125391384604) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 9298140911126400680014) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 7748542312855034740744) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 872488965) (lf 3522871) (lf 7231871355800711905300) (lf 872488965)) (node (lf 1035927981531652258) (lf 981863889643962384) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1053955576127045770) (lf 963864884029259820) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110016382146554406048989228) (lf 1062972117538930708) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42332338626565) (lf 3375473) (lf 828753594928267302) (lf 42332338626565)) (node (lf 1433773) (lf 8855446040869469945872) (lf 1433773) (lf 1433773)) (node (lf 679957) (lf 8264979113515059462196) (lf 679957) (lf 679957)) (node (lf 16846315699) (lf 1099000917779185732) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 117660831105048) (lf 909824988243640370) (lf 12013723795)) (node (lf 101717107859607) (lf 927851479636181016) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 963880277192048712) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 7748380183268449107976) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569869) (lf 100066497495094) (lf 1062957271447568452) (lf 51131384569869)) (node (lf 680003) (lf 8264979100320919928860) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 9298276037806919712880) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 801722104512135188) (lf 1543577607)) (node (lf 32438613270539) (lf 774698305845559312) (lf 32438613270539) (lf 32438613270539)) (node (lf 12249124504285601153036) (lf 8855446056262632734764) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 882798991828877354) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 3219847) (lf 891803992664358950) (lf 702640716170477700)) (node (lf 63225878470707) (lf 1116978477548142616) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852302357) (lf 8855364995867386429492) (lf 7852302357) (lf 7852302357)) (node (lf 1135043461982863588) (lf 1099000918181838922) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 810733704834072708) (lf 900809546141335580) (lf 8117450199120411656248) (lf 810733704834072708)) (node (lf 66524279136281) (lf 1080977167783411736) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398229021) (lf 8265123239698251857992) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719069) (lf 7748434226463977652232) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489035404) (lf 1117002671837872200) (lf 990907373722501202) (lf 990879889489035404)) (node (lf 47834057990151) (lf 7896134290838605381660) (lf 47834057990151) (lf 47834057990151)) (node (lf 893029) (lf 945830694914506760) (lf 893029) (lf 893029)) (node (lf 3408145) (lf 7231889365801174908940) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1140924423) (lf 3162451) (lf 1098959680723976212) (lf 1140924423)) (node (lf 1417261) (lf 810727102864588816) (lf 1417261) (lf 1417261)) (node (lf 15101190289) (lf 9150404811357684154414) (lf 15101190289) (lf 15101190289)) (node (lf 1974385) (lf 1004410481391730744) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 734172510832263184) (lf 882798990016872490) (lf 11745222791)) (node (lf 33538661834773) (lf 837765192095219736) (lf 33538661834773) (lf 33538661834773)) (node (lf 991319) (lf 8264979114614571089974) (lf 991319) (lf 991319)) (node (lf 16577880279) (lf 1099008059235991647) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 94568939356204) (lf 990899676335603772) (lf 14429905047)) (node (lf 102816351084699) (lf 1135039055815114776) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 1008923970718318668) (lf 139103322218653) (lf 139103322218653)) (node (lf 974959) (lf 909801896486076424) (lf 974959) (lf 974959))) (node (node (lf 1826971) (lf 981902379597906006) (lf 1826971) (lf 1826971)) (node (lf 8486430125394151096454) (lf 6641611587432091074604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 1004410478438940684) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 8707691942095406694412) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 945832894541742092) (lf 1597573)) (node (lf 434221) (lf 1135039058432458864) (lf 434221) (lf 434221)) (node (lf 50033081294923) (lf 9150404810258172526636) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 1004410478975811604) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 3539297) (lf 1098959680724336660) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 963849490866470928) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222074355730) (lf 9150666020136072118318) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896979) (lf 891820484734795844) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187981) (lf 107213926793240) (lf 882803388063383602) (lf 1187981)) (node (lf 134152566751380) (lf 927841584031383576) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133398278219) (lf 9298059835337991585850) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 7453151213295266594824) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 1116988376039227438) (lf 7748542345840383574084) (lf 14698111123)) (node (lf 11658900734477227950124) (lf 7379508363183486566428) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1153045214564941984) (lf 8265123247394833252438) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 8707809033486695284744) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 106501) (lf 3506491) (lf 8707610881700160389140) (lf 106501)) (node (lf 466983) (lf 1134986279256260624) (lf 466983) (lf 466983)) (node (lf 59928551710789) (lf 1116987273641558060) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091627) (lf 122606687060006) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42334217805837) (lf 3482023) (lf 8707691956389057855526) (lf 42334217805837)) (node (lf 1974447) (lf 9298275985030361579536) (lf 1974447) (lf 1974447)) (node (lf 7852417093) (lf 8855337974269622157364) (lf 7852417093) (lf 7852417093)) (node (lf 8389599349) (lf 990900776048754758) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161436819) (lf 123158389325848) (lf 9003001997752602951730) (lf 14161436819)) (node (lf 135801968418983) (lf 1080973869248479256) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 1117002666804346952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 9002758780282980319240) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86322065875085) (lf 1116992774085738550) (lf 8707773038774536716358) (lf 86322065875085)) (node (lf 1728707) (lf 8043681221830785957916) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1004384089891045384) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 9002677717688710758412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 7231952420594004721684) (lf 9597689991)) (node (lf 10994736881380318609451) (lf 8264916043329066860560) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12322920488879339913230) (lf 9298239971626505338924) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584210991) (lf 93465468461098) (lf 7584210991) (lf 7584210991))) (node (node (lf 774704907479523460) (lf 3473789) (lf 9002956955159259398182) (lf 774704907479523460)) (node (lf 100617462112403) (lf 837764092583575576) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038389123694614) (lf 8855401024664405458996) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980596) (lf 122609640210514) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810733704834072708) (lf 1008895937198424092) (lf 891813888269008952) (lf 810733704834072708)) (node (lf 8120639513) (lf 1008923970718318616) (lf 8120639513) (lf 8120639513)) (node (lf 6510321693) (lf 9150593976835685220424) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609606975724) (lf 9002812823478508863496) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 221199) (lf 119857706909772) (lf 9003074072938827055186) (lf 221199)) (node (lf 98531217821732469624815622) (lf 9150512887853136592924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 74773770788872) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 765688909446594572) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4899086345) (lf 3408215) (lf 882786897804951572) (lf 4899086345)) (node (lf 33538124898317) (lf 8264952072126085890064) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174882961) (lf 7600959373956556062766) (lf 16174882961) (lf 16174882961)) (node (lf 13577380161132323242088) (lf 1004418177973239864) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 819744752043212816) (lf 7305793452179133595690) (lf 1187857)) (node (lf 64324987412501) (lf 981880382318559256) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510272537) (lf 9298059833138968330294) (lf 6510272537) (lf 6510272537)) (node (lf 16577650871) (lf 6272523563778688778248) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 963877534184423468) (lf 108858631045180) (lf 31337759285257)) (node (lf 102816283967642) (lf 774704902915325980) (lf 102816283967642) (lf 102816283967642)) (node (lf 1135030266232520860) (lf 1117012562409111628) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 1062924286098374664) (lf 2105591) (lf 2105591))) (node (node (lf 999887088542466190) (lf 1080981571400237142) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 4899528773) (lf 8264925065921484406828) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 945832893937762316) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473695) (lf 76972793757708) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 8707854071681992327180) (lf 1597575)) (node (lf 827445) (lf 783705503086870544) (lf 827445) (lf 827445)) (node (lf 99740291233316286277107722) (lf 7600959372857044434988) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9224444023324234301610) (lf 1004413777510744084) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3342691) (lf 7231889380094826070054) (lf 13624270987)) (node (lf 16040452267) (lf 1134986279256686608) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 7600878312461798129716) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7718199347) (lf 945863680263340100) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 107214597963800) (lf 7305793456577180106802) (lf 1204243)) (node (lf 65424633258023) (lf 1135007169977434136) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 1135009369000869946) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 8707529810309797806088) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 98961147322420) (lf 9002920942854914785348) (lf 8043618171440365453450)) (node (lf 516151) (lf 8264952078723155656732) (lf 516151) (lf 516151)) (node (lf 942183) (lf 9150666042126304673878) (lf 942183) (lf 942183)) (node (lf 2105597) (lf 1098953083654569992) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 765693304540315668) (lf 9463472261)) (node (lf 7046750217) (lf 702640711807500304) (lf 7046750217) (lf 7046750217)) (node (lf 59928551710733) (lf 8855364991469339918380) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091565) (lf 1004418176765280294) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 81000834017453136196747268) (lf 3252619) (lf 1062940778772791334) (lf 81000834017453136196747268)) (node (lf 16174653585) (lf 837755296490422296) (lf 16174653585) (lf 16174653585)) (node (lf 958557) (lf 963869282075770932) (lf 958557) (lf 958557)) (node (lf 112434676557187077582389300) (lf 1099000917913403462) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15944596496389) (lf 136352529055768) (lf 882806686598266936) (lf 15944596496389)) (node (lf 1107986675685277846) (lf 117653516156952) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510321755) (lf 8265069196502723313736) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658288700) (lf 7305676339897124077576) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682645) (lf 963872585778118714) (lf 1098987168515031110) (lf 121506840682645)) (node (lf 125357748953282) (lf 9298059818845317169180) (lf 125357748953282) (lf 125357748953282)) (node (lf 1990819) (lf 1004403881100640264) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 747674507984289804) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 8707691946493453205524) (lf 11208351879)) (node (lf 129204227498123) (lf 6641611572038928285712) (lf 129204227498123) (lf 129204227498123)) (node (lf 16040714439) (lf 810743595539005486) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 122607492366386) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3383707) (lf 9003074048749571244070) (lf 5301739535)) (node (lf 6863008549520194945170) (lf 963864884028997656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 8855446060660679245876) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 1099000918718709842) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 1134996726765027356) (lf 990893080071340088) (lf 5838675991)) (node (lf 16711622837) (lf 1008926169741606936) (lf 16711622837) (lf 16711622837)) (node (lf 8389369933) (lf 9298276015816687157320) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609204256988) (lf 7453313342881852227592) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 778255) (lf 136352529055820) (lf 1099008059235991656) (lf 778255)) (node (lf 113812943986823) (lf 9150548916650155622428) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 1099000913752653832) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 7231925394598193938444) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79174032212100) (lf 3359067) (lf 7748542319452104507412) (lf 79174032212100)) (node (lf 7315365933) (lf 819734302119346192) (lf 7315365933) (lf 7315365933)) (node (lf 131955221397648) (lf 927837185985052718) (lf 131955221397648) (lf 131955221397648)) (node (lf 1657395039200706664) (lf 107758515421244) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10035172900632860393480) (lf 963859940119330832) (lf 891806191687614506) (lf 10035172900632860393480)) (node (lf 4094074901) (lf 1135002771930857496) (lf 4094074901) (lf 4094074901)) (node (lf 794697) (lf 1080963973643862070) (lf 794697) (lf 794697)) (node (lf 66528306077753) (lf 7231754255613330292744) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84626873552489231146975240) (lf 1008913530458210348) (lf 115455700910140) (lf 84626873552489231146975240)) (node (lf 1126002723126591642) (lf 8264916049926136627228) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794719) (lf 1135030259721961548) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 7748515291257270468616) (lf 2056431) (lf 2056431))) (node (node (lf 2214797329) (lf 1135024766928781398) (lf 2214797329) (lf 2214797329)) (node (lf 4899528713) (lf 7379508371979579588652) (lf 4899528713) (lf 4899528713)) (node (lf 108807751488355205487820872) (lf 76972793782284) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195173) (lf 7453367388276404027404) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3375401) (lf 9002893890470824935436) (lf 90119)) (node (lf 15100813469) (lf 1135026965952036954) (lf 15100813469) (lf 15100813469)) (node (lf 7047028745) (lf 8264952087519248678956) (lf 7047028745) (lf 7047028745)) (node (lf 7315742763) (lf 765693306889125908) (lf 7315742763) (lf 7315742763))) (node (node (lf 109960827576452) (lf 3318163) (lf 945837292588253204) (lf 109960827576452)) (node (lf 130303739125901) (lf 7600959357463881646096) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 1135002771931103278) (lf 6107619411) (lf 6107619411)) (node (lf 17248952557) (lf 120952655151164) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956877) (lf 1116982327450206224) (lf 1062942977796407338) (lf 9731956877)) (node (lf 134702591025331) (lf 981883680853491736) (lf 134702591025331) (lf 134702591025331)) (node (lf 991257) (lf 9298167919530025418806) (lf 991257) (lf 991257)) (node (lf 141303956283577) (lf 630578721601978376) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959644179) (lf 810743601377476654) (lf 129749620686908) (lf 3959644179)) (node (lf 68723570860077) (lf 7379481341585722294300) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827035) (lf 8265105228598277226574) (lf 1827035) (lf 1827035)) (node (lf 1153058960071049438) (lf 891787499989942280) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1597587) (lf 3424567) (lf 6567788569145960087572) (lf 1597587)) (node (lf 3691307015) (lf 79169937670160) (lf 3691307015) (lf 3691307015)) (node (lf 129207314768011) (lf 9150485875051465343020) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129722466349) (lf 81370840555540) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 3309933) (lf 801732000116785190) (lf 1155085)) (node (lf 131403384971431) (lf 9298122862643030704144) (lf 131403384971431) (lf 131403384971431)) (node (lf 761939) (lf 9297978767246163886132) (lf 761939) (lf 761939)) (node (lf 16577880275) (lf 122608700686404) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 13086851096) (lf 8707746006181656166450) (lf 10403094675)) (node (lf 101717107957927) (lf 1116994970222805016) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139035) (lf 9298167921729048674362) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250203) (lf 747672308961034248) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 1135006073083625524) (lf 990899677141106756) (lf 33537050976269)) (node (lf 565315) (lf 819740899189112860) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 9150666047623862812768) (lf 1990885) (lf 1990885)) (node (lf 2105585) (lf 6789068428839538032652) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 801722101559345172) (lf 13221666949)) (node (lf 1333122668064718856) (lf 6641602564839673528336) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12249124504285601153092) (lf 8265123224305089069100) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135039063399415980) (lf 1099000915765919782) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 95118293082253) (lf 3473785) (lf 882796793409601574) (lf 95118293082253)) (node (lf 30240126951443) (lf 981870486713761816) (lf 30240126951443) (lf 30240126951443)) (node (lf 7852499013) (lf 1135006070465986612) (lf 7852499013) (lf 7852499013)) (node (lf 139104933028021) (lf 1062960569982378058) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 83417800140907063963435012) (lf 810737553593761820) (lf 7305793459875714990136) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 138546787221528) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369947) (lf 8855401035659521736776) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 7231925392399170682888) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990879889489084564) (lf 109962102145096) (lf 1062960569982451786) (lf 990879889489084564)) (node (lf 1630279) (lf 1080949679992700956) (lf 1630279) (lf 1630279)) (node (lf 860261) (lf 891787499385962504) (lf 860261) (lf 860261)) (node (lf 3293453) (lf 8707610877302113878028) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 990873288056471572) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 9150368766067990708240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174932169) (lf 9150395804158429397038) (lf 16174932169) (lf 16174932169)) (node (lf 16040911023) (lf 122607895019576) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 95668450910254) (lf 7231952432688632627242) (lf 13892722831)) (node (lf 1482805) (lf 1135001672419213336) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 9298276004821570879540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 129749620686943) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 900814494413422636) (lf 891820483057057852) (lf 14429642899)) (node (lf 67623924949035) (lf 1117015860944044056) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 1117005965339246668) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007735) (lf 9002839845076273135624) (lf 1007735) (lf 1007735))) (node (node (lf 1826977) (lf 1117005970372755534) (lf 1826977) (lf 1826977)) (node (lf 127008023044231) (lf 9298167905236374257692) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 765688908842614796) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 7453313345080875483148) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 909804097522712588) (lf 1138821)) (node (lf 1368227) (lf 1135030262339436640) (lf 1368227) (lf 1368227)) (node (lf 13490495625) (lf 7379517379178834346028) (lf 13490495625) (lf 13490495625)) (node (lf 15906726091) (lf 1004403881905946644) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885902347) (lf 3473761) (lf 8707854076080038838292) (lf 2885902347)) (node (lf 61026049810471) (lf 8855337954478412857360) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026216531) (lf 8855446057362144362542) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255348851) (lf 129757338239036) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731940489) (lf 107212852920344) (lf 7231952437086679138354) (lf 9731940489)) (node (lf 134152768102578) (lf 1135006070465789976) (lf 134152768102578) (lf 134152768102578)) (node (lf 8120770585) (lf 7896107285733515526202) (lf 8120770585) (lf 8120770585)) (node (lf 140754200477880) (lf 6789068426640514777096) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12550643867) (lf 963865988708352046) (lf 891820485338775620) (lf 12550643867)) (node (lf 68723570810909) (lf 8855220867485170778140) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450695200) (lf 8855446074954330406990) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 909801898499457032) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 73733) (lf 3359035) (lf 7453232284685629177876) (lf 73733)) (node (lf 1035923583015338118) (lf 1008885487810838544) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173196812426) (lf 981879282807177260) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110016824881924623630434348) (lf 1099000914557960212) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 24740957921293) (lf 3408241) (lf 7231952430489609371686) (lf 24740957921293)) (node (lf 11745468561) (lf 9150593946049359642640) (lf 11745468561) (lf 11745468561)) (node (lf 6241804357) (lf 9150422829054728552500) (lf 6241804357) (lf 6241804357)) (node (lf 16309182643) (lf 909835982755938374) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 119857706909720) (lf 9002920932959310135346) (lf 14161207443)) (node (lf 135802102669479) (lf 963880277192015896) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407790235) (lf 981894675969966152) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 8117315064743311228936) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 981884785264377910) (lf 1098986069003403332) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 900805692481929244) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 122605479125012) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 7748299120674179547148) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 8707664924895688933396) (lf 2617319431)) (node (lf 58827831877675) (lf 7600833256674315042832) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124504285601103884) (lf 9150593961442522431532) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584211051) (lf 1004410480452206634) (lf 7584211051) (lf 7584211051))) (node (node (lf 774698310208405636) (lf 3375485) (lf 7748542329347709157414) (lf 774698310208405636)) (node (lf 11289920813158069854226) (lf 783720896249823256) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1761367) (lf 9150512901047276126260) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 990907373118521426) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85771907383428) (lf 89620667269148) (lf 882806689014251576) (lf 85771907383428)) (node (lf 3825639449) (lf 1117005965339246616) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605853) (lf 8855419050058031251528) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 8117369107938839773192) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270359) (lf 1135017068199903304) (lf 9003002015344788996178) (lf 270359)) (node (lf 98531217821735768226848834) (lf 8043708243428550230044) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 1004418174752014344) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 7305676342096147333132) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1140924421) (lf 3195219) (lf 7453367392674450538516) (lf 1140924421)) (node (lf 4094009387) (lf 7600869285471334072336) (lf 4094009387) (lf 4094009387)) (node (lf 16174932113) (lf 837765193303277614) (lf 16174932113) (lf 16174932113)) (node (lf 62129856946281) (lf 1004411580903374904) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 774708755769425936) (lf 990885382684377130) (lf 13892706439)) (node (lf 64325524299827) (lf 900815587817930776) (lf 64325524299827) (lf 64325524299827)) (node (lf 712729) (lf 900819986133090358) (lf 712729) (lf 712729)) (node (lf 16577880247) (lf 1099008066416705644) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 927836092177694764) (lf 107759119401020) (lf 963870385950048390)) (node (lf 138001260109995) (lf 1135043453861691416) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553499295962) (lf 1080981565829988428) (lf 138553499295962) (lf 138553499295962)) (node (lf 909407) (lf 945830694041911304) (lf 909407) (lf 909407))) (node (node (lf 1237135) (lf 1008923975214694486) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 7379481350381815316524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 891789698409218060) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 882782497342455820) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 8707809035685718540300) (lf 1138823)) (node (lf 368645) (lf 1135043458626453624) (lf 368645) (lf 368645)) (node (lf 99740291233317385855918146) (lf 837764093791649836) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 891794096455729172) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476770955) (lf 3162467) (lf 9003074038853966594068) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 1008885487811264528) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361377491) (lf 9298276001523035996206) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896947) (lf 1004411581708681284) (lf 7986896947) (lf 7986896947))) (node (node (lf 10805715081) (lf 95668450738200) (lf 97863514685490) (lf 10805715081)) (node (lf 134152768102548) (lf 1008906378532012056) (lf 134152768102548) (lf 134152768102548)) (node (lf 104576584825608357357961290) (lf 927843783054819386) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615675) (lf 7748299118475156291592) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 1135002774548742190) (lf 8117477227315245695044) (lf 12550627467)) (node (lf 95509714816837451367415836) (lf 810733699934355484) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 876645) (lf 8855446079352376918102) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 9002956938666584981512) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630618117) (lf 3178813) (lf 9002758786880050085908) (lf 4630618117)) (node (lf 319497) (lf 6346382602065745772560) (lf 319497) (lf 319497)) (node (lf 42336231399437) (lf 1135001672419475500) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 882796792805621798) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 882796790993616934) (lf 80999653353768227677749252)) (node (lf 16174669969) (lf 774704900767711256) (lf 16174669969) (lf 16174669969)) (node (lf 5570600981) (lf 9150485879449511854132) (lf 5570600981) (lf 5570600981)) (node (lf 68727597867061) (lf 108858631249990) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 131952334995480) (lf 1062947375842918450) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1117002666804314136) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 1135017065582264392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 6789167505832317108232) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230805) (lf 1116999922186387510) (lf 945864780378947654) (lf 121506572230805)) (node (lf 1613893) (lf 8265042150715703230492) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 747672311309844488) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 6272640659568023879692) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 7453313349478921994260) (lf 10134560903)) (node (lf 10994736874783114616842) (lf 8855211853688846254096) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13893198023) (lf 9298276000423524368428) (lf 13893198023) (lf 13893198023)) (node (lf 7449731119) (lf 1062972119015325738) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973579) (lf 3506557) (lf 990883184466690086) (lf 1140973579)) (node (lf 102816485367955) (lf 900814488306286616) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164807) (lf 9150548929844295155764) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982748852) (lf 1062964968028889170) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 98966516703364) (lf 1080953531236483100) (lf 8117477220718175928376) (lf 98966516703364)) (node (lf 12416639157) (lf 1080981565829988376) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057741) (lf 9298167929425630068808) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975708) (lf 828737102253850632) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778267) (lf 123156241842252) (lf 1062970465587101788) (lf 778267)) (node (lf 98531217821735768159698950) (lf 9298086840443081441308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 1062924286098661384) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 8707628891700623392780) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4899151881) (lf 3424599) (lf 8707745989688981749780) (lf 4899151881)) (node (lf 59927477723179) (lf 8855247882485865283600) (lf 59927477723179) (lf 59927477723179)) (node (lf 16175079569) (lf 8855337970971087274030) (lf 16175079569) (lf 16175079569)) (node (lf 1657386792662171752) (lf 101162049855544) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9346855575561) (lf 837759150552727568) (lf 7453367404769078444074) (lf 9346855575561)) (node (lf 4094107701) (lf 1008901980485435416) (lf 4094107701) (lf 4094107701)) (node (lf 8120885321) (lf 927841584031563830) (lf 8120885321) (lf 8120885321)) (node (lf 9150697582724241866934) (lf 6567671468958578475016) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677893641) (lf 981879287706239020) (lf 990902974870536252) (lf 1677893641)) (node (lf 137451504287914) (lf 7600833263271384809500) (lf 137451504287914) (lf 137451504287914)) (node (lf 138553297944732) (lf 1135026961187029068) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105583) (lf 1098953083654209544) (lf 2105583) (lf 2105583))) (node (node (lf 2214830105) (lf 1117010366271782998) (lf 2214830105) (lf 2214830105)) (node (lf 57729259987013) (lf 9150368781461153497132) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121098345) (lf 1004418175020449804) (lf 8121098345) (lf 8121098345)) (node (lf 3490079) (lf 1062926485121630220) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3227955) (lf 9003001976861882023948) (lf 1204363)) (node (lf 1315106070263595012) (lf 810727101253746704) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 99740291233317385788735498) (lf 7896107278036934131756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 945837291984273428) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3178857) (lf 765703203097755686) (lf 11476885643)) (node (lf 11745419407) (lf 7896134284241535614992) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 8043600170231632674868) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896691) (lf 1004418178778546244) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 102265520603160) (lf 7453367409167124955186) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 900822184887795736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139091) (lf 8265069188806141919290) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 9002677715489687502856) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 963869287243235380) (lf 8117513256112264724548) (lf 1286173)) (node (lf 516143) (lf 8855247889082935050268) (lf 516143) (lf 516143)) (node (lf 942187) (lf 9298276023513268551766) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 9003074032256896827400) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 7231889370199221420052) (lf 10000343173)) (node (lf 466953) (lf 7600761199080276983824) (lf 466953) (lf 466953)) (node (lf 59929625468997) (lf 9150512896649229615148) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590573) (lf 1004423674323501094) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81000834017453136398098436) (lf 3375481) (lf 7305793449980110340134) (lf 81000834017453136398098436)) (node (lf 1974417) (lf 900805692213133336) (lf 1974417) (lf 1974417)) (node (lf 761877) (lf 981883680853688372) (lf 761877) (lf 761877)) (node (lf 139104933028083) (lf 1004418179181199434) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29139004497941) (lf 138549404860440) (lf 990893079265771576) (lf 29139004497941)) (node (lf 1107986675685179542) (lf 119852807847960) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555817037) (lf 9150512912042392404040) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672121417788) (lf 765686710423339016) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682637) (lf 1008908582051905594) (lf 945866979402203210) (lf 121506840682637)) (node (lf 109964384813188) (lf 927827290380402716) (lf 109964384813188) (lf 109964384813188)) (node (lf 8929278100447367282850) (lf 74771019038728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 7231871351402665394188) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 9002839851673342902292) (lf 13355835527)) (node (lf 102816082649227) (lf 6715398548333900709904) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893165199) (lf 7600869301964008489006) (lf 13893165199) (lf 13893165199)) (node (lf 16175194287) (lf 882803389875388466) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3408255) (lf 7231925411090868355114) (lf 5301985295)) (node (lf 8929061901273753084066) (lf 981879282806915096) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951430) (lf 9150593965840568942644) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986896951) (lf 120953259155548) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691175955) (lf 783720904101576748) (lf 8707854095871248138296) (lf 3691175955)) (node (lf 136351858475188) (lf 1080983764853276696) (lf 136351858475188) (lf 136351858475188)) (node (lf 6241755165) (lf 963883575726948428) (lf 6241755165) (lf 6241755165)) (node (lf 1056891) (lf 7748461248061741924360) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 138549404860492) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 8265123215508996046876) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 666609717040283660) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 801717706465624076) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900799099506311300) (lf 3391835) (lf 8117477200926966628372) (lf 900799099506311300)) (node (lf 7315234829) (lf 9150404794865009737744) (lf 7315234829) (lf 7315234829)) (node (lf 131956429406352) (lf 963865983540887598) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194349) (lf 122608700391484) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224988445433233416) (lf 963877532305375248) (lf 909820590197129258) (lf 1224988445433233416)) (node (lf 7852236853) (lf 900818886352863256) (lf 7852236853) (lf 7852236853)) (node (lf 991329) (lf 1116992771199696950) (lf 991329) (lf 991329)) (node (lf 8121131065) (lf 7305541231908302716936) (lf 8121131065) (lf 8121131065))) (node (node (lf 1269787) (lf 1080958479508570156) (lf 1062964968028782652) (lf 1269787)) (node (lf 33539064504365) (lf 8855211860285916020764) (lf 33539064504365) (lf 33539064504365)) (node (lf 778331) (lf 1117024657037197388) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 882780300735184904) (lf 2056415) (lf 2056415))) (node (node (lf 6509830169) (lf 1080983768276009050) (lf 6509830169) (lf 6509830169)) (node (lf 57729259986953) (lf 810742496027377708) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 76972794044428) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 7748515293456293724172) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p38835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84c9355333808e481a998c03f25e20532997c05d25111f7e46287dea65b1ef4208422f8bde08ba98ad315206e130c865532b8b5e1b3a413c8c5104d4ca60c781c2a64f0a6c04d8266900f4a44403532581664812991c1c3032215ba990c19902ad4c7e02c806508214c7603285ef07e14c6e10987210e360b92076c0ed01d200a298cc4ab098a130483853178e3e15ac3ab44a1876a128298ac4c5098240b2989c18303614c4626684b9234122560fd889503621fbe41f87eea61f1c841bb43c380820f0a986c50709fe13b45aa530b8cb619642df48c3918a230a984c0c703953c667b98f07034e3c6a782d3091e0a06ac0d68ef09e0b3c640d38f04a6133c4477d81a91ee14c1e02c803f00f94c1614c8264a02710d42219012a60741e425691a4a6031dd43bd875289431abc25052ff831a030c0e144a1826a128297ed2fd17ca15445e452fd8aaa157c6bd52fb8766186c2df408780860a0c04352f98c0e022c2d08257113a204641e8810a5ef3c9c78581a71de54bd609584a2a5e700fc0a792f1803201f2977c05904614bb62c3858909394bae2f685e90f0d4ba61da812b09414b9e3908378a5cb1e741d252e3876a1282911c67b1027488c40952e181b60a5a96fc72106f54b760c781c8a5b7186c0518268a5b315b424152d78f161adc39e52d58116181c05b92c925a14b4e33386630b7d4b460458258a59f104422e83f0a59b2a145d780af18354b2e2878d44a02313ec27a84f91aa93ff67fe9011200210d480e50119ffa40442199004a02310e47fe500d88b210c27fed011201a10fc7fe52c9a43e1f0a963cf3702ee40ea962c77b0ee61c3a961c78d0e7946a621d843723514b060488258908f221c42347d9910e1f6295fc5ad0b5e1cb23dec5ef0f794af60a281b0a5771ea410683a4a5731e743ac52b78caa0e7c06d8294a56b1e3438a86230a961cfc33c92b391a2234c45752b18caa189433c52af8afa1e542c7475d818e030c3ae805d00514ab62e4802f24d14aae2e487370c614aa62e686070116497412b921f0ff54a9e06a87970f0d4a960488256903b232c40e52a3a54618943138d7ca54730c43118c50a54317442e691b0a53f04d42524323873a0c8a94ec03107754a6e1d8805f01e20fc2117c20f00ca0a841175299864e1ef294bc09908554a560c8818d08554a4e2c4864b0052062c0fa529191ba204a947c88b251b234c3f352758dba49d2945d22310c5035638e871b0b7d0346068800f01a94a26107822ea50f026421647bd841e1ef2942c617085a10a401087230b7d4a0e0ea8100a5031c7c2b58758a4ff061428d527d8caa19ea93dc65504460a5a93cc099085d49de2b5875a9123224c4485275873a088c32a829703b20c92939c043245200a2938c71903120da2937c7290cb21e1a936c5870e561e1a1e0c047078149ae357813505c1073634f85bf0dce1b4a0e5c1cb03c20732466c5e500a60f523dfc7fd119a1efa934c2ff04fa087a933c115019d1c4639087868e1b1c443ba870ca4cb22943ff5263833e0532930c735088a18c292fc7ad1081497601a827f043d496e302862ca49f00f4927525985fe09bc10f52578e6e18ba92ac11900f9494e087807ca4a3032c0da81bb03e9493e08780cea49b0eec318924b908a229645e88a4a493067c0a75241823211f2404d2411011491e01e923aa48b1bd40b6833ca4870464040485590aa49064658840a47f005c0078080a47b215446587faa477043c03f43c58b76169c1e252398ba20c0c10f52378dea05b427147d7900222ac3eb523590aa232c3e1522f808a0f020abc71f0a6905460ab801102a1021e04b80ca810b021c00680848c670ecc917462f8c66165c3175233a4520532918c605087218c2917c61b014610b2916c72906ed48ae04b829904cd48a6093812503e9489e26e86f6a3cb162c33484628ebb06d40dd80c303ea04948f2475b8eb61dcc3ae51e5841e033401481b5037647928fcc213061247e2428c88710a148963b8867b11b6488e46e88ac9097232c42a47ad8f5a212a910c12902a5487e4658808a43b007c0aa521b8bae0f1290cc84d10ad485e00192158c0e095a450c5df07a51ec63d888a0a42704ac0a74821803e053a3d9c7b3104121363d8884c877f0ebc1df5211875e0f0a907c3af078948363db880ea41718c442a88cb114548263c6867aa40f0ebc2ec83c490b704a40aa47b78f6e216a40fc81f101722f4405520583fe15f4038858f24070414900c88f0fa322d43e8464b82ce05ac01446478c961694323416582d2059401451ff8e3e064429a47bd80ca08c20edc1db03aa1c5c1b5873f105e237446747bb8caa1e542bf80db0402163c444888f0f7a1eec43e87d11166146c080843d0cf147f604d829b04d51b5e182812905c11b4636b85a70da147ee28084ff09d22d628fcc1290d4a0b828fbc1e303d207228abd1f7229a10dc8ab51f7887611048a451f5968a35ec27a8d70a3e706340c8842ea2b747cc8ad8443229147ce21e843722a147c62219168a3db07940f581c8a3d747ac7fb8441230947ae221843f1fe50ba68f691eb05f60ba488d51ed85ee47b28f7c18f06f147ae8f591ed85fe0bac88951eba21a0bcc8a251e98ef2479e02e91e580c207d28f1c045078947860218154a10b12a425d9084a3bf00bc01c80351de1) (ReplayFast.packedGroup 6 0x4adc124865511a21f4c45b87cd251a218c3e889a504da0894586939f196e17e493e86770eca188409e8caf25be05fc0a081ae827b0e7c0c18251035e1fd408f813d27431eac3fd821ea73f119466788d9028232bc0c181aea73b338c53c8ba1198a02c40fc878d0c464e6463382ad198a338c311872f14f22e840588c0b01a2191c9cdc3911fed4e6606d865511714e5e9a38100a40b29e45d08cc50162337c2ac920519c61a2c34181f9056a0aec6338c0b01b604043e587d12522223c9c9858f19ce1d8c14a88d10492092c1118caf194a1c8496f837703c207b4972832b0f0d481605885590f2a481458653958f020aaa9c9c55b27231e3c2c7538f911e22cc3e888892522036c32a938da4fa234411e8102a717092495b53898c2209929aac47308da32dc9aa8ccea70f01cc08153858aa2331246cc72111b14e0e02283be91b3114c209841519b6159c46c53818fbe1f3a9bfc80510914df694887caa6f71c6420a851aa6f3037c22a53778ab64a3a9bac72b0a7106060c081b0a51f07ec0579337251e223c0ea87d102014d6e329935aa6e7010c06653658c461e342b181850e2a105439f93650a3523660cd85368fdf1fbc46c537180b24a2299fd33f0b1d4dbe2eb83bca6db064429b536b8ca6114a9b4c5ef07dd4d9e38a851aa6cb20f446b53618b9a09fc92e92650c614a3e0fd928e919f1e349b0933686d71c5c4708655049622b4948882f06d60a520edc7170e7e076c467929105294d8e0cd872b0a6d19f63c084e48cef19f43b18676a6c3222c44788bb11664d7e39f87690cf14a3e99b928f03654d764488818a6b7037422953598fa2040a9abc71f0a6d4d5632983c908a94d4e0fc8567198a336c058818503661fac3e8933b196e01d4082533b88ca4cec08047dda51a1f721b5c1d506d54d469548080a69f04140588cc4a69b194c33d534b8b1e4d2644888b6a68f218c3e55345823202129a1c657052d4d0608187d50cf54cfe39f933d9176222a99dc0dd199d4c16448858ea607211c3fb52e190221fe296ac19119b54ac603880af0209480e10080b32406163a954c05500ae07d2952c7b50fed4a0e94181b2a53b480c99b48b9820219e43eac7d511714a1601e80cb24ff005c03e527587b21392930c7151169496606e8102a4a304d435782e2a49b003400c81548ebb010c3ae523980864942806c3b3201948ae1d3924c8f7714fc3dd51a9869649d2472c27925a9238e98c930291c31e3495848df8b92498246ec43d2351234e107930491a30e7c97048cb84fe4aa2462c3a7253922f630492a4916b15fc93f48a187522282449c0392471221e2e8925891070ecc942483f842248aa14ac39f0529107e1d5841e8b1f15f42c743cf87520f3a1eac3a907a90c961ce8324852f0e7c14b4291873e0a4220dc3ab08350c861ce8320863f0e7418f4293873e0a4a1ddc3a707750f461d483d087a70ea41e943d787520f5a24ac3ad0929146e2bf851a88a7160c22945178afe145a3f9c83f0fe520b641f882c903720fc40d47d5907e1f520efc89303bd1fb644987ec90c3224c4304869912621a241ec89311051f4e44987d28fc7224c3f1400b907a002a402c83d10091f2641e87c88f8320f43e04823907a208a3dac8870f691f1e44387c6916722d44594867916a219a40bc8b5102d21de46288769177234c468487f91a621fa42fc8d310bd20c646988309133237444c47b991ba1ee243ec8dd10f921ce46e887290c72374431482f91ba20ba412c8dd104922ae45588ba907722ac41d4859917a216241cc8bd10711f1645e87c4912f232c44b47ab91961eaa436c8cb10d91dc6471877091b723943b8489d91be1dc244dc8e10ee1226646d87708b4322642d04897912e16823fcc89d0b411fde44d85a083bf1fdc0ef47f58fea077a3f9c7f903bd1fc63f981de8f731fc40ef400b8f72002a3dac7b500151ebe3d7800a8f571eac00547e783f615f42c7888b11a61f9c0c181b111a21c5c39e888911ba20bc17a8368a4d317249345339808e483a1b4c39b06d10dae1cd836a8a3315fc28c44d58b02135222ac58308a910661d58418883b0eac20e44178756105a842c4c321094c9e1089326a4370ebc90d53218b0e4c821e1c3af0785055e2c38156a5df083c97751e3875e478a97dc21125f54bd61da92f4a53317bc94c533784024aba960c60925814a561d99294a52f0ecc94b529f8d5e4a7a93cc3b324f149762e6925ca4e30e6c938528787664a1a466c3a911990f1602283c487830ebc1e0522f875e48ba8ffc56b23fd118e2c5846284c7084413142678422099a132c21104c94cd61d991e28a63161c29843bd875e0ef2218c3b3086110ae1d9842a88530ecc21446d784261b5a24ec3b5093908c61078230845b083c1164233841e08ca134c21104d147f610891fc85bb084c16e42e184260b82252c3b50949127e1da849e8457083c11543ef87620fba273c58909cd13962c484e489c7162427142e584260b9216fc21305bd0b8e10982e284d7084413543f187620fc21f6c3b107d90fa61d883e887d70ec41f5442d876610b2217c3b3085d128e1da84a289bf162426f44e18b1213822cac5850b2914e62c385388a6b161c29a45338b0e14ca29bc5870a6d47ce1d991f2a63b0ec498e52ed876a4bb296dc21125b548de2c49236a4d7)) (q (ReplayFast.packedGroup 6 0x51862f780650465517e3079278a8bb005c066545b811a200c3e380bca8b3177c1e754578a3a49e2a2ac05b07dd514e04680bca8a31764a27c40f078548ee02d923aa89b17648f1544b900222ac35e54498d461b32a23c1350d5e0b92a22c60f0c81207ea1c80b8800b000c0028259103e0b42a21c6550526510640d88da8feb205c3fa543f8dba50443c8882ca87b022c05e543b86c6181c96854398f8a1ffaa1bc1c123c150d635187510da950ce37d813ca863025c131542f87fe177c02883d4a85b1a8c97a542b80b208aaa14c6550cf132a65ca8cb9071232a224cc5af07da1264273539f8d5a4e7a39fc7170e7d509e2ec922ea84b17d433b5397a72e10429d1c6110c814e4e06f93a2a67b150438a878f03f64e4c1c7933ca847066c3958534a84303840718028a83f1e84a0b541d83061c5c1b4541b8de60d02a0cc78f0a82163aa0bc2070b2950561008474913b1b8c0b183249067209c4194831906222726cfc50d09ea367a16ac16500520b5419e54138ca619e2939c097042249ca965cf6502ee4172951d2cb25463132a08c34d02b6503e36e8324a5974a8c6d486291af140468088b67166613dc5aa5011a0224b2c6cc540d989e308c2878ae0a80b13fc27e8b36a807500ca02540ba816312c2a18b82a81715042ad8b7aa69b17dc9a654038a16500aa04c6250e85501e0b684e6a80b50146a4850d165d501627984f5166d500e28484f116b147160c581c2a32f3ff446e919708864712a00c50d23e94ffe099812f03e94ff6313862318ad020e207804101054fee573862315c54fe63138b6ca7ef072496e818d04d14fd62078cd6a7e7063c0fa53f1831e0dea9dac16327694fbe0238152a7db184413353eb831e4b9a9f4c6a50da54f9e0c2854925794f960f5932706f54f8e0fc878d016208929c6c78d0402154c9d547eb8caa036c3f287eb25221f44459938ca50707e43e987ed25054f7e05893dea7c307e43ca855527554f7e0fc93dda7264f6e900810087931e5410083c8a7b34eec08053d7807a032a9eac5d50d9d4f4e0fd9392a7a31c5439f53cf807e01fa9e6c867111d4f2e1629270a79304a416e53c782da13929e2c553119d4cf699e873c905b20b446d41db8496076a99fc78f267d4f0e1da83b30a654f060c781c6a76b1b8c19153b18f1a07e4312886b815e22e23f9c7f310d54e5e0348102a6ab4d1c08148358fda20d2467c625119d1f9e2ad87e683031f24424413b82760602421c7b11085339e022921a99c700fc954802899bf00fc66dd2a900f9335e02083be999f17ac1f74cc59eea08dc85e47dd8fba06ba65bc1910ad20722657c267194b16942da86d298cf4e5c2294c0b916619da43fc87f11152e860fe8b0d80e2040a23ac0dd02010f2632980dd117108963119398827b04f41128475196e11dc27e8cde844b04f41128cc508da333c2398cb70416161467182b302160ae46338c0b073e037c2fc86270cee22dc456886925224d549d2927b273a335c66d8ca5049605b4657819b03e9089666f8225079129e632a927b11b3204c33c43c9998a338c1e48cde8f13062c0c6802887931e5409e82090f122e8408a82b30572319c60586550c4e19e445b88910b1e14ec29f83c88f131e542ac858f111e22cc15982b918ce302c32a86270cf108960ff8b0c827b29e446c813d0d161a0c238846b198a32dc66780dd0576089460587cb00ea02cc07f422590c64a4415a8c670cae4e7411282968c4306440e4413d94f24ec446c86210f1204f41038ce30f1a339c2b685948c43331467188d914f24ed460580b30c4e188406e8ccf08ca4ef465b53bf8d464ba29dec5f900ea19dc3ea81048c4329e46718cc5276a302c05986270c4223629dad3b5055a319a199c1f506660aaa9ddc7d10fe94ee643f8864a76b338c32a8a7901b6331409e88d9040e1ea49c28cb708ca333c2ca86550ad215b466d8ce7274a188c43188ad0cf14ec60fe8b0ca70b17e403a934091b304f453c8cdf270a1a2c34493b11816331405993b511b2080406d81010f961f44948888f0b1e1d8c3c7829519ce09241258caf276f063c96f53b58aae14fc673928119b54ece13a9186a7630aec9c2ccdf270a11fc24182c101e219a46628c0b19c615443138a7901664cdc445885f089a104c23183d909d2335a9d7c5d90da54d3e32a80db1112223c94887d111664adc9a78100a70b0ab49c247bb83121c643dd53ad8eea1dec3ac48a98f9222a29c2cc6719be338c3ca8a7904024e3c9c29336a7574e3c99b53a98256054a9d3c6ed0f0d4e9620a93a38cae114a9cfc6a90f0d4e7632b8294a6a7081496e534f84f219e299dc03701794b5694892b6a40b186413549a58e520dea1e4d2d5039104f653c8ba1198a481409e868b0d0611c42358cb7199e0f2446cc2b518cd0f260fc80b101ba04043e588632522195c4688295044b115422983c9082a335c1128cda8f9b1c7c2b38758844b0aec60582230496329465786f524d904f65d08cc50abe338c9ce8ce7027a481453c8ba1198a02c40fc82ad181603443138225195e1f3465b84652676333c3e5865301ba218c46c47cd83f217e403a86770faa4d3a310c10111721f4c32988b7199e19dc23285f9196d08961c293531fe504f66338ce314f22e84662939d19ce481416081f90162036c08087cb2522) (q (ReplayFast.packedGroup 6 0xd404686051c52170472e872f0c62229c3e380bd033e15c272ed51d0a2938d608c8e33807e4bc40a94ddd9b8a545471c41f183e2543475f84a92a123a6a0f8cecd2a1a12ac75f404f809e37641218e28809f3b2401f804f28f2544a027c08d0756543476c8e2905ce07c41828e65006a54d409187fb0f56012c02795131bb1013e2c4858b00a2013c6deceb9263a390a0f8c2e72a1a3b6471481f10f0639e46de83091d1e0cf473285c7006a54d4091869d04521fec3d58363103a012c72b82cf063654ec7214dbdaa1a3b642558eee92f307cc13f827b1d1d07ce751851503e6549c13d89791d26543425a8e8492f3549473f41f38a2a07cc75142d18c2209a20f9d50d0b0a161ca8780351c52171ca9281f31d9a3ab404684371b7a21243e480b901ea08e41218e47260e37720f9c0351c52171c0f982d11b7a2124402953505fe3972168ce290b8e07cca928e9b1d3e3a5c73083ab02461a7417995350ff6207444b82d10bfe18241b08e4f050a234c11c8e3883e75494714877f03da5464094897503e60a141bd85c7006a25e43fd8803108e36f474d8ead1d3e3a5c72783ab0d22182444b4dbd9b7a3afc25a8ecc9b7b25c47144979aa6a25e4120823905ce39eca7b8e4692f354d4120823905ce0bfc16e8e67064e38d24bac6a5061252da4b8c43708020eea0f9ce292a3254940f98971060a25d411c8e391c8e12d471e49758d4a52da4b8ce29048208e471941f3806a171c09495190426549405381f30b1207b42c3858b263a5514052824104864f247368e751ce239bc6de83a7086e0fdc046803f00b20eec014884112f225c4a9f8974a7930c143bf81ed064e0dec9e455458ef2079c14c93ed002e08ac19383a4830306041dd4ea39d461452aa0c5890b160fcc20283eb00b636d2751c1e703da029c0e18e258b0a161c2b845158a2a3a8caa08e24aa8716242c585e10bbe381498e8e18aa8312f4717440b880e0fec6da840b1c313a8e28a8ea32a1a129c25e8edc8fe71fcc229553f89220f343d54e978b12162c2f085df1c724c7474b553d80b20c9ca9dc29904553af62c4858b1c8e4c7475e553782520b8a72ec2f31cb93a8e28a8ea29d8703d4336847e9d47543476884ab1dc91456a9b93330a2a3a8ca8584a91da1145676184bb0876542c053858503ce07b42c38e9f0a2a35cc2aa81c9178539fe13d8e7eaa7318443214ec3aa163afc76184af1d3554dea858e25094e3882a9ac5c72a6700d410f553186c64b02a61c6a502520c241714eeb864e47e276ac5d329853a9e2c3858b252d226e461889a9c533baca988ea726663baca858ed5095a38a2a84d44d0b0a079c0f6858726665422a98ceeb2a1612a476a552d80a617941e94eeb9dd654b42628e28aa5f2164a69552d9dd654342558ed4aa57067c0a855298efe1de42c285870eaa15ba205c5890b16016c20583eaaa4f1d44a8e55258bae4ce246fc27911bd548e2c485870b1610ac214801f0b6a1292a90c5870b16028c30d8430aa3f1a94171551d8b0a161c2b7551b8b4a483aa8cc5890b0e4a7a9cec0df2739545e254950d1bed545602c9513807e4952a88c4fb19a5543e3a8856eaa1b16242c39506aa171a8c9765509838615c2a83c12b093d4a7e1da929e9be337c498e8de4aa0b161c2c595038c1e10a2a80c05b07d553fe3cd856d282d53f6395819b06f54da60329368a8d71e7c38747118f321c42a34d46b28d15266046843b293153ee1388f40a9f30bcc1818f0ca9ef0c9c16e54e38082011c25694e2a9eb1c7c29854f38c221912a78c29927d953be3448644a9db183c21654eb84ce53a62d69288a9cf186c21754cf8082011c2ec84ad299d3fe613e8ff8a8cf181421e94d328ce5396046843d0171533ea67824329c712ac78f54e18ade06442bc54df832214e2a33d4670c59534e046860529a553762ef83ff00a20f4aa6dc60704f24b42a6cc3270461535e3908754a9ab11b41f654d3887a106aa68c32705c1533e25684ab2129533622183baa9971dec3ba94c98d961d52a03c6f5280d531e2d285a308ae0fb4a62c0170859530e01d821ea4170234302843d2416106a41cc21f072e203641c87fe8f6700d40178efc8453048c17582d10452087a2ccc03906c6048412c880d243e1ecc3fd82d10b32087a9f4c30927d1530600f80d2a97f1a8ca5ec51d25e952ee00f80ce845320743fd4227844e08a495254b9822a0342a5bc751296b175436a54b3886a181431854b180120b42a1ac5d5286952be16888230ff152b62d294ab8b6a1b32a54c289019d529e303862ca94b005c06754a38022007c06654a18c4622e291dc03d2475527e02d807ea93b004400f949b822a033246fc60711bd526628a841ca4cb4994316400586c60012918c8a92461525e35192e2a92b1a8c2df54938b6a09aaa48c80907751fc641387f0a91f16b4320548d8baa1b34a45c5b50c81522609482e4a90f13bc1ea5485a852204c46854838c1e4a1aa40c5d50ea21b32a3fc51d093951f62da86cea8f70034a3cc01902a551de00c8232a8eb022c05c54738c36028c13554018c0e225a8fad1f51ada500459e54718c12106aa37c011241d47d626791f509e613ec5a0546d8b5a10b2a35c4fb0a1a2a8aa34caa5146613d455747af909a1ebaa33c45101ea19b423e546589a20f3aa31c7b51005) (ReplayFast.packedGroup 6 0x2fe09482e0817702fc00180ba9d2f0c140e14e9386c644da153c2a70cd53a3e7f884351fdd3a1621b8ff69cff025c0674e7ba362472c21b9024982f0e0c60b4e79825a0b8273ac203038539c602d83ec9cdf0c2c0a84e6d802e099a733c09f04cd399600c82e48ebb083c3ae42298d3a08a22ccc2ed0b3139760fc92b09cb709e497c4e578c264032729c5cb245525c601b89709c9f1954a424e498f1a50221b5c38706d51f9e1c187e69b334c346cc4bd984022f62723c5cb2965390e13b943a9c7f037c9d24e3d83124dea71dc39126ed38e61cf927a9c5b174c7164e2584f238923d9c03b0f6538be1c4941c996f081c65b483f850620fa2c3c58723fd38b601d83ba9c4b022c90a4e218a3a10ba70ec03f02a5386637a93c69c2b1a9418386d29c1f1b741914113803e004408981bf0199382e0c885349c13018c1f544998032059c24c4e058bce0fb26fdc7810b1205ac2728df780be07d26f8c4fd0a0228926f6c4fd0a022ce26f2cde522720c0c8264de585e60bc484a4de1880a0fe48664dd3a73e0b8a496c92b125a16fa6e7cdcf087e10d48bb4dcfa2da10e48b44dc582862b326ccd1fb16ce47ec2778d989b73186c051856b085d36be33085be97b3036c9ed93368bc318943c6867888ab037432984548b4308343d485948a870284292842e8997025c13444b38f2e1c22247c53f266d07ce10283a483cf127c2d3946e809f013ca8584cb03ce542476841e78996123c1fd84b3009e178426885d90b12079c0f69509266607cc0e285a10a86513c6e98177158916860f98589289e374c0bb8b3c8a8737ec01980b10a86513c6e9454380a205dc1ea85a100f1132e24784b3009e16142c481e703da161c29d84cb09a24ccc0e28bd90a8635b42a68d948a8716242c3854297b316142c4858717822f6429f8bda899712cca8584cb1bed1a662a08b46896751340274287850e033a027c4b303e6013c34c9517096607cca86869903e616142c38db9095212ec7684979860e0b822a1c5590a8635aa34cc4b3009e37b434c8ddd04863712421c0970532098a34cc6991c72132c6f28843097638fa421c5850b0e15c40e084b303e51a662658de5008a483c2d385d925da391c2558e3c8997013c259c4b30996130c2628eac899712b4259950b09863a7a259c4cb0b4e4bb42ec84b30bae54a2265d44f0b12161c265946f093d132e12184ad1b9d12ce2598ee509723b42259c4cb09663b72247c9790d32123c6f08842891f123c027950b095a36ba247c48f0d33103434c448f9d7a13142474de19c76377602c8dd9807a494a247ce3b009e07cc24788429b930c9c170801929b125e612189789b7b0c2c6dac1c102a117862ef85e11b6a3af4a858dbd1b5e12a474b4db58bbe178425584c51b6a36ba6dec5df0bc2542c6d784ad009e51344214db9838215c26dad50d03e536be2c4858b1c7a4c7475949798b12162c6e4931d1b71210e2c4858b1be120c602181528f83025c133477f8c220a1c41f46998b12162ca8045a18f82214a2bdc57b2a222c222bdc4f30a1a2c12247c10d260d07ce0278de103e638b42c2858b0d12210a205c5d7245d07ce0278de10d3238a40f9848f081638520f9c83103e638bc3bf8e292a86171c1d585a10f62013c6f081151c52171caa185850b1611fc37d866d0bf907ce0278de11c5207cc247857b0bb238520f9c8311c52171c0278de103e6168c2d285d91c2a00ec4bc8e1d086a0eec420921f1b5e38241418239107e38126d7c273117a090c14682391b6a4dc470249798b0e162c04c8430906318143038e1d2a4238222bdc3f3091e48bc70a41f383e6013c6f08e290af6478c70a457b8af61a667538e1c8af700ec1d685c72a8636bc2bd8435077621044248845243e212c44b8805114a1a6434a869d1c1625e4704809104e64b0445e841b083a087c316922b070606241b486570ce220c24bcc2410472090c7078e052a7a36d2421c11508fd1dfe2c485870d221a4c710929f1c151246100929c879b1704a0041f3aa1638820f8c8430775013e0278e2903e21dfc1e68e2d092207cca868ed8892316242c585e10bbe36f20f9c9792a4207cc2e385870b1612442ff842892f3022ca9081f3006a161c2c587c30ff654d4121823905ce3764721803f260e03d405b819f243a10aa248c3ad243e225c968869d0d220d8473294c31ddd0f363bf804f2a4207c40f98e2912f212446ee858b0b12550c71082391c0a4c7470c8607011600d42e38585048636d408c83cd08f6110c2078e149bbb5484053828a8923548c027448faa820fdc70c43cd875a16242c3858b185e30ac6168491079a123c95249798efe181c027952103e207cc01a8e290b8e16142c3858b085610a4007801f0b4a3894724925d048608e4173897926723774316866d0bf211fc1dd80f51c9721243e494749c93181c2c2858b10061ffc3e388a528ea3b0c3164e2588864ce412182391bb925e645387c724c650f23bfc04f2a4207c40f980a71c12395c3bf828b1c9654844bc8b751c4a06b472949798b0a161c22285711ca51dfe0cf80352a421dfc0f6837b1c9625e4401925d24d20bac72d94c31c9125e63e395210b0e162c21584290112169405e93390886393a28ac05924a907ce13f82711cad07c6a82804f8a2a161c751858503e625e402781f1087a)))) (q (q (ReplayFast.packedGroup 6 0x5826402821eac0f17ec2fc8b6aac0b552c23482b3280551c60489470ac0713147894fb784f609bc7db55e78026579ab00c36304513bd61378ef4a6434c84a764f2f9e5e08e47cc55ff846e3f12afec20925c957ee2eb954aabf33bcc13895ea9de73bcc11c8f06abef576c11b824304e23f12aefc5e90412577a9bfced526fe38b2afac3172b620c3a3dfc317064e0c5203cc02f00f21efc10f50b38b8e4772792d0b31e4a090411a8f309e4b3c947b150b3847e090c11b90b2abe7171c2e685d32359571613795c4abe317a49444f2584723c92af7d5ef1e263c5c25a8f1eabdf57bc26684b71f2d57be7c184b91ef957b60219212a9830044a6055eb9e7e08e479055e9abd23dcc11c8f26abd308dc12190baabcf009410995e5829e0c52af1cd4509de2ccaaf0c77d0eee1d5486686c3261556a6ad48d34ab9f1b1c2594dfb87d23814ada95cf0a4237eaaefc2a1045a0d5c97255dd8bf617e46bf55db848608dc84f55d984e63bd2aebc271220d53eea7d8f08abab43ec1379170aba712a42608f96aba347548d884ab2345475625484c123a9573e70295b50032128aae6c3070ea955b6357956cab9700e478955c9a32254b486455c7965656162838d349a9356146a455c581221662ae1c77d0eee1d629e6d3cd272556feadf8d7aab8330d42868ad8ab7f141c5a055bd84fe3fd2879cff704e243caaddc50115811e163c295b9a7fe127aadbc0130042034aac3c24b27393526ac3850709de3522adac7810bce54fcabf4ebf8f0a47fa6aacebf1aaa2ccc2818b66ab67217c4575349a69219daad8c129029d56be1fc9008ab5b0c944148292ab572b942858c26832f4c3c0cb92e6ab5314345954ea3a81a143475153e787620ebc208529d85ca0c52938c5e7253920d61c09271106a4f9a8cbc5570b1d3ff63098459085123767fe919711ba1114220919aab4f188c39f55a587b2139a414c8171051568e01e80cc9a4f0e3c69355a18c161902acfd05305e24432acec63f0b7d566e45d873a81fb03f42c755438cc20f64aa1556d826a128a3a9c5670ea548ae169956d06f1014e029922aab330f940334d558a0e3552acbc01300420332a2ec00d28b92ea61c18ba8ab2b05240e1550f8efa1e04a875593886611048074e97831e3a5c1bc559182b60c7a6cecd9d2b2656445b255938a1a13ec6cb559189e62d5aac7c43720ed5636311933eab171a941704dc5828a3712071c0e300cd5626ac48401080e3da2ac4d16f08063dcaac3cb2f09da2cdaac2c5050a0613ac5ac55838c2a09aaac0ce19202155fe2f383e8aafb082c2ca54038b4655f29dcd3b916814046a019010aa4f54f4a9352cfa59e179c208557d8b4a19aaabdc613085955e604a809303e955de006800f01e555d602f83ecaae718541335571813e07d2ab7c1b501a555b60f4833c9aab14042828d54aa7705b4a9d8340aad7010c41080d2aad3005c1f655678aae150465f55658c2a0992ab1c6250c4e331aab0c2d923dd25ae28084fd15ad259e4b589670b7d2b561628ad4913b088c44e555f84463cc2a1bc129286d2fce06d8bf2aabb16bc2da866a82d30cf419d81692511399e1bb8e6706f1065e0cb8266836315840d85523aa462b94aadc501189d4af60c18381257955661ec84deaaaf182c321555585a60de2aa9c20f04260ceaaa8c6150f81553e3be87770ea9553638b873aaa97182c3224daf8cca36baaa4c4eb15b93a168bd8e8522e1551e84484a920ed5516aa28c270a0a2b92aa2c5070a062b5aaa1d53b280d5506021814eaa7f138c26f816b07d954f61da83b109bd54ee10983b50d5e16fa48ac911122a16fa4bec97b12fa16faa94c3f100c60d02622c4eb0a063112a0ed41d15a2051455b55278c961392a91c50709fe2b82a90c1910945547607981f4a80b1394a0284deaa33026c13355179aba1ae465c55119b061ae466353b99a62143c6bd4e3d9c7a4ee471f550f8a7207a427347ef828605045c2473d8e2a06140d8c73d0fde06c2a86c6bb0279542e6f090c6a5631e2c35a92b0aa131ccc41655058772113aa80c56b26d953e60588b72a9ef007c00c80f2a99338fc61054b385a64912a42c16d068151e60a08143173d50ee3bb87810e1150760a0814316e1225644a858e8e170d6c38546e3873a1b8c416889ca813141c2828d589d873b0c6a9850f1b4d50160b384a2a803105422653c983d20d029e3c15b1c1d4e961dc855f089d230645d88c0a6f7159c29b5377882a308297cc82706494bb6914816ea56315743a1529d87b219aa93dd15b1fda3f9421a8fe68e631cc444c52639f363e3c21e8f06a45717941eb521d8336064c251520182da0cfa7e7cef51f9e0ffc7ea40fda40203f2759ceb31d5948568e39021086e46b28ffd3ff09453e268ff8f8907ea3e028ffc40307fa46428fdc40322e1472ea7c8f1f05e23d52866c77d0eee53223f3c78f0fcd000600083ba9b3b369c5b584f51b39403603082309f1749441a04eef808201fa772c05709cd3b7631286271a6d3b467688b6b0a02369a76cc06525113a9e0308ea69da3141c27f8b649d9b3e2c7ce83f71f053b261a0835e9d87142c2868d589d7f1404a024ebd95c23ae62798adc9d67143427d8c409d5b2b9462784f51889231621a88c49d4f0cb41184ea38a122b5a74fcc0d0c462ffa74dc3c70821) (q (ReplayFast.packedGroup 6 0x5446a869510982f0e3460b4927924e248c01457178bee091ab8ad4032b415c4e3c0962b067d5c46307842ea5db4bb40fa570f8b7216ac324570d84de3f5ab85d6cf061d5c26ab6942d061d5a3eb47912905e241e2a1cc5d30b8e453a80cc4a90982406205bc035043e50e405b53fda7fa314c3148dacae0f5c1c6b884ef16895c1e276850716795c162dc85ab0c815c0e2db85a90c81596e108965aae03386476c9200adff1bac19e563bac7643ec1389004adfb088c5fc56fb8066069c05e5547aa8e130c25691a2adf3181c31856f78132493ab7ac8a928795bce2eb9444ade30ad423e56ef808a0332b76c205038d5bae0c882070ad2071ab74c0db27b15b9e37484dead930d741d246678cce1e1a0ccc1992d915a7e01e969e9c23027421644c99d0e39f42648e10adcb176436656e38baa1902b70c35b03e55b7e1a192baadbb0d5c95d56d983364dd425096d8adb7066cb6cc72b06f15b5e76b84b71d515b563749274ada702146e156d19146529ab67c5ab0b7a1b32b66c5d907795abe1d985d52d5d5b2e2628e26ad93065401456b1897a5ac2b63c4c1097a12ac750851d1d395b1624b86ed2a7d4e2e948938aacd759ac2df56c383de139ab60c1eb0a714dd60cd9374ad7f1c8c39385bead7b004c012814e9043003c41056bb8c463aa2b5cc2991db1000e2c1857f00055adea2c8dc6ad6b07a427156b3898a36cab58c4c51c455abe30785bead5b00dcb4c885507755aae34087868c13160c2bf80910c12107ab54c5830afe16042be8d9507b23622b53c5ad0c895a963cf96a38dd21c22b50c019029d52a69e38e2aa4af0a0492b44198132010ca544003909e1eb442c88410832000c1dd56998b0615fcb4c569f813200a2b4ec7ad07a15a6e2c1857f0c0a105aa2cc5830b025162b4cc08d0831061e02883d0811f487c0478259030e1eaab4bc6050839595606f9654ad2b1afc3628daead271bac3c354e78146539ab45c0652d1552ee00894baad23004c01080cea3cf479c119568f86060bcc82450f5a1ea43e41ff8f3aa9f302cca7c568d95fe01c4535568b8bde0fb2b44c07700ea287ab43c6f109c95a169cf82deaa2f5434a8b4f499e920fd47a35683a11e41dc2199082aa1b1ad4a8656818d561a9c3c3567f8dda1e1c35584e6906b0b1441a567d83ee07e451348c191824b5ab3dcb2b00e22a12350c6a10d3e1e1ab3cc7150a8e1cea435c1f910d559de0a4814b01d94d0e06f9342aceb195c11188d0ace71b9c37285beab3b18e4ace56718f460d740f9566fa9ca48d4a6942c7858e0c8ab36c71f0e361dec25986c5280a0f7c06a44238846118a409c5f70f22036c93e88131c71527e206949eacd7008421756698d7e12cab33c6e909c9126e24d8538accb195406d9384acc316b42da9660acc7168c2d3953f280a5986251801907d9597e2f58786acbb037cb2b44c78bae4842257c4af098e474ab2dc20f0555596696d82aaa72b4e541a056578caa19e44098296ac8f092cb2356558cae4e4cb228296a883160c1cf865728820a5a3ebc7d7028d52ae2ea94ab0c85594e351849cac4b58948d756518b4616b4321564f83d6071ab26c047077d592e30b8428ac9318343214f8b82da386491b8ed91f15591e9ce93932c8b21a440c404f809e38a2b21c28529e557ee20a86530f1a188c2a587150ce622dc41e88690a3657b60ea8452aac3538473a8578aa0317e433b49718b8a25c2153c615054d510e33f95faa78f0704af6537b8e3e4dea1a6c34d278d4de632b937889331bb424c53e78e4a5582967c71f2a01480637a92009db317bc76c47f38b061fca772c39f288529e61cf8a789d7b4f9c9674eb380b63b92702c45d1c093ab67568eb31d79392e72583baa16342c411c915ca1e758d48795641ab060a2ab1fc521033958f6274850115b925f62df891512fa13d44b9563b84fe09cc7e6563993ea121c500563584fa58d2b1bc6130851575eaeb9020ac6b09fc1398fcaac6742f411c9186aa7754ec91b5631813e0db4098819cac5f55f423c5319870a2f9268dcc351a360e145e4508b87b23862471c8e32632130c254908aac5b3fd413890f0a437010490d43c38bae0f0ab15c0592be1082e08c820aac5358640d3961cac4f09ec1378fb704723f52b12d1d3096e4252b11c26f04f63f32b10d0b7047245bab0fd1af0472432ab0ed02d047241d2b0ccfbf0472400ab09d0c50472469a105c6830415583eafb96049e333c1412195e91e3257fc0d3823720653cbe7978243046e435a97bc07725ed17a62f4822cabbf13a45ab52e18c124b8445e420b8572082a9a5c795269619e2ae6c6c71aa90a9e2f482a684175864105877d0eee5874ae655498a0a5522ae6d60f0416584c08a82b32b9a577caa295f7abee5762b0ec6c70ea9586e13d8fd6ac27584cb0cd5df1e493cceb0c823f046a3ccab0ccf65046e42d2b0acfed04e243aab09c20b2c26583cb0a87812b9e585e2399522ac2b0454aec95df2bed584e14e95cd8efa1ddc30a95652b9a065ab07c20b2bbe5812aecc27f2bb15816b0290d9046e3e6ab02c24304723cca7e7d58904f609bc7e7420b8f02583c3bb957d2a96169c2b3960508da082c2d18dfb280a573c6a4560f8f02573cb0756118bce1174335560fac0a3552b06d4032a953bfe77f83f71e0d582e20283f92379) (ReplayFast.packedGroup 6 0x5dee305860d0f0d5476abc951caa770f7c37a953aaef31a8c36a5777a8f22b2c0a28b0aaeeb1e5c38755c1ab8230c2a3ec5a528f95dce09a9236aee314046cb576f82ce51c2bb6c6a309455dae04d809d0c395da63c087770e1d5d9e35f86c50b7d5c763d1971caecb5d9483084c120d95d9626184c522e55d8e0b384e2aec31ba437a835ea9af1e74a6b573da0f212f483954f98986130484b54cf84ce098c30c8378a96317ac37483f0a90b04ac70e54718dd2138a9e5d075276b13148d7520d86c6429a05cc08d0171448e0618820a2430d8ca588258a23f51c490688bca23b1d44a2250df8ea25b8a7a6c7970eaa1dec2594e61877e533c1de4ce38e7621469598674906720cc03a8077143520ce525807115ad1ed637a9484894b1474ab6449387060b149e588332769109ea7c8f4d0886449421382392145109e24983f31e9a110cbb18f47081a447489285df094a4484268843d223e109c2168451079e214c408846908ce1114891861f014e5d8416097650515109eb9e8f4d08865d8c7a384a522421ed421e911f076639842d685b921be109c42890a326e212b48248ce3053e48a286fc43d08863d3488f90df085653e600784431e9a1ed4bb18f471cc25cf49549254a1bf3d34221843d223e186c86f97631e8e124c206911d094a448426891250bbe0fcc30f80a729f15cf67a6844309260fccbb18f47224a103488e84a5224213442ef8445224610f488f861f014e149405094e70856437ca7cc45108ce11a4a7c83ce894b110c7a687b51cc21114891843d223e147489993ff094a5cf42a144a59e9a110c21e911f088a448c73087b50a3a124cbb18f47255212942178429001e11a403e44a588863d343da97631e8e398421e911f088a448c28e913303ea4ffc7fe94e70926103430f80a70b5a16d430b84a51c32136c977878705560464345931caecb186c05182990a865d74bac575f846e428aa7cc85310223894146931d85160b023dac4431e9a1ed442890a300ca0164208849290a3110c7a688508f6b3d3422187b523d3428c428c23922491ed68f48f4d08861ed47a38493081a447489285df0b820ea408d84452246164c1f9843d223e0a3414c976121be203c72d88510d1a4c7422894dd856a11fa98ec5df079e133c268947f224147a698e822a8f6b08dc7a68443087a447c08d84452246164c3da847f08ae4474028845109260fcc85191e9045608c4bb085dd101e21441e951e99e9a110c08d84452246164c3da847f214647a498ec1e3251217b41d0833ca3d33d34221843d223e115c88e84512ec2203c42894dd22491ed6034849308863d347308445224610f488f868308ce1a2c89287b5223a08f4851931d265a1bd491b87870a3a592a3dacf4d092601a474d449388863d34baf91e90f6a046c91f8492a6a353e452547b59e9a110cbaf87b523d3090c7a347b59e9a110c21e911f09260284730800f02324d42249d75f1e9a110c24990a3268a08f47a344939e9a110c21e911f2eb64474110844522465d74baf8e610f6a16b49758543085a1644345845b0906046c08c81f523d23d1c249880f2ec208ac122832d221d1ed6baf8f4d088610f488f975b223a0884bb2880f243e1fec2498f4700b20464040803f24ba412417e9114892721442ef83a90b8211142218f4d224610f488f802d00a25374a1784512caa18cc21590df0a3a022c72d912109261ed2bb2c4431e9a5d849b88f472ec7090cbaf57619e9a110c14682991c4a437abafc4431e9a4492baec6170a4610babadc4572d155d661bc9472aeab5a04251574f87fa0f4a899c09d08b610aa898c5232c9544ae29281b70ae13d367a6964d225641347a6843d088a090cba74f4d887a103c7a6912d04863d2a7a6c40f22563d3482682431e193d3620784451e9a44cc7a74f4da6664ce42d394bd1e9a44c425591389e9b103c7a684ab2e9b090c7aa4f4d84863d32a63d4c708ae4844006800f28da0fb289ac45707d944ae21e84452256004400f920f0b4a1764ba684c5225e388489a574dae9a12b4baa57578bb21b52895d12b2e9a10f422284ad2eaa44ccba88243225944ce1219132aeab090c898512bae9a10f422285b50b4e483c00784c5095a44ac217824322661474898512ba2561a8c897574d887a11149fa8f4f1e965d349038011095a3d34ba9c6a32ea31474251574f877a335c1df85a51e9e3d2c00794cf1c423d32ba6c4c51ea95d2e17982ff0606411aba4d74905e20bf488d5749a0da0bac82847f182b61fc41a6574783f202c49cc52238caa488c95b57458b4a16d436a5743a89a070aba0c5a726715cfe04681ad087602f2721ce4305d6487c3fd925cae7b16d425153a78b124e9ab9dd39f05c952863c694a0ae73157c95e57378b4e1902b9ac29f251153a626e83f0820b0a64a74883e81ff03fc0e88104a6ab03749aa845490ff163c43f851a86d31d9c1b457338e424ae2ad3c78d2b4d5cc63d1820907495cbe3d196c8ae5b168c2d786d49cdb08b411585ad1cd95cae1c688ceae531e8c0f95349a6924cdab70c7a32dc15c9e3448646a60b1e54982441983224b3c2b59281038e10640e451ff81e25a048ff557184c6026cab857258446036c32a88d12e474df4081572186ae4802b8fc35d0d8e1c32b8ec35b0dd61c3ab8dc51f09395c661a783550279))) (q (ReplayFast.packedGroup 6 0x56c162836906450d1e109835d061d0c4e109820f2f960c4c4c48987068e0b1409f904483db084c10881ed06ea07841bb8773074a26de48b835d0a0e26520f6c21304225f242de85ab130e4c3c1ba81e103d607b44db8a070daa084cba44a07802648ca4dbc98704260094009814d2e951d0e0cd89b68cc7198c15547418e861d7c3a04a0186ae07ca4fec77b0eea5e941bc49f98282050c5cb49f186f20dd44f6c6190f8127a60e089e781324dca4f2c67f0d0a1a824f0c6e70be127760f2964e939f242c03a89ce806300c472949d3898212ac8cf49cd897a12ec25391a4939315242b085551b4926de10982110e560df207ec1fb0ab202c407e49538a7214cc38f8578928325047b483ff22dd25061fc83f71ee524f610093989273542c6f083ff217d24d63cf870892633d6c1fb8f62925b078c1d24929abb253ea493c77d0ead248620290fc923b455c7f4490f8ef61d5a484d1a7200610ec8cc48ff9cf6404c8ce843d200d23ae7f784331fe122766e7917b22e210cc8c248678f225d1a3f9c45108fd16ee0f784628b6f0b4c18645b18f4e07ca2d4c869107a1054af69366876b0e2498943b183c20dea00ed59b1115005600e80152f2a23aa00ec3b1076a005427081e3003a54f43ba859512690ece1a2889c875f1c843ab4027895a467a00ac01d0b7616a42db85b10fe60ecc49689f1002a507c48440158766254c2db85b10b5216ec496801d004e0ebc00a83b5029e05048429073090f129c83843b3803a1684be94023a60a22da00ec86711fe5f4c1d98477003a008c00a82bb019d0ece43388ff13da243c43388ff003a008c00a8473019a07049e194ff08ca5c0c1d783b52a8e27941d98a070c4628021d9c3b3076a121c20a89e7098641f2487c86711fe13bc4db4867803a16ec2d483af076a5e5443381c1121e53fc36688e2921f5e544f0486790ce0072484c50713f1219e01180152935007600e886711d714044e64867803a5e543f9c58d0b7616a42db85b12fa64982080c0e708c500764f4890f0b7616a42db85b1003a5e54080401d803a27e449e89c9121211c44e989dc803b16ec013801d0b52008c2db85b1002a0ec41d983b50a0e140c49689212a7a138448e84710db21dec3c081e903de0e7449c84730a72118c3c888eb126224a4bd48927082a0374329936b10ce1dc438a87f3128127a6be989f1126b5e545068507126927964f4862313c9279e1d783b107660ed44f3490f921e11c44f6490f921e27b627791b4921f13bc2398465004e0074011801507660ed44758927125227b4a7f9797121e24c4058848713eb105480549ed803a00540138023124e24e426783af076a2504b8191a30c46053caa349e193c2141c27f893493c32834280893c93a75c0c2dd85a9075e0ed428386cd142e5f5c50949cd89fe24f24e4d7951392141c28289cc93935e5449e8503124123fe2dd85a90b6e16c4bec89f1020304044a988ff08e22724282892c91ff53fc4fe93c313da1c544e9853b0b7616a42db83af0b620ecc1da89f52e06188c3c695d10d6259e446b892d107a58e428b84a923350406bec89f10b7616a42db85b1125a14144e4847113ea11cc47f89d3020211944f0410183f202c432980dd294204044fe87cb2f2e218c4f6841526d55f662dd85a90b6e16c493057d78c465742bead181095245cab1cc5010a0a27c44e493c308ca27b44e9841513c14d660fe80712e49470606e9358a36b13ac49051a3a78611c42329703236a24c41d783b5082a27942438623202e10dc8d151b5875e0ecc1da91b50c4658e48058443232946d61d883b3076a470426891b4afa713a42778934a4c314044964a05895a130c8b549e7a32a13448c649b7804e00740118015124d256e20a9260923b0ec41da9795280e247428389b68fe70ec41da84e103de0ecca9e878108c607a43bd853902b25e54a038027003a008c00a89091262247449e8929073a13fc2818935124211c4a7f84731272243c49388eb0ca6061420a81f901ba1fca484c3b1076a13840f783b32a7a1e0423181e90ef614e4bca8027002a141c2808505140a279c50689cd29fe11cc0a7895b13ba24240a080b1082a3eb2be8c2b701015f3e0f68786af9b0c2c0a657cb8dd60ceabe4c18f06e95b4645e8435243e5b42be3c5810afe1252005c00b10ba107abe2c6890c815f0e30284350c5923162e588c4af8315e446e57bf8ef61d52bdec0b301fd5eee29f8e3caf73036c1008100af6f12ac28c48659c7e1054432885f08995ed610093dba7b6163abd9c6890515076e1c381daaf2f159cbcb57b1ae965d22bcfd79f03854d063c89340af5f1f44447858ea683037432985f726815eb61978230af5708049a557a98b0624a2affc2432bfd5e9e30f86788e7f189439f57a583c20e92bd1c82728215e8679787392bd15e7e0c782e4af3b0814972579b8fa6040abccc35d25753bd677a8efaaf2f0ecc1da94f4af2b1ba4a9e5793828a1aec0d853c38ad24f0abc8c7d301fd5e3e0588490a82b07a40f181c6a20b09bc13e9104a78706449e1537da82a4df49ce51e581e24792bc6c62326955e2e2b08bc4af131754322578785fe5d22bc2cad10a162ff2bc1c7870a525d52bc0c74f0e921e1abbfc6c90e1953b622b94eca67f156c0fd933eaefb17ac3749454a92b0ec41ef949528e1) (q (ReplayFast.packedGroup 6 0x267e109821111e60e0c1c7899791ee5f2447642198036004c03e82bb01ca084c10789970432241448385f71e623d4411182eb11ea5b74479499781ca084c1078937127617dc7988f5104460bac48d96dd1231086600d801300fa4aec2de8213004a16ac10781fd04320d7c36787b5069a04f44cac4fb133d086615d96dd0432262a4c8d5970515262eb6795e684330394109820f042208644c5898f132226cc1118f2313270d8c790499181ca17dcb9289b4931f084c1088a169317039410789c1138626ac2fb955e9313283c48183691266262c038897b057626224c5c21304220e441c3898a9313283c1b4898f1342256c505801b0026282403e89891265263e109821107060e3c4c5c9bf2f9225524c4c20f01ca084c2fb84fb1e6227bc11187b51361261e03e833a83db0ac423f40e583da0acc072495bace2256a4afc5f70cf520de1078211106d256e109835d2d7a0c324a2c90d0a1a256241bc8372bf209d4aed4939927225144b2838b129525161bf8381128524e64b0899b070a251a48bc91712c2266c1c389a6922f245c1c1838d12c9245e4c2837f138923eea58870e8677083caf440e583da0cec07294dc91e342d411c916291cf084449443479816231a072c1ed068e0ad415680e4906f083c3f4d5ff1de51cfe113834d82a65e1a15bc01b002601f2072c0e50b720cec010842d0b565a4432282b70e7e1fa4a7f883711ce250c059834c91cf0cec05881f9069a25bc4bb865301ba1054633483791de23b405a834d8c4e0d323f4c5ab0026159c90788dc869b08441a6473f8b7216ac3229691004210b448289e312fe02cc2de80250b560844009920f11ba58ec254856713fe128c4fa42b784220adc482897f142a02cc314834c856f1fa415b833b0426084441b88fb1216194c3c685e1116e22bc41e88bb11ce23b4be488f70aba0e1c39f48e78f1a158c4ad83910e7e24043a188f6906f0844059834d9fae09bc7fb42b78fd20cec2de85ab0b7216cc477896f130a03743c69413116e1f4c5d0891481cb16e419d8021085a0adc07282af2cb604541a647e98c4e188c4c2434d8b7216ac322801b002611cc08c8e05242216f42d585b9041e16cc10896052bee25fc4b385f924c608dc49c434783da16ac2dc820f04220d1c15b82af0c8a25b408a81192c1d0d1e0f6833b068e0d34b4882b108f90d364e388f900360844009834d2fa20ac44b680752bb21a24a7d434d867611f21a3c8f903da1fa4acb8347129e07b42de80250b5616e410880130cda0d344ef879b106e1e444ed85a1055a083490785670c8a25b4b64963b094602bc0aa84c309523eba41bc94f03da0cec4e8865301ba084441b896d2c6a21aa41bc2ad03d90d360f6833b13a2194c33680dd04221cbc9d8970506991fa619d89d10b56004c2d085690ada27544ef920f08e22764b828653055a1e34108969112da18942f0963b115e130445d9678869b0a2c4b6434788e2276219dc0f10cd2596a189c20f06263ef411c8ff48627083c1088271059b426c11c90f0859716ac2dc94ee857b11c4040424f8c7a0a2c15e9596849b1c7c3ab42278b7a16ac36a421984260844be441ed83da257c18982178036083c009834683db245c19d8989062607b44c588e706920d3410b835d106d085e189801b041e08440098217213608dc79c87e900f9085e10b821911ce07b44c5831306762624127824d11e208e44a282cd0596089a4a2c213222d23c648b83130036083c00987e911e201f40388f26869b084c1078211221a43941a690ac8677083c189801b00260cec4af834785720d1a19dc33b06ae20de10a89868677084c107833b06721dd4496434d849e093416682cb0432085c1134313922e26dc109820f062626243da835b131e13ec4ca431383da262c189898706fe257c00d8013057201f447880710426083c1628f2304723d42189c9b7068607b44c5835d06ae245c4c48313128a0e144af814114190c4e4db835713120d744ca86dd122e0d0c18981ed1316083c108883712be264415f89930f2217dc38188bf104a0d341b195db1e7e0434b134991906e373c4cb89b706ae262448b835d132a0d0c0f6898b140e04e428689910ada5a440e54837802a373c4cb8205033e1e744db891706ba265417385bd003616ac2dc85b30422004c13682b905760e64478807d0832264cb35883700e217dc7c7921f117a3cfa6e7c9b7122e0d744ca81ed1316084c00d821100260e1c4af82b9057623c403e899300e217dc50bcf3f06c63d424dbc1ed1316084c4db8987061e0c34509899707122514b3896ce94275e74b5e49b783da262c1c08383128a5e744cb431384261ac418982e9061e261a189c313136e261a503c91702b6006c1088013140d283648b815b132a07b44c5801b0422004c15c8a0791e201f4038898d0fb620941a6941106c608e479f498d83fa01c40be431385fe0c4c4c3898d057208544af498d8626261c109801b041e004c17990a1046e01f47a243138626251400d820f002659c41a387e9932a083c10887e88627083c1088313132a0da43f4c2bf0572264c4af85f72bd243c4138810d1fe90da600d820f00260d1e03e95e886271ac41a3898703da262c48b831303ee5ce44c643138fca20bc3f48827130e07b44c58183033e00940098917029a0c4c1a1835b1312) (ReplayFast.packedGroup 6 0x26ac4cf895b136a143448d49598426006c10780130f6a239c03e895911ee0e04792835711e525663ca80e5271e4cdc2ac91f492a3084c107894911ce1ed4486895909f6254247cc2b911f126164cb828e928b08040fd82b911d9085e10b828e927f08641098a1306190a3e147897b0b7a16ac2dc85b30a022452435c1fb255d1d8e4c58910851f03f4109821104324c3c0728021041e004c125894b137e1d8c1388273127e032c47b90f31f7a036c147868913821e54435493f822a0c4a3b1c2130422086498780e50496261207ec93f01ca251415d82bf128625ec47780db138a271c40c82950ec603f44b649c785760afc47789c501ca036c4a181fb2f3527162de85ab0b7216cc038891493731c7c95c4945927e084c1088219261e006c0098945057226e44df895514120da41c089a112b601f44d38a0b0bee3cfa4a2c2130422086498780e5051a0b044bf82090caa4b944a28939131125161a180e512b60d5c4888981128a258a4dcc2130422086498780e5057226e44e088f70caa1e5495b9291115a5e9c4cb49b98036004c03e820f0422269c7908f39136f08e44c749a7841e0844aed499f92920e044cc4997857208444c8424f8422093c10c49938422086431e8990927f084c1088219261e24fc4df826d0426084410c930f1312261649c895b123e14344e1493f927e25f61c28988927f24fc13682130422086498780e5057e255c32a89891272256cafe8357121a25641a18949128b088c0ad86dd2b5924fe13682130422086498780210026032c48b895511da24fc49c895b12892576108961a927f08447e580b3129d236632a879511b24ada48bc211070a3f2c05780b511f1242e87981152d2121462c0857f13d51d0e10781192bd10d3679582391f1d089e01b943c800b1a740028228843303941098025041e084400982190572089c3a18851130a088c3c6890b2f920ddc4a18713105a0d344b0838f027e0534815490b844e086415c8851130a1e3407287430446084c10789650e2e20b448b8961058a4282416c0e5044619541cf820f12b6260448885f70dba5044720882c90a31d0c2d585b904320afc15c864301ca083c1088223121603943a18219057216ac2dc82bf0c86088c108820f1f6e043415e960504ee576a3a1c0e5044e19542d585b904320afc15c86430426083c108895d0e865f2449f89af129226e44b1854f07221e3431290bd047221424aec2270b5616e410c82bf0572190c4be89b912c62574312898692fb086415c8213041e1ed44be891112e6239c4c5c4fb1301239e109820f11cd26261078211059925f62d585b904320afc15c8643042225f410c82b90426245c4ad83572e15261e107821121e642f408682371ee9089e2d585b904320afc15c864301ca084450a897f044e088c4d9893f13820e1c4bed0f3021a0cea49fc213041e08441bb83750ef64f22113c213041e084411389c12f92255c1c8890ba13609cc85e422781ca083c108824b070e426a10cc0e50426083c10c8989044e0aec4be890b142a080449f807109ea5c944fd87b5137125f615b8227057608644c4897d0426084419d898713460e0c1c789c12f92255a4c3c95b1422143449b485190a24f424bec2191312089c15b897d130e039432a88e903fe5e3447c49878aae23e24bec0e50f1e083c100938f266e4f4ca0c853b0ee2029cbd093988ee3039406d865504220a2c30f8679116e1f4c5d0892f121a18861028620844f039414682c10432262407282130036083c0098771044e0d3403e833b12fa258c1118f2305d625844ad850d130125f600a85bd042616ac2dc820f0b661ed44be48e786b65f2a113c01b0026261c3b887a701ca006c00988e7122e01f41138a01057a088c4aec9b9070e26aa15ec20f042209bc79042278042084400980cb044e3bd41c382bc91cf03941098021041e084400997c906ee0dd4065877b03d23edc1a088e7044626e2473c0e50722088c4a44771842608443b888ef1216239c1c88387132d1dc6038834d11ce1dc449f48e780d20cea3b8c391070e243410982112f92247a39fc20f042209bcaed434d8b7a16ac2dc85b312290af64a580af11ed089e4c2890b00420844009873e843303941468219044e0b044c282bd08e2273c1a6473f819625740578ef4869b5a44b8788e6844f086448585ab0b72084400982bb142a190414580a7056e483c1138071127d089e07280db0b7a084c012820f002603fc3e592911c7226e43da96dd25c6089c0a995ee843308641b442bd8036004c15e421981ca00841078211002608641a680cb0e7e0e441c68fb7128e088cb6e89488e7f08641a68943071e25844ad898a869b0864072839f0426006c107821100265f24b48970f122e32dcb6e895b00fa0d341c388ef12ee258c488898101b615fc0c4822300e207f44c987f0869b23dc4b2891f00e2239a10cc219069a256c4cf80710e7e24621a6c21905760d34b6e96cf01ca0e7c1078771120a23a448388f50caa1e342fb82230dba504486d8e412a111dc6072839f041e036c03889371276246c32a878d0bee088c36e8e3921b6390440b87330ee10d3610c85bd0b561b3c4cf80711232084c01280130699091e1118e39100e091a10cc2bb2576039410c895b06b6267c39f8919134626640fe97248e7f084c01280130e7d))))) (q (q (q (ReplayFast.packedGroup 6 0xee47e690fb087a43da128c15d049e25b42dc85ab042e19b43228213042208649878965004a03f410180e50b7a16cc0098251039e14ec2b5920f12ee38f44b7846912ce0ee4129d127084e3f72128c11501f9093e10b866d02ba03f407285ab0b72093c1258645022a0844b1a895c849f085c336815d01fa084c1088219261e16ac2dc86451376189c08a826f12b9085e07e811501fa046410b815d106e25fa10bc2bf01f9073e0e581c923e62374999875a82bb0ae407ec1cf043203f43cc802501ca006c00982bb02ba23bc1bf88f3140201f447a82230e7e0af20aec025043203f43cc820508325e7415d81cf01ca083c1088217049e088c0ae96911f6d05764c089770afe062407280db073e006c009807d02ba2442127c213041e093c4c089630f6a25cc27d8910849f0dfc072824b0036083c108801300fa093c500891b00e226dc790424f8426083c1af813d12321ed44ca421781fa009415d81cf0036004c4ad96e100fa085c4b1837f1331085e0728213041e088c10b896112220b140388f22842f0394125837f051e24620e7c0fd0347084c1088219261e068c4e182bb12b6259410a899a8347084c1088219261e068c48f40fb80e203ea0d1c0250426084410c930f0a1a53fc4df40fd81fa05520b0c0b30c4e22e20aac0e50426084410c930f11ee036c4e08155135638e440c87d31742247a0aac0250426084410c930f041e1ed4b7088f881fb0864012879d040a106400d801301fa28044ad807d02c2055447a891b049e26d20aac0e50caa0e7c1118155120223a4483857f0e3250fa0aac0e50446195406d88d110321f4c0aa8ba11275058600d801300fa03941cf890513fe24dc4d98a1101b615fc0c4815d83fa1fc41b1828e81fb0094109820f01fa05740b089b30f6a5b844f98a1109f624da0b0c0e50426006c10780130345057607e80e50426006c107801302ba058447a81a3858a088c853824300fa3c8a0b0c0250426083c3da96e111fa241c27d88e882bb009410c82052f3a1e7420c80fd02ba1be41af801b002601f41278213041e1ed4428879101ca19541cf892f125617dc38c86db2449057601282190f3a081420c816102ba07f449d80252dc2246a0aec02504321e74102841902c2068c07280db073e084c1078a03136a15fc0c487b513ee24ec0ae93bb1741068e01282190f3a081420c816101ca5b844d789ad0f7653fc4d84161802a039406d85bd0b6616ac2dc966b04320094bce8343058a068c16280e5073e084c1078211044638e47189099214a205440c825304a20d9410e821b0756209c0ef832102c2057c37086df2549068e07280db04320094bce8343039e088c71c8829063d055640980e481fb039447980db13460864012979d0686239c481899881971e5449e4025804a1d0c1b480258426084410c930f019603f40aa8939004a251cbc382b90b421d444c841558426084410c930f0196252c07285ab0b72055415c82bf128656dc3229635049625720aac0cb11da084c1088219261e252c07e80e5041e5b7415b89490ee22432065c0fd0426084410c930f01ca083c0d1821711ee032c48282b706760e0447996dd12b623d448382230bee483484f4025804a004c0aa40cb842e264c06542178572032e07e80cb06260afc10b846d12dd0c4e07e82192b6e084c108930f01ca083c48a831312723edc11196dd13552456072824b12f9085e4b6821304220864987896501ca16ac2dc86450f9a25dc2a68e3c8197068c109821104324c3c0728021002623bc47b80cb042d068e0d180f506d11f363cd87cc842f092c48b41a381ca036c10c80fd0426084498792bb0686068c49c82bb042e0e044d188e7133e240e71c8815104e039411180f50036004c03e8919051e0d8cac848e7934603d400d801311ce01f448c813d049f01c412742178432084c108930f0346083c10b89ab0f6a239c47cc9bd123e13ec4e142178432084c108930f13360394012820f0026088c0aa814505d6409a0d1c0fd25760d0c0fc80e501b603d4109821104324c3c1cf801b041e004cb6e895b00fa085c4d589c3123e1b74111807102b60c946db882b0fa6077c0d180fa842f03d400d801301fa01f44ad96dd03f20394109820f03060e1410b89b512761dc61118071051e0d8c791421781ea006c00980fd00fa5b7410b896312360aec03889b3049f17dc4c7421781ea085c1b1824e851f03941078211044601c4790424f8036004c03e80e5041e08444d382231e41085e07a801b002601f407285bd042616ac2dc820f0b66085c48a82bb044624dc2fb90a6842f039406d839f04261fc40388dba81fb084c1088219261e03941cf820f01fa0a3c10b893f0572093c4df895512060d941b181f90702088c06d89a11c62256c50587f11265093e3b8828f128a15f415c824f127e085c07e82130422086498780e5073e27044ab890506ca0d8c1c080db1346256c50887f1126d1dc64c2879501ca19541478945042e187c9a5877111f2253c0d693988ee30a3c4a282b901ca195430f934b0a760a243ca85590a7e1dc4476424f849e0a3a49fc28f127e0aec4a8493f842e084c1088219261e26fc4aa89b1070224fc4d04951842e084c1088219261e25444ac89c113660e044d1893f86ae24fa4acc28f12a2251410b82130422086498782b912b2) (q (ReplayFast.packedGroup 6 0x276c3244ff18dee276a4f8c09713e2098a7f7cf2702ee40aa7eec5ed2f593f5e4de833513d616ca16ac6f502da271416a446f88de520a7e6c6c71f971e5c3aa4fbb84621e240b281f49f6f06fc0dc81f49e471c44936856e9e431a8c97d4e7f808a39fa779d175080a3daa76ed1450606414a751c74b0d4139ee231847e9c6301140674e29864e51826fdc9c5019d37de4d782329bc302640674dd3a8d61c342ea87ba9b9f04a40144dbb8222041c0fa4db78bb25de26d7cdaf143e051450c4daf8282050c51c4d77814a00a266fc12d02dd02e601a80b899b71ba4a9f4ccf937a0b82296c52d2f9d0dce1b9826a98cf1c7c0ce49a7811a269a605c19300512f0e26e8cce955702842174a17a79a4f4a50ad4fd2ad924b621087272d82118a169c2d31259284e12f94fc94231e6c2b38594941f135c28f8521141b1e0c0278e048e671e2c3b387330e0503b607682aa94170a644854a0980c201740fa4a07826a1abca68407b80ae01ec4d8c0551361280e90084a093ff007c0a9470b8dd61c2a4fec205265127ee4fd8c251836188c61449fb9dba34cc3148d5a93ef1ba43874919881a1392027c04f123127d60278cda929f013c4a74895809e22524acc04f12b1279602789e493e7013cb4249ef809e54724f5c04f2ef5278e027978293bf013cbaa49db809e5e024ecc04f25d92756027957093a7013cb9d4667809e199a4e8c04f2b71273e027967e938f013c6e949c5809e55e24e1c04f2d011a8602786a09383013c8f349bf809e5a4a388c04f0e2126f6027939e9377013c9f9473d809e1cf24dbc04f27fd26d60278cde8667013c19949b3809e4aa24d8c04f247126be02792ea8c97013c32545bf809e16fa4d6c04f24dd25de02792328f0f013c9144783809e1e1a0fac04f03e91de602781b524651626027891907d916163d096a2809f1de42c285890f06013c4bb49ab8446595240fc81f2a6902de13d80b6934f497401a881e93470a6414549a1abc6267e2748501165d266e2748b048d231a441e649998b5e1b4a027c04f047238a24cbc01f04d126565178a2b09e628ca4c9d31f0461053601f814c932348c4b9f400586c600124c7c29905060b024c5c00d2d4126262a98aaa930f13a42808b3c930b141c6bd49818aa614f46bb46998d322cfa4bfc93b198d25f62aa853d178525ee2da85a70c8925de3848d9892e7175c322496f801a52924b6c2831cfd259e25186a30e361d5a4b2c3bf077a00342d183ec8b1719a42c591fe92c7090411f926292c33edc84d82711f7924b61ab89fd24560cf43b9892c92bb1e8c49696fe92b713f42828b4092b31a1cb554957a04a09c4885495586ba57f24a8c00f24fd253e01e8cda929713fc2808afa92933b6470c494782520c240a94945a9fa0b9247cc8f902ce138249fc19b0e5653f41bc890b127b49ac9ba493baace33042a58cd8927302bc9ee49378caa23a2499c78d0c4650a2497d08520e524ae3ca867a81fb07e407e491fa96a1c2248dd63d15c213bc620491980c637da48bc0b1250524560cd872b2aa924362ab92ae9217028c30d8266920f517c21786170eb1241619786f6920703bc01449018192030c2dc48fd8d4648749734287812e0a1a47cc4df1c321bb4170446f8132011406785d70c1e11bc32248f7a5b60ac4a3948f584e617344248845100a229476a96f905ce1cbca3e48f38e3e1d52477c0952add16a62a586530b5123b63c6862327a123a62ab978c91cf011c9d448958bce597a00ac0152ecd214600a959c906f0054b4f482d802a5afa0ccc01503311e2600a87888fe30054b3647bb802a59ca3b8c0152ced1d8e00a96948ebb0054af04743802a36ba39fc01528410b5600a82d48e7b005493946e3802a4b4a370c0152615192e00a875c8b7f005495345bd802a4a4a0e6c0150399035600a80d482cb00540b245b9802a192a014c015005116ce00a85be8b33152c32986230f1a1c542d488d70e7515ee2b485a089373ab410a84778af604f21b4c43d088643021b3c23920b50d960908693295d0ceeaed95ea86431ba4a35431f9f7608e47f543138df23a8a112c78d04490b3625e89d2858f10dcb5642bd8b5e5b120afc15f058d0ade2f594e8851f1aacb8d425181325bba127c28529e108660ca849a842f1b94b3441a38812531a076c015051a0394076415d8bce37ea0aac1fb112903f62a7873c81031994aa140258b021b8a010c26f0b31006e0c595948027084400980fd04da0574344890a80270574010846f01fa006c107801308ce0204af4402182ba0aec10c80250b72008421692cf02ba0554072896d12de25dcbdd897b040e15b423b86892d22073a0aec15501fa03941078211042e057412582232135057610b81a302ba0ae40aa80fd01ca084c10782110446426c8508367058a25844ad882d0f22260210bc02502ba0ae40aa80e50426083c10b87b52dc2093c125876312e5093e07e8988842f057415c815501fa0394107821112c6092c16641a382ba0ae40aa80fd01ca25fc125898882bb03f41b4415583460554109821104324c3c15f89c1137603f42d585b9057225943228627130d03f607e8115002a0574109821104324c3c127896504a20d8c4b685b90b56085c3368645004a03f410180e50b7a16cc00981cf0a7615ac907966b12ee38f44b7846912ce) (ReplayFast.packedGroup 6 0x5a9c384467d8cfa273ab62cc1f15ae13ec6135155a2ae3f92862d0c5229e0fd48aa50c587f610048a350a980765b127dfcfb9084e42a21b4c3691f7d430686090c508763efabaad66709e151b622b946d1ce15d263d08708ae8f1e5c3ab573d881a39eab9dd4051b315ce6b6d94e6ae6f085c428571b91061e0ab87c63f2c1d5c36abd842d08561c9c852570b8416276ab81d2e311c55bfeabd975d0f055b462b581caa9270db4a4982e4ad9f2544a9356c996ce0d2468255dfad92577c5b256c989de5dc2b62c03500723eaa621cae309de310ab60c77b0ee61c22b5fd4e72db651cab5ec4e509be059cba956ada3ca11fab07c7972c1d2fa62fc85fb17d11bb636694490dd95aae69a85f71a655a9e2ea874b13d61912b50c5a32d4d5a7e91b956d12915a562da9736a5e300449785117986617dc61a504da22e0bf4175904ca22f445c1789068ad27130c2548faf086e41f2b48d12d05e24202606cc07180613d45684b7196e230341c48bfaaacf078c0e1407b802e01ea74fd5631d3d489e2f5922691db152c47647258d4a251216cc72505b11e4e3c88792925b198449649798d4a25e21d7c79d075d25761ad895c8e471ab4ab342b780c60ada10cc72304315a3e28e85a5085e007c2d384a28c7718ec31a9685802616cab40c5ed0f05002e1d5800aa92b5254b334ce38f1a338ab3fc38f2f254d363c8934cacef172cb68553baa763862970c3ab25c13e2e37a8f8a8ebb004c3ae55538aba2f9a9b5c2fd05fe417a848c4bb212143de87b973ca1231304848499f89fa267a19ec33d2aa6059219cd36b041e0ce2b39c5ad2cdb005c944566b8d5e487492856698a3a4a7ab2fc3fd228d1bb637684de85b30b641bb565b9eb2110c7b242d785ae0dd224cc2dd09320b7ab27c75b11e615c2b1ec78b0d6e1c0a7c8cac90a0a2eda4d3c43d134d3c067c88f01086a3c227c8c443086e3e42679cc79044633cab1dc09f04d5589e2a89626ac7326dc4ef56278aa615545e5401d8f1e00742c7561b8dd25dd28cfd19f0f0558569678c46ac1f1eec97587450f0557e6050842aabef2824944529383224a4aaf6ce1909e157aebc28c06a81b304c1118bf489e313c4a06496b92d62b842828c22abcf3b6479255e18e3e1e0a278c4f12bc213e462044f189e22b82a08cae70aae2b62414c22310525042af1c149029600a2949d7cf031e4a4a278cadd09e22b5aaf0d40d09e2142c56e55d9a6fe3da2aaad5552baf0904adcc23f1ee542b68568241046a42eaadbcae502822e02ad5cf7307f63daaa06cad7184613d460f481f806a207a189c3132b565032414c829268556beb668708ab3b2b642808c30929325243da559b95b230b427a8c30a15b42b411c9140ab2f004c0e481cb007e1e22acacefb04e23ce27e9c27b04de3f4aac7c1e9014a0592abcc78913b155c6af4956fabf2576c13a95feaad30c5425088e2aacf0dc409882e4aaab3d5c1219140a1cb3f8c13890e4a1df0dec0c98ccf06ed3fce87782711fe5426e84d81f4aa871754a74544181be5102a9ed79f062954767b0824322b953ee94894fa83e317140f885fcaa172bdc1118b16aa131e1c0a754fb84464d0aa78c97d1ae615245e2497d8aa225f2a74c6a10d99537604c975ca8d351a463949cf939e5a1c2d954c7a1d209c47f545f18de217c28bdc6f122f542be8578239229d520e84e823921f143c613e827321e12f8629e8be09e83520c7a05143a1ca09cc8a154b584f243c2a57c27304fa3ce2a52c2e70da143ce879827b2e19526e2d185af0d99520e1378f74a8ef0cc40b750eba1d609bc8a15469844633baa30c61904c950fe30c8782a8433be413f8f64a3e304f4580850d19813a3e8f88e8ea54f0db4953541bac6a575a8f8c43d23e13826b4583e91c12506aa0cc7b52d1638629ffd61504fe09cc7e453f9abd24fce13e9604a7bb26bc11653d584ca098c2d69568a79b1e643aa53c98d4226f418a53c38d5a0c3a9ddc6e902dd4e7e6d18d911a4a38f46485399ad1e100c8e5536b8dde0cf29b3c4d70f054c4e04f82688f271e4c3c58da88fdf1fbc55c814515d14c2e35086d2a12343dc84852cb8132118a477c04311dd45168a292caa60b5dcc92252ed89c21bda975c7bb0e114b4e4f58642a5532d9409f8be2a54f07d40968ccea52727ac39649e58baa279436a527f8baa51f432152738d424f5284dc017213549be4e192e2a4c322542c452398f461c2a84cc3d9213148ce35086d30b461bda918ca09045548ae10181c4938326bc4e05229a8ee0b82906c6ef0f05469602e82309dff469477f84052b5d47fe3cb89bea3cf53048f051b5935e08c28d2cffb20060ffc77e51a3865e1e0a47cd26b11f104de09b8028a33f4e9c37885b2a33b16d4134517b87be17c28b8c4d903e9262629e8988a2cf0f64208514582f605e478e510d9386442e4db92e2a107563c8414fad9f563ecc21a8faca1fb18a49fc4beb97d6154c5f250f78986131425f91aaa1eb22541f646ef8de61bbc2d94995a8d2265285fc1990a6d185e30b8782a16b16d437b50a58e0a1c1c3c1509f8c2216ca84dc01f02dd42662d0847ea0e326f436b4bc380c62f0a822c09b01e53cf682287010dfe4622490d0f520e2248479e507187ee0fe479f4ef3816a02cc51d494192823bcc8b35045a28a1bec8a0501393d6))) (q (ReplayFast.packedGroup 6 0x511c186412fae3a08cc19997091e4a0664c0986c10d8e1bfc73687bd0efe1ba4c0d9667280a04bc392830c8eff59c4c0c877e86670664c09830906664914b8e8d988667066479298130612601c0cc8f250f7a1bfc9998411307e267a0ccd81303320c5a117c22f2bc1066679295f500261c341199813061e366470c981b2e020194b5c822f2ada0a7c0cc8043258d0666ad88199040a0ccaafacf25302657d418b582da5ca078496f55f58f7a1c34afa963f88223552aface6d30260c3c38680471b3257d4c0d81f3288e1dcc9f84e6d853239b2acac783112a1bdaa9cc017003258fc02754c7b05a104298cc017033a28223bfc4e90efd0ec630887a3074a5d9c1d889d2a58f08fc77acef504f656525abd7470c8d1dfe5628a2b16ae38ec5ad423384661dfa7ebc1151cfd08ce96380130466604c98c830d1e4a3f5cc218d549faf1754208932d0c8e08bc2f7874b1fad4c662ea94f330814b1e11983173025234e59a85f7166d0b565a18625168d08ceaaa93191e4a531c0099813308a08cc9638043297206d40dd8d551b32282416a932c84671844127953911a60a6400b85a305a608cac22cf250bae54e4c20cce7258d531ea639812b07b07ac155498f822a263ac03d333309954e614c95392bfa0b02a63d555308a4c6613e983ca58f531c1219806822304b41724107820e04443c34f91a9fa4fc42b846ffb0263e4437f9319258e2d945b385f706962c5c1698b253092610411f8f9aa58f0d540bd83491b4e34141698d25258e36ac31282411f354c6637f877fb07a09f4aaa46ff9f22604c3bf93192e122d945b3834b0dfe17dc58b984b05a62c94a559849af3a55541c28ac8ae1305ec0bc9848a6334c645b28b6706961bfc2fb8b1730960c24b84584b847e3e7298cc355069234141698d25258e36ac1c39554a58f5e7498c95548eff4b1c5b28f9116ce17dc792955504de09ec874877f1fd54d0603881fd26815c269228d98a58f612cb8485d52aaa09bca7992c6b09b35546cc8411248a1ef2c25d813062e5c263238f251f22604ca928d551b321044c0d822f09ae5784b84584786962c5ac20cb650c4a2da2c1dcdab09f6366abbfd00d09c945163a2874b233e36627c8cf91228a2ccc275983f16a94516c09870d308a1b1c7c8977f308e2d94b388b690c4a60ea7c8d8130e1a1b1c951984130264514aaa83912ce23e42c24c2411e3545168a2984788223c94b8e87bca28b604cc22914526661c32c22c70d30871b1c3235841b0261c3436384ef1b3660fe3d189f6b07b458c1218f64b0772da456485611682483c2bc80b5008a40729c0c0ff27022632c1cc2b51db160d610a813cb027604ca919813042a60d4584983789fe04f2c1ad813042a60ce283813cb0630744474582f8baa25ec369582d88d20fc2c15d53705d160a604b9827853a55ca011c0230ced60965688071148d608e37182c0b0431ba448d58138f46604c38692c52e3a3c943de91b5082200349034929847e24a2c0fc7bd201a599ac0dd2370f7a137c27085ed2019604e4b5981b042a604ac0dd81b12d524c62018930b0370854c0d581d8f3e3c94962971d056a4f72c0ccf25258a6062c0dc4fd0a0a2c22c0cc7a32e3a0acc9ee58178c4a19dab43d70104563b64116816b2d0d6056b8c8ae506a22b42c09ccb30a022bfac08c34f068a2b4ac07cf5704fa3d925fccad106922fe2c06c12d05c5602eb98972901a16026170926b2edd601e7ab827b1df158a687b8578a64758a4b10511593a60b942d395a0a1ef4c8c0e54c0b98160dda7ffc10d2fcd302e1bc825f18152f864e4855317c1205e17891148fc3036c1118291102e1f82497c4ad232a10f47ff44878d8e5b047e64027a10a009c25f8486804f4214013892e8e5b1c1c350872ca123424487b5805897612f4b0f5803ab7a461ac00c9452ad95ffebff91d3095a4252bffc4ab098a421a818c4ab098a40c2bfec4e90a022d6abfdcd9b09de2da2bfcd2f32fef00fc0de81b713e958d65ed84ef159143ceb1a90f2afeb08e48c15737828a050c560472d8e5a4292084c10922a9432611c90c88bcf5cdc2f3960eae1f18e4b8757f3a2d645cabf8c4ab1ffd45ae26084ab22d55fbe4c38d6d09de2d02800d7ef200206ac7d557ef835a069c83957eda152087aab3c1e92acd5fae3078542afd3066429c57e7807a254406757e585fa3b52995c5a326555f8e171955d138d5b161aa8349182945ee1a48d0aa2af45ec06a51558f0e054a7f3c7a10f361b4248ed157123a45542198fe6988b3114b6257e1984e17dc6124fad9f5a420e841843d088641babefc5d513d61d1432157dd94ea287c27a8a7099ab337458584f519a95f6e3098428afb316d421457d79c4216d4ba857d38a5a58e2be8ccc10a162c02be5d58b025b04c409681f4ad5704f42fd85f719695776aee96aaaf77300c2778ad0af5b168c2d797850da95ea6309842eaf4f4964bd2c7d528255e865a18d6f09f635fabcfc76328755e6e2fc8e2caf2f175435f80130e86583aaf0c79d2bc1185eaae86a08c27184c30b571baaf65c6abcac51d093d5e4ea3e96e2af1b080c9945787ae8a5b8abc2c7472d815e0e4df91b4af03085c371960eaef7004c2df577998365dce618850b15b15dc630c8615214950ce1819432aecf1bac4f5548f8b46523a4e7c6470f2e) (q (ReplayFast.packedGroup 6 0xc14b148019222958a61ab8305222a007cc325601b16658a29b3c2ad2916104476c897f06ba0d5c1d182b907420a14144826d30f20c14b00969531661194b8a909d09634bd428f93670961427686a961f0f6662ac851909cb16711fca7083dd07b2117c4ec5601802618fc31c87492c22467c6cc86392c221194a7f86390c7e004c44a919f10a20fc44c59886a1ab12a426095d3046e4352a25c0a50b71433e7c68237219d42de2e8944b043d428e2558239234135de23f83dd08be115c6bb509da14642dc861960121395f4e27685071609344e6898507163d45c68b8878109ae49ba8b8c9eb2c2249bcbe99170b163004c31f80d50ead62be35693f086e307d41b8980cb15b069c80d58ab8ba617442e391aea2af1df48ab58a9ab3211f24bfc5a112fd273616e89f305be04b4230955c8963270c97444af895e12c2166c9cd059912c68d084b1235d12d68ec91a7096a4732c53c30502a145a621d844122d1336666c8cbf0a7a3302c52c7753101628e3de84e50eea19f28e7c3e308f146aea7e956d31450b3616691ab0952473ac51c37706ea1aac90e58a18bee19dac4fd1a7203610dc8e1589d8bee49f2a78d4f10a8a157c5ef589b832214cac1ecbe70a8e2f7a16cc01305b20dd4371983cabcb1c844f95099925211fa4bfd48b12fe0d7484c50cb9f0608dc8655099857242621edc3db082142666aa90991b314a4e1169231045617a42f687230b5e4a4c00680192bc9626676c822d246217a42f681e903d65f4c2734cd98aa2151466c5897a63e08aa1edc3db08fd426684c8410b12b3e2c6cc5891b12255b24bfc97f06be0ae46aa8d99211611fa4bfc2ad0746522c009835b12fe624e31f98058c724baa4bfd48f045a601249dc97f127615446705805b00a3cbac48d4fd24a11c8e11692310e4626bac44c2eb05fe61ceba69138add30e7cb74548bb1121754c3983a10746623c2ca94810ea2522ac47c7050b4227ac86f588d816203faa50c6532941622e6638b97071232aac44c2b925e261fc15683a330e66224b6e8e330b4210342328e1911c6127c93785672e2962261d182b930e60a142d097f925e261e4c3ad87506bd445688a89fd29fa15dac43d55d2791621641d8398a143621482690a1310d621682682fd3109428617882392141621e11c902ab10b0bacc41c239204d2eb65f38383175962063bd8781233d2aae3078aaab0e761ccc3fc2b9010961cec39840d30fb38641ad8d98b0e761cc9a2587b92521ef48f258738232103400983a130e600fc4da895125e638cc0f59671032211fcb8884630f02549c6cc58738232004cc39835d08fe61ec2ea948d0d861d0c31c9144b0f70a14c3cc315142a238ac3bc4e11b31285650a9446b0e70d7c1d1811925e211fcc3998758e121b943749702b0e71c14bc389eb2f2d589666984ef1611582ea1d8ccf2f61124e58b8b5516d22c942498b5ca38f10dc22191c697cb2abc0588be4a96705b437a94b3280d4c460dd8dfaa49706fc0dc89eea01712dc21a84432015464e925862c98cf08b44d78721045a08ac91889af002e0064633435397fe30d41a98ad89d9b58949889087096a41d21ffcecd2c16464c1ff91ae932f18641b7899713a561c64168538b0df29540588b7c9273080449c578bac4e5e2c6be586d884215c2c35c04f03ea16240758028a59b04a44e34ef39de64b32a62c3e907d616b4a625351a6a23c1c2008efca6a3100c20390029de73bcc9a858698a0a619e2818b44b0cb03cc096586388b607d2c30d6db0add2fce92c8bf302053d06a578f40b0bf184c93c559982d656629e1d3c3291161763039264a597024c965584983824dcaaccc0ef2b3150fea1f84caacb7596c77c524ba4960eeaac7c1ef2b1d18ee7518745112a18ea8afd84930ba1104221915eb0bb3fb421f8fe8b0b707e45175143840207ec50c50eba1d609f48a1585996b62da42798b6eb0af2cec9bc8af0b0ab56fc28084ff1689019e0f58066af234d0cb2a8819087a5e42c29d14f04863d62c27cf25025e0ac4c299687309e3522c29c79f30a35da496289bf27b9613e792812f08220ac476c584da9464782bb1c2e5288e5d8ac25c9c5019961268a8914d088a3f92932c5cd24ca087ac22cf6706063c3ab2fc9c3093952261879489062d24c6498965f1eb15dfe70c977eb08704f427f850716114c6600c9318b08317e46295751936e270cba8583f88e25512c10cc33268230aac0ec7510c8d5b1608a96c4b03309ec784581388e20344c03d4ff0c8d5c261a58b1289b7136c88556c583820342b39c12d05c104be95d812eacb340f47d4827920d53de62038f78ac7f2f0c23155f59df2090c7f553ff8cd247940789658825f04bc9ff87a330421c3aad4c1fd26a952cebe981f4a7ff04bca9152c7ad8a2b941a58ad2a48b53ccaa582aa925319a437f477f857e034237fc0f1055506661a48cfe825f06640978d9886670a6473682d304ca59cc131412f825e0ccc792877f0d121bfa3bfc2992e0239b237fc92927fd0cce09783330b6255aa199c33330260114903831686670ccc09782b52e010cce79281990f7a58fa119d5a91a6108be0388a9683336074097c12f1b323554199819904661bfcc098f252e12606c3bf92450dea3864a59956d2aaa08bc27f8b6f070e2c9a3bfce6d0f7a10442ec9449305a) (ReplayFast.packedGroup 6 0x271e9448f2486730f6c4288285055a0ebc3ce86390c7e4b940f081e325be4bb40099271222a4bc4bc783392e26271abc7c2dd2bcd49c6b439270abcf5ec423b52ed82a221461d788511c525a541ab948f07460f6c2eb86412b4262e4976831490a30c5c9798851062e0ab4a478f2513164a229e1d853088257d288ad5e70821214631f831726724b940f18285305a0c5c15688510ef64f0c19f93071f233b642084851a5ca078c0f08285305a18fc3ce82ad075e004c7c8885129121bcc4d7833e9f231d5c18789bd2aba16bc357801308b261c42b84d778ab25e3a17dc2f905ee0bec8364d4183d6254a5cdc0131aee10421d7c3af0f524aec1ed98b9050a0a242eb86412b4227ac7c8835f317a62ec19786f52f6204f490d87e92bd262cc5cd84fb1a822aea7c8c7a9257608341448285055a62e418a85a108ca4452689c41108ca0fc21d7c0130f3618e431f92bb0b420f6c1d782ad08ca1d24204840f1f221bbc70c8d132fa632a4af446738f2219ca7c8cf91257549c633e915724e2467aa9dc12d05b938a67c8863907b6175c1568d992a76386471489489f230d7c1d7d8b907b60d5c7c883aea8df0104a718f9304723cb27c8c79d062a175c106920f050a285402082ad18ce0a24173872f04da1194c4398c106c21fa4af4839510762004a9a97fe875f62e47c8879d316216bc1d7835707b6175ca3783149f230d5cc5c8f91062a0a1450a4f9187b6175c90798b9062a1d241ab879d0c7200442b88285055a3e444a289d30d523664c62d27109bd40c6bff82392061630e9b783dab1830044023929cb17f62ec16f52edade60a14976546fa8de0b92976c60d081239ec0f581ef06f627aca2392ecb17b183491690ef31770cac4f558b9aa4a0f6a777c0591ddd39ee73d8482a1971ef48f290caa30312b42629180b16f102470c509d8026102484e847e93130a9411545479312151a73dc4091cf562d6a6885af29b162ce09e8cbd09f62c028b9d061060645cabe9d7d3027962ae02d840d1c09624e9dc85090a162d128b8c9b722e1622610381c2b103004ca518836b0cb13b451557f38f1a29e249ec93d05bd564602f80f2a4471e449115177829616e4aed516d858a5642693c76926952eb65d683811a4d151e558854715512fae5f585550ac236aa68ed16d086e45da5d5cd1d175555e60a59578afab12744714867827a318c5ce8cdd1982219c53a516ba2d65f52258c9c309615d4618296daae1f16444f586408d7b1bec35e56afabb6262ab17d695291e1754b5795a108c5589606180c9005125fe3a2874b0d8625faa78c04323c2216c0938374820f4784083984c92fb25f4a78560180e22bda0f2c1eb03ca070aa9ec45f082154e664c8410a9171e34b324d418162288c1c48a3497372e6c0588a709a2b0ca4195837186e25f3c0fa4ca9a6ce522a5deca91167235049a08d5a975332a468a8ba9177934561c783811a290d1e3c885f7068e1c0aa45c2ff27333e7411b90daa6cf0bfc79ac24304723cd2482d81b12094c8611c8f0aa1973b6411585e900ba118a5d5cbcb07062eaa84ec90308c534761c783811a39006e00d953c8f271e4c3c787951b59344e84e8782920703ac4814c9993d658443c149278e8617c2487c777124d179e09689d287ff1dd448743db87fe0f6c64c85e72f0e1c1c00987511a263a8eb17847c9a271d8cb8745e799320ffc1ed948b0bce5e1a30bc2ad0c2d179e20885d5002618e42f34c9986ba0f6a62dd3212a050f6e1ff8b050b420ffc2ea83db0da61b4431c948b05720ab4751936709050f6e1ff8b050b420f6a582c75129192736a4687510b410f6ec3283ff2916004c15c948d0d860f6c42845f187c617c24bfc9af10a12486275850516090ffe156948b18b658044bf975119325624a1d96c1291e54e468982850572120c23e83a107465d2487786e9139a24841ff939908be2f0c7a4d5db02a12486ac49689124258941f7492192423d241b184eb0a0a2c8a64cc0130c7e18e43a792ea87ff0bfc1ff4c5b855a0ae4b0095391a26522c14284832ea2316c64c948f2d2a08b4ba486e92fe6432a64cc3a30026624a62dcc5b15fe32d45359359193161e6c4495e8b0c7150cc315875b102138abf9d89125d25ec2865d0d52fe60bfc865421984320b72b00d6012a72344c4bf948b0b221194208835f0e1252c4b12c00d0032054cc3a499bac4a14044cd560192fe5d44a9c948b00260a24208943b2e1e0e8415c9600aea354e4689835eaa730ab4a9c8d13050a0d6cba88d48b0cb0ae42415629853e0cb4aedc1bd036e07d2a9cc2ad06b6344c4bf948b050a576c208962908ca164ca9c575f8f6a624491b5539a91e5a54a9c85692ea20fc424e800d0032054c47157519f1646ac91b5539a91e15dc0a894fd1f160fc4a9c88e2ac5315bca7e9894abb7522c009863f0c721d243a786ef0f064d9eb088410a5270bf417f907893ff003c4ff51038f6a6244a03509d935e19aa689c97f29160a14144826d07420ae41d182ad26ce0d5c1ae9879060a4a4c68985030a0a28cc57d8b1b16d601d411185f91e61344e3f495e908fa58a484e91ab1a263cec881845b08b25d4279dd75f06c6576c79d575faebe3d1a881c4c1086e44bc1b19102a52708b42f492930bda276ab8acf2904723dfab14d4692cf65774798511586ae)))) (q (q (ReplayFast.packedGroup 6 0x12cc37387970e16264c84d86e92876085c16083a12fde246c84c82ab2ce61694c3c97dd01661fa406893eb0995451634490b98102191a84dc35d0c6d411677d823d1f7940be04980f28c6f40bc31b87510b42020434482c1208a0d7c2ea847f29e65a9c1978928a08b40bc31b87510b42020434485d505820d5c36190452133264c84f9098a08b0204b50502f81021a24a5586369b0f15f42c085831b0d199e00a87bb0ccd3b263c5873a9c2b47dc27141378f1204da690d2372a512f8669084ef16492726a4d944930e1271e4e48be092ff08b42f492bf2d0125f6135963b0136426a493c92719c2157466049278aa2154c66342a5854a4112340cf1102af090c834408181020aec1d183db0d02249c99985d7055a0a24009920f291a003402087510c72072c2d081570d8611fc3a1914482af52343a88e1500261b4c0e685af0d464a24797897d02ae07a4764492786ba1c14c47978713d65e5c23f468181020aec1ed85d70746004c00d98050576006c04083a30e121ba41ed85d72b420d6c156948f045a5494907801124de5ffc121946e896b5fd485c44afa05e08dc78a43b1895e12d2040c68907621a04040948d0c7225fc95d85d5291a1b0c6cc80130b66249c23f43b18d1202044e38681055a0c3436396e30c1a1754ad083b100224bc49079114938f02043409333055a59c497991148d0f08fc1208f988d031c3431bc6890035020604085d5002618dc34097930c721d2c97282ad2576078c4e346818d0e18f434092728c6f02042ea80130c6e5e1c31c87bb2ee918de31b8dd281031a243868080a147428c27052ed9042484c0ab9710a59360ac377400584de0012938d45d310125fe107897ea467027ca4949a7881a51b24c4c27f134d199602e89888be319942f847938b1a1e4a89fc7a113ed373e14494b88c2b031cbc642a98c2a0aa2109c2131b9d427e108909e9f77083c7dd50e58eea48ca3bcc1e10ef1241e04c890686cb0bd41b2400585d600125f0cbe1307943566288c470a9e2df2861d82721ed3f4ea018fd28d531aa409e50a383d207bca254fd3921e555a7e8c2dd035a06ac7d34945811650f4964825687bb02bc5ce42dda0a644fc0d48fe285a304a405f98af05b9097e13d90e48037097c168801b2d42191c4bd952507ba251412696dd25e6262c97a823121aa587c25590a32185251600d83dd01a2097ca9282d125e611fc097841106ae0f643de89951d5a47d405987e887bb004c00d86472d42097c3ce82d1040a280498b82c102d20f74a7f847e8ee309ecb11826f08663f421eec77123ca0f641ee957882d3539c0b444dd8c22065c9c4425f84be006c32382d12dba09343cd96a112f60c54ab688e30bae10244b9920f29e627acc6092df0dee07a4270437189ba07d212fc2d106e2006c4a283570c8e1e74a7985d70c220c544bd82c107420a7414d89970bce3f4c3ab825f2e7a3884471514388fe4794160494588fe0b4418a801b06e20d5cb50897b05820e84c3d80f1025a25140b450f7932e1e0a1b8c31705a30dc416881509d9b3b3412195ee9fa7104423f845d07b256521b8c01b12f6191c1b8824d1fa6083495d835f05823fcc3cd88e30bae19144f586f52fa53fceab6849d09461ed414f89b69fa7006c3238371049a1e6cbd886ef2ada0d7cc5d86450bae238a1b8c01b0c8e25ecc2197b10dde11fc1af832906561e7416083a10cd203c41b84b9b8c224e24a8c9673032d2aae0ff914282630b8416f813125bd09363cd85670499219e0578bfe867f02cc51c42a985525462168c01b05a20cfc20cc0432976054a19fc01b05a252ec4bd86470f3a339c98b83398946238a168c01b0c8e53fc00d86470f3a081420c833912f60b448fb83ff25ea0cfc23f42d18c8e5e741af879d058225ec3a4962913fe219c9f582d12131219ea9b98bb06524f94aed46ff9fa63fca354cad10a1a301a1d7c3d923c90ce61d7835f06710ebeab381e50396006c4bd8647067208144fe81c3301a0b040c682d1272a0cbc15089da8673006c0a5d79d0c8d006e144814b31720ce4ab38081039627f41028357062a006ca2396950d5215b43ce82ad310e0cfead28d9882974aec19c979d029505a6a8197110cd20eba0a5c16901020ce4a9281490296004ca47969503e60ab43ba8773050a0a249f894890dfe563c19f931f25111bfe102860f23e627d45cd43af90ce1bfa0b4c31701030ce4040816907b6175c32086110c1a4fc4c5c9695075e1ea44f598bf06be1bd4bd897d2875f0ce40408169040a62e414490f682d30ebc0409695291e0ce41428289257607cc10282ad0eea1dcc3bb93f12a6e05a41168f2515565fdc3104aab8ade47b40e48aab2e793b769e1951c9c5328241184867802e08c2428c53f16c50ebe95d83ae8ddf0bec9b58edc875f0ce40408289040a43da040c3390c7e0ebc1ed98b9241e00343ce828903961d242b68205238a559c14293b7055a18fc31c801306be1bbc90695f106825f8c0408d98875f5e7419cc851050a0ebc19c85d71c525a5432095a124e262e41d198bd317e5ec4156813d0c3e13fc43352718672175c71495a12de6523c15683af081e39ec9978f249c530ce42eb82ad075e1e7431c8e2925ca078c00989c7a4e2366219cd2ed0672523c1ed8851055a493499889c6a5db0ce41d785792121) (q (ReplayFast.packedGroup 6 0x3d2605f820906ba054c79dc10b0f0d3bf605f820922a923961ae815287d753fc0a840bf857200fc02182b3001e02fc76c97df056602fc15c83a3001e00341f582672ae618643c188e507de43d4374846d0625239623984692962548a1f5c8e5007e010c15980bf1db20ae41d180470022003c0068f49188a0d6c1f584f1181a1bdca638ebd2b3611a42d68ccf085a3bf21f5c47307d5311679d8c449e9300fc02182b30572003c006835706ba54dc79dc4731d59239601f804305660ae4007800d11ca1ba437a96172a6d23967a48473057223941ae952291cb011c01f8f490216010c15980bf1db257a43f483d907e60ae41d1802b04120afc07a961706b6273ca3695f32c0a54ac19d808b11ca3cec22181809e9300fc02182b3017e3b6415c800f001a3d24a9b83572ebd3d2602182b907460d747a497f128e13d261ae80bf05720e8c006820903d22834384896b29aa5eb42d040bf85720e8c01f804305660044007800d04123d240f481ef2fa65f8c1ae835b045602fc0b794cf2dce1ba4ab897f18e1250b44b58cb702a15f8e7a497d3008600fc0f482b90566003c00695371c320cb41948c45299e55c2bf0d0f32a455f76603850115a13d26be982b9007e010c159800f001a3d24a9b8e19188a5f74befc7e92bd255c414093ed2c095f7615c80430566003c00682bf29d64a24b5090f2aa6f08acaf495372a893d26be982b9007e010c159800f001a0d741ad9667045657a4a9b84f10b42042c7a457d3807e011c20856fdadfa2fb212cc60704b15e5e56d8ad313562b3a0c0c03703024ceabc9cfa304e63ecabc7d28b27255e36042812eaeeb26dcba952458ad2505a4f9c783065627ca23dc2bf08f5280e5018a1482d305a490d86370109273602a80f282d32734bba81690baa5e3c3a587452f1a18dca21920f0f0600347ee8689058211fc0789244af1f5dd4b93578daf0e27360b4868906ba27325e1c40317855e1e3448482aeeb05a4bba80812d995226a7f909a898f25cc26389eb001a3f720b4c68902d23e1e04098c282d31a240b44bc387ea3e1a0b4c16906ba006a482c32f045905a624189050c8e5a8423e879b06ae08342d082c1049a1d2433480f102d21e0c231987b178607d4a448314920b2414144890519ce18dc344973d81a254eec038482920b1a2448295250c6d2416241973d2f32168434482c10c8e25ecb50801b25b25494b788669049a276c97a89052a8a4d4480ccef30fd1401e80c953b200d4d46ac4827b26a15e06c3d82c0aeeb1a241ed573d8d1262e20d7c1f9016206bab89ca091fb95c465d880df170d5bce3de923103d2599aa5ad4b5230d411613c9044a44f46b42018f9aa1ef48cc91390f6ad2b2524808568184863542b22c5f91b5958ee9bc96452739430e86194cea3df099c131861923dd58a630c82668763306c61a83b1186547ee8fd8f74abcb1e5caa795e51f95588e05a813f1f5157c64f8818f2861564e1f09592abdf3ec42629022ab57018c0b755a5864e59ca8ced56713aa559c4dd4c03865246740fa44f997fa2b4427c8c02a1fb4ff46c186251afd0b5615f90fd057e0b52a6ac47329a946ee1fe91baab2b1ba425955938b72038a5d5cbab31153bde77b84271ea51bde15f846908225a841f845eb89ae17ac35386f6ab1f4bd4aae89deaaff4facc30557d92763cba7f8c97b2d423fc217ac8ff1f5a133417a47678ece1c0a1f5c46d07d555e6390879b0ea954ee80c97f0817f54ec05f86ad0b6a099c1bd51cb8e1a5dd436a4de5a396090c6f25537a6d64fb4ab755298f3655f21f7c89507dd3efe04f81f49e0312ac7be4efd9dfa3a141758fbe9dfb08dc6a8cf011df9353e6a885f71a9d2426c4f959312115476120823f1efd14be2318373814214bcbe7409f813e5f3c30c8372aa330234b4b4be997d22eec2fb8bb8aa0740cc86984b7218d538e4cc9288a543174c9504065841e019401443c18bb20f02a49c0a108591a1e343951c8a5f14bc21749998b4626621d8c5f5076105562aa8154a91304b41b689d2a3470a848d1519d813e0db48ce980ca8df6294273546d825a51b287dc26f04fa43eaa36d6732aba333aa25c235218d5126bf085fb3081502ec3c8bfe8a4b1494afc5369a6d6306a8e3d1c7087a466264cc4d719313a3e9b482ab125255fa742ce8f1d094f9636e8346a7871dec3b997de9dff3bfc13d8940a65f4cbc85853959af64d346b1536ba1e639b49fc4f8587f6101ca718f84a46707d40969232a65f08d486b50d5a81643528bad5ab080e0ff48ba47318cde1cc298fc1f730b5019e29c80672fd14c46bfb93309fb309cc7ec52d3a4da0cacb6d42f585ea094a876c27321d949ceb02833b04ee57a28fbcf2f0fd21114b025045a08a3fd28a2d09308863ec2860d03508863e827a7cf53087e3d3a83fc43f086a41fa77ecf811ef610f477e48f99c3223e256acad515a53f06a088ae0980b430421984411f812fee6008bff17da301471e8bfaa133034402193108c6f42648a286370102085c3a287050e0e175400989eb214a5e0437082c0a28b020431b90990e0a1c1c2ea835d13ca4b4a84dc4710c8d426631b91450966426c374821721324bc47199702a13318dc8a284b30dce426c374821708224264a7f8d13041a054402f910ba216238a84cc68908fe54f40408637228a) (ReplayFast.packedGroup 6 0x8b41ae82090bae17542d585a50c8e11e43ce85a1049a045408587491fe258e421480490dee428c87a80172fbe551237bc4dd060a238a1f0c11b05660464097835706ba082434485d70b4e11a4208864728061e7408583e121ee13721f0c5d70236046409786890c8e0454024810b056611a4a0184110b460d5c116835d0412038c2d586f70e925c2c7f882b70bd60f840fa87a12fd65fa2024c0bf00911e86071811b023204bc2d18357056608b408a86f708e615c237bd5e90fd255c479781ad0909046e08c811a84071e845cd411b8d12080c323874f0e92052c15986f706be239408d8d4891cb386464c92368f43300c26e411b8baa080c34486470e9e052c37b835f01c6042c08d83b105661d242eb84732a721bd419595e68def038c0a585d504061a24323874f0216046c1d882b3022a175c2d385a328765c744e78691045a2e6c37497b10dee005c3d084732fbe30323d0c72726a213e237bc5d504061a24323874f02960acc08d85a72e3a2e6c08a85a3045a042ca1d869101c60ec4bd889cf0dd2175c37b89210e4f55c45fe43b1817e25da101c14b04061754b60868916ad080e2d08d550bae17542d3868904120d7c1d182b3021604642d184690822191c7e98ed922e20ffc3488d208297046409740e382961a242eb85d50b4e04541d886470ad6042c08c80e3036e062c19c40e3af3a53fc1018e75017e1e1c071815306ba36621d8c14b0b46046409782b326a616841d181cb0ada28041ae822d0761052e34485d7029618dca9d414b8d12052a348cd152ce519362d385a31b9116266598cb917fa32c457f8a6b088f1e3c2ab9324875b1d44aa1431d875a1a420b5c1e9040a05ac0e182bd821a253a0b5c05703de07a410289d9031a26d203fc9bf2775005603f94b90029057626f84470f05005615e801500fe0fccaa2896b0f425524751859302d611ec18e966728e2283c0ae82170aed11eeb668584863b1ba43d083f31d46164c3be81e9141a137c0b3847d063a15dc10b84a2863b164c508851d0c8e04647c48d5107fa100c8c6843d1ff505aeaa483f32a8a25ac00a82bd0f423a8c2c986e9063a07bc3c1844702d6137a223c51f2c7105ae0b581e90b261e841f984d90b1223ec32685a30b5e111a18ed54907e655144b5807f002a0af43d08ea30b26599ca388a0f08f615da15ec01500fe0fccaa2896b2a920afc06882bd0f420c74341847a8c9b336cbc2889488f71ba4bc28782863b1e84374859503c6599c4b286830f061c7c2c297db0e8a237215ec07f057e0344009801507e655144b587a12a921ba415e859503c6599ca38896508f61a0c18e447b92ca598cbed96610c92237218ec7a10f06270c15f85290e4e237448f81691ba50af6aa483f32a8a25ac03f80150f421ba42bb82bd063a51c426f8cdb02d6168c47d84478b0a0d7436a431d8f421ba428f86830f05005603f848507e625ac2368505143600542358ae7016207e418e8ae2802b0fccaa29549088e0fccaa2954912d61e84374878300261ba438f871b0e3a50141f180150965111e00986e90ec612ca18ec623277901fe28283f312d655143d09245283e53fcaa486e915ce2b7c1dc871500fe111c235846d15c6191c50d86230f1a11ec3c18adf0afe19a422e8679159e501426f8e19115a0e7c72785a70d5e2b4c44c83bd063a449a223cadf0a762b6c20a87830c9a111c3418ae280ff0ee41f9896b2a8a1e849228adf29fe2b9ca0f95490dd21df403f8adb2cc644c420a83bd2026466c47286231ef62b8c15f808480ff0fccaa2954900fe07bc22f966680ff55241f995450dd225ac3d08207248a250ca7f8ae708d62b8c311846d1436191c3be83b908c60f9403f8585001e55241f9896b040e1df4aa287a1248a58e491b8911283e5b34aa3803f22ee47e48fd8ad105d6449a03fc3b907e601fc1df80751f01250e3be913308ae58e426f447b8c9a1e0a23cc47b08f123961f984072bf62b8c15f8832910310543e5886326b5121655b88e5090a13bc5bc45178f1a188ca09448596fa250c79d8b810f421ba42428b7f0a0a2dcc2398465146e2ddc06e87830fe22e0c3c68b750c465e945d044859e762e0437487a1057e28dc0fe847116e601cc28b84850b41145e5be8782890b0afc0688b7508d62df423886e90f4244c4242953f0b46404cba496cd010a3542242c7130a760afc51b846b16ee2dd4242851f16f6105428b91c111013cee2878b731e7611c45bf4f3b8a1e2dcc2398a3708ca4d045bb4b7d956e2df42828b7296fb2adc4728b7d08e628da5becab711ca11945bb8b7d1e764d045bf4f3b956e11c44724b7d956e23942388b7f1702250c55b88e508e650ec51b846516ee037479d8b8316fa2dd279dc2170d8a608a5bec64d0f1a188c33c88b70fa62e82472c50116f9111e311878d0cf256cc223473f8c1e5e222b6c0bf041247b48aa418d8232038e05f80131e761cfc15c82b30412038c060818d039207d40b6923111ca15b27a4d7d1196124266a88e85046e09ec13e8fc68adb05b4060835f060a242415f8d552a8a15b4323936a921311ccabf83b1aa4655c49c4936a81c702fc0098f3b0e7e0ae41d182b304120afc2de85b92bb607d40da81911e92054c1ab830b3132038cac995992b1e5f7ca248965252a24241d84f3b84123cea8f6d1ed02a1))) (q (ReplayFast.packedGroup 6 0x187c69998c311de0a2429d92bb1a6224145d7979d0c4234dc2a08d2e920b4aec2aa8d3091df4aec698879504024abc44788b32852080e1568c7281c30ae410482bf1836191c4bd96a12bfa0acc4828cb111de4fb4070820291df23bc1c5837f175e4edc6864905857e34cc1598c730caa57f41a18b2b12aa0d5c69a95dd19de51a411686dd02b642ec13795ac91df09b4b508647125641bc10495fd05660434af495f7120a08b447796a706ae0c9cbd88cb0a0df09b4b9e492b92560214836d67b1de924ae13696a10c8e57f4159962d2bba24ac1ad905f845a2582495d46906b657720edc78d03b51f5608187d51255414614193269e3f515c28e85b52266128c08989b69ce3115c738407d80fa046478f440b8512102a81bc647090653fc779407d80fa3c7e6b58f1e9f6b00f4a4f407d80fa02126b5c243212924f6071864480fb414484a83b7023201f484b86370482417a03ec93d212a090482f811907e64254978906d00fa003401e8fb5088635ac11c937f010640dc17398b480fb046484a807d00b208e481b5051881e41e2133c2b504cd24f613e906c88171a2432381151b9e102ca7f84830c6e5e7210cd26b127a4dd410c4ffb8c1e14747108ffd003e128c4ef85a70e9e1a14a2247af80a21ebca174ff1aa1e537c231877b2d853f861f196e680c3517402e80611f6d214695d84828d331a642ab88509fa754f42414fc79f8e45ec5b74fc786aa0d2c58e494fa75a570c2df477799ce18da3a4d2f3007e0464042807d0eee01ec3a447778eee0214040828b037606d44a747779f7a04644a88fc705064d4c156826a8e9300fc08c895125e24c1c7de874926a63f1c134474983e616c43bb87489f8f16d42d2979d2e521b327dec1192fed3e06a7f96149ef723e42504f5589964c4c0e142d1831e0b441ba4f3b848242ba1b8c3710f053a3e11c8dc89c9f1ba490387088d2326f43484dc99b9209fc13e8fbc9b9342f413d8fc69ad709ec175937e9a4b00d413894749a435da4b074d158c1e25ca667c6ef027932ce68282d31a49076e32a862503b532663c0877b0eea0034008807e8de71b9c379835e98df1dec3ba89af12092e6e3ba832b199d2e0e20a935b25164d325c0c22318dd2dfe2828bae96fb11945d74b7b8f2e593a5bcd2c52ed25e0a41fc283053220fc1998e6d13da5544ba291ff194921962a6886496ef25bc92580d096eb0d84a394b73834e121255bc35725dd28de2ea96492aae429493f4083810642ac11c913888df10249c1440b8d120a246e78647008a102c23794bb288653fc84e481f87b65cf2143c03d050d042602c9246810744e4041974c816f0264a7640838b8e020c14c90e3051a016408482731bba3f847128427016e203c90f9243108e228c02094a72f3644a2084c1092275190e0408084816f00d405b41179012389205bc3f30b8e3894213880f108e0eec2079128810744e405b826d16f23d5402c8ddd1fc2042489d84270232020c983808522520fcc5ba4109946e090488940b78212190c5bb8fe1006a44e42e38b791eaa50ac08b9239302a444c05b8a3721c6446cbd8913b2a6a109c3e287fe816f2de47aa8059021241445bb8fe116e644e42e394eb22365ec44a881a701ea02da084c10930e5045e5bb8ab71fc10426321803f260e045c0844643862a0b9c5bb8fe116e644e45bc8f5500b24dc4983822b0b4616b407a82bf06ae0b4cafe864316f644ec213881e96f709fc138913b2712438a5bcc24322712dde89c8ddd2e992dd6bd8937e96e70234045912f1416438a5abc51d29cd2ade13d911a946f4d1408c880ba43618da3e2c08b10161f1445294db017a0e24b7c49b5a33e0fba24cd251280e12624a1c9ff25fd247e22b84109203004c48095668cfb046424142afa9fe61520f6c63d018e0f6cbce40c783da54940f6936f0102031c31c863f0c7a004ca7f93092ace437c3a784090cfa4bac6cc41ed855e07b42ec891e8c2b1b8cac141ed855e250c0e5828b0bb2483c007801303ca5b346dc89b50022010400684092ace072c3a6828b146e5b44bb68db90e8e004ca7f84e10c2a1e0c55b81ed29fe09ac2d692891b321c147924ab783961d1c3a687830516004ca7f825b0f76366230ac6e10dc611fc30a9582946f1a9435093eb053a560a4dac5d90812118c8f287432b061a949f54943a6660abea7f92771242250c99c964d0b4e4bd420484b309be36620f6c2af03d9250eaa7892112860a2c3ce8205055a027c0e14943a706030c0648921002653fc2049527096636620f6d1e503d924863ba97be923f03249074911a80a5f5244ed29322e510ce219889c91f73a3c8f248e5abba4132406c3990072203410f47a1ad0641fc839843920dd10ce87d910504de09f421991008eaf16042bf8d6a8e9303b416046f788e60202092c1251b7516aea1e88a92df113762b5871f0f3a1d5a105c1ef2c7d039e1d0967281c7039c2eb8049041618dc0b480e30d121754323848308fa1e741068a110b160544471420b84160124bc644db89b607d21f0d0b104824cba105c6890baa1c34024801a8237194c32a8c8a81cf1a2416080498232046c34485a70b460824097835d06ae0acc11683e1009211b4323820b0f3a04542d580e71216137487b81008b5755c418940498d12046c159940307c2168c08c812f06ae) (q (ReplayFast.packedGroup 6 0x3c00897d680f3033403c8fb1023a023c999862b2045023e0d190090b9a4fd404780511e0d023e0d19009011e104c9fa93392c9a3c1c2d283f3005e087c3fd921f0f5a0f4446683d508a2166c319842d1faa0224b2a8256811f133c26890152e824ba203cc0cd27ea3c1c01c85cd0c3e08fc7f5807910a620143f4849504da282ca0d40798b9a03340d1900927ea3c1c02883fd047e0edc209861f00f217742ce85e50bc6023c1e884cf09a2134c80a84a11fbe0bc409083cb103a0b3c192882b10c212fc22443cb807204e43fd821f2bde506c2ec8f20811f068c80485e51f8a4fd4783823f1fd600e42098451079618cca0d9655011e1fec24ac893043e408c17382f10bb23f7c90786a500225342047c6331faa068c80485e51f8a16742ee859b243e21b412b8009011210b421585a50b6a144c90783bd092a00340089015046262dc971407987fa05dc0288039075217346fe8dff0c3e1abc1ea8451099e13442698633202a506c7ea84a10c0e3f7c1788121043e01e43fd880301ba023c3ec93d903f2051a357c0512e9d0336357843d000a033408ec27d1fe903363578435087a00148018f990b9a18141d580cd1f625934999933927ea102481185a30b4e3c1c804802f047e3fac08e87fb243e207431587f31fbe1a4c44b85e51f8a3fd489084ab1faa405497498b7053208b23f9c129060a53443f4462b85fe3fd208ed2691fe903362629023240e4fd400680111e0e08fcaff8feb004212b480a4021ad9a525cbb698b70a3e0e8c8da4005819a1abc21a8005008641d49da80210d5e10d400280cd008641d401e8f7f0c0a08fc11b914f218e45bc183883f224a571487c4021822a00143578435004209f48b740218d5e10d400280cd0056010c83a811d007a3dfc2e68605043e200c3ec862b224a04840bb8147033e053c87c8091004245ba315c0cd005617343578435000a00440219075023a087c3fd921f007a3dfc352951f06c24b0487c862b229e05d41418ad08c5700143578435019a004401e8f7f29a208dc863414f85060342066c6af086a00147cc80cd05ce36d483a811d85fa45ba066c6af086a001408e8f99019a053c0dc81bf1366494a0a7c10f28ba494a08ec273212e43e2066c6af086a001408e80cd024e41d2066c11d0b9a1abc21a80051efe00bc10f87ff114a1fec42587ad243e1abc21a80051efe053c8d78f990b9a12b48d081152156181406694a30112025404b94972eda18ac87c84cf0a3e164c12b984b051a05b426c89c1231e431c1fe88cc823b17343578435000a3dfc017821f10061f640a791af1f3218140cf81c1037e41d48b7811512da43e40488021224a05dc2568147234204742509891142a0c1c0b68e1914062714032414f8d5e10d4002814f078918ae30285790ae21cbc289862b083e19b43f943c5898a41d20a7c14f1f31034e04b828301a500167cc944d0b9a1abc302900f27ea3e749c18409046e436c11f9165022a01847ee83c523c6168c80d80052efe35ac97491d2a0830494aa0501ba89a3e740228237022a25b486d910900c253648c480910042020a002d44d1f3a011411b896d21b644248c4806129b20014041500f898a11bc7cc900f20364fd478d501b9f32403c83d80450d5e014480d811d005e0eac08a896d208241a404894632559406e7cc91e30b460f14807944d2036386411b903304620454030501ba5c65ffa807c045029d3e663578439086a469c9fa8f990d5e10e421a91a7201e4ccc8ec843d2036045411b90d708de08fc8ae908109564732840c0450256483c2d185a71d4e4ba484c8e190c965174118500f8d5e10d421c91a7087a406c022908d241e176426291d89f1f5dbc91b82e08d5f1abc84a900f0c3e471c8ac93f512c51abe84a900f088a470c30f91c70d5e5934023933326724fd41f984092392168c2d38f8f22f246cc95687fb0f5a12ac8df921325d206dc0de84cf316e233471490d08d5f187c84a900f238e42042e6827f0d5e5b3426291c88d5f420425691bf27ea3e3c0198409046e46cc86883a900a21abc87f8299098a472490386a3001a004497198b704551abe124808b216204d419386af300142c6840912d2d2204849d050ab8b221d342bc50a38d06120a84ad095233210fc8e1909b0986420284dc043029f0704093c14f024b049c09294a2a12f04544b65095808a483c2ec91c9212a12f48e15095822a131484081c11042612216ac2d5057e4fea30ac78121c9084610886149ce3172cbe148fb81e223ea3f2c7730fc91de60f587788e7b1e6c39e4b9b8f022e6a211c40d1ce10a1e087828680bb0174b9a420b8f02082a16bc0eb0845064e0c982d6a0ff07ec98f42a580ba0a9283cc2bf1fd141ce173960a8c17182cc5e506f841e628a836d7052c5d302e2e59192932f176498548b58b6a62fa35ec5c30d79185e15d86168c771e6431d47e58efa265a3a9c01318151bde37b909a8e7b1c7c3a94453831e071c39e82d0835f03740c28415035e1f94431887d08a61da445a489b91361c0a80cc7910f1a35727f4c2851fa3038cb2142dd9fa20b747f481a720b134ce2a0892b85720202482c7450ccd23be1ed86468a83038404285410d12191c60d80e120de23bc48294ff20312416070978691df15043448c1b01c241bc160829920d9150615d80e1150a) (ReplayFast.packedGroup 6 0x1e8c15982b904120afc24b822d18ce5942278c4f90b0a57aa24bc35b022a046415982b909e2125a24cc4993032331224cc27d04fe3bea24bc4852dfa4bdc56843e9817e0acc10480e10f460afc024810b06b651b408a811905720fa483c8e6d26d661e45fe43e9817e0acc10480e10f460afc024810b06b651b408a811905720fa4116822b001a144c5fe96a10bb90fa6c3c8726817f0ae415f83e9146e0384159835b02325cb4116960513f6126405f43e984120acc08a80e10f460d6c24b82b900920fa424c84f7183a2fbc4b58c0f142226ac9bb8c1a89ef0ae408a811909e3177483c95708933038415c82bf0bf2101c24c80151865126615c81150232177483c8ef487d3038410482b3022a1e8c1ad849702163bf415f804928da02fc82682b901c2045408c8bfd0e4e41e42ee40bf8572038415982090f460afc024810b06b651b41f49549002a02fc8268bfe892f4f741158c672f0a51ec0e543e981c21e8c024810b022a046415982b904120afc24b90792d424dbc7e783e922e2336a24bc0e1022a046415c85dd2e610b5633080e18092045408c84f10fe6038424b84990a820b5427b86270cee15b403b862b169d15b678387670bc513de08a81190d5e2d1216ac7f3009213c407084970932150432a82b3096622c445b88ad104e21a4948850f23520b5459d9857162613dc9ce83c7167a0924125940723562c8216ac7f3009213c407084970932150432a84b3115a4a4445888272352046408a850f116e21a43d482b9057e189c2b6864705aa178c41f862b162a2d445008b03071a461a315c8b710d218aa41fc0b5158618ae1fe93788adb1fcc24c862701c2125c02484f10a821954259850f115a4a4445b886110d215b4a7f8ac3272638fc9ce8413158e092c2b393631579150608a811905660ae415f862b0a8231f457980771e0e178c05a864729fe2e2a315c2bf15f6321403b8f070bc602d432394ff1721150608a82b3269a22dc430850f15e2189c2a08ab90adb02d49d24541a9fe2bf4afd8cb715e9126615c9544892f03842fc87f281c31fcc07082bf057251242fb9835057e03843f982b92892045408c84f12bba189c315804911ca02d415985f718f221946a784970f52126432395fd0ace1c7c1ab824d27ba33cc39f96cd180a3f0a24cc56d1fd9125e15c8119068604ba070c7f3022a046402482b30572125c24c8d2b183631cc69a934d01c222b224cc0cd0c4e104c6138c1d17de5e3c9a644978c561fcc08a810b00920acc15c82090cee22c445b88ad104e21a49488541107e309c60e8ad717de13ec8d48e3f26f24d0c60f8c0f18420f1c110816d280e125cb9087b503ea487424c483f816a408483c8ff504de3f522a0cd2b0a82306c639902127664e72315c4f1022a0ae415f862b2bba2ebc2a08c1b29fe27ec41f462b8fe613c402482b3057218aca7f8bb1090a2eec5c38abf2e22189c3c898a114f2595c45b8ba5044221a427d8e3f27264de45d98bb508260f1ca0397210f6a59ac9bd462b8fe6045408c804905660ae415f864713f64064436848517d22e1cb88862b046e595a436c7f320320afc15c811509e227ec32387a900920acc43688e50ca619e445b8869121217dc63c49099c7e49146a748e58bee34fa436c677116e21a465b883f183a53245f7483fa30e207613d90208fe70afc3f9940916691fce15f850328122daa16ac2bf0c8e0b5481046af80ee3c1c3578f9b0ecf3dcc83c82751e7d1abe1408f7281c34a4407044f1809211e2070d343273a088413b90448093012423689a105720acc07082bf09e2191c3b38119025e1abc1ad83a3022a0824b7986e921e6242cad789088ecf0ae4236896a817f08243c380bf031a5f32278c4f10d5f11b46aa44f184124b94024811502320acc15c82bf06ba0d6c27890792d4225ec098822d139e1c9c382987889e30824972879d0092004c236810b09e21c143b186c52bc216fcb1c8fe1134113c610492e506b60d743ce804908da042c08a82b30572535caf286af21e62ff427897b1031a0ec2357c90b13aa5184ab2820b0f0519861ae97308c573e6c9318f0712160a04a5a45e38bf2189c7cd404988da0ae44b5811905720124236810b022a0acc10485e3202204bc879856d26d6300c4a445e382320ae40978049022a17761ad936a809311b408a811905720afcb50897b0c8e0b2c3ce80490b6627ac080936f26a1040618986e909e1038607082b908da5de408a8119098e15b40808f488adb0d5c9b544c782320ae409740e185720acc2369779022a046410482bf20f2191c070879d25ca55c476c84c71dfd040615c82b308da5de408581150232082487985e305720acc48583a3021604541048691020217741d8856d13fe06dca6745e3a1e61df4ab286611cce300c9b545dd874611b4085811502320ae410482bf08ba1a44bd888e506b61c144e7895b26d116760e5853b1cea06440f2919d2652471415f847929fe191c8798bfb2f625db4ba295b50e59144e173820922aa5ec214bc655052d134e1ae8215195912ce3c8895e892b1d7c3b34449a60212ca1e5c32712f1047603c8445019a0f2c999811d089246e490380112ea612b48db4449834603321e5c079019a068c06684450796131408e91b926725a3c25591b68797068c8de411d834641ea047d68f241e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ea401e8099106e49c40898fba85931dc48358607007641a40ab8f11105201642e583a707764dfc4208241243e0f34829825529b20b2482344238b9610d4a4888bc8413055c788882900921dc483585ef1db21034211949f2d165ae41469065007a114481e8209086a447a414d02b047241a23fac273294d1fce56c807718351e4e071837e8ee341a43b8824120a51dc60ab8f110f26486c3b8479382ae4d1478846438232190a3b8c63702321a023b3c04905811bfe37f827b04fe462a37fcff920490e7e37f8771073e23aa3b0c6832c211c9e022984a8d5f4c140324661819a46b232bc60f21bd18ae277850717b9178e3a3874d135d0d9e1b390288bbb09f413790428b3b0d6c11540e181c25752263c4c720d63ecc0d6908e8b1f2aec0388a388adb0e844fa4541acf601d403b8a2689a710f42694513ae724b6a27cc457250d13de21e925a89e33d3c7a344d38502181404692ab11525bea263c4c70356069c80e44c79fee06a48c244af895e06ac0d48ff4895f62b48c1449b834e407439b901e851f0a3c4714497840a070a1d8c4712a450e7e8b48d1c84eb418413a903e86ff183ca77431982320b5691f89a685970fcc042429582322542104c61f031b596413b82811f45046e1cf87f51c71042e196923081c309f487640df871e1212024c2b30572082415f811902160124239846901c2037c16586472c1a1e740c684c70d223bf415f96a10c8e038c32280d513d65d8408d418d80920acc08c811501be063483c84111db255c20c6c04905720afc06f86470f3a0acc234960d2d420384165907908e6042c08a81190bae25cc0978efd01aa27ac30588b518de5d84ab8811b988a30348528de481bf0124239811502320ae408d8409025e037cc3e936a81bf063415c80df0a022b620c6c1150216038415c81190092046c09783a31dfa10242348473056608240c6829506b6246cbb08e4f09ca5bcc384800f2ace58143f4970d283a0b1621e84ae852b04bc1af98b71889063608a80e105720464024811b025e11cc2ee936b316e126a08dc4c701c20124239811b031a0d6c8f8804908e60ae408d84c7031a0d6c10a95c0831b131c08d8115021603841d18efd009211a408c82b30572082415f946d312e4dac8508bfe8237045408580e1098e3bf4024846902320acc15c820908223b64b0295e90fd2110c22282812646587424282fd2652070c0c88bfa81bf0ae408c812f022a042c0708efd009211a423982b30572082415f80df15ee32046318bf50236588c5c681cb233a06348798c6f0c8e58344ed418d822a042c0708efd02320acc15c8209233a55c208dc38b06fe2e349948c7081bf0384024846908e60ae406f8ccb042a30ea06fc1150216038477e804908e6046415c82c50442037c08d84f70529046e10482bf1af2063408d96472652348a14ac295273a4a44456934d30690a5611082492ae1037e162822101be195c070804908e60acc15c82bf189a2b84a06835b189e12cc45b88ad10d24a4427d9379052a31041e3824922050b1632b834301c20124239810b022a0acc15c93432caa20549488827115a06349a682c5180e30c46278ae1082a0d6c623893f182645b460c42c585720454085804908e603840c6934d0566178416a83b1306a0d6c2b88319058a5ccc6be84151b490c6615f907906310b16024847309a60acc10483a301c20afc234810b06b651b415c82c48763045408580e11dfa012423484730566082499481cb0a760ec49cf93948763042c15c82b3022a038477e8209233a0afc1ad90f306335a8482f42d5822a042c0708efd04120b540c881c285ab0e8c070811505660ae410482bf306a0d6c16a90790c8e319c4b042d5809211cc15982b901c20d6c49f84d304120e8c15f8469021651b4162c2c518ce13da162d2a31a0e33845d682c52231063610482bf189a35e420a8da10236064477e81c282370afc66e820917c60ec4954838b016a3ea2070c04908d211cc15982bf023606340708d8f191e2d9426383571052340a070c1190572038408d8791031a0b54024846908e60acc18c8b4116962bdca8586272cb90c66283811a831b13fc08dc2d5009211a423982b304120afc08d8661168a2bec5a78b6716d6189c06f879514f22c6c169835725ca2c9c1b58b6e82370b54024846908e6045415982bf031a0c6416983572bfa13c427c879303fe144c2c78889111e4a44459811b192a364cac38d288237046c24b85e11b0513e66d38c911b560dac65944f186ae5cc20c6c04908d211cc15982b9057e063427892a30cc2369c6488d051b2236ac06f97f289e3063416a804908d211cc1598209057e5cbcafe8d7b1b4e32446828d910686189c0ad822301be4d0c53c88150ec24be20c6c04908e6045427884f90a2657f429d804908e64bf40248473022a072c0c68d988a2714ec5f586210aa2260227cd67112aa589a278c2d5009211a415982bf0cc207fc2788497192a34246c9815b0692088c9a188151032209c44883250ec2163a278cd7f190a359c67f92af01be4d7471c44978c4e046c9a543e9817e22b216ac04908e60ae4330952281c30d5c09740bfa52220948d4404985aa0384b98810b1dfa0fa405f82b3041203843d182bf0092042c1ad946d022a046415c97b109e217749b7849720f216747e7449786b6) (ReplayFast.packedGroup 6 0x175e2078ee70486375a028cc4507e6043c2c185810bae1e4c752840f1d6e375402883d1109e2164a698ec52d9612ac25e93391da65a3c76f479388123a922ebcc45021e175c204840d1b86131425584bd1c263a747508793047a38dc01696b9110d1e4e22b96c72fb252f22ebc10f188a1bec2eb8e95021e15f426284ab097a385c7588eb50256023c99c8eaf0b4e10f4971827f1862161461a45d787e651644298805098a12ac25e85d7081e04643a7ce132ff23a822ebc41124ba090c1738dcd11ce36ca26ecc0d07f112c62c1857d057e269c23384711ac602cc5504285821e0a1426084dc850b175c2588285021e1e4c1bf874e8f2710241f98793098a549470b47938bae513c2c185810f2651641e880511ba91e4e42787ad10b2227c3048793138639523c9c5df0f25270e3448fd08f27170c2eb86fb0bfa1314336952529e6381a3a7c4c52a4a386a378ce4d0c123a6226ec4dd1bd612c4142810f0b063a9437d86f108e61194a4486370e1a30fc5ea80b51acd1bc625882850afa1bc431b870d189e2abc0598d7a8de312c414285830afa0afc23486471b0e56546c844b1a6de043c6028285021e4dbc3c980e318721d3c258867f202630642608e13198a12ac74e89c325d21bc484f8cb2998b0fec7524cb39c9a182442b884d195b51647524c1989823a52258c2850e9e038c33f8c3926de043c60c84b1188a311e2558e9c988b1304087474f8d0a1d3c323467f8cfe552a3c9c793021e4dbc2608e98987313140874793850a1e4a610c5830afe15f461c846b188d0b561fb84051d6a0b546e84c0da4be5162142c2b901021374087936f050a13046f54285821e0ae4606808126de0a1260cc4c11c250a1601a8285095613044438ffb1d393036040810f26de301625e84c11d41221e7268e991cfa30344434bff848208fc6ea44dd8512045426e48b98afe15f47c044dd8d121374053861f1b9e191c3b7857f03a607743b2857d29fe4b3c6d088b915511376344945f0c8e13740684ba587ee5162143c689174909663448fe8821f30149a2810f1dda0a1c76582591bb604640408792850f3ba45ff8e0307e6043c77682431bb610341438ebb1cb2516490c8608981b48f43044bff87e6043c7768bff1d56486c602c2591bb52ffe2e982c6934f160c2be82bf08e2119c0408c3a8bcb00dc1fcc5cb29990f5e2c1858100a20fe41e842cb886a5a6a12cc2431dd1043e77482431bb604646ed810f1c0609fc12c8eab08863a4477482cb2fca08e403e95151c890b2e3fd88031096211cb4c8e2d1d960fcc1fb82d51d750966774840f1dde08e4722410f821e4fd4755410f821e0f5c765809904b210fc77198491e3e01f425b8eda84b30f5c7658099134e3aec01e810f1bc22ffc1418e911cb20b2c303803b0b9a160c2c083bb26fe394c4208383243e1eb412c800707a10f5e01e810f0b0615fc2c08605086a105c42b884b109a210471683f3293e491c75d804b00b20f5c2f28e4497ff09f47484beb88d202025f4d4bb01a249144ef4bdd856227ba5e1c471010906660cc83552e1106660cc8b449777461c7499106975b3a7c6048cc30c5233925d2c11505125cf2069c0430382034a5c8d18102252e2e7c68f971f2a3c5c78184d31edd079e0f3849c8f0b49e42d69279216a617a24fc9d12cbe118423e865f0f0a53dc24f48ff91fe10f422184ab23291f5e01c87d7043d2e1eba2815696ab2d542008bc296ab2d541fe83fb1efd2d567bc918e93eb27d451b4b15a9fe1b42563c3c702b2599a561d1e308212af63c1871f2fb5278e312934a82cf1ba4334927507b247940b389e32dcd280e4d78df70b661b8c30e431f94060c7a51bd0af1e76512a11ac2350482436250ac2bb10a1280e11a82411f8927d64fa88f108860c7a4fac23504823f1422190d893b72b6461a9821149927567d082391f6127063c6967e93030a6cabb496d854258aa275c9a10a0a13ac5aa4961881e04ba4afc1b52bc606ec027493f85861ac409c8314921355744e148eb85f241d2472c381022522d60fe9386915304c4987489185be562c39080190f061b8c6fb486da8f603cc8aa486585da0bbc03e46498c2241e40408648907f2544ad141f783fe07f40fb8a9729fe28f241cc38b106f04fc08945bd840a03242de48298d861b2c2d94771833e054419e95110da201f219ec19f02825cdc58042db80220b6c19e4233b12608ca396c45729891b3e26084c300f91a063c497428b3b04840d38146883b0a0495542c985fa00e441c420985d654ca0abc72d0da1044e34080fd27ea418207ec1571e2220a402c877120d603f413f82731f52041481e40fda0d2082483183f702ae3c44414803b00b21dc483585cb0092044c2d682c907764dfc4208849108a090442587c9114a414c2ce829912a20414135942b1f520c9cb6d974b01fa10bc83240fd8c0a39c472380b9011a19c420e80fd26751676834820920c60fdc08982c90482414c3b8906b0b9600ec1dd8841243e4dfc17385af0b46177c0ab8f1110520e9c81e86071ca61cbc1e686b300fa1b3c6ee903d02ae3c4441480590ee241ac7d48e25051a1672164c1571e2220a43b8906b088637747d44113a0d2082483185df07ee055c788882900760164024877120d6004c9b8805d051a0a6481e842320ca0b2421f844320ce)) (q (ReplayFast.packedGroup 6 0x1f0c14080350b9a087c5ff838f24151d3e22b84bf998a3a521ebc505167d00ce02884bf0e9e2a1c2348467153e07140198ea8838b1d4485c4033821e12fc1eb8e130e9e253451f81c5150e11a42338a9f00660f6402887c32d7a1ba408784bf07ae384c3a7894d147e0714543846908ce2a7c019801307b215fc2be8c4f1547368c2838b5c8067067c019857f0afa35cc6bc856b1afa42e475484ad0c4a3a745ff851d1d312a7e25f894d0e9e043c1eb81cb147d2a1e0e2810f07ae12fc3a78e130b0615f45438d630afa160c2bf8d8908fe12c475484450f863a8428e84ad1d392a1e08783d7097e1d3c4a68a3f0afe15f40e285831b12064473a41c5821e0f5c25f874f129a28fc2c1857f08ca11c4a7f86f71d5207146c58d610c46363251fce130b062a1c232847308e228fc6068bbe947f160c2bf8c0d147e2f3c5e980b3090a020475484450c463a842b38bd6950f160c2be8a87181a2f42543c57d150e30345e24a8788d2004c23380510afe15f46068bdf14822f8c059848517d63aa422287c30c463a8422c84210a462f9c3a68783233e39f4a6582fd173925363a7810f0b0215f44a689cb17b6361c2348d6d01622a8a4e5c5830b0211cc2328bcd1abe02c454f494d8e9e12fc2c1857f0b0225344e584650ad236124e5c57f0b0215f46ca8d870ad611a42338d6d1b3642e4b5d8d96929b12fc1eb8c051d411d3e1eb810f0b0615fc2c0857d0e9e350c6a28d3908da34b454480b1176607162b48191040e07123a7c3d7097e384c08780510b0615fc2c0857d13962a1c75081a917622edc5da894d175e11b4235843b088a3a6475484210baa51143a5871f0e9d2a1e4e583d7097e384c0878583188a164c2c88c47150e384c6068bae988f11b45d8814116592a1e2c1857f00262a1c0588bb1188e2ed2543c0130b0615fc5458a87188f12b46278a0f1d3931164e5857d097e0f5c709810f176e30360d38e7c93970f5c25f8e13021e160c2bf857d181a31146238d4d1a7a272c6988c4f80a212b474e86a30a3a1f0c75485d529021d0c2dd9666988f160c2bf85691a762cc423681772da531162c1857f188a164c2c885691a76117422f84ad2c723a72622c0510b0615fc2be8d4d1a7a272c698845708ba0f8c3e18ea9166635542ea8179105a42947354c0d897e043c2c1857d1d4230346228d3d08ae3a6421d8d30988b12fc75083d7021e160c2bf8207038a064469d84571a5e30e621d8e98981b12fc75083d7021e01442c1857f181a53fc10381c503d6064469d846b1a5e41b42228ea8981b0f5c2bf857d1a9a064410281c4980b14ec0e544bf87ae12fa5ffd699246a514a25fcc0500a21764a278c0d00a2481c008800d0bb2513c0878c3900a212b411b84bf17fe090c7208edf1cee00847694c39881201442ec944f1baa371ca2c8853100a370460cc27b05fa54d2606cdb30486389a602d6cd00a12f562c1857f0afa34ec69e85691a562ec405882b9150d2abebad89c3847238da4d3c43b2d3221743e4973f1cf9227e13d8e7c910f17544d3911c878310241e0487ba6663a52304c57f0afa06b439c856487af0f5c75286090f27090c6e1474f890611f4a7f8459233e2eca304cea50472545471b43d7a66601420c3d459030e3752087c051021e377c1eb93331bd50f5e1eb8def021e377c02885830afa12ec2548df91bea4efc351942d09b252f46f98609296e054470095db0ad21d3a304c10f1bbe01441858de9048237fa1ebc10f1bbe01441eb884f10b212ec2548df91bea1a8c00994bd1be60b2c3048e011bce17543a89481296e18449d1830b1ba50f5e0878ddf00a60f5c6f195151b611d3e21a845f1ac51bc634e81232f8d0a1602885d50d125112087c051098637aca28810e80d744c42c8878280a301443a7806b27ea043e6ff82431b6101ae3a7810f00d64fd443d406b80d612ac087406b8e9e4fd403587ad2c9a0fcc20482852d6e3752142c74f00d61eb4142964d08120fcc08781870de23ada0c3c5830b02061a378d459097a4f1c75a42858e9e4fd42c08dcd1da650bc75884092c9901ae3a793f5050a043c3fd806b1b9a3b5c9568e8280d71fec3a793f5050a043c3c986f100d51e4e25e93c71ba11bc695682431d151aae2038ea48baf026404b86f08b930a0ca5c45b59b6638ac70d83d7086a000a20ec10d24e10146028810f0bae107426096b12c9a3a8220ec5c900a20a1408787930982221cb26812b083a3a6428e94bd2f2a3ff42da86ab274e38842c889ff1aaa3f342b7441d8b06181421e94d31096228c20e8e7c910f13042628e1319ae21eeb6582432d651e4e3c984c1188d1e4eb2684c50f25215e2c0857d1ad9014e2c1858100a51f0e21e84431d311e4e7308e1e8baf12f408745c9850a31147548051050a043c262964d1c5501ae1218ee680a30a14028806b188a3aa2035c2850bad0146028826d07e6043c3a78409081e12ac03585119b9a090c769406b8b0612f4288879300d6534c42c887a8a23160c6e38dd51ba25164047884f2a5e372a035c4bd098a17242c185810afa00b43c994d3241659bc42b86b5109a144403583d11c2e011c2c1843d29a6212c3e19213033e514a3c9c79304863b7a3c9c08f04863b123a7c74f188a3a923a7c10f0982043c1218dc30232131425e874e80a3311414280511d52) (q (ReplayFast.packedGroup 6 0x275c2c18d6325d21374142936d0efa14d407584628a6b014426f86a325d20b5c2c1857d0a6a358a0edc2d70afa275c2c18d6300a2137c35192e9050a14e42bc80eb2bb6076c26c85d520da1b8423141db80a2137c35192e905ae160c2be8d6313ae137429c85791afa14ec14295db09b205b48f2846323f232043a1865d2db661546bc8d190d92076c4ff9641186103ae0f780ef01d6117caf196670da114e626f84dd0a3e0b5c2be89d70b06358c02886a325d20a143a8874d259e14e43c186e930a914e63a190cd02a1137e26e82d7050a04e4028885709be15943a3853903d215f42c18d6328e213846bd83d90a0634c22b2c139050a0b5c26e857d09be160c6b188570af23fc429ac3d90a572d042828d3089bf4dd42be8d1900a21ac43b581d703a61d94a7a989b1afa06c60d88bc489bb13742bf857d05ae160c6c4828508d2119c1eb8d7289bb15fc2be82d700660fde6a683b91ae50df6019810f086e110476042d7850a0b5c232847108e60f5c2d085830afe35841be805087af00cc0878051086e110c2208ec7038a3b0216bc2850066043c16b8437088611047638ec11d020f5c2008ec487af01443a882852e4e25d473185d5021e16045ea846b2dc64e8c582970f245a394437483631a1d0b5e16b857f1a5e014465b84dc85af0b5c02885a106fb15a426e42d78afe0f5a142c57f06fa0a1430482d707ee119426f8b3f0a0a34ba26fc2d7196e0b5c02884dd89ba05421fbc2d707ee014426ec30b25750fde0a8805105ae53fcba289ff08590b5e1be82850c12160c2be8d6308ae11641be82850c12215c01983b700a215f41fb942d05ae275cc2a86e92a4e00fc48f8b551a610fde22b837d050a182442b857f0afa137cb7384e10ef607a429a8aa2850b014430783ad0baa0df414286a325d250b4294852b0026467c22c86e12af6552cad0800f03da4bb2142c0510c1e0eb41be83f7050a119c5f5873e875b17543a586850c810a16019805106fa0fdc22c83ad080a183c2ea82850e8a11b6009919e880b16042be84dd1a890fde30785d518b65f121d6c05100660edc235846d0e7e0f6c50a437d80a252fc1be8457075a11ac1fb865708090fde01984a91d620fdc769440580a252fc31d43ad86fa0144a5f8033021e15fc2c0857d075a35b46ca84dd088610846a2846721be19f21d6c37d08ae116402894bf0066043cb5e96e70eea0eb431d844330a90df609c840500a252fc1be85650c66160cb5e96e70d3e5204879828b187e141c56d437d8aca44c4292870f0b2616441be91331ffa0dc2387c0510066043c2c1857d08f2358c221863b0ea21aae30784b12dc50df602885250c6644c41be8033021e1ac43b5858303ae074c3b285930b2215a42b3804f21ea1bdc31d8443177e345c6b481b1871206c231dc67d00651596019810f0b0615fc2c08d851b0e357c2b483b9139634e226ec5810afa0ee46b644058066043c02885810afa47e418494c3080a1374a5f89752442003c2b2863b08ae1194a038d6d088619f62548ed68c77149421686331349159602894bf0b0616042b292371a71159602894bf0afe16042be8457280e350c6a2856902a1137602891f9298610142bf858109ba18eca1186ab0aca350a31dc67d00a1137602891f92986251c00783090d4a137497486f50e1e18ec02891f92986251c007830909ba1c3c7bd94ed0c12160c2be8d628e1f01448fc86a52986137484592e88c1300cc087844308823b8226ec57f0b0215f4a1186ab08ae1194387440589ba014401983b729860c2435291f9128e0034007803f0c121bac20286d50e421e5c8ff861308b210b2202c0510baa3b9c2028dd68c130fcc18493e91332175489a8f8889bb0fcc0288033076e137408784430c111c3ea038d948d57160c2bf8581246e3612304c051298647e4304867d8cfa003c4a3467d86121a948fc92e90dea05b433e845709c919f623c863b885a3f9c30946098b0615fca1187571ac2159622b940689bb0fcc18491f9297e488401f8b55246e1cb225fc0072d390fde0878033006e0fdc26e40b981622aa2019c0b9006601441f996cc81733a9425f8ea100660fcc087840707f6370c74a8565006a02e4754889f0c12269c74c460988ae53b423c923f057e54a447740b987e62abc05c456580660fec74a84071b8612fc1f9810f0b0639ac2b288851096182475494d31d325d6c11d8e368c1362ac02d8ea107e601442ea86090e961d1431d80131d460fbc3c189b508ae135c2ff8e9929323a72304d8ab07e6014435586850cf9159601984071b860fec74a98ab07e6014430485650c761a143554609897e3a840878ea9088a182473e45658066101c6e183fb1d2a12fc2b2810e8d57550cbbe870e8acb3a841f980510afe15f433e872f0e9639f475181ad08ae30e42b2467d80a217541f99445291e523474c9455227e10ec4ad44bf80660fcc02884bf1d521d44355948f11de3a9420383fb1b863a54a2a8b05227e19f2355c4bf0d123aa225fc033021e1d3c3e186ab1b860fcc18c84be8f8719b42c18e990f86534c302884b11463a942e08e7d050218b23a7c0330e9e1aac6e183f3248102e674c87c301711d3e019810f0e9e253473e40b98b06534c42588a310ba1f243b781d303ba1d942e6827f01724e1492d494d8b063a64a69885d100a) (ReplayFast.packedGroup 6 0x100c05280510e0e000470b80030b0615fc0c38d3b021e164c507418780c636cc20180a50002385c028857f08ba429407e8071151503f6001851f021d02e602885830afe16045988b2f165a491422e82d5021d02967138db30b0215f4706817b0e022cbc599913f166d018e0008e171f6a00ca001c0030952387a029c0630032010c0da81bb30d5000e01984a90976426c767400180a6000428881d70006014407e86a3014a52dc00081b11c4e171405c40fd800606c407e85c504b903f600181a9014a00040d884c31b66389c05c824502d23832052c10f0361000e05283c70002014435184110066010c974942d2752004c9e39213061606d400185b91b7603f2001c033036a000405283c716aa061c20881b10afa026404b91230a6e1dcc1439417000610cc61140fd8256010c07e8029309e62a2000c0330002075c71380531da606c49e384bb1dbd00060d881d700a600cc02880011c3e090425d8e731b7a3b3a000c0510d4600cc0d88ba510a620142e283f503ae00ec25d8295249e09b410f82e7290a388c08494b7000200cca548ee083af130c0d8c0a51d4a1e4c0528ea51386377401940038362213c42c85830afe000c2cb8416836312ec76041a9822a00ca084c0331c363c7c71140b9817200cc78f93c70b6903f6021812b26e6192c06740b9814a0fd41fe8dc28003160c2c085cb086a0b2c001884b07a2210400040a580a217648f1803280a712a40198051094e12b405c80530de24ccc75080a51cbd014e437884d0952014499980531c6e32b401983f307fa04246e140b980660144a268e12814b0c24a1b40338362014407e81a90172164c0d680a50066130c70f41b1895200ca0d6c51d22665dd20d4c5a10171043e26184bb1c4503f6019810f01fa10dcb4c884b108225c414240fd814a06c401940b981fa15fc2be803307ee15fc2be81db01fa2f7c2c18d89021e11a405c8d7281fb03f42c1857d0352358c0d6846908ce2a5c6bc81d70a3a15f42c08d6d0b06358c1ec91e519022d042be85831ac616046b6908b26b233ea0ebc5810afa35b42c18d6307b22d04b738984835b01440ed80fd0b0215f40d48d6d058e160c6b1845d05aa06b469885792156254c38f81d72f9d0b5628f84d721561e0a163c5830afa06a46b189d701fa076c02882c70a3e15e485582d50ec656fa16ac57d1a6216046b6878303af1ba40eb42c7835a160c2be81a91ac616046b681db2a1e350423141ad8afa06a42c18d630b0235b407e851d08ae5b9c9dc41a9835a076c019810f0afa02c416382bf0352119c1dc8a8c858f043c0d680b50066110c07e80a5058e11e416a82d71c56069c74642d7910e0142163c10f035a00cc22182c705ab043c0198437014a386c0d38e80858f03f40528033076e014428e842121be0b5a0d6c1db0066160c2be8bc517a206b45208469075906b608780330afa076c5e2844301fa02941db805101ea06b424183d7038a0b1a0d6c03303b615f42c18bd108ce0eb207ec1db0066043c2be80fd057e06a423381ad178a2edc220837d05aa3b7a0d4c5830afa2f446b180b1154103f607e826d035215f40ed8bc5035b06b40528033076e13220d4c05106fa1cfc30440fd83b600cc2be80fd064211a40d48bc5075b0ee45db41a981fa0c8423480a5021e15f40d683ad168234c41fc81a9023201dc6d943f9835a3a1a1d6c033021e1104743432183b60294019810f0b0615f45e88d63169611040a08e2281fb03f40ed810f0afa120c1b180810c120c845e24363b0de30c207ec1db021e00cc2be8443178a06b407e81a91d0d03f605280fd006506b6052810f034e06b47114321814a043c71581a91dc10a16052803304bb130c71341db814a072c0ed805104ba1d44075805104ba076c0528033080a0a143a8956109050a163a885d5057e1a1432e89e529d205a4190425d8afa0974142852b014a00cc1db810f086e110c76382c79c561474b6b4285806615fc2be83f684bb0294019810f0afe15f412e8d730886130c715425d83b6119c23483f30a76067c019810f00a21ac43b7876b0b0215f42b5825d07ae35b46bc8d7d07b20a147638ce30b8a0b1a142c10f006600dc2c185810b960fe431282c71082060425f8eae84bb15ac0ed846707e6067c052810f006600dc2c185810afa115c28e863b0b96110c1fc92a3108209b43d68181000e0f4470b84b71d61076e0528033076e043c2c1857f0afa36240ed8d6308f2110c12e851d0ad60a1416bd6d71c550a1608786ab00a1097623c85830afa358c2bf8d89032202940878609245612c423f41db8afa160c0528033021e358c21b81b18986386a052c033021e01442c1857d050a0b5c0d8843708860df476389750baa1d4473185792afe3a0405284791a3e19241b18e50814b0b5c14281b106fa01440878033086e110c763875129c215e426e80a5080a03ae23484672171029600985d5014a61c41f18ff0814b1d442ea801313921ba4351851f286a1d0c075830b22ee1e0ca3589cf014a09741d641b180a2137c35192e909ba0b5c14285830afa358c4eb81db03624d5c967852d0d461d0c36581508a5b07ac2c1857d1ac6118c26b83d90a5a34c43cb81d78a0635ea0d8c2d70afa137414281db26c6346409c80510d621dac0eb81d30eca35f40d8805109be1a8c0ed82d70afa)))) (q (q (ReplayFast.packedGroup 6 0x9e3cf82bf000a009c16f805300261c24a35830b1b6a61340dd81b5283e2834027847908be1e1cb128064804f004c373802680a7004c204922f0782168c384802785ae014ca2e4005800a0afc15d94ba800b03f4206835908ce0c6c01394b1126a018cb9683f10d1211bc15f80132c4a5d14a35879f05be11c40a786832e3a0ad4c1c83a12b165f240ab819113de13641be9605000a090c11c8f2d09523ca21bed2732b3903f6009831b06b25894013814f0f3e0b5c38480632e5a0fb4235923b0d1260e407e4359857e0c8615d80d0829f0afc0a78013012e00a4064832108ce52c449a80632e8a099a190c013012e00a4064879f1c0a0b5c3c182b513d9009e3cf831b004e0b5c1ae946a804f0c6c23786890f3e0afc009840d08ce11c4a58946b0e12573c1ac86c10d921ef437090a5004e15bc2bc8f23105a06fc1ef95ab24963edc4e282b1031649cc48d402786420f7c41689df004d0c86a4b802686370afc15d896e85c74d1c9bc42df8c2613e216bc77b0dd20fba16acf0904fa3bea167d6871e490b2e02a846281d748fc07589b1279d0b1ec3495c6850b1e0c41697a8816f296405b8a54805f00bcae5425d808604a432595b083db55b447e41dfa7fe0b020eec30718065f2a0edc9af2511062e14d826282a7076c36585d902a61a9416f82e30316006400f8011298653fc102879d074a125c0e3980d065615b43a3878329760a8c15d8fd301e5054ebce81dd23f24edc0ed85d90d961694a7f83a1065226ec993829b025238740a9957705763f4a0eec721276e076c36585a5018a5e741af92b913fa0ca48288fb683b7031435286d3060e5e720ebc1ed0ea2076c2ea86892c860314a7f873f30aa548c205839e818b1b1406287450026075c31a87bb12b1075e062874503ae4294bce41db99ce54940e541d7818a1b140f6954a83a7004c37041cf809e52c2072c28d01ca1b8a08dc29d2ac9031606293b70e42046c1418097249e609c852812e82371e5c94080c527d655b436386bf1f1e1c8400986c529fe046c8fc922128f64ce48ff803f0ec63af423c411b93fa0316bce86c50236074c3a380c50e3a1e5ca7f8205055a246c0e793f721e5073ea7f891b0e3a4a0426597ef120e478c21940c583a61c743a387972502046cb2987050d8a1b1ca7f82052dc225f40e7891b21e6018c16080c50182483cbd484332fdd073e10294ff0576031c15c89432fde073c06480271c6645547e9886c83a7004c35f86c503a6429208dc0130d7e1b1408d81d38ec61b8c370876729fe0ae423f411b8d7e1e5c9408705280a1b1c3628013040a53fc3c185bf0e8e1fc41f183e70092046c0e9894301e658e42de8e1483a725ac9ea82c100c643ca08dc2b509010006000811a8363000444d41a980021cc20c3c0012dd105ee000922482c30004772412b8002077a092c0010f71048e00088da821f000444c41098d861b2c3a140eb80ae4f3a070d755062502de2868a1a80cb11e422f86890f3e0afc4b78e0501a23ed403182b530160e84b70983913da1a4422980b70b1257a40328c171a6d02deac480652ee6029607084031e81019621988332bd60bac2784063857e1b1c15d8419057e1b1400986bf0dc21e7c34480630e0a16fc05282bb0d8e429438f985f2f0a03ac23887f1158601942f780b681d70afc00986e10f3e1a242df80a50e2250fcbc2922f01d617bc2d080fda4e625aa075c71f2f0a2d54a0285a1134102deaf48f2f2fde336417e87a080c74b1403140a59bba3ed44f040958086033a031c6890f3e1b1415f80130d7e1b843c187bb2f3a018c30e8283012e39fc9eb984e80c70afc99a9271309d01461218f0e806705bc5bb40038d225ec2000c1d7000200cc028800300c6384c70b85d900cb10249174063800600cc03181bb104200cc0dd80a500ca0142031c0030066029c028857f03a602dc04c8095012e20840e080c100c6030c29993330bae3a647268e7d10ba09bc4088c21185e22e45298c4b1892089445e40b7814a014405b8065878201440198043242603ac74e82e706120c2c72f8e6b014a00cc02181230d3a1bc44388823059e0c6c09280651c6d03ae0838032816f029401980430382004c4af93a9016e3a742538ea0816f0f0402840a5800221ec028406380a21a8c97480010066271426c887a8007000c03180330086029405b81bb2425029601980130256010c00080930052017c05240b78066010c05b81b5242502de01980510d464ba400081f509b202969e384bb1d69018e0198115000600cc0318db30806029405b80b91c56043c29d8161021102e60409812816f02940318db30002385c1db80330b0615f4b5480b91c5618dc04080b71c1a03440bd92cf01d62d2a05cc0030b0615f405c84bb021210d46b140b98002385c2c0857d08ae0f6470d84351ad9029605c8d5500c636cc20180a501fa000470b80030b0615fc0c38d3b021e164c2c88a0e830f000470b83b70066115c2358e1b103e38ac0b0c8c510aa0b2a07ec0011c2e0edc3b7858303a607743b285810afa351469c8a8908ae11ac70d8d471a5a058421a8c1f07b638aa05cc0631b66100c05280b90002385c02885830afe15f469e8d4d08ba03f485240b980c636cc20180a500a21c1c0008e17000600cc2bf85810172061c6a192452946525a0c3c0631b66) (q (ReplayFast.packedGroup 6 0x16f4580453182a214c22dfc049144d092e1258b01057616f610a8ad88b77054c9f5424b84962cac2dd8b412f320b1a2ddc58d12b5092e2388b410b1a119c59d824b06ba6152125c2bf144e03743d382bb03e62b640fb82b5015e24e4578937d168e0924125982d164116e637496a50f3e1fc410b86c50dc21e0a2dac0472a110b5e16b870885ab0b5413f827b1ee9167e00f809701d9164622b84790a4a44c42c9859124c1165e086883e8b13130c02845839e023e0a2c0c45f16a9157e2af95528aff1b14333428588b20a122bed4f920ee13148d8456584b60dda29cc6e90026549c02d80288a6f0464978453582a20314ba245338cbe196c32e966d2af514c619e81128a5b480435795268a572424251426fa9ee26da0e2c68908fa071423f425f84be3f241378fe28a5318cc30d9862842711140fb40878026021c04b81b50376084c01489f105361e1a28ac3171e7a1c3466745118d1227d2278c11305f2567a26fd80309bb09f440e44d9822609f484942cb80b60b2a201c5e32935020604092bb09ae0b0426c801b0baa1914307840323c9136604082c12576135c3ce84d90c22183cbb3987a89b30204160879d00261c342ea890489af012423f44cba77e3dba264c1cb1e0a07da25fc2ad04d60dfa258c0b1016612121cfd5fd073e052e344814b2bfa21420a5c7510e1a1a240a5801a894f53fc6aa433f83ee0cfc2424493a83a12060a8805088df1b44a86807c88d3009c208445d8d120ffc9b744538b3e42da035c46500d5070e94a82072dd64a5c0e1443b910657e421596372ed607d2219d47904e30544089418d831a5e4c138904284a314c47058250883303348eb42e582665482001c2e700061bba096c317062a04b419482e4882f0bf417f807c880b09ccc2e44039256103409743ff9256102468a80b90092450a05cc0b9038b11cc40592ba817311cc040812f08e6020407180130dee1a24b5080d50f36191433f80b929123f4431b81690c1627cc2d0820d038a5494c0e85670b0a0d6cbd883fd2bd255bcbdd41c5838a006a1fed31904610f0e918819112fd0d9e10087d485bb036c08193472725093eb7a94a680a3416c02883c320a9014682d82dd20ba093c02842dd87fa0b747d3803d0a2a0d9a18cc40d06310b7682d840107fe3c3c8298281088600dc2e582dd1c5a4dfc422836705ce1bbc3e2903b05320b7c9b842dd85ba0ffc20143c3a7ea014216ec3fd049e103c1e1915f05ba072c0fb4403a68a3c3a1e1d059078612ec82a40b988e602e21e1d38320b6103c028424f86ce416c12783f30786100482a424f8c86102c7d3824f12da016408c8689080a40dcb5086470c1a08c48ff801a849f25b43448643049e40ec02c84170232100c9e185d520b6083c1389449083246d4906860f20ae445c0e2843b20b110663a594aa882f190c9e180590f465e0a202c6430d1224f2201c40b1f4d093e83c8951049d0ffe121905a87fb014482d43f98d7601f21e0c22311a21db419242fb85f661121dcc3b907822afa1fbc0c50eb50fd69d681d707fd0fb63a3874d0f050f8e1ec80f10cd252ca1efd31703ae4a021e8c2b5121507de0fb83e2869f4a44b3a41f795820d3c5e2850d03ed0d3e56081f708ca2efc2388bc7069e4d0451e434f958207dc2868473178907deadd8bc503ee2b042388b7e83ef2f245e28bc7158208341e88bcb2e5e27e45cb834f07be2f040248a3d03ee01c41f18465177e49643e787cb0fbe218c4c68ac708a90f8e5bf8ac087bf13bc56043d78bc20e349598e4887a30f441eb848487a31e3431283e307be235445983d087c70e341f143df87be1aec1f1d799172d0f7e72483db8a7616821ebc2b9257628f41ad82ad15822e9c9ac8b8887a3504ca808b7d177d0f060a0814515fd0eb61d684ad09863df21dcc14102862e521d6cf1309523c5a1bfc081051503d607a837f0cda3e1c1cfc08114290dfe37c866d01ea0e7c07182c106fe0eb409792bb081a5ab21d6c63702d225cc652801a873f17dc33680f5010a0e7c038850f2e7a40dc783439f81ea5e34042866d2e7a05a41cf883300ea085457f439f8df217dc7838f7304f655121bec3c723c90b7e2f1972c82af2c0456886271615024e34c849280675b9c3519404800b0aec0ab8033057e52ec4b780050f3e024c9238479025e4b2c067804500862d5416f86a10e0a42944d096e72cce501429485ba863718a4b0242df8f3e1c24b5286e52e05024e3cf8157057e52ec068896f000a004c16f841101fa011438496c1019e1e24102809300fe07d216fc2bf2fcd055e0198005057e50ec8518fff01fb1044032c5d9158500ce15f94bb01a21e7c238846b248a505cbc6806528765db40194065857e0344238978d0f3e505c2358be900670014b7382bf297625bc15a835b0065014e37593dc804f0afc19082bb056a1024013868b08e2119c206800500ca3b6415f896f0c6e03f41f885ad0f82014a07ec3a1057e25bc0798ed90c6e03f44dd943100c5053e1ab8f8a81fb3b6415f863703d20adc0b690c300c501960138ed9057e102431b8471081a001404b8063a4e6548a029d2731d59009e204840d309d001615f80050086009c233805328ba528ca5889352f9a51aa029c02708ce001402181bb036a073c027893528d60c2c02981ef22a9014e15f8bdd2131) (ReplayFast.packedGroup 6 0x30423f860b0822183499987750ef60fd437286eb2e261b5c1bc80ef03ea0564b3888e704a23cbc727809281df06ec0da82bd00260704021890301de116c0a490bf0bad182e0e0860a8c1b06ec0da82bd0182104499983f18f461c22060c063002606d40dd804312be013c41891552752117cbb783f1039e1e8c38480c52e5902668f28766812724ec2a3809300e24e02031c06306ba27fa031c60d018603040dd89c5012e06d415e86350132009c3bb8ac30b463a9c0314099818218d423f80970132030c4ff835730f61d9a31ac1c10b4118360e0860d0b423552306c0c10c17507c00284828b07574c2c14609ac3a0bf4b1045e78a621b422f1c79d2501175ec3c957c8bab1044a8d842c85030a045b945bfaada0c522bfc7970afd16f613e95bc8a6b14d465245ab8c7a3e1a2cfc5cd0fe9082613d8208821707a408543738c260dca2b2c10d25091536007859e83171ca42b2409b8136062a298c1d702a500be01d802e85b7007c16d452f80861de226dd3f1031e1ab41ba4487a13a120a22ac70b20e501fe03f878287c309e42d5427784ee1f121d9c1eb0a5d06a633881a887371e04c624385a54e179a0d7c54d035d08d611a88f085871a9c26d42b9938e0f82088c11106290ace4338a6c84e709cc19f42af8962296405a8a4284e712c405a8a46849743f461a4247853a09a438e878283a3155cac641b38f1e465a0c1d60711a5058eb44968c829726cc92a40a981522d040008b4704962d0c0a58ad90092289c0b18b21070e4f120b1c0a9168200045a3855302962b640548b4100022d1c1258b430092289c71d81f702c65b6c161818315e208141008625266e5cac9a489e3111a2c043b48653104e59c4169801d16762d1458980f10dfa383c0ac89ba82c7052c56c80a9168200045a3824b168601245138e3b03ee08043128b3f0d321c54b9581630039060e0a58ad901522d040008b4704962d0c0248a270c4a195446c836b2f56092459094fd0d3105561c881fb0ab618944f18769267d052e15c8001168e02a45a0824b144e2d0c156938d15e104ee45b9208815305540fb814b165605ec239967d144e092c5a18001168e1e3449284650b422cec29d865301ba4ec456c979916020e3c95d835b055a2c4c5788e390fd65c9440a8819252204ec037882710d24a0c45683b308aa02a43d7920882f705540fb80010ee22d140aa81f702962cac0008b4704962d0c23284731676289c32980dd27622b64b6e82ad1626204c578415580022d1c0aa86bb02c71ad45809671168905560a58b2b08ca2cec000815515e20ab456c824b16862d1c3c68625282622bc45d96790af62cfa0aac14b165611cc51380db04962d0c32a828d02962cac0008b470f1a119459d81550af62cfc38a92bb06860d6c5898e3904462064a20802510d21b6459e9857078e00cc2c2415582962cac232824b168619541468b450966204c45b8b1310d2615c1e384ed1c322cf20a5c15504962d0c0008b470f1a4aec0248a27055a052c57881d10bf249f445692910a0638e45a2835b16250556c338001168e05540fb856115b20e441258b430c4a058c45788bb0e821aecbcc8b0082c7092c5a185f90002605c5a3415595b259c410a8b008297092c5a18001168e1e34156966515e103d629881f68003092c5a180f50bee17e45a28001165503d60aa83a10686092c5a180f5168a0004b97835b009215042de8b13144e0ab457880db048d03d607a85bd0572092c5a18791160216f41568af102c62cf436d814a82c7092c5a185bd055a2bc432a81550df20d7c5138163115a4a4446892b704420924baf416384962d0c0b0c7913139052e0a588c7116662720a5c24b16861e440aa83430d721c0a07ac24b16861e440aa83430f3a0d5c58986dd01ea0ae41598ad915e2195405f8223115a22fc33a870304e6187c35881610e261d5207ac6f9055e092c5a18a2701ea05541ab8b130df207dc27f8b410f9a2cfc0c2854902c6052c163416383ee59f41258b43144e03d436e879102aa0d0c3588703119222fc3f680bf15e20ab456c80d1015e13740d9415582aa4aec5a0979d03ee092c5a195fd144e4f8457882ad0b7a1b1cc2a4155a5765e743ce824b168657f4b278a2701ea1c345a2414b84962d0c0008b45144e03d43ad853b0f3a1d5438994d716420e6c2fb814b03ee1e44b27815508ca2cec329817a82ab59f41258b430eda1b742598b13116e5b743f692bd1601052ea7f985500030004a7f814b02aa2c82000c00102c61b1c1c24163800211cc0b189550b79058e1f98d3316f500062438b210002060c05c9578800307dcb3e8a2704962d0c3638b0102a20cf4089838b15b20ab457880db00024f845a04001890e2c843638b0103ee054419e811307162b641568af10d8a1afc1258b43124602e43e68b3f030a4aec1ad8b1311520004bb8815902c6525459e4487890e05520c1c24b02aa2c840a58b7b08ba18dc040414b8e420fcc06293f11f965d1c83c845d1a6618dc0a5415582aa060c5a04385857216f20c1c0c50f2e5a8c4c3415584962d0c5a0879503ee060c1c286c716020cf41c08154870b2dec0fb8b410aaa0fcc1258b431a662b641c2928f0b7d121e05c85d50e7a2cfc0fb84732cfa175c2438b008baf07dc41a9239162517560fb86c71602054419e88e48b7b))) (q (ReplayFast.packedGroup 6 0x212442295e910961f24452804d22f204340e591410172461c220802122de110c0168f7300e202a2026c443006e172c046969728a6539427b8e470e2a07e40c289c0805b00848b784af009200b4bfc9182805b008425d916e804300849999189008e4fd40e591412bd24ce42d184bd09560174753918322fa576c909402188824fd47b9802d014e072c8a080b9230e3a2408986f122f203341d5808d0c0a16f401091890606224c4c4926526c21fec40180f901ee212c02687c72d2e106ca2981850ca604ac09d402183964504109811327ea3dcc903800d002212b411b917d004242ea378c2130226023c256917c8427044c22080a70396450405c91870426460a220c4411fe9145603189e68883072c8a08049088245bc28a811300c62084b774515888245bca2684c52311110622084af8986044a220c1cb228210de03190408397110438081130e1e45bc0e584431fea033421f91831e3e12dc8be41cb8e1e45bc3808343230e1a2422086f11fea072c21b91790c1e437c28a44418e02044c0bc80a88397460c387916f0e02044c7fa84af039611040fb4213895e072c109470fa7ea56e2380d5d706861c02086ca4d05160a6434296be81d70124bfc407b807e0434075807b24a91c06a8a90ac8dfb5dc465240878086021a082ca0902091bde14c8c6f012d1bc620591868d9f1a2c08f89f72fdd06eebde8bf2823f0afc5e1404d809a047c3d541b5837606d415e46998616038a2f7c507015117460ff8201144911d605884748b67042c7df41d78da2075a2d7c9ff10d915d6291857489e3036c06e8c74878b13c417b82fd00a10a3e38287070bb20fb435097452e5a16ca137c5d104dd083e107830104860a3a180c6cf2c063e0a107c3c5051e4c5410785ef25321ef455b830106b604f42fd85f73072103465a420f878a4c5405c85db041d0a3e36793ca841f01647ee820f11c6424405c896d051e50ac97782990b5e244428e851f0746280a147d0911c320a3c34c43c584421b3cb0f823907891bae5fc84928dc700dc725401d9a4e0072370c3b902251b6e19497ca8daf0fcc2c88b548da702a40a081f68047189c01146c98a02354a360c24320411a1ec2c8d9f307515e6bfe97fa838b0714a914115822a15e434340338dd200ca35cd39318391496b4086ae80ff44c4292842b1ffa44cc0fa8017003e01fa357c0cd24291ab680388ff2ba11aaeae8827f200d1a7e29883090da1025e04b869e8cfb19f447346a78b9a087a34fc283305258a434cc3a30f051a1619383a107461c8a340d7290ac90716b33891a82333b7408c915f038a457c48e860f010a24ac233893c84a30944afa43f982860fe233fc03f1316495233ed3bf09420c3a180d76510ca1b3c0418301209100be017821e8ceb018c8f04663855a0e844f7461b8c36198a333d8651465196e31185572691195e27785071549192e922815086cf195406d836689d7267c275464984da034416a46478026011434045dd8bba044a322c3350619190e0fe80fa82230d5c08846418f460d744fb45a98b5222dca09463f871a3dd22d5c0db16190ffe2ab920285831e3c2ab93da81f7036c07d424d8ebe1da433d41d78772545c03e41698c8e075c06840e380c6479a05cc0490c7e16ac1ff863f29fe1a2405c804912f605a4071835f041a4dbc0a8982f11c60b041268ff281c71a2405c804908fa038c7e889cf0c8a1bac30797808c7f1a2432386890172630a219c3270e4502e605c83ff8d12012424183ff086518f603181508c77075c48746398ec6553a237c72f08dd18461c788368aff1e5c0098639058215fc30889eb0c1e1ba447d847c8aff004c31c82c10e1a1d142bf46398c7218fc6904637818a3d321fbc63725b20fda31bc0c50f2e1a2438480c51241183623594f68c17258c93d45d7821a00f4b67457da52220941e0455f8d1243ca295c2050495121e1ad92ba88ff0ab463d44739aae143459c4433809218da20ac27f1fb10d365c08ce8867f33ac58884f519d90ace7569201258d09ce9a291dd04e608e486e4273aa2a103c2be426f8b9a42ca128c241047e3c1a03cc079204104a609493ee80e701cc62141c78ac6245a039c07315c504febd7988c80e704fc03987a904de11942bd8c3d1866312420a81c70dd25f6cb8e870900661ef42068251069909be2828c2484a301dc0388c2508e6295a039c48500e631541288c09071e10ca128c13f25760d740e3407380e6302412895cf038d094637481c78a0e314a039c073027f1404626407385ce0544242813f186601cc05c846508e61f3461e8a57035e3122039c4850092309452b80d1010a01cc0e38ef084974b7403193c0848b1ba4aac41c7896202bc6194165848a08f41924149867e09cc1594115ac4e157cbc540efa7fa092a067c26f0a55030610281910c42018c0e340959f7208e47ef4093ac8a3572031c11501260aec0318094812707042d08063037606d415e8013008611fc2418093082254f44af91548127120c20480c10086018c009952701263662060c0630086033c063933308fe024c0dd81b5057a004c0e087750ef61e04b8980c106be41c40a495e301de0b0c243959904a21e12060c1b503765c4c3bd80630086033c063933308fe004c0b2832b01de07d2049c1bb036a0af40e08043014e04e41a1941f000a) (q (ReplayFast.packedGroup 6 0xafc7a0835d0095013630388970ff21fec40892170d4d012e02480b91eea19b415f81dd1e72181c6df8049055a0d5c52c8983182a2b9407f815b0f9e1f2c3ef8827009a26343fc80392c11009602480b91eea0afc0ee8efb1e72181c7a08ed91ed60e8434283a302163d14048835d06ae08ac9ee804b0e2600943fd86a71daa00e47b4811300c61c9a012c3a90f5a225c1ea83d30d2e0094a208c6c81230ea409e835b045648c49ee804b0a5e1c4c08980390242087c3fd87ad0f560f541e98091004a595462c42bf8532070c637813d07421e8c1ad82a9a46217a404f426584fe00d42e6821f0ffa1ec42ef8f770df608e42fe8f272aaa19b40ee8299038631bc1f8813c83bb029c30f8f39263a0a3446541c3853231bc1ab83a1074619942f485b2832f044c0948f44829f216c7a240538f3e04bca3592c50562014a0a6ce650455000615d8001025e0afc000895125e24b940f082b5029e0aecbce80270d12065c35f86c72e3a053417083c5299e43cc37541978002053c15d92bb004e1a240cb94512a4643ccc2a833313e9065e15f80012f3a4cc44a892f125ca078415a814f05764aec0138689032e32bc96f4197aa3e098c1e290f30d51000615d814f004e1a2415a80010742065c879833309be1a2474741978d12009c87981c30f321bf499382650d22065a0e1c65902360aa40ee819680030004aa280010762053c01382bf018a1c1435f86c5268a12140a881d310660fb478240018026000423885b9123500061d8835f07f22b94344802708e22b8400084f315ba5d84c5b816d1232070c29243f987620d7c3448467056a009c15f847107f229642868a5487f307f4038955b0a1a13ec5fa8c3b1862310416e9761316e05b420989191aa10ec60a786c707620fe20ddc1fd2b8201c420a81bb187e2fdc60a94fb0f9510560fe80710a1a06ec609940d2f461f3a1fcc14f0d8e55121a0c41512ad070e341879908ce2af20a7c1c3029e0c5c0a786891242573ca6b82b505764f34a3087990eba070c18a89bd004e0afc1d08357022243cc98d976307f10c86c0a8492829f0aec15a868929ae0c8429d93cd2d820d041af814f1b3211c46a443f98c1a3ab21a0c689279a518438d879911e6009c15f92c92f1a43cc2338bfa86431a243ad41c385760ad434494d7004e1e6415f8683064205449668e3313fe53fc49091ef0e12070a190c2bb056a1a24a6b80272e3e4f34a3090f3307e548a0e1c2bb056a1a24097835f21e6053c75641bf83b608ac3a387be804f0aec013877e80cb1594097402780ca06e40df82bd000a53fc0e18d55004e03f20e1c7990d124a04a7f93cd12421c6c25380272e7501960e1979d057e51746ec86890642009c3ad80650386613a190c689057e51740e1875b284e491cc2741c3857e0c8415d8063282a1a243ad82bf0a6253fc00293ad12de3ffc1028647038611a4ae641c3856a0afc4b7835f29c60d020bdcf751ee2070c21c8f6c810b106c23592bb06b6021469f85071659021620d92bb06b60214ac2817a810b106c95d8357010a2bfc15d821515ad021620d92bb06ae0124042868907f210cc15d8a6b149611cc54894ff01a23bcc51d838b1df511ce314863e88674aec1ab8a6b0576085441943f983fa106c23582b509e24aec1ad835700e2040c3e5929110c60fe411093430a0e31e21fcc20d25760ad402480850d120aecb028683009202142358689086611cc24c83f888e710f43f444338092021423587a512de52ec33a80d1205e5bac34895f1295e4ddc1fc441b8576012420d83432f19106e219841b0b62404491b87a7056a1a0c0a7894925a655b2220c4731ab910ce20d835b0b61106e15d8d5506b600143d38049083620cc12f82b50d0626fca30836f12b9106e6aa835b009202140028ef31df10fe635c8bee87ef05443704291852209c495d42918d922cd2138cb350d922cd41389799281109c61488cb5166a09c45dc80b900920fdca3d93cf28125b84b60943b0f465e0c838987887ef0fe42838d5b07ee3562148cb3504e22ee465a80b900920814547808508660a44031841b1a22063cba18441184a0e342dd8d5a88830a0c8d580710759106e1c18d5b0c6e53fc7614291966a09c45dc82050836125c8e2956703225db4148441b84e22ee459a8433009202e420d8049151e32d40a1827117720d0c6ad86d1071a0e0cb7080731a2233c415682d102b631dc12487e1131910ce59a8049010a09c45dc8cb5028602e4089947b08361b44b9696e1046257a220dd4ff07ee3b0a138ccb504e20e2c03983a1055a31dc0248a8f071e356c3ce8145033e106c21998a7166a61fc0388f0b044633c41ad9408883732d4138838f1ab602e41c08d1129ae4b9c47e81e9166a0a46a0484ef28e2351a138ccb5028a067c13842138092120a0e5c04908f904ee13e827b200904ae1ab9230821b1b0478440f984d6007c410929c809b056c36f810f0d360c8a016c021048600b422180a705aa0884619828b04920a6464180491532036c14888190fa6040c0fe80a8805b110c05382d5006e60e43458683076e250460595550c0a181c7b68f3911ee539c14c8c6f24d900860e59141009a00b47b984410172461c010916f088603de0248540809b00b422080a70396450405c91870b7a00848b7844300920fcc2f2937f1082) (ReplayFast.packedGroup 6 0x3044834743804e52e43a0d4ff09ad18e60628ca4812303348dd8f9a8027004c31c40498092024205bc049016d145602485148e7f01243a445d180921742147c013051d16be02485ae8d3f012434f46498092192209bc013026d198e02486628e7b0124c124731809238c2396c0132f3d1c9e024959082c701240b145d78026175a391c049263915fe024857e819f01240674713802620a2296c0130a590abe02482ae850b004c14244bf809212fa388c04929ed02060248080829301240a441df8092077a117c049045d1c3e024902e8a63012429841538092054a1bfc04906fd127e024849e8e0f01244ed436380920d8a084c01302111c0602489808dfb004caf146f180921c9a2b6c0490ad9163e024858e8dd7012485c46e38026253a370c01328dd1b7e02489cc8dab0124bc646c980924c42360c04920fd019e00980668a8f01242a342a580920a9235cc0491cf51aa60248bbc8d3b004c481469b80922f9234ac01330e91a3e00991568ceb004cc52466780922aaa332c0491bf51966024896e809b0124026465780922652326c0491b5d18fe02493728c6f0124419460d80925bc22fec049297517ce00987f08bcf004c3dd45c1809255da2dec04928b916ee00987428b7301246f845b380924b620e6c0130399035600980d481e701240794565809228c22a0c04914f514be0248a708a3f012453a44f98092287a014c013005113de0248a5a89e3012452344e580922952265c049143512f60248a58895f012452444a980922a0a253c049144512660248a448927012452f44838092297223ec04914d111ce0248a608873012453144378092293a219c0491451108e0248a34883701245484415809228921fcc04914950fc60248a8487ab012455643d380922a4a1d9c04914f90ec60248a9a874f01245374353809229da181c04915290bce0248a1c85130124533428780922942138c04914d909960248a38845b012451741dd809228aa0e0c049144106a60248a328347012455a4197809228620bdc04914fd05a60248ab2829f0124532414780922a62095c0491501048e0248a4c822f012455840e780922a9a068c049153902260248a72810f012451640618036090c010404d8cae199a025ce8f09bd00b685283ed0a3e15da012c14511c9006e0128f69003611747ba401b804a3da400d964d2d9a044c0448f76803700947b4801b2666481c089801100960b9c17c82f11eae3d1435294d12bd1006e0128f6908123dac1f9801b1df600840248f7704ca022417982e7032d009600d8efb2aaa57a405c8f75005a555405c8f75009657a400d8efb0042009479c96b9053231bc1d0868502163d1417982f11eee044c27284a90995006e00d8f692aaa012c173944d00c1006e00d8f75010e0a0c79c860704da00842e3804d076e00ec20080e71eda03447b8843f18160eec729866d0e6a57747bb841111ea13e2073c021080200ec1db8607086a108c60595e9051a19b47c895dc81a301244f484ae810f0134024804b05ce0344073804912de034402582e700363dd402680430382038c0438de11ee23d5c7a08f6d08720d4a073c11306060bc47bb85e71e890226181804a80370134024868905120a1c044801a809b013400995e900960b9c31e811306060bc47bb8f450e0e1c1435283270c9a224436a40619eee0c0c179806102250226024816880c3018c021814e809b575c7ab40258b8209e405386070c3e092433685f90be6012401280611ed24c74145828d1cb60ea44b484091ed500963378dbf01121a6c33886970246206c34e8f6f04f2009411c82e705e2013408988e71ed1022634680490cda029c30f82491e8a5554af48025263a0c9c173829f01cd01861d393030bc9013622185c10bf219bc2f286e311a2045a025c0492aaa57a405c8f75004a01340258061051a0a6479c88cb1df604ac0448039086e044a044c0b91eea232c77d86070042171c10f87fb1006487c3d687d904ae22f4003800901123db4b7785150346067c0898f6b22ea051c2ef9486825702e47ba88cb1df63da401d9677080a3db421f85151ee2044c25b8f1f1edd018605c8f75009a00842e3804918de018477d925d0ffe229427b8f6d01221a2c341837302430e8409540918172070c98e40619db231bc05c8f75009a01248ba812106ba0e841d18357021608b411585e927ba48c42d185ad012241bc3938d9d2f4201841d9806302f5048676c917518de02e47ba804d0d161a0c3c180910242005c1ab822a8243012415d8e3081233da4aec843f086a3dc4a6e8f6c809b02e416a86f7295d012e012955501723dd401082392bd2012c6378ed9009a31941d0810b01223374070917504e103860248a7708ca330cbc88ccc812316342728cd4809b57a40109555004a012c11c82bb1db201245238bed01b60e840858ad103fa040c3e5929126863004233846b01c1012e15a82ad00e50096aaa80b91eea008411c85c72bd20904024866d0bf219bc33885f30bee0afc7a08f3903ba009414682a1009604f409081a901224b840268f6d074e0ea47b481a31ed506a605c8f750ce219bc2e38dbf021e1c4c8528f771f961a3c0d489a90099048602487cb01fe0ab452340918d2e1a547a28a071edd012eaaa8021048257a42e382390cda17e405c8f750cde19c42f985f7004a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d5492c82e3190509e62a1986304cb38440fa425f804a1c32099c1330d5d096e3e787cb104e4a441e042538fba05f20e9c00f04f106be311854b0899065606e94a08263132c0988507097904c6265819f06ba05442788611006213da072c4ef18590386012879711c65c0ca3f965f032a4dec1094031804a00c40408f4c818b01c41384031804a097c7a6402581c200c436382af2e66168430e80c50f2e1d642f9899b0c7200941a240e180620abc4dc8031055e168400086bf0d8a038438286e309d6473ca0240e180621684b0d84ea81130cf40fb40318d7e1b143cb8747006202240e989bf0f06429437380e125de42b2070c0532bd1022601886bf0d8a1b1c062808901ca03849fa81512c56044c261962081c31afc362808901ca00c4b8e85e92bd1022604487970d8e1b143a380e1214a04bc12d87830dce26fc01880c509ae159c2c983fd2bd1022607087470d8a1e5c3c185e7137e022401880c508ca15c421090cb2bd1038636287470f2e1e0c2f386e9214a0224062840d2576135c2b8892d0a6e525a044d6cd00621b1c062805f87ee4d14ac440318d7e1b1419f81d301ca1b1c02f80310112140428f8cdd18c64d64b8e8ca08113017c36286bf067e1b1c0e9803101ca031455d84f916162c249f08ae88063017c35f86c5067e074c2dd86c7018a159c0188abb09f22c2c58180a90c1e2c1a018c6c50d7e0cfc2dd85672c6e017c36380c502a2074c07287510a761e5c277971d2576083409887670396033c2f4826d04a60504070852f074e120c04482711c7a00c2070c1cb04ca06bc111807126b2038481a41af98c2317c0d78c5c84cb327c64d81af1939094e1328b9f170a4d645c9405f8d7e1b1419f81d30b76135c170833f2e3a1afc36280e50d8e1e048e585e9018a05440e985bb0ea21e5c106856700fe072c09881f7019e0c0c02f94052d2610247d682ed04a50c0e1a682fd058b3eb44ea93f505890b8635f86c70d8a0cfc3c091cb2e3a03140a880e50b761e5c31d820d0ace01fc181813182620b8473c871124650c0e0e9820d01ca16ec2b380cf03960e040a2838b0bd21d44018834d13aa41340d28303058a514484142c5858a5812181c0a909de090c1818d6f19f25c9463f434da3c616f42cb8ebc80630fcc2f487810ea21cbc02f94050736195cc5584090bfe0eb47d6954700620d34816465791fa5ad4973463b867e1afc36281d30b76135a1a2cbe109d21404591433f8e8e1b1c06287970f06429437492bb02a20cfc028899b028a18e219fc747214a4aec3cb87830dd226fc36286c7018a266c31c838b0702246c12d8345067d18e6b1a84e90a022b1230ec6c7018a0542307c88108e9096e4df878321de096c2f345f1ac0210e223ac1f908e90ffe3c783fe8bc702e43e645878c76570a085c1e3021515fe15792b884e709cc7cf456f850660a21cfc0b9073d14b62f1849ba9fe0fd221dc26d26d50a16307843a84f30a14b8d424f84f2093a0d5c1ab093501060208f8489cf1bd429642d9a21a1c449374133880e354200cc6e9141e5db4ab6801f003204cc4db8e05141a117caba872707da4afc39481cb2d16598cb9682b1264e0b620fdc1fb03f2139213ac2750225097e34480b90afd096612c825e84eb40047d582750909118e34486ea855f0fd405c92ba815f0abc0fb8c35015e0ec21fac6890426020634486eb0d1202e40404247848e098a096c12d03e90f9e931840f0d5d0f9624a92d6821b195c8fa86871d5a02cc314810c86ef02a4038812286e32ce40dfc0710835054e1a885f709661db4b1e41378c4623b4084d2b33141041e2b792790c7215c206ac577311215ba064c0c901aa017c6a440d5804e4aec06487470d8a1afc85285bb03950326a7f9383293a47842b3879b2a9e277c47140c3a4f2617c65287052575013e689804f082103061ab82ad0455026604c94ff0b2e0264363805f018211946a440c1813253fc02f85bd0f36513401381cb0822344c44a87470b4102663638d9900bf041c009809929fe513436186cb004e017c3b3879d040a039406180c101e206e43a3821306e21042061c0270e81017e04c8013060e1b0c365830b0172240406480c3050604242c381370032054c02f83e507ce3edc94b80d52d0a570c30e41538b0e1b84273871d0f020fd430e8fb70d3a4a5a084c09900261b0c18582e52dda004c36180990ad6128c00c82e5061624047db802729fe041ca2686632a7a084a083c09900260c1c361830b1ffe00f414a8901020e0b942b64107807a04dc75980551f6e0fd204cc59700261b0ca4e80b901321f34251879b0b7a513418581070e8e1d0c0df91a32369041e2d08099802602e4a5c85c90b7a1b2c0138357055a08ac04c810725721a3c1094107804e0fb408484d6813302e4013877b0f024eb433a85710c3a108426b401380260264298949d0d4a0b84a5c828329fa5db491b40998e420ddc9f585c880271e74231809902a65274a8f8107004e02e41d085972ec22524633835f289a17c400987432eda284426b4743875a090c11b95028be31b14bbd83ed0be2165426b45b385d64122231c2ad0131054e15680c506be02e40a989488133009ca5c94ff08c615ac31c927909ae16cc1ec809888c71d0c060c0b92b8652e403189dd29fe009c060846307b2084a060d4b90746) (q (ReplayFast.packedGroup 6 0x94ebb080010f4e00140fa833106be32642b6825704a609662d7849684a74934129425783ea00140b789d9238a094e0018ad12dfa2dc47f7424f885a524c04ec017003e0274a3b81f484671e9c10580052fb6184c3c1842d2262003c04e82950c4225dc78c8484844f14cc3d383a1056a31bc085861306e60992104c6330411082e002868921e609b41e84209800a5eca09fc559027d04662c48028814703640814005800a0a5415d924e812f4f24088402780ee01d40d44005814611a40ed80270d12001410482b5044e08cc23583a1057652e432c822b062604641e880972be2082c919845f16aa0c6c220423383b6001411382b50f4e028c234847905761684a5c85fd0cb215a4341822b13be08cc4bc95f10d1249ccaa242338d1245ac9f99544844f0ad43d381db000a028c2348357010a2d5434182bb0742196411982270e1e1a42119c46b08be1a44b4a4227a8323822104c005014611a4104846b04650826051846901ee11e43d285a105761a0ca5c85fd2d8a5bac4ef83ac83e3033412182391e5610d479441198d1207c2051c119014507c6939831281470d6410281db00c60aec32c8647008a199415a810b1fae028c344927283b70aec097411988e24e0a046c08d0151043e35096e4817b4294a3e40a3aa465a9448d408d88ce16c40fb811f00d2048c6188c2b24b21f44447850d27a630d412f8c3681175a2caba82aa801309ec0d396fb00121f5a01cc5d71b3100de9a280068053060400380a3006e00a40c08007055e45441139439014e00d48ad80390116439c05e828d011a232a05ec10f0117016414c829529d500e60c08a36806f00dc0148181000e5bdc01c90e7011602f4087c2af22a2439c3038fe5006a089ca1c87670cda093c2cf84051146487c9688381227902f604596f7023202f43b38a37023e1a2c00080590aea076a05ec5b10ecd022e15791510c0e5bdc7f2808b006a089ca1c914f051a232c12b82e7102228dc14f808d02320c648a383a90bbe1fe434680bd090a3ef44fe8205301902f6b7b811906323f94058914711f20a1c268966922950236303808b051a095c90f88a3101e1f1c05e96f9071e44f201cc1810052023201bc0290302001c01b803921ce02365058a3680735bdc7f282af22a2443c721913c806f06048878029000e089ca1c9149006e3f9404690e7021e082401c81f0821f043c3fd4209843e0bc40f8c07b00a1043e0c08227243e54c489e408d807a425a01bc181055e45448a486050756443c1139439229e39a401a915b011a07c43fd88030ffe212c3e388a529a600dc05e94e524b618c406e871503f2040c338866f26aa1f2c08785df0d2e225a0f8d439041244f2014c181000e00a40cf85971fca094c0f8805084a7060412c800680530604003802901473f946ee8a368053060400382af22a2089ca1c803504a64534135913d0e7200a44c891488053028ca1c8a3700b20a649b8942b28e617b41b082db059200a401f805084d7029c1298119229a00d41579151044e50e48738607287a0f844a287c70e5e1cd4146880322a6497451b82e72e5a4dc2129c25304b3545451b4253a29e0abc8a8825910ba214c02880a7044e094c1f9840d228e09ac228828b006a029c319913d229249eca2d8c1884d7453c2ef8051079e534c26784d12292452c28e9653253e454c3868311286509660288805183244f2129c051227a00d405382af22a2089ca1c914f18320a2c3fd88030ffe1eb442587c7114a519c8a483190c662d5c862914708a2452c2ef9464844f089c2058258844f454413e913c83e3069c89e4181a7ea001e0038f59030211747b24181800e3d6412981f104a63c9417d8299000e3d6409c81811ec2481c006800f251208ac2d682df0b6e09aa0c0c139044e060477c42fb8c3e089c145812e84a7089c77c80350c3e603c2e680071eb23d9c129805105f6224c3fd88030ffe487c42587c7114a3d8c792833d1e6e232ca6d88df051a0d847b08ed91eb60ea42ef831d079a3d7c3468693011e3d0c7ae814d094262dca33433d8c3e603c792825300a23d9c1138ef90b9a0a6400d84d30e6e069c7ae8b750591094e7b382270c3e3c940038f59095604bc7af89a3059e19f2113c12f1ec63c9400d82271ece1c3437d82ff027a0c5c12e830e844f001ca268f5883e34ccc02841818a7611142644037887a5462003c007055e3d92003c00709763d82003c3b7006e001c7924037a13600da0a2c2ff003500de2c48f58800f187cb2d8ef9028a19b413f82211eb200dc2e58f6303e20eec9bf88411092487c3d687c9044e3cdcb5c8f5b00364aec17e805104a6060400388a108a2135a129c2e72a55089e13f8e251a4a089c06d829703f25c8a0f8c5f91ec5051630f965b1df250847ac81451e6e00dc2e596b90036094c317862d24ae1cbc2cd8f671ec624c40f8937f0df25292129cf59114e211c4988e2c828b00dc2e5824f080a067c17381450901066650486fc815f00040188199067a4aec2f194ff015e33f467f934119ee11942878cee815f07dc0a081fd00e2056c0be87db252220941e0850703ee05046ba8c85030a152415680af04a50cf6018985486071e2c2fb83030eda1da4460870286071e2c33d88b1115e230c45d83e485db090c86342e3aabe11ca170c2e11aca33dcb928c7c85c3) (ReplayFast.packedGroup 6 0x45af41d3800234220e5c001039507360008c82838b0004661419980022db2090c0011b01041e0008da881fb00046d640c380021d44086812101fa159ca73913305561c8c08380fd0ace1d3404c80c2820f4aec07ec001039a135c22b82130ea207140cc80fd0ea215ac6dc828b0132041a0ccc001038a066426b8457021a0fb401281d325cd03f6156947301fa0a2a0e9c307065623e430a41cd8002066426b845b08ae048408683ed038a0e840fa8331039a000418381df0a264c3a0e6c02506bd071600092e503c61d340f984d708ae00942b8851d30ed0666000819903c207a4294875109ae150c090845b0c3606f614581bb80021d9a0ccc0010a8607a426b845b1f6e0712090c0010e9a1d1c4d781210e260434350875107da532c97d8025039a14c4a7f84d7084a066418680990375066689581bd033107363a68747135e048438981c503a6109408686a10ea20fb4a6592fb039a0a2c2de863f0132191411841d38002164c2b381210ea204341f694cb0e9a1d1c4d78713039610ac142800f066e0adc90392ef082107363a8874d0e8e26bc08686a102420fb4a6592fb297243cc38981c5004a1194aa241c5800261b426b412180021d340e283df0242135c22b8213039a03f620e80fc839b000409082130e9a00940868ca50a861d1c4d786a107da1d440e6837f13465d6419a9228839b1d340e283df004a04343a389af194a150c1f68751141643cc190832f074238a20e2c121004a1d4408394e703770a2cbf04121804a329408683ed0e9a1d1c4d7859304f20cdc806410d800211640868ffc823f176490381cd03a504362b384d68203597c076d0310009027604e80b929fe165caa7879b29fe1f34a4e89df1d99037e01e8597037215b205bc0010425027684d8063017239bc3ad408d800202a45b4862316c9022e00084d6810b0bac0414015802a5812029c5730571005e0128448802b1cdc002cf35273100060458085002a014c15d808d268a0a541ab846708e2000415a8005016e06ec5708fc115a62b3c56d8ae704024e449ae9674800b0ad400a8053074200049a284710d12005c00290f32c52098c74b93f52f81023615d808d08e20014344809d0fd2581413f9522813b005415d808d08e20ccca9180050abd02366aa808d0576001434495451a92386421d408d88d6021400b80050d1225942924085810a6154045c01506ba014a042c01500a60d7423882c6802b014c00286890f4e0ad415d8015010a11c404590f3011a0b5414a826704c626b4bb097ee811b0214238801500a602741ad808c813b02a4117850d00e20ec2046c0150119022e042847108ce0fcc00a80a905760ad4029837702462fc404e95c103fa2fcc1ad87cb069e3042042c01501520aec0028689268a03dc16a8505183500560028689011611c49a28085011611c49a282bb002e001434486371aa2006cb66964d082e00545fe408b85761e9c00b80050d12022c9a280df0c6e040418987092d9a354206fd345000a1a24042c2d509be101c042843a8117022c20782b508ce022c14a86df0d12005c002806907ce0aec02983a10f4e3a1446e8683081a1b247d682fd0472037cc4b8dc92fb9037e1ad94b308ed022e00b80050d12149406f84090d06014c1af846705760ad400286890876022c08581c48117014c03082bb056a005c00286892c0a1fa404580cd087a0a3c9b3825281bf0aec0008053000a1a241ad98b7021902f61ad932a814330ac1c68cba813b306c2338c2a811b0aec002868900d210ec1bb405383b60234029811f30a90236367805380024d1420785b1023e005c00286892f81005e046801708ce4d14792801708ce4d14046812f0562005c2339345011a014c235968720210236046835d002e1974046845b08ae1e7c235834308ce4d1410580050d120aecaf68001056a0e8431b95eb12161a4400d80a12ee63bdc05e850b09ca2fd460981fd013902f656a8ae72f92037a050cc2307f2303c56b8bef0ba202760ad80db04b6040a046c2bb002e119c235820b0625022e002868923ed005e00286330d120a2c00b8471011a0274105841306ba0d5c15a80b703765e5a00bc20b0826005c3f980a9024630ac0fe82dd0c1a2fc200bc08d013a082c209801707f210dc045849913560d5c25740178416005c05e8c1c802f11e43d29345011607ec0078017014210a4b2585a521ea48445aa40a1811607ec0508479268a023404e8005024203b20fdc4790f4a4d140468005085a10ac3098c6f01db32dc25887e881174d14319865f01da10b42d685a501160ef45aa40ed8cbe4d14319800f003e03b4b4583bf16a902f61058413010a303c4d5860d17dd023605e808d04122582046c0bd0416613c08f85b1041212140fd808d309e0a5421685ad000a1a2415a937113e902f69a28226813b027405e92bb08f102f631980050d120a2c105809d017a11c4119840f090a104c0028001056a093c18f851106c630ac61b8a1717e1093e15a87a704160164b438b791d5908ce04e8227841204ba05ec5b1013b089c105841305760e8415a82530d0600043d382330ef65d8412780bd013a07ac94a81510005094e5688bed180213c439e81fd05b9027600082330ef65d8412780bd0f4e18cc105800506f627cc04e82530b821b7c0798259249a5ec45b8873d0035))) (q (ReplayFast.packedGroup 6 0x91a015d2f5285a1c6c3aa401380264aec05c804d01320c1c03c930f0056137c0e18e8e8057168400992bb009a026401580790ace07b4183836101721cbc04880af0b8e032425680c28193044c8448229209d030e80b917f034e0b22057d1d1095a424a048c0132576013404c8091005700ac90390a88123004ca7f879b0b424aec02680790ace07b40488099018602e402080c3019a026405c93f5015e090c06440af85ce1a9c400883b060e4c3c1b0872f038601841a987e881230c1c97381e90d96009404880af03161a54b8340af8172551c36980a90226141c13e8c34812307a41c084e12e0d01e603c94ff0122013401280af0da6044a057c5ef1a3501e600992bb009a168404c80c30172159c03c85250a6e5db4020407981224aec00985a1009a026406180b90ace53fc9fa920700225db405780b902260324070824300f10386258827b02621212064cef11e2a10f478e40af815e006c3248485034e12b478140af815e12b412191d0815f090c06640918026013495d85a1013202e414581c304da0c1c36186cb0186009417385670b261e6c04895f3215202bc7d686af043e130c3fd87ad0082594cbb687b5003e26dc108829b07da033c2f58451019246441fd95c88193004c95d804d015e168404c80b90122030c7d684c30516070c357823906d101067d680412a8d02be95d80130b42013404c8091215202e4af9828b04da0b9c2b385930e5e02bc26796532a8e1a9c3ff88a50c6217fcb6e82ad12f902be95d80130b42013404c8091215202e4af9828b04da1b0c36580250d620d0c17385670e5e02bc1ab829504220fb436c80c92a8e1a9c3ff88a50c6218bc2ff86010c0619d467c8d71073a1e442fb81b0819314dcbb640af8b420244009804d2576026405c828b03860c1c01285670192594c3da80ae8193026405c828b03861d0a048c013009a4aec2d0809901720a2c0e186c30d96030c01285670b2653fc9fa92072d9a003c0088465033a0844bb6870103ea0fb41988091015f02a428380ae812302e4035c2c50fd2581421e84ad219d013600992bb017216842b385930f3653fc02683152af21d54aa7871d0e3601ac048828b2c6247f40964091a57602e43cd85a10b26159c009804d062a55e4ab687550e364fd408881bb053e03b2044c18d098a0d02035d49d0de20ca44e9404d802616842b385bf11c50106805892e8027168415785670f3653fc00992bb0192013404483b900d64fd41de8e61077e5b342d285a7001a003c008842f09460384020809081c30ee419582af078e0b5c1b885f5023a4742035c01329fe01341dc85a101120abc95d80c900d602761dc82af268a04ca035c5a1268a1b5a026c5a1055e004c95d80c90396164c3cd804d006235240358fad01861644086845b12420572035c5a10ace0ef473083bf0b4a169c0078011085e128c83e8faf087a4222026c5a10026072c2b385930f3602a402680250e5a161410b849f01c24fd47308f17210e13bc2038d2c809b0b1c009d2bb002602a4a7f81f7006211940268359107204f40e28cbb268209c2026c5a10ace0d7c156969f2e0d004e0268031055e53fc03581010b7a165c04e89990026344a080c2af1f5a1abc19585f706e101361cb84090b4200c423282af0b261e6ca7f835f1c3201ac02682ad02020a2c0858249065619341b887ef0bee488a080c5a127ea159c2c9879b29fe51348f186f12a9e168c753810082170a2c162810b18de0a9c1528fbe809b4fd415794b907360134258807904863bc21cdc32b06e250742fb84de872f1024018835f1c325c1a035c5a101860434490806a87170c2c1f5438188125b321b8cdc502790d8e0f786da86b302a42838c34815f02bc1d840f9adba0ab40de82ad01f10d4e0d3839682331b44a8691da805301a40148119098212ec1a980eb22c10d4e034873f02310d3e11881c106ce2baa1a6c355308d0d160e9834904cd05ee0d4834902f50cfe40485e4867b0cf406181c8867b00c4296879d29fe126c490875501161c6c22b973a8393126c9d695c30a5a1e74102890706e6072219bc4230c4a0ada0dfc1bf0c4a0a42189c3dd0a3d024e0df85fb012506fe59c80379bda355cb6f803708360a440df831306b633d49ac847e862700dc0df8371268a02e420d82911aba0c4c27d85f71a963e6c69b82ad019a31ec22b93591c3233d20dfc03701720a449a28371037e35742fb833585f63e6a0dfcc2906ba085465c4037837e00da189c3131ab90b8613681ba8003000417040e180020382024c00100910a46000829081df000407740938002024a067c001019d01ce000807286570004bbb41df8002077a0abc00102ad0c860008bac863f0004383431d800251b218dc00128910c6600086b88627000435441838002060a188c0012d550bee00089fa85bf00044c742dd80023b42153c001054d0b6e00095de85770004a0442b9800219aa15bc0010ac90ad60008b9e85630004651428780022be2142c001199909fe0008b4c84d70004644426780022daa132c0011a05098e0008b6484b30004646425780020f52129c00106a5093e0008b0a8467000466e423180022c62117c0011595089e0008c9482d300040b4414f8002053a0a3c001028d084e0008cfc8417000467242098002348a0fdc001191d07860008b8e83b7) (q (ReplayFast.packedGroup 6 0x11bc95d82ad06861fbc2fb86550022188c3694011855e1be4a8682730ce6163c4588561118612546714001a5761684008835b06ba1ea4009801908ca007c016864b02a200cc000802b26663a6c01b402b805a0d740a8801908ca1ea4106864b00fe18f400f801101720134015403793fe18f405c8535170e12fc08d90f3006d00060db835d0c7a02a41ad80b905a209241bc877d2d820a3c20883c700020ab421d8036800300041e9963b08e500060fe8071000100de05483771856048cad48072806747e4a1d9070805b0064232801106b60d74009802d0aee03d45d596db29fa18cc10c402dadd6007c00c8465002202a41ae87a9002600b420480332e921614372849d1722105c2778cbc806702a41ad835d01725134bab80330c2e10ec072402dadd6007c00c846506b60d7410687a9002610443de80372e8a5cb40168b870d42063c4fe804f30125f2482896390e8500b63b082a30e861a8c75f401f80320044054835b06ba02e4106801301be103c14a85370d92103400f81f70af64ca4ab3988903ca599c4e888e32e8a12fc98990f301c9007e0cf857701ea083c5d5958b2db500461ad80190022168406f801f08221ef41ae863d0e860d74009801908ca1684008863d003e037c20880372e8a08343d4802d0af65db406782ad0bf900b638294b9005a0ab43b04037841a1ea4ba485852876238c0e785212cbd007e00885a101be0d7431e835b041a1ea4022944d1c9e5d2403c857b0372079cb8980ec8023006400f840f0021007e2d0835d003e1b24008401f80321684232820d0f52007c03f851d11c65c3414a8010803f02e47d68e8505fa02e47428fad003211941ad835d003e094c158824f050a07f406e839d02b62c343e5812502fe068424b82b4803f02e47428fad003211941ad835d041a007c2bd91c500825db4107401f802600dc0bb801e806f13e45818abb161e07e40d38194803f004c0b98171003e193406e92590f961f4c45b8517194e2e8c1ce81a10249007e17e81411731004600c8465041a1ea42ca835d01720044382801f13fe4cccb7f8524803f0044009835d2e5a5d1400c8465041a1ea42ca835b0172007c1478db7023e0ae4150806a803f004cb96820d0f5216544c98525035a1d0a008c01908ca08343d4835b06ba5d242c2943b0de61b9400f801111c61044885929b05b1007e10687a90b2a02e4a3d89ff02a206dc8388fdd13b203cc156829b21e661e4bdd401186ba00642d097490de65b04a1d840927ea119410687a9002600dc00184552f6207ac0f7805d0022007c09a80d50baa019a01bc019287616142d0974927ea11941ae80b9090e1be410687a9002600dc04781e705b2148488696d90af60ab4b89829b2bd202245b84037817203b421d82bf05165eea00cc48706ba4d1401b820d0f52004c04893830c7a168404e85852e5a607c00c857700be1724a7e8ba916aa283c3a140198b0a08343d4857b006600643a1409d8c7a4e0c9a280b9041a1ea4009809d0af606e424f88e32a8e5d14b9692791c5207c204ed38303964d1410687a9002615dc02f85bd293a17240b794fd175216045aa81f50a4e0fba048c5a103960d749a280b9041a1ea404e80912d9a0efc73083bd287611ecba4801119321694937845530c6058c5c5409d890e0d749a28037017208343d4964d28f627fc0a8857b036e02742c2849f13b244cc356409d8af659340099745085e1492048c1cb090e0d7401b80b90f52004c04897450e0a026c7d68041013a1a8c1729888813711642a187830a460352048d34506ba02e410687a911c60c042c2943b24d644340b1845b05e9020e05c8929037901e62de949d02de1bc201bc0f701524d141ae8487041a1ea4009801b006e050c2828cb0806f00dc06882710766051c1f88383071e0e342fc812b03ee048c0c782ad24620b8a01bc343006e07141098121071a056c039898d055a1f6c2be81cc806f02e41a18079006e17e47cd81cb01220ab4078866906421a4404140918bf207f40488d01291631a2048d359190e317439b8f9d23f2020e1758f50806f00dc6778cb10706056c1c7838d1a1a26340fb8c1b05a20ab43ed824925aa31ca03ccf1b1e3a17e467782fb26b2080a026c2ad040e0134b26804708ca16ba026c9ff28f60ab43d48569040e02a40268465019e03cc8b585832bb6031417f82eb01060ca418e404d855a15a407b85832a0e1614b4f835e805706ec10687a9002600ac65b9417036e03ac026860d00f21c2c1ae85852e92073cb60943b28f65c4c208907113b2011c3a9809b21e6502a026c20d0f5211942c5964d009901e6075831f0dfe10ec500951080570544b6e835d0cfe20840dd820d0f52004c2ca802b0536609c2da85772ea209a430c8783009a1484161404d8d560ddc2c1402b837643cc0584013a9fe1e6c2d08013009a024484d807907d62084057803112421d54061871d0e3600acb6e80f90376091c058d87b063d00aea7f80130cfe024403c879b0b424aec3aa871b0e3a030c2b3802b0b260fac057909b009a5b7407c8485026202c435693390b6a168c8d287e880f301e400940c38122004c2d085670f3653fc49088212f5102beabc8091873e1682026c26d009a02e404086d4809b004c026807987164aea026c5a1002609b4b6290f30f3653fcabc89211042) (ReplayFast.packedGroup 6 0x7c100804115ce06cc44788b30c461e54a098ada809b163405b4041806e007c2c6808b016e14b419e8adf0a7e2f6456791e500620f6475c8ae4806f163401b86230c4e2b9c0189522806f163400f84b1016e022c0658037090a2b3c2ac886b1116217c226841323ca0f6448d4037803e00dc2ac804c806f163405b808b0aa2007c0658ab908a208043ca93370046480cbd597b5111a222c3b686510c9e076406b80d900de21dc42f844f089a1714209800b23ca0f1c1ec84d51589007e00f80410459007e009842300be065c01b84cb003e0e3c00882ad00ce0bca00fc013084600040d480a9056e188c00f808700be065c9b288ed0866235423288b3284a1052020c01f010e01e42118715056e1e3402f8197030a199c274967f03ba0044320804080f3004c0188078806f004c2118337056e1e3402f81970722007c043854f27a223544598001314206a200fc0370026017c0cb80a9003e52e426583372e4e02d415b8001035201ae2fb9020806f007c265805f032e0adc11686c10aaa00dc0548023006217dc0d4403780be065c116801f09960adc0aa8422803f0ab41798037045a007c0088067856e00040d496dd02c20fa40e0401f80ce108c01b822d00be065c1c782b7000206a41a883db003d00de15b806708461e3415682f30caa017c0cb866727a62234444888f11864a44459806b094e066c395837b04920224008807f02a649f414981c1047a06a411d803681130ab40338423056e017c0cb866700d6129c395819b06f609249e98889252224540e0807f856e0bcc32a8223052501ae9e9888b11764a34444882f0ab61c5c1c487e71c5e0ed4961893f0021019e15682f300be065c15b8013045a1b040548559255e223c459803102c206a202fc05f00fe00c421182b700ce08b43ca82ad2dc20bcc05481c10caa188cc188a7880bf01ac03f80310846019c116805f00220adc26587a303761aec2a983d709d2194c0ee8167086501fe0338079808208b2035c0670b7208b2033c0670002004c02f86d10022108c0d486b7056e118c05486230aba476c2b480870b3211942194067800206a4281841480bf017c03380a9056e004c2118623056e59c4b6e82ad0352070417985f70caa02fc456867280cf02a415b84cb0c4e017c00984232ce25b7495d81a903820d0c36e86b5068d017e1169671008313fc0d4401f8d6e0c0a008c01f000204f4020801300be019c035846500222e8c6638cd100db11d43e988b726990046033805f003e000400986d1027a004402f806d0c46007c000950d002601ac23180670da20524a5c902480db007c033800100261dc40fb406b80da01ac57f406d80ce007c0008013027a054428781d680cf007c00080130da204f4033806d30fe058c1888f9d0d6a545c2878b0e80db007c033857b257600041af82ad00be04f4020846500da4d0427d969f199101b600f84650af6017c000813d00262c3c35a80a9160616645834067803e017c000813d0026019c2318465064201b458786b501522c0c2ae8599023215a4583406d803e004c033832108ca118c02f80010da204f40208071268209cc35a8cd080cf019c00f800100261b44157806b2a2e06fc0b1827280d7007c00085030279019e00f8001027a141c568405f803e000409e8507049d010600f8001306613e201bc35b0031007e02097dd055a00dc00f850115d100de00f80370a76154429e805f0afe1c7c65f405f924e00dec2180370caa007c018805f0a8213e40ff88e904e1017e01b801f0f2a08049d5405d80da028a027c15b04b500de01b824e80830104129801f038a013c09e80310416111c127404f8082007c286824e8083013c018813d0082007c286826d02ad013eab18041809e249c020404f8062610a020c01f009e4cdc44788b300ba01046638031314204f2027c041009e007a02ec01f00820134027c541006260da026c7952692090c901400b8756013420f800b0f6e12343fb404d891612249524041803e1e5413681550c4a0104100804d266e233cbd59349003a2234447934f070e1db432986510c9e170c3ef88271166013c12183fe809f07dc4ce8c5d1956028410280f1137662840ac813d2e525b840548343193626341b28322809b1cbc493404189f200de280801e805317e4010401f803e301c01483430466147c0268ce1006e5ca45848b9d0082397201bc037005101063e988b70482605a00fc01f009a338200fc041173a3304119851f27c6007a026c029006200da020c02906865ca401bd719161100b6221937e80532c2401482330a3e00b41fa807105aa3d0416f8cc10c4e5812014c2330a3e00a46038b09055a00da016c0290466147c584802d006f318c06d9359174232843e9835b116e058409e402d961200a41d083a300d202dc1568c07005a332c01b813d06be13ec1f18cd2806f00a41d183a100d22c241568c07005a332c33480f10d2202dc119851f07ea0d6c0188ca119c2056c01b87e30fa6263407f8139014e0c4c87989fd1cda10340ef4037905622dc2f0876d064a0884494840d0a264792016c51f03fa08cc329934124b204f43e98031116e1784670402b814e036c32a8f9b037a092492e92b710022064948883b0fa622b40819209034a0e62014c029000e147c0388b08803f0ab463140198052001a008c1510df2)))) (q (q (ReplayFast.packedGroup 6 0x4d1403f8027003609f4032407f816e004c0df934500c901ee17c811280cb0abcb0280418082019415790f280d70a7cbe5406584da0a640dd404180d60194136804101720e8c1d081bb0dee1a6401182a1053e1774350807b1bba3d04052807f06ba0d5c3de841102ee060c58f90f1177501fe136806500821a6400886f7017217740a1800a80f70c1cad2404184da008c421804080f30c341e280108083377413692bb07ea00a42ee90eb00823d02035d44d00cb09b40dd80290046017e150829f002e0e8c1d080038006025c008404182ea002a014d56b00c601ec09740238046063ca5c4023804604bc0148205057900a60328023a9720104008802900c614ac102802306be01747db8c0302da5ec403782151d59017614d81ba808300a40dd829b005206ec1308205020a14ac7db82bd00c617f47eb80412db60c54bb68742808317f41ab865902de3f5c2b783a3055e1f9418385db08d900a601497c9060e064c1ab93f103761df43bd84db29fa018c2958659094601040f780e909c61cc4ab440419f6e0aacc0d8cde8053008c03193f10ee606ec102877d2f921a4407484db29fa00a403785fd0e620ce2014c1bb01e2022a011c0010f46602c1ad835d01c600a4102852b008217f40114041837615bc14d83852afd00a6c05835d01c600441ad87a30002029ca60802303760e842b7829b00620e1422a96db209a1ac410a848521aa00a45708adf267a2b9a014c0730c2213dc62882430921008e1ae801106b61e8c1ba897908a9005e37783170021002e054800b002e008c0cc803105b9008e00f800b002e098c1008073016606cc2ab86290582222c06d80dd10be0a1c13f844d0826479405b83d905b5005e00f800b00e602cc0099727033218a400b822f29724e6a00bc00b0002099c0398013033218a400f80b30af6076c2a587150d6a3b2446b88612a0a0a44232940104fd002e00580290046017400f801700be2d9c56480410f1a158c1c88067838e22dc46b935e80bf002c014802300ba005ca5c801f0962004c0009727159a4e6c01b402380462b82014c02900bb002c311862715c2004c5734029803e005c25894b900520fd4035402980265c9c00f8017096252e4035401780521be400b862700ba017c00980671652628445b883d042a0044b6e857b163a3f1c5b186dd03121c642a297b7068d019e00b862700521be402e805f00ce004c2bd8b630f5207ccb938205003e02cc12581bb0a7662845c188b716a221842c591d5089d019e3d481f3031e004cb93820500ce0dd41bc8729264e26ec03796dd038605acb02406f80261b42033c7a903e60c1c58a405f8376002c02e8b690a5a2d7401480170c4e007c05998a1170622dc5a587d301fe01d4599833d23ca0f64986405d8052005c313801f0166002c397972700ba15ec02f8af7314222c445b88af104e1f4c45d80ff00ce2c941c3855d2b4d019e0348205142653f4c13829b053226ec11f823702b23ccca0783a325a62c5a02fc01f06d6238459288ad271653f202ec029002e189c02e854b0e2a1ad40848ec880bb01740148791002e189c0058b5d1692504c45888af0bee230c45d855d0d6a4ac476496df0e65017601480170c4e007c059800b00ba2d74c5088b70fa603fc03a84651661017638a854b0e5e5c9c0148791002e189c00f80b3001606ec02e85f7314204dc45b88af070e0e3443088bb164a00440d7844f0e760b4c20983b7099a61ec20c86af01a6424a02ec7a9002e06ec334854b0e5e5c9c01486f90c4e007c05984650306605c81088b70bfa18d443089df09b2113c25b91d08053005c313800b003e06ec102804d0e5e5c9c02e8b670f520e942bd8b6100520e1c1c68b270022063c169805f169e03c40fa846502d6060c59b80751f35017e3c686270b5100a60058b6700524ad459b865308ca2d3a02ec0172ce20854008404d806e0004020c03116d100de5b7801316cd005e0058ae1002e008e0008ae4802f002c570801315ce188cc5088af11761e342bd83db15be1c5435a873a8017007c00580b3122602b405580370402005c57394110c4606cc00e88e92692223444785c30eda194432788270fa217dc02e8ae52ce25b840088ad330221acc0af92a4802f00dc00b801f001602cc2c680310a5a2b9456f850917062b5c56d8ead067a0eba00bc01f001602cc01b82010f2a2b3c32a88e915ce14b456f853f2755002e0dd858d01160104313800b009a0f648f28413003e005c2a89336802f222c42f85510899002e0208037002e017c5ad80410c4e007c1e4803704021e542968b530a7e123c01192032f6a5eac444888b03aa035c06c806f0ed21944327887d10be21fc28c844f0b8a002a02fc627003e08040d985572e56223c00888b32ce262845ac40178082189c01b801f0402013402f887510f221cc42f87d1111203fc99b848f121a01a429d8017123e104c1db844a80bf007c020855100bd005e2c683f509e6005c9678578802f2d8c00b8b6080bf189c1e482010f2a4cdc01192032f6a5eac44581d901ae0364037876d0ca2193c42f844f089a1714005841306fa1352020c01f0402010457394110c4606cc112888d11162b3c43b885f089e1134209804d00be11448f283c707b22b74160801d11d2076406b80d90b9e1db4328864f09aa1244037800a80bf) (q (ReplayFast.packedGroup 6 0xf42b68191036a3ffc156801d02fe37646ee80a70116007c0268037022612d40b98171030e151a01bd345005601a400c83a30b2e037ca0b8dd900b600e404584510076174c01e856d031e06d46ee85371ffe09b41f9803707764dfc42082e705fa0bac3d6951f209654b48134037805601a400c8dd90b2e037c1d194170072022c02680a71ffe0ab400f803d0ada06440c7801d0d6200dc036807f04ae082407f804f0706019c132407f8caa1e343118679116e22bc3e988bb0c86151caa684a880db0074048893700d900de0158069003237642cb80df0746505c045804d014e3ffc156801f007a15b40c8801d02fe14dc14a8037012201b427f865509ea01fc2d581a30a72039a03fc7950fa21f4c44788b7255e10fc33c4037820e045c06d803701fd01360e48587059500de3e988b70f9621f494882970472093433b8435087e033428d81c91b49007e00e801f006e02a407f82630fa6195445b84b31266013201cc02b00d200641d18dd90742015c02a805b0b2e06d406f89bb282e000c3c0943b0071014e86491ac80574d14120834300d2020429b8ddd046a008413e82f700224aec043802b04be1c34340967100a61cfc141807e80570d0c159802b055a007405996c906ce05ea043c34325760a5401e971d09ce366203bc0b900360bf417582ff1e3a3d4c7758272806f0074036858d07ea007c03b88b7115a1f4c94897b9256e092401b407780da007c00e80910f2a4e3c99b942900ee20643e997b9088a02a203bc06d003e00743ca942901b638e427f807700da007c00e80910f2a4e3c99b853b0b1a0fd40468b1b010e5cccc4a408d81221634018835b011a2c72043c0910b1a02345b7407786ba0d5c58d406d80da163416d406d8a02163427e8291011613fc13386e9003a5b541ec8245211605640f18231003e036c04880310f460e94384834306ba096c6db939680cf0d5c008401d80da0004018801d1926140457e401d80ee01b4000809300ce0a1c57b86230122196c474890d0aae1db4446801d104e1ac491c8aeb010e2ae46bb93df03b20592043c06d00ce0a1c311800115ee02442ab801d0d6248e4474876903a20fd4b949671002202741c18aec80cf01b4018800107ea1e8c0498071010e025c311850100ce0814b94967106b6004404e8c7107860e0cb19409d840a063c29592312c0a0af436489fc80cf14040368001012601c4043809700622e3403380a5015e0044169835d18d60d2400c409783fa06ec00081fb0f1e025c0d981e1111a223cb9487df0fa20d0c586925909ea0764135825902fa5b5409c8900810f021c036c09300da089c57d807103fa252c6488013192e1e3403b86232f4e322c232802718f1024e0368289003e000421c8091012601dc0368289006211f40008439029e188c474890d0aae00743b68769111a1ac40e888272472124c0ad834906460064177835d0021024e03682890062000421c8091003e053c03b80930c4623a43b6890d0aae0074446888f0d62209c45992390cee124c0ad816480db01dc05886f900da252c2f8406d816201d405a807115de01b42328af280db02c404e80b500e201b45c18ab90af62bd205ac507003d02960cf8c93014a019a058c0b1016a141c57b40b58df2252a059c34d06aa0d2c1a740b1816a02cc00880b10d6e0d4400986f9003202e436880770c4609ca05ac507050d02ce03b80b10d6a4aec1ab83430a0e0a1c575862327c902c6009850715f902be6388389171902b6115814d131601e2055d033046e3c6a052cc93071e2e3204ec14f00e20a1a049c47d00e22bf2048c20103fe007a03bc473039a02a403b8c8100023214013934118e6119463e40778a0202a201bc0a7037900ae1a28355069608c200ac0152bd1009e03a80a525760fcc05293450a0601dc00980b91f36009c15680ee804f0fcc9a2807701723e6c01b8027014a140c04880130056068c31183b080570fcc9a2801b00ee02e47cd803706ae009c052850301220b9c00980931e0e00ac05540939f36029c04e87cb252202ac06d8e3901262c6a055cc970c463212049c1fd2cca4d643c68d0a812305a4039826703fa0ab495d96dd044e0d0c0e9815b0446096c79880fb014e012203bc503006e0fcc0528027063617e40c182ad2576089c0b496dd0686036c0e9815b04b622d201bc3f3268a0294009801100ea00dc2fd8145015d00de01b807507e64d1400d80a500260abc008802700ee03f462b809303460ab464b80db17421f2c94892b705fe0bf417582491f3a3c6c7a881bd298618d4a78407787e64d1400d80770bf20aea03bc3f300260abc9a28f9b0e6e02ba01bc07507e64d1400d80a5055e16340c18f9b00ee00dc39b80aa80ef0fcc0c18075268a0044052801300ee02b40cc407787e602949a2807500ee006c0c18013003e004401380b115ce0ab457e809104421b4465440b1815a0042057c6d11f3902b635b80ab80de3e7203bd6df014901d603a8077003d02961f980b681475474c2940a189ee01c4573408d8e5e02340d980a8813b01d407f40678f1a188c2b18066812f080409f40918caa5c5c40388d0811f083c00b407f8e4a01e2013c02700fe17ec9a28021055e023c13e9226811f01fc01385fb2706008415784dc81130abc09d4027804e021e00080b680cb0c3c1748010804f) (ReplayFast.packedGroup 6 0x3418a85d9240e003c36694ad27ce12fa002c0092c0a1fa492e87ff114a200445587fb0f5a00d4008800d00760c2c0238015000a12ac01f84270d2642dc35e84ed023a484c46690d2807f00dc0548507007d00ee92e88030fb200d401b8011001a0c5401585d9034e07dc213859d08121404283862b00761a6a01ec2e7004a18f4145821b04da00340048037002e0bac99982ad07420e8c01e96bf0a4a012c382895d05524ccc004852501520034b0287e90072179442487c902a2067c05d945300e23d2a025c2ad001a0d7c4a4806f23e90096006802504864132017c0090f6600348928f511fbe44dc1dd8237108a429c13b829921c1007e01b8019074206ec14680092c0a1fa400a88cb24ba0cec400805d107616d40cf8398800f0024128802f003e001a019c23f0065012600482410486001a01fc0092c0a001400a8453255500f6006800900ea00dc1758f5108023d1a01dc0130dd9006e004801b05ee001a019c2eb22210096006800900360bf41758f0c802f003417f8084801b003435280170049003600b800d0252005c0088417006d00960069757004a4eba00bc00d00665134019800d002e0c141ab835d007606ec011944700be00646738009007a001401580150142315c25c86fb1f2500ee00b830500120ab43428005098a00aa00bc033002e0024097825d1e4900ce173800d001200fc0dd803301720c1418383a10746477c1378019006e087c400883b0086070c150829f00060d8499494d729fa0e4c1ca85770075010e137800923be00640214033a5760fd40dd828d05ce00247928251066600ca01fc2e7001209b415682af007e0c14183804923be09bc021c21f006e00ac00a87e91002069cc42403f855a00fc0048f2525765a1c6cc403f80123c943d19850807b339c022954f0a9a499a01dc4c703561cdc03e4033805e007c0c0402f8012090411f8f3f11963e6a00fc00904a2090c8b188cb21d100360068019855e010400493f8801b0034004802f006600441d083a3006e006400f91f920e20a84654401f80220bf420b806b005500660198011006e0bf417f802f003e0e8405c800d051a0024193835b0032581401c802b000a009c19d80e32986181c3f48361067e095201bc00900c100ae004802a806700bc1838305041d00be004812f003f0ab400640198536300a006c019001a00bc34283a3002200cc00f80370d3e629a01cc039046e0bb201cc0092e2900de0048ca880675c74019402f801a1a1400c80110012007c17e802b8156090c990401f801257a200cc00d01720b9c1838305037609b41ab868500124a840178801107657a400a839506c2511c766400d801a4aecb948009059e00aa006c0192576003401b91f92e3a007a01bc019001a4aec386801f8012493479291151db25604115400d803e00640048f2504560034ad8401f80320b9c18482d3003e010cad8401f83760abc1459473037609b415792a100121ecc10f8803108e48e40138009003e182c7164019802e1a9401b800905c2006417382af2be600bc400883b25760b9c17080091e4a55540568361072a1cbc08a40198012004400c805105fa555201bc00925765c74b80802ba22a404200fc0090145007609391230df9006617b807a80134d1420780092a26015402b803f2a2a00ac173934501020fcc29b8295003a0064025937f13ea0e8c1d0830b0ada5424b578191059a237472b89de80330024a8a801f006e0024a8a93450102006402940378012545400e9618803300740448009007e545401582e70a6e4974400883b146e0c2cb0f873724920e62004c08f006e007401582e7268a020414a80092c4228dc991961900a6012c1ae830724ba200441d839907261cbc1b091e92c3258847219483295a12fc1344009a68a0204af98037003a00ac173806900825fb440188010f8e20ec01c802120ea46b480181a707321ce48d3803b003201e40bc84ad00124684252866080770c1c0e191251c8643e201cc041006e00ac9a2801d00d2090400c835d07422adc0e1837f00e617dc02c80410806565cadb8274806f00ac173934501020fcc29b801d00d2023c01c804112da016401b824100320e8c1ae8fdd156e100ca4d90852bc2259a01cc04b26fe00dc11c84c3218100de9bf84c3228900ae008802b006e4fd471a889c806f4d142078e350056004403480370032090447540378056004429b8609079600dc17e8816806f16cc089402b8022085410d821d268a14dc14a801d00d200ac17b82fd05d600641d183a11c6a105c01b803917360d8c4bc835b2a3e00ec1bf808329fa00f43098430807b0edc9a280811f5a0c7a01dc36f06da1e0c0fa8461053a17040a54039b106413201bc3a3076e4d1404083f30a6e0a544b680591fba0f2c3c18fa5209e1794213884504ee40e414c809f240a625c9b892e7017900ae71a8011268a020400e8069005600dc00c824105f2451201bc02b076e00449a280810a6e0a5400e83a3074247ac0898e8505e25d7401c8b9b006e5bfc3098755013500e67ed8443223100de5cd83630c2609e2015c011003a044cb9b849703220edc29b808f076e5db4502401d805601a400c8ddd00723ffc13680b90b2e06d406f819f003a007ca2695f32c26587402986090e72203200fd3f52c410076015806900320e8c2cb80df282e))) (q (ReplayFast.packedGroup 4 0x6ec0068009006e0064b0280730b9a002c1738025002e0bac0719333012a109c009400b8032000c013800b005a003a005c011074200340058029297219643238314801700240019605003200dc1d081bb051a1fa492e88cb10020cec41d800b266600ac14081a726520e647aa872f2959002e001801f0085000e01383a3074206ec0048041053e0a8400580292972196401180250006004404c864706ae4cb431b831b0669002e020807303760a8414f802707460e84004803700160b9c10e801705d6265c1af832f065a07d41b98525002730d42fb802e801706ec150829f0082009c1d183a1001200441ab800b0f7a004c2088507184d004e0088041002a043c0099522802b003418a85b52672168c2d28ea71c52576c8f994170631001601e801106ba0054002803d04da009c00e802d8012581401c937f098607c428a802a803b0054141803d0022003400e80632f920c5404c82ad07420e8c1ab83c2803b005401e80110b7a030200ac005007a00441ae80110516070c1368027001f0024b0287e9005a00e2002c03d00220d740028011001e0034031944d0629003e0228011001a16f4a26801d0629001600880052c9a0034b668314800b0a2c0048011038658143f4925d100220ec013803704da00140cf800f061600541cc400f818e) (q (ReplayFast.packedGroup 2 0x24792800303760ccc1468029000d000e001800500024ccc15680091e4a4aec88a968709d50016000800d00f1000e000800d00c90006002800d0012000c1ae803100022574008803700320094175801701c64ccc0059605012a109c04580b722ce566a005c0090f7a2d54208863705f601da001c003004e) (ReplayFast.packedGroup 0 0xabc0018001001a012400d80330041000e00280110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38835 : (runProg 6 (evenMask 217) (s38835,get4 s38835 0) p38835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h42 h44 h76 h82 h84 h88 h94 h96 h102 h104 h106 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s38835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z6997,(R u1 Z3 1)⟩,⟨(R u15 Z767 15),Z4700,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 Z1832 44),Z5332,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2701 49),Z6095,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3738,(R Z7149 u116 116),(R Z190 u84 84)⟩,⟨Z1096,(R Z4840 u102 102),Z1096,Z1096⟩,⟨(R u104 Z2081 104),(R Z5477 u102 102),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u88 Z2889 88),(R Z6503 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4030,Z7466,(R (R Z377 u24 24) u40 40)⟩,⟨Z1307,(R (R Z4970 u76 76) u102 102),Z1307,Z1307⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z5624 u102 102),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u44 Z3091 44),Z6723,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4306,(R Z7722 u94 94),(R u15 Z619 15)⟩,⟨Z1506,Z5086,Z1506,Z1506⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5815 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z6846,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3559,(R Z7034 u116 116),(R u65 Z29 65)⟩,⟨Z917,(R Z4738 u76 76),Z917,Z917⟩,⟨Z1911,Z5377,Z1911,Z1911⟩,⟨Z2765,Z6148,Z2765,Z2765⟩⟩,⟨⟨(R u65 Z238 65),Z3794,(R Z7321 u94 94),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),Z4879,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),Z5517,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2943 113),Z6555,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4084 u76 76),Z7591,(R u1 Z414 1)⟩,⟨Z1363,(R (R Z4993 u76 76) u102 102),Z1363,Z1363⟩,⟨Z2328,Z5694,Z2328,Z2328⟩,⟨(R u127 Z3154 127),Z6764,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z677,Z4406,(R Z7756 u116 116),Z677⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5113,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5863,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3296 127),Z6885,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R Z7079 u116 116),(R u65 Z65 65)⟩,⟨(R u20 (R u18 Z985 18) 20),Z4764,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1942,Z5404,Z1942,Z1942⟩,⟨(R Z2800 u102 102),(R Z6283 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z275,Z3859,Z7354,Z275⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z4912 u76 76) u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z5555 u102 102),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z2995,Z6615,Z2995,Z2995⟩⟩,⟨⟨(R u42 Z472 42),(R Z4120 u76 76),(R (R Z7640 u94 94) u116 116),(R u42 Z472 42)⟩,⟨(R Z1393 u95 95),(R (R Z5025 u76 76) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2351,Z5767,Z2351,Z2351⟩,⟨Z3202,Z6791,Z3202,Z3202⟩⟩,⟨⟨Z715,Z4502,Z7806,Z715⟩,⟨(R Z1761 u102 102),(R Z5159 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2542 49),(R Z5987 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,Z6924,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,(R Z7118 u94 94),(R u65 Z128 65)⟩,⟨Z1064,(R Z4804 u102 102),Z1064,Z1064⟩,⟨(R u104 Z2013 104),Z5426,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2846 127),Z6412,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3883,(R Z7420 u116 116),(R u79 Z328 79)⟩,⟨Z1285,(R Z4948 u76 76),Z1285,Z1285⟩,⟨(R Z2237 u108 108),Z5583,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3036 63),Z6695,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4258,Z7684,(R u15 Z529 15)⟩,⟨Z1447,(R Z5049 u76 76),Z1447,Z1447⟩,⟨(R u42 Z2367 42),(R Z5791 u102 102),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3233 63),Z6825,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4628,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1800,Z5186,Z1800,Z1800⟩,⟨(R u49 Z2598 49),Z6032,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,Z6970,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R Z7006 u116 116),(R u1 Z12 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4710,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u104 Z1845 104),Z5337,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2719 49),Z6112,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3758,Z7161,Z194⟩,⟨(R u88 Z1118 88),Z4862,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u42 Z2089 42),Z5485,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6521 u94 94) u116 116),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u88 Z385 88),Z4044,(R Z7487 u116 116),(R u88 Z385 88)⟩,⟨Z1324,(R Z4975 u76 76),Z1324,Z1324⟩,⟨(R u44 Z2259 44),Z5650,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6729,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4318,(R (R Z7731 u94 94) u116 116),(R u15 Z634 15)⟩,⟨Z1510,(R Z5093 u102 102),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5828,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z6854,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,Z7056,(R u65 Z34 65)⟩,⟨(R u20 Z926 20),(R Z4743 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1918 u102 102),Z5381,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2773,(R Z6160 u116 116),Z2773,Z2773⟩⟩,⟨⟨Z249,Z3817,Z7330,Z249⟩,⟨Z1171,Z4894,Z1171,Z1171⟩,⟨(R u44 (R u42 Z2138 42) 44),Z5522,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u113 Z2953 113),Z6563,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4092 u76 76),Z7596,(R u65 Z440 65)⟩,⟨Z1370,(R Z5001 u76 76),Z1370,Z1370⟩,⟨Z2338,Z5705,Z2338,Z2338⟩,⟨(R u127 Z3165 127),Z6769,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,Z4419,Z7764,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5128,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),Z5870,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z6890 u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3641,Z7097,(R Z87 u82 82)⟩,⟨Z1023,Z4786,Z1023,Z1023⟩,⟨(R Z1946 u40 40),Z5409,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2804 u102 102),Z6300,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z290,Z3863,Z7360,Z290⟩,⟨Z1242,(R Z4917 u76 76),Z1242,Z1242⟩,⟨(R u42 Z2154 42),Z5560,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3006,Z6624,Z3006,Z3006⟩⟩,⟨⟨Z491,Z4138,Z7644,Z491⟩,⟨(R u20 Z1402 20),(R Z5031 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u42 Z2355 42),Z5777,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3211,Z6809,Z3211,Z3211⟩⟩,⟨⟨(R Z721 u94 94),Z4568,(R Z7816 u116 116),(R Z721 u94 94)⟩,⟨Z1770,(R Z5163 u102 102),Z1770,Z1770⟩,⟨(R u49 Z2546 49),Z5996,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,Z6934,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3686,(R (R Z7125 u94 94) u116 116),Z141⟩,⟨Z1074,Z4812,Z1074,Z1074⟩,⟨(R u104 Z2063 104),(R Z5434 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2852 127),Z6453,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3974 u76 76),(R Z7431 u116 116),(R u79 Z340 79)⟩,⟨(R u18 Z1290 18),(R Z4952 u76 76),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z5589 u102 102),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3050 127),(R Z6707 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4275,(R Z7689 u94 94),(R u79 Z555 79)⟩,⟨Z1470,(R Z5053 u76 76),Z1470,Z1470⟩,⟨Z2378,(R Z5795 u102 102),Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R Z6829 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4648,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1812,Z5190,Z1812,Z1812⟩,⟨(R u113 Z2633 113),Z6055,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3454,Z6978,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,Z7014,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4722,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5343 u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2733 113),(R Z6127 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3762,Z7169,(R u1 Z213 1)⟩,⟨(R Z1150 u24 24),Z4867,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2096,Z5504,Z2096,Z2096⟩,⟨(R u49 Z2920 49),(R Z6531 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4058 u76 76),(R Z7575 u116 116),(R u88 Z393 88)⟩,⟨(R Z1337 u94 94),(R Z4979 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u44 Z2267 44),Z5669,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6737 u94 94),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z648 79),Z4354,Z7739,(R u79 Z648 79)⟩,⟨Z1520,Z5100,Z1520,Z1520⟩,⟨(R u104 Z2494 104),Z5833,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3269 63),Z6861,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,Z7062,(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z4748 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,(R Z5386 u102 102),Z1923,Z1923⟩,⟨Z2778,Z6243,Z2778,Z2778⟩⟩,⟨⟨Z262,Z3828,Z7339,Z262⟩,⟨(R u88 Z1212 88),Z4900,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u42 Z2142 42),(R Z5542 u102 102),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2965,Z6579,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R Z4104 u76 76),(R Z7620 u116 116),(R u65 Z449 65)⟩,⟨Z1377,(R Z5016 u76 76),Z1377,Z1377⟩,⟨Z2342,(R Z5757 u102 102),Z2342,Z2342⟩,⟨Z3182,(R Z6776 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z694,Z4454,Z7768,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5149,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z5955,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z6898 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,Z7106,(R u1 Z92 1)⟩,⟨Z1037,Z4793,Z1037,Z1037⟩,⟨Z1977,Z5414,Z1977,Z1977⟩,⟨(R u63 Z2811 63),Z6319,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z297 u102 102),Z3874,(R Z7374 u116 116),(R Z297 u102 102)⟩,⟨(R Z1260 u17 17),(R Z4938 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u44 Z2191 44),Z5565,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3014 u106 106),Z6660,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4166,Z7650,(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1409 20),(R Z5035 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u42 Z2359 42),Z5781,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3220,(R Z6815 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z728 15),(R Z4590 u102 102),(R Z7840 u116 116),(R u15 Z728 15)⟩,⟨Z1787,Z5168,Z1787,Z1787⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6015,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3395,Z6938,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3706,Z7131,(R u20 Z158 20)⟩,⟨(R u18 Z1082 18),Z4820,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u104 Z2073 104),Z5450,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2870,Z6464,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3990,(R (R Z7441 u94 94) u116 116),(R u79 Z346 79)⟩,⟨(R u18 Z1296 18),(R (R Z4957 u76 76) u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u44 Z2247 44),Z5614,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3061 127),Z6713,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4284,(R Z7695 u94 94),(R u44 Z569 44)⟩,⟨Z1492,Z5074,Z1492,Z1492⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5805 u102 102),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),(R Z6835 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4680,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,(R Z5318 u102 102),Z1817,Z1817⟩,⟨(R Z2645 u116 116),Z6068,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3460,(R Z6984 u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7026,(R u65 Z25 65)⟩,⟨(R u20 (R u18 Z877 18) 20),(R Z4733 u76 76),(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨Z1893,Z5359,Z1893,Z1893⟩,⟨(R u113 Z2744 113),Z6136,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,Z7294,(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R Z4873 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2125,Z5511,Z2125,Z2125⟩,⟨(R u49 Z2929 49),Z6539,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4066 u76 76),(R Z7586 u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1341,(R Z4988 u76 76),Z1341,Z1341⟩,⟨Z2318,(R Z5676 u102 102),Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z6744,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4370,(R Z7745 u116 116),(R u79 Z659 79)⟩,⟨(R Z1526 u32 32),Z5107,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2511 49),Z5858,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R Z6878 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3601,Z7069,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u20 (R u18 Z974 18) 20),Z4754,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1932,Z5392,Z1932,Z1932⟩,⟨Z2788,Z6256,Z2788,Z2788⟩⟩,⟨⟨Z270,Z3832,(R Z7349 u94 94),Z270⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z4906 u76 76),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R u42 Z2146 42),Z5550,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2981 42),Z6596,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z459,(R Z4112 u76 76),(R Z7631 u116 116),Z459⟩,⟨(R Z1388 u95 95),(R Z5020 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2347,Z5762,Z2347,Z2347⟩,⟨Z3197,(R Z6782 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z706,Z4466,(R Z7791 u116 116),Z706⟩,⟨(R u42 Z1723 42),Z5154,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2536 113),Z5968,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,Z6919,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,Z7114,(R u65 Z117 65)⟩,⟨(R Z1048 u17 17),Z4797,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u104 Z2006 104),Z5418,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2834 127),Z6347,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3879,(R Z7395 u116 116),(R u15 Z305 15)⟩,⟨Z1268,(R (R Z4943 u76 76) u102 102),Z1268,Z1268⟩,⟨Z2230,Z5577,Z2230,Z2230⟩,⟨Z3018,Z6668,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4182,(R Z7664 u116 116),Z512⟩,⟨Z1424,(R Z5045 u76 76),Z1424,Z1424⟩,⟨Z2363,Z5786,Z2363,Z2363⟩,⟨(R Z3227 u94 94),Z6819,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4610 u102 102),(R Z7850 u116 116),(R u15 Z735 15)⟩,⟨Z1796,Z5178,Z1796,Z1796⟩,⟨(R u113 Z2575 113),Z6024,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,Z6945,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z163,Z3721,Z7136,Z163⟩,⟨Z1086,Z4824,Z1086,Z1086⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5471,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6488,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z364,(R Z4014 u102 102),(R Z7450 u116 116),Z364⟩,⟨(R u18 Z1302 18),(R Z4963 u76 76),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u44 Z2251 44),(R Z5619 u102 102),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3071,Z6719,Z3071,Z3071⟩⟩,⟨⟨(R u44 Z581 44),Z4296,(R (R Z7709 u94 94) u116 116),(R u44 Z581 44)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5082,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5811 u102 102),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3251 127),Z6839,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4688,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1822,Z5327,Z1822,Z1822⟩,⟨(R u20 Z2666 20),Z6087,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3467,(R Z6991 u94 94),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R Z6998 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z4702,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u44 Z1833 44),Z5334,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2705 49),Z6099,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3739,Z7150,(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1105 88),Z4845,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5478 u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6511 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4034,Z7467,(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1308 18),(R Z4971 u76 76),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u44 (R u42 Z2256 42) 44),Z5647,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3093,Z6725,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z621 15),Z4307,(R (R Z7727 u94 94) u116 116),(R u15 Z621 15)⟩,⟨Z1507,Z5087,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5816 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),Z6847,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3561,(R Z7035 u116 116),(R u65 Z30 65)⟩,⟨(R u20 Z922 20),(R Z4739 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1912,Z5378,Z1912,Z1912⟩,⟨Z2767,Z6155,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z239 65),Z3810,Z7322,(R u65 Z239 65)⟩,⟨(R u88 Z1165 88),Z4890,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2134 u106 106),Z5518,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2946 113),Z6556,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4086 u76 76) u102 102),Z7593,(R u1 Z426 1)⟩,⟨Z1364,(R Z4996 u76 76),Z1364,Z1364⟩,⟨Z2329,Z5702,Z2329,Z2329⟩,⟨(R u127 Z3162 127),Z6766,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z679,Z4410,Z7757,Z679⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5114,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2525 113),Z5864,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6886,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,Z7080,(R u65 Z66 65)⟩,⟨(R u20 (R u18 Z986 18) 20),Z4766,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z1943,Z5405,Z1943,Z1943⟩,⟨Z2801,Z6288,Z2801,Z2801⟩⟩,⟨⟨Z281,Z3860,Z7356,Z281⟩,⟨Z1235,(R Z4913 u76 76),Z1235,Z1235⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z5556 u102 102),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z2998,Z6616,Z2998,Z2998⟩⟩,⟨⟨(R u42 Z475 42),Z4126,(R Z7641 u94 94),(R u42 Z475 42)⟩,⟨Z1394,(R (R Z5026 u76 76) u102 102),Z1394,Z1394⟩,⟨Z2352,Z5774,Z2352,Z2352⟩,⟨Z3203,Z6806,Z3203,Z3203⟩⟩,⟨⟨(R Z718 u94 94),Z4506,(R Z7812 u116 116),(R Z718 u94 94)⟩,⟨(R Z1762 u106 106),(R Z5160 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2543 49),Z5991,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,Z6928,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R Z7119 u94 94),(R u65 Z129 65)⟩,⟨Z1070,Z4809,Z1070,Z1070⟩,⟨Z2029,Z5427,Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6419,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3884,Z7422,(R u79 Z331 79)⟩,⟨Z1286,(R Z4949 u76 76),Z1286,Z1286⟩,⟨(R Z2238 u108 108),Z5584,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3037 63),Z6699,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4262,(R Z7685 u116 116),(R u15 Z531 15)⟩,⟨Z1452,(R Z5050 u76 76),Z1452,Z1452⟩,⟨Z2368,(R Z5792 u102 102),Z2368,Z2368⟩,⟨(R u63 Z3234 63),(R Z6826 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4638,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,Z5187,Z1808,Z1808⟩,⟨(R u49 Z2608 49),Z6039,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3437,(R Z6971 u94 94),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3521,Z7010,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z793 79),Z4714,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1848,Z5338,Z1848,Z1848⟩,⟨(R u113 Z2727 113),Z6120,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,Z7162,(R u1 Z200 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4863,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u42 Z2090 42),Z5486,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6523 u94 94) u116 116),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4046,Z7488,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1330,(R Z4976 u76 76),Z1330,Z1330⟩,⟨(R u44 Z2260 44),Z5652,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3119 u116 116),Z6732,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z645 79),Z4322,(R Z7732 u94 94),(R u79 Z645 79)⟩,⟨Z1517,Z5094,Z1517,Z1517⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5829,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),Z6855,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R Z7057 u94 94),Z35⟩,⟨(R Z964 u84 84),(R Z4745 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5382 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2775,Z6163,Z2775,Z2775⟩⟩,⟨⟨Z251,Z3823,Z7331,Z251⟩,⟨(R Z1181 u95 95),Z4897,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z5523 u102 102),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u113 Z2955 113),Z6567,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4098 u76 76),Z7606,(R u65 Z441 65)⟩,⟨Z1371,(R (R Z5012 u76 76) u102 102),Z1371,Z1371⟩,⟨Z2339,(R Z5753 u102 102),Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z6771,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,Z4422,Z7765,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5129 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),Z5871,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z6891,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z7098,Z88⟩,⟨Z1025,Z4789,Z1025,Z1025⟩,⟨(R Z1947 u40 40),Z5411,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2805 u102 102),(R Z6308 u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z294,Z3866,Z7361,Z294⟩,⟨Z1247,(R Z4918 u76 76),Z1247,Z1247⟩,⟨(R u42 Z2155 42),Z5562,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3009,Z6627,Z3009,Z3009⟩⟩,⟨⟨Z502,Z4142,Z7646,Z502⟩,⟨(R u20 Z1403 20),(R Z5032 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2356,Z5778,Z2356,Z2356⟩,⟨Z3214,Z6810,Z3214,Z3214⟩⟩,⟨⟨(R Z722 u94 94),Z4574,Z7817,(R Z722 u94 94)⟩,⟨Z1782,(R Z5164 u102 102),Z1782,Z1782⟩,⟨(R u49 Z2547 49),Z5999,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R Z6935 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3688,(R Z7126 u94 94),Z146⟩,⟨Z1075,Z4816,Z1075,Z1075⟩,⟨(R u104 Z2064 104),Z5439,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2855,Z6455,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),(R Z3976 u76 76),Z7432,(R u79 Z341 79)⟩,⟨(R u18 Z1293 18),(R Z4953 u76 76),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u44 (R u42 Z2244 42) 44),Z5592,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u127 Z3051 127),(R Z6708 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4276,(R Z7691 u94 94),(R u79 Z556 79)⟩,⟨Z1471,(R Z5054 u76 76),Z1471,Z1471⟩,⟨Z2384,(R Z5802 u102 102),Z2384,Z2384⟩,⟨(R u63 Z3239 63),(R Z6830 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4674,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1813,Z5192,Z1813,Z1813⟩,⟨(R u113 Z2634 113),Z6063,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3455,(R Z6979 u116 116),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z7015,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4724,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5348,Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6131,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R Z7170 u116 116),(R u65 Z221 65)⟩,⟨(R Z1151 u24 24),(R Z4868 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2099,Z5505,Z2099,Z2099⟩,⟨(R u49 Z2921 49),(R Z6532 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4059 u76 76),Z7577,(R u104 Z394 104)⟩,⟨(R Z1338 u82 82),(R (R Z4982 u76 76) u102 102),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2295,Z5670,Z2295,Z2295⟩,⟨Z3124,Z6738,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4358,Z7740,(R u79 Z656 79)⟩,⟨(R Z1521 u32 32),Z5102,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u104 Z2495 104),Z5835,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3270 63),(R Z6871 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3593,(R Z7065 u116 116),(R u1 Z40 1)⟩,⟨Z969,(R Z4749 u76 76),Z969,Z969⟩,⟨Z1929,(R Z5387 u102 102),Z1929,Z1929⟩,⟨Z2779,Z6248,Z2779,Z2779⟩⟩,⟨⟨Z263,Z3829,(R Z7340 u116 116),Z263⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4901,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u42 Z2143 42),Z5547,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z2972,Z6580,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z450 65),(R Z4106 u76 76),(R Z7627 u116 116),(R u65 Z450 65)⟩,⟨Z1381,(R Z5017 u76 76),Z1381,Z1381⟩,⟨Z2343,(R Z5758 u102 102),Z2343,Z2343⟩,⟨Z3184,Z6777,Z3184,Z3184⟩⟩,⟨⟨Z695,Z4458,(R Z7773 u116 116),Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5151,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),Z5959,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z6899,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R Z7107 u94 94),(R u1 Z104 1)⟩,⟨Z1038,Z4794,Z1038,Z1038⟩,⟨(R Z2001 u40 40),Z5415,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2814 63),Z6336,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z298 u102 102),Z3875,(R Z7385 u116 116),(R Z298 u102 102)⟩,⟨Z1262,(R Z4939 u76 76),Z1262,Z1262⟩,⟨(R u44 Z2198 44),Z5573,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3015 u106 106),(R Z6663 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4168,Z7651,(R (R Z509 u76 76) u106 106)⟩,⟨Z1410,(R Z5042 u76 76),Z1410,Z1410⟩,⟨(R u42 Z2360 42),Z5783,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3224,Z6816,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z730 15),(R Z4600 u102 102),(R Z7841 u116 116),(R u15 Z730 15)⟩,⟨Z1788,Z5169,Z1788,Z1788⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6016,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3397,Z6942,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z159,Z3716,Z7133,Z159⟩,⟨(R u18 Z1083 18),Z4821,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u104 Z2074 104),(R Z5464 u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2880 u40 40),Z6471,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z349,Z3994,(R Z7442 u94 94),Z349⟩,⟨(R u18 Z1297 18),(R Z4958 u76 76),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u44 Z2248 44),Z5615,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3062 127),Z6715,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 Z578 44),Z4290,(R Z7696 u94 94),(R u44 Z578 44)⟩,⟨Z1493,Z5078,Z1493,Z1493⟩,⟨(R Z2397 u106 106),(R Z5807 u102 102),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3248 127),(R (R Z6836 u94 94) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4682,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1818,Z5319,Z1818,Z1818⟩,⟨(R u20 Z2654 20),Z6071,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3463,(R Z6988 u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R Z7031 u116 116),(R u65 Z26 65)⟩,⟨(R u20 (R u18 Z878 18) 20),(R Z4735 u76 76),(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨Z1894,(R Z5373 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2745 113),Z6139,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R Z7296 u94 94),(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R Z4874 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2128,(R Z5512 u102 102),Z2128,Z2128⟩,⟨(R u49 Z2930 49),Z6540,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4070 u76 76),(R Z7587 u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1343,(R Z4989 u76 76),Z1343,Z1343⟩,⟨Z2319,(R Z5678 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R Z6745 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4374,Z7746,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5109,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z5859,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R Z6881 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3602,Z7070,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u20 Z979 20),Z4758,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1933,Z5393,Z1933,Z1933⟩,⟨Z2790,Z6260,Z2790,Z2790⟩⟩,⟨⟨Z271,Z3847,(R (R Z7350 u94 94) u116 116),Z271⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z4907 u76 76),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z5551 u102 102),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u42 Z2984 42),Z6599,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z465,(R Z4114 u76 76),Z7632,Z465⟩,⟨(R Z1389 u95 95),(R (R Z5021 u76 76) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2348,Z5763,Z2348,Z2348⟩,⟨Z3198,Z6783,Z3198,Z3198⟩⟩,⟨⟨Z708,(R Z4478 u102 102),(R Z7794 u116 116),Z708⟩,⟨Z1735,Z5155,Z1735,Z1735⟩,⟨(R u113 Z2537 113),Z5979,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3335,Z6920,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R Z7115 u116 116),(R u65 Z118 65)⟩,⟨Z1058,Z4798,Z1058,Z1058⟩,⟨(R u104 Z2007 104),Z5421,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2837 127),Z6348,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,(R Z7396 u116 116),(R u15 Z308 15)⟩,⟨Z1273,(R Z4944 u76 76),Z1273,Z1273⟩,⟨Z2231,Z5579,Z2231,Z2231⟩,⟨(R u63 Z3024 63),Z6671,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4184,Z7665,(R u15 Z518 15)⟩,⟨(R u96 Z1427 96),(R Z5046 u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2364,Z5787,Z2364,Z2364⟩,⟨(R Z3228 u94 94),Z6820,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4614 u102 102),Z7851,(R u15 Z738 15)⟩,⟨Z1797,Z5179,Z1797,Z1797⟩,⟨(R (R Z2593 u82 82) u116 116),Z6027,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3432,(R Z6960 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z174,Z3727,(R Z7142 u116 116),Z174⟩,⟨(R u18 Z1093 18),Z4825,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5472,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6492,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z4018,Z7451,(R Z374 u24 24)⟩,⟨(R u18 Z1303 18),(R Z4964 u76 76),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u44 Z2252 44),(R Z5621 u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u44 Z3085 44),(R Z6720 u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u44 Z585 44),Z4298,(R Z7710 u94 94),(R u44 Z585 44)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5083,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2401,(R Z5812 u102 102),Z2401,Z2401⟩,⟨(R u127 Z3253 127),Z6840,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4690,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 Z1826 44),Z5328,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u20 Z2667 20),Z6088,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3488,Z6992,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,Z6999,(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4704,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1834,Z5335,Z1834,Z1834⟩,⟨(R u49 Z2706 49),Z6108,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3742,Z7159,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1106 88),(R Z4859 u102 102),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2083,(R Z5479 u102 102),Z2083,Z2083⟩,⟨(R u104 Z2899 104),(R Z6512 u94 94),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4038,Z7484,(R (R Z379 u24 24) u40 40)⟩,⟨Z1317,(R Z4973 u76 76),Z1317,Z1317⟩,⟨(R u44 (R u42 Z2257 42) 44),Z5648,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3101,Z6727,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z622 15),Z4310,(R Z7728 u94 94),(R u15 Z622 15)⟩,⟨Z1508,Z5088,Z1508,Z1508⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5823,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z6850,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z7036,(R u65 Z31 65)⟩,⟨(R u20 Z923 20),(R Z4741 u76 76),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1913,Z5379,Z1913,Z1913⟩,⟨Z2768,Z6156,Z2768,Z2768⟩⟩,⟨⟨Z244,Z3813,Z7324,Z244⟩,⟨Z1167,Z4892,Z1167,Z1167⟩,⟨Z2135,Z5519,Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R Z6559 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4087 u76 76) u102 102),(R Z7594 u116 116),(R u65 Z434 65)⟩,⟨Z1366,(R Z4998 u76 76),Z1366,Z1366⟩,⟨Z2330,Z5703,Z2330,Z2330⟩,⟨(R u127 Z3163 127),Z6767,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z685,Z4415,Z7758,Z685⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5117,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2526 113),Z5865,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),Z6888,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,Z7095,(R u65 Z68 65)⟩,⟨(R u20 Z990 20),Z4784,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1944,Z5406,Z1944,Z1944⟩,⟨(R Z2802 u102 102),Z6291,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z284,Z3861,Z7358,Z284⟩,⟨Z1236,(R Z4915 u76 76),Z1236,Z1236⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z5557 u102 102),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z3002,(R Z6619 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u42 Z478 42),Z4130,(R Z7642 u94 94),(R u42 Z478 42)⟩,⟨(R u20 Z1396 20),(R (R Z5027 u76 76) u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u42 Z2353 42),Z5775,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3208,(R Z6807 u94 94),Z3208,Z3208⟩⟩,⟨⟨Z719,Z4510,Z7813,Z719⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5161 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2544 49),Z5992,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,(R Z6929 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,(R Z7120 u94 94),(R u65 Z130 65)⟩,⟨Z1071,Z4810,Z1071,Z1071⟩,⟨(R u104 Z2061 104),Z5428,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2849 127),Z6444,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3886,(R Z7423 u94 94),(R u79 Z334 79)⟩,⟨Z1287,(R Z4950 u76 76),Z1287,Z1287⟩,⟨(R Z2240 u108 108),Z5585,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3045 127),Z6700,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4266,(R Z7686 u116 116),(R u79 Z550 79)⟩,⟨Z1455,(R Z5051 u76 76),Z1455,Z1455⟩,⟨Z2372,(R Z5793 u102 102),Z2372,Z2372⟩,⟨(R u63 Z3235 63),Z6827,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4640,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,Z5188,Z1809,Z1809⟩,⟨(R u49 Z2610 49),Z6040,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,Z6972,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,Z7012,(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4716,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 Z1851 104),Z5339,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2731 113),Z6123,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R Z7167 u116 116),(R u1 Z201 1)⟩,⟨Z1129,Z4864,Z1129,Z1129⟩,⟨(R u42 Z2093 42),Z5496,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨Z2912,(R Z6527 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u88 Z391 88),(R Z4050 u76 76),(R Z7567 u94 94),(R u88 Z391 88)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4977 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u44 Z2261 44),(R Z5663 u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6735,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4334 u102 102),Z7733,(R u79 Z646 79)⟩,⟨Z1518,Z5098,Z1518,Z1518⟩,⟨Z2454,Z5831,Z2454,Z2454⟩,⟨(R u63 Z3266 63),Z6857,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,Z7058,(R u1 Z36 1)⟩,⟨(R Z965 u84 84),(R Z4746 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1920 u102 102),(R Z5384 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2776,Z6164,Z2776,Z2776⟩⟩,⟨⟨Z260,Z3826,(R Z7332 u94 94),Z260⟩,⟨(R u96 (R u88 Z1210 88) 96),Z4898,(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z5528,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u113 Z2956 113),Z6568,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4100 u76 76),(R Z7609 u116 116),(R u65 Z446 65)⟩,⟨Z1375,(R Z5013 u76 76),Z1375,Z1375⟩,⟨Z2340,(R Z5755 u102 102),Z2340,Z2340⟩,⟨Z3175,Z6773,Z3175,Z3175⟩⟩,⟨⟨Z691,(R Z4434 u102 102),(R Z7766 u116 116),Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5134,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z5872,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R Z7104 u116 116),(R u1 Z90 1)⟩,⟨Z1031,(R Z4790 u102 102),Z1031,Z1031⟩,⟨(R Z1948 u40 40),Z5412,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2806,Z6311,Z2806,Z2806⟩⟩,⟨⟨(R Z295 u102 102),Z3868,(R Z7367 u116 116),(R Z295 u102 102)⟩,⟨Z1248,(R Z4919 u76 76),Z1248,Z1248⟩,⟨(R u42 Z2156 42),Z5563,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3012 u106 106),Z6628,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z506 u76 76),Z4150,Z7648,(R Z506 u76 76)⟩,⟨Z1404,(R Z5033 u76 76),Z1404,Z1404⟩,⟨Z2357,Z5779,Z2357,Z2357⟩,⟨Z3215,Z6812,Z3215,Z3215⟩⟩,⟨⟨(R Z723 u94 94),Z4584,(R Z7837 u116 116),(R Z723 u94 94)⟩,⟨Z1783,Z5166,Z1783,Z1783⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6007,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3393,Z6936,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3697,(R Z7127 u94 94),(R u20 Z147 20)⟩,⟨Z1076,(R Z4817 u102 102),Z1076,Z1076⟩,⟨(R u104 Z2065 104),Z5441,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2859,Z6456,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3978,(R Z7434 u94 94),(R u79 Z343 79)⟩,⟨Z1294,(R Z4954 u76 76),Z1294,Z1294⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5594,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3056 127),Z6711,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4278 u102 102),(R Z7693 u94 94),(R u79 Z557 79)⟩,⟨Z1490,(R Z5055 u76 76),Z1490,Z1490⟩,⟨Z2390,(R Z5803 u102 102),Z2390,Z2390⟩,⟨(R u63 Z3241 63),(R Z6831 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4676,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1814,Z5313,Z1814,Z1814⟩,⟨(R u113 Z2635 113),Z6064,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,Z6980,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,(R Z7024 u116 116),(R u65 Z23 65)⟩,⟨(R u20 (R u18 Z875 18) 20),Z4726,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨Z1873,Z5350,Z1873,Z1873⟩,⟨(R u113 Z2739 113),Z6132,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3764,(R Z7171 u116 116),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R Z4870 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2109,Z5506,Z2109,Z2109⟩,⟨(R u49 Z2926 49),Z6535,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4060 u76 76),(R Z7578 u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4983 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2300,Z5671,Z2300,Z2300⟩,⟨(R u63 Z3127 63),Z6740,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4362,Z7742,(R u79 Z657 79)⟩,⟨(R Z1522 u32 32),Z5105,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R Z2503 u108 108),Z5853,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3272 63),Z6872,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3595,Z7066,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z4750 u76 76),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1930,(R Z5388 u102 102),Z1930,Z1930⟩,⟨Z2781,(R Z6252 u94 94),Z2781,Z2781⟩⟩,⟨⟨Z267,Z3830,Z7341,Z267⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4903,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u42 Z2144 42),Z5548,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2977 42),Z6587,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4108 u76 76),Z7629,(R u65 Z452 65)⟩,⟨Z1382,(R Z5018 u76 76),Z1382,Z1382⟩,⟨Z2344,(R Z5759 u102 102),Z2344,Z2344⟩,⟨Z3194,Z6778,Z3194,Z3194⟩⟩,⟨⟨Z702,Z4462,Z7774,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5152,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z5960,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z6900,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,Z7108,(R u65 Z115 65)⟩,⟨(R Z1045 u17 17),Z4795,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z2002 u40 40),Z5416,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2815 63),(R Z6339 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z299 u102 102),Z3877,Z7387,(R Z299 u102 102)⟩,⟨Z1264,(R Z4940 u76 76),Z1264,Z1264⟩,⟨Z2215,Z5574,Z2215,Z2215⟩,⟨(R Z3016 u106 106),(R Z6664 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z510 u106 106),Z4174,(R Z7657 u116 116),(R Z510 u106 106)⟩,⟨(R u20 Z1414 20),(R Z5043 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u42 Z2361 42),Z5784,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3225 u94 94),Z6817,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4602 u102 102),Z7842,(R u15 Z732 15)⟩,⟨Z1789,Z5170,Z1789,Z1789⟩,⟨(R u113 Z2572 113),(R Z6019 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R Z6943 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3718,(R Z7134 u116 116),(R u20 Z160 20)⟩,⟨Z1084,Z4822,Z1084,Z1084⟩,⟨(R u104 Z2075 104),Z5465,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2881 u24 24),Z6472,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z353,Z3998,Z7444,Z353⟩,⟨Z1298,(R Z4961 u76 76),Z1298,Z1298⟩,⟨(R u44 Z2249 44),Z5616,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3063 127),Z6716,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,Z4292,(R (R Z7702 u94 94) u116 116),Z579⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5079 u102 102),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R Z2398 u102 102),(R Z5809 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3249 127),(R Z6837 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4684,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u44 Z1820 44),Z5323,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2664,Z6079,Z2664,Z2664⟩,⟨Z3464,(R (R Z6989 u94 94) u116 116),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,Z7032,(R u65 Z27 65)⟩,⟨(R u20 (R u18 Z879 18) 20),(R Z4736 u76 76),(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨Z1896,Z5374,Z1896,Z1896⟩,⟨Z2750,Z6140,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),Z3774,Z7297,(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R Z4875 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),Z5513,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2932 49),Z6547,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,(R Z4072 u76 76),Z7588,Z406⟩,⟨Z1356,(R Z4990 u76 76),Z1356,Z1356⟩,⟨Z2326,(R Z5679 u102 102),Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z6746,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,(R Z4387 u102 102),Z7747,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5111,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z5860,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6882 u116 116),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R Z7071 u94 94),(R u65 Z62 65)⟩,⟨(R u20 Z980 20),(R Z4759 u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1934,Z5394,Z1934,Z1934⟩,⟨Z2794,Z6272,Z2794,Z2794⟩⟩,⟨⟨Z272,Z3854,(R Z7351 u94 94),Z272⟩,⟨(R u88 Z1224 88),(R Z4909 u76 76),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z5553 u102 102),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z2987,Z6600,Z2987,Z2987⟩⟩,⟨⟨Z470,(R Z4116 u76 76),(R Z7633 u94 94),Z470⟩,⟨(R Z1390 u95 95),(R (R Z5023 u76 76) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u42 Z2349 42),Z5764,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3200,Z6784,Z3200,Z3200⟩⟩,⟨⟨Z710,Z4490,(R Z7795 u116 116),Z710⟩,⟨(R (R Z1759 u102 102) u106 106),Z5156,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2538 113),Z5984,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3341,(R Z6921 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,Z7116,(R u65 Z126 65)⟩,⟨Z1059,Z4799,Z1059,Z1059⟩,⟨(R u104 Z2009 104),(R Z5422 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2840 127),(R Z6408 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3881,Z7397,(R u15 Z309 15)⟩,⟨Z1282,(R Z4946 u76 76),Z1282,Z1282⟩,⟨Z2235,Z5581,Z2235,Z2235⟩,⟨(R u63 Z3025 63),Z6672,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4186,(R Z7682 u116 116),(R u15 Z519 15)⟩,⟨(R u96 Z1433 96),(R Z5047 u76 76),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u42 Z2365 42),Z5788,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3229 u94 94),Z6821,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4616 u102 102),(R Z7852 u116 116),(R u15 Z739 15)⟩,⟨Z1798,Z5181,Z1798,Z1798⟩,⟨Z2594,Z6028,Z2594,Z2594⟩,⟨Z3433,Z6961,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3733,Z7146,(R (R Z188 u76 76) u84 84)⟩,⟨(R u18 Z1094 18),(R Z4829 u102 102),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5473 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6495 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z4026,(R Z7458 u116 116),(R Z375 u40 40)⟩,⟨(R u18 Z1305 18),(R Z4965 u76 76),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u44 (R u42 Z2253 42) 44),(R Z5622 u102 102),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3086,Z6721,Z3086,Z3086⟩⟩,⟨⟨Z586,Z4300,(R (R Z7720 u94 94) u116 116),Z586⟩,⟨(R Z1499 u95 95),Z5084,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5813 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),Z6842,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4692,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 Z1827 44),Z5330,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2668,(R Z6089 u116 116),Z2668,Z2668⟩,⟨Z3489,Z6993,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3508,Z7000,(R u1 Z8 1)⟩,⟨(R u79 Z788 79),Z4708,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u44 Z1838 44),Z5336,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2707 49),Z6111,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3756,(R Z7160 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1112,Z4860,Z1112,Z1112⟩,⟨(R u42 Z2084 42),(R Z5480 u102 102),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u88 Z2900 88),(R Z6519 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z382 88),Z4042,(R Z7486 u116 116),(R u88 Z382 88)⟩,⟨Z1318,(R Z4974 u76 76),Z1318,Z1318⟩,⟨(R u44 (R u42 Z2258 42) 44),Z5649,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3110,(R Z6728 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z630 15),Z4314,(R (R Z7730 u94 94) u116 116),(R u15 Z630 15)⟩,⟨Z1509,Z5092,Z1509,Z1509⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5824,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6853 u116 116),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7055,(R u65 Z32 65)⟩,⟨(R u20 Z925 20),(R (R Z4742 u76 76) u102 102),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1917,Z5380,Z1917,Z1917⟩,⟨Z2769,(R Z6159 u116 116),Z2769,Z2769⟩⟩,⟨⟨Z247,Z3816,(R Z7329 u116 116),Z247⟩,⟨Z1168,Z4893,Z1168,Z1168⟩,⟨(R u44 (R u42 Z2137 42) 44),Z5520,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u113 Z2952 113),(R Z6560 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4088 u76 76) u102 102),Z7595,(R u65 Z437 65)⟩,⟨Z1369,(R Z5000 u76 76),Z1369,Z1369⟩,⟨Z2331,Z5704,Z2331,Z2331⟩,⟨(R u127 Z3164 127),(R Z6768 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,Z4418,(R Z7763 u116 116),Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5118 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),Z5869,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z6889,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R Z7096 u94 94),(R u65 Z70 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4785,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z1945 u40 40),Z5408,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2803 u102 102),Z6292,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z287,Z3862,(R Z7359 u116 116),Z287⟩,⟨Z1238,(R Z4916 u76 76),Z1238,Z1238⟩,⟨(R u42 Z2153 42),(R Z5558 u102 102),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3004,Z6623,Z3004,Z3004⟩⟩,⟨⟨Z480,Z4134,Z7643,Z480⟩,⟨Z1397,(R (R Z5028 u76 76) u102 102),Z1397,Z1397⟩,⟨(R u42 Z2354 42),Z5776,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3209,Z6808,Z3209,Z3209⟩⟩,⟨⟨(R Z720 u94 94),(R Z4554 u102 102),(R Z7815 u116 116),(R Z720 u94 94)⟩,⟨Z1765,(R Z5162 u102 102),Z1765,Z1765⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5995,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3378,Z6930,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R Z7124 u94 94),Z139⟩,⟨Z1072,Z4811,Z1072,Z1072⟩,⟨(R u104 Z2062 104),Z5429,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2850 127),(R Z6452 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3915,Z7424,(R u79 Z335 79)⟩,⟨Z1288,(R Z4951 u76 76),Z1288,Z1288⟩,⟨Z2241,Z5586,Z2241,Z2241⟩,⟨(R u127 Z3049 127),(R Z6703 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4274,(R Z7688 u94 94),(R u79 Z551 79)⟩,⟨Z1465,(R Z5052 u76 76),Z1465,Z1465⟩,⟨Z2377,(R Z5794 u102 102),Z2377,Z2377⟩,⟨(R u63 Z3237 63),Z6828,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4644,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1811,Z5189,Z1811,Z1811⟩,⟨(R u113 Z2632 113),Z6043,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z6974,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7013 u116 116),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4718,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1857 104),Z5342,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2732 113),Z6124,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3761,Z7168,(R u1 Z211 1)⟩,⟨Z1142,Z4865,Z1142,Z1142⟩,⟨Z2095,Z5503,Z2095,Z2095⟩,⟨(R u49 Z2917 49),(R Z6528 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4052 u76 76),Z7568,(R u104 Z392 104)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4978 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u44 Z2262 44),Z5666,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6736,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z647 79),Z4346,(R Z7738 u116 116),(R u79 Z647 79)⟩,⟨Z1519,Z5099,Z1519,Z1519⟩,⟨(R Z2478 u40 40),Z5832,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3267 63),(R Z6860 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3589,Z7060,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z966 u84 84),(R Z4747 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1922 u102 102),(R Z5385 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2777,Z6168,Z2777,Z2777⟩⟩,⟨⟨Z261,Z3827,Z7333,Z261⟩,⟨(R u88 Z1211 88),Z4899,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u42 Z2141 42),Z5530,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2958 113),Z6571,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4102 u76 76),Z7611,(R u65 Z447 65)⟩,⟨Z1376,(R Z5015 u76 76),Z1376,Z1376⟩,⟨Z2341,(R Z5756 u102 102),Z2341,Z2341⟩,⟨Z3177,Z6775,Z3177,Z3177⟩⟩,⟨⟨Z693,Z4450,(R Z7767 u116 116),Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5148 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),Z5882,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,Z7105,(R u1 Z91 1)⟩,⟨Z1032,Z4791,Z1032,Z1032⟩,⟨(R Z1950 u40 40),Z5413,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2808 63),Z6312,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z296 u102 102),Z3873,Z7371,(R Z296 u102 102)⟩,⟨(R Z1259 u17 17),(R Z4937 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2189,Z5564,Z2189,Z2189⟩,⟨Z3013,Z6659,Z3013,Z3013⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4154 u102 102),(R Z7649 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1408 20),(R Z5034 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2358,Z5780,Z2358,Z2358⟩,⟨Z3217,Z6814,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z727 15),Z4586,Z7839,(R u15 Z727 15)⟩,⟨Z1786,Z5167,Z1786,Z1786⟩,⟨(R u49 Z2549 49),Z6008,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,Z6937,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3699,Z7129,(R u20 Z153 20)⟩,⟨(R u18 Z1081 18),Z4818,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u104 Z2066 104),(R Z5445 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2860,Z6460,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z3986,(R Z7440 u94 94),(R u79 Z344 79)⟩,⟨Z1295,(R Z4956 u76 76),Z1295,Z1295⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z5608 u102 102),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u127 Z3057 127),Z6712,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4282,(R (R Z7694 u94 94) u116 116),(R Z562 u76 76)⟩,⟨Z1491,(R Z5056 u76 76),Z1491,Z1491⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5804 u102 102),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3244 63),(R Z6833 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4678,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,Z5317,Z1815,Z1815⟩,⟨(R u113 Z2636 113),Z6067,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,(R Z6982 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,Z7025,(R u65 Z24 65)⟩,⟨(R u20 (R u18 Z876 18) 20),Z4732,(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨Z1892,(R Z5354 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2743 113),Z6135,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,Z7172,(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R Z4872 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2121,Z5508,Z2121,Z2121⟩,⟨(R u49 Z2927 49),Z6536,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4062 u76 76),(R (R Z7585 u94 94) u116 116),(R u88 Z396 88)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4987 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2316,(R Z5672 u102 102),Z2316,Z2316⟩,⟨(R u63 Z3128 63),Z6742,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4366,Z7744,(R u79 Z658 79)⟩,⟨Z1525,(R Z5106 u102 102),Z1525,Z1525⟩,⟨(R u49 Z2510 49),Z5857,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),Z6873,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3598,Z7067,(R u1 Z42 1)⟩,⟨(R u20 (R u18 Z973 18) 20),Z4752,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1931,(R Z5389 u102 102),Z1931,Z1931⟩,⟨Z2783,Z6255,Z2783,Z2783⟩⟩,⟨⟨Z268,Z3831,(R Z7343 u94 94),Z268⟩,⟨(R u88 Z1218 88),(R Z4905 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u42 Z2145 42),Z5549,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2978,(R Z6591 u116 116),Z2978,Z2978⟩⟩,⟨⟨Z455,(R Z4110 u76 76),(R Z7630 u116 116),Z455⟩,⟨Z1387,(R Z5019 u76 76),Z1387,Z1387⟩,⟨Z2345,(R Z5760 u102 102),Z2345,Z2345⟩,⟨Z3195,Z6781,Z3195,Z3195⟩⟩,⟨⟨Z704,Z4464,(R Z7784 u116 116),Z704⟩,⟨Z1712,Z5153,Z1712,Z1712⟩,⟨(R u113 Z2535 113),Z5967,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,Z6917,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,Z7110,(R u65 Z116 65)⟩,⟨(R Z1046 u17 17),Z4796,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u104 Z2004 104),Z5417,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2826 63),Z6344,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3878,(R Z7392 u116 116),(R u15 Z302 15)⟩,⟨Z1267,(R Z4942 u76 76),Z1267,Z1267⟩,⟨Z2229,Z5575,Z2229,Z2229⟩,⟨(R Z3017 u106 106),Z6667,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4178,Z7663,(R (R Z511 u76 76) u106 106)⟩,⟨(R u96 Z1421 96),(R Z5044 u76 76),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2362,Z5785,Z2362,Z2362⟩,⟨(R Z3226 u94 94),(R Z6818 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4606 u102 102),(R Z7849 u116 116),(R u15 Z734 15)⟩,⟨Z1791,Z5171,Z1791,Z1791⟩,⟨(R u113 Z2573 113),Z6023,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3417,Z6944,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3719,Z7135,(R u20 Z161 20)⟩,⟨Z1085,Z4823,Z1085,Z1085⟩,⟨(R u104 Z2076 104),Z5470,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6483 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z354,Z4002,Z7445,Z354⟩,⟨(R u18 Z1299 18),(R Z4962 u76 76),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u44 Z2250 44),(R Z5617 u102 102),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3068,Z6718,Z3068,Z3068⟩⟩,⟨⟨(R u44 Z580 44),Z4294,(R Z7708 u94 94),(R u44 Z580 44)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5080,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5810 u102 102),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3250 127),(R Z6838 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4686,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1821,Z5325,Z1821,Z1821⟩,⟨(R u20 Z2665 20),Z6080,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3465,(R Z6990 u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3557,Z7033,(R u65 Z28 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R Z4737 u76 76),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1897,Z5376,Z1897,Z1897⟩,⟨Z2753,Z6147,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),Z3793,(R Z7304 u116 116),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),Z4877,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),Z5516,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2940 113),Z6548,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4074 u76 76),Z7589,(R u1 Z408 1)⟩,⟨Z1362,(R Z4992 u76 76),Z1362,Z1362⟩,⟨Z2327,Z5683,Z2327,Z2327⟩,⟨(R u127 Z3153 127),Z6747,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,Z4398,Z7755,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5112,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z5862,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z6883,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z7072,(R u65 Z63 65)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4760,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1941,Z5395,Z1941,Z1941⟩,⟨Z2797,Z6280,Z2797,Z2797⟩⟩,⟨⟨Z273,Z3858,Z7353,Z273⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4911 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z5554 u102 102),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z2992,Z6608,Z2992,Z2992⟩⟩,⟨⟨Z471,(R Z4118 u76 76),(R Z7639 u94 94),Z471⟩,⟨(R Z1392 u95 95),(R (R Z5024 u76 76) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2350,Z5766,Z2350,Z2350⟩,⟨Z3201,(R Z6790 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z712,Z4498,(R Z7805 u116 116),Z712⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5157 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2540 113),(R Z5985 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,Z6922,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,Z7117,(R u65 Z127 65)⟩,⟨Z1063,Z4800,Z1063,Z1063⟩,⟨(R u104 Z2010 104),Z5423,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2841 127),Z6411,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3882,Z7413,(R u15 Z320 15)⟩,⟨Z1283,(R Z4947 u76 76),Z1283,Z1283⟩,⟨(R Z2236 u108 108),Z5582,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3031 63),(R Z6691 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4254,Z7683,(R u15 Z524 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5048 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u42 Z2366 42),(R Z5790 u102 102),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3232 63),Z6823,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4618 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1799,Z5183,Z1799,Z1799⟩,⟨(R u49 Z2597 49),Z6031,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R Z6968 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3735,Z7148,(R Z189 u76 76)⟩,⟨(R u18 Z1095 18),Z4836,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5475 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2888 104),(R Z6496 u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4028,(R Z7465 u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨(R u18 Z1306 18),(R Z4969 u76 76),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z5623 u102 102),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u44 Z3087 44),Z6722,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z618,Z4302,(R Z7721 u94 94),Z618⟩,⟨Z1505,Z5085,Z1505,Z1505⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5814 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6845 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4698,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1828,(R Z5331 u102 102),Z1828,Z1828⟩,⟨Z2700,(R Z6091 u116 116),Z2700,Z2700⟩,⟨Z3491,Z6995,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38835 ok38835)
