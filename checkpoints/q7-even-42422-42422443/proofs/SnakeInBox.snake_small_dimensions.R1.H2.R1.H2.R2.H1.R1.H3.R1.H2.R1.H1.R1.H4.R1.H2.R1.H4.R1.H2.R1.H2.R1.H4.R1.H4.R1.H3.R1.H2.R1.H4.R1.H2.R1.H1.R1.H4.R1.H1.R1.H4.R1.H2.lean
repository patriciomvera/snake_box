import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s25129 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900827139535339566) (lf 90117) (lf 90117)) (node (lf 6912663591) (lf 900805693824106524) (lf 6912663591) (lf 6912663591)) (node (lf 59928551661581) (lf 860285396368900132) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566573) (lf 6789149506826970382372) (lf 8389566573) (lf 8389566573))) (node (node (lf 900799099506311300) (lf 1080973874818842696) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466419) (lf 900818887963639860) (lf 1466419) (lf 1466419)) (node (lf 16846119067) (lf 1044946171204460618) (lf 16846119067) (lf 16846119067)) (node (lf 3326229) (lf 93465736675370) (lf 3326229) (lf 3326229))) (node (node (lf 1812111379) (lf 9150395787665754980368) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023605) (lf 900825483691229248) (lf 66524816023605) (lf 66524816023605)) (node (lf 7584161895) (lf 765686710691774472) (lf 7584161895) (lf 7584161895)) (lf 3342675)) (node (node (lf 1946329101) (lf 7379562404179991855128) (lf 1946329101) (lf 1946329101)) (node (lf 17248559265) (lf 860277697908342792) (lf 17248559265) (lf 17248559265)) (node (lf 1974505) (lf 801717704989229068) (lf 1974505) (lf 1974505)) (lf 878300893047848976))) (node (node (node (lf 1335435) (lf 927848737702264884) (lf 1335435) (lf 1335435)) (node (lf 7046733833) (lf 9150666010240467468316) (lf 7046733833) (lf 7046733833)) (node (lf 13893165199) (lf 1004400584578973734) (lf 13893165199) (lf 13893165199)) (node (lf 2056439) (lf 828752496893034532) (lf 2056439) (lf 2056439))) (node (node (lf 13624369291) (lf 117660831187030) (lf 13624369291) (lf 13624369291)) (node (lf 3557187621) (lf 9298239976024551850036) (lf 3557187621) (lf 3557187621)) (node (lf 193522637217886) (lf 7785513055) (lf 193522637217886) (lf 193522637217886)) (node (lf 3440943) (lf 97864320057394) (lf 3440943) (lf 3440943))) (node (node (lf 1237015) (lf 79171280273424) (lf 1237015) (lf 1237015)) (node (lf 136901614280857) (lf 1080969471202164800) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117020816129425608) (lf 1044909887320522760) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195235)) (node (node (lf 1564833) (lf 83569326784536) (lf 1564833) (lf 1564833)) (node (lf 56630687948871) (lf 122604673974280) (lf 56630687948871) (lf 56630687948871)) (node (lf 13724918087124272316468) (lf 909804097791148044) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 878297595049787416))) (node (node (node (lf 11074084997) (lf 1116999922186387510) (lf 11074084997) (lf 11074084997)) (node (lf 352293) (lf 963865983540887598) (lf 352293) (lf 352293)) (node (lf 12470512453668972421186) (lf 1004411580500721714) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8658034785) (lf 8560054953404329705510) (lf 8658034785) (lf 8658034785))) (node (node (lf 1140973579) (lf 6715299469142098378768) (lf 1140973579) (lf 1140973579)) (node (lf 101167217918116) (lf 927841585239539766) (lf 101167217918116) (lf 101167217918116)) (node (lf 1892515) (lf 765686706262409224) (lf 1892515) (lf 1892515)) (node (lf 3473729) (lf 101162855268408) (lf 3473729) (lf 3473729))) (node (node (lf 13745439023113) (lf 9150287705672744402968) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998078618) (lf 9150666034429723279432) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68727060930637) (lf 765688905285664780) (lf 68727060930637) (lf 68727060930637)) (lf 3277173)) (node (node (lf 4362346521) (lf 9150666008041444212760) (lf 4362346521) (lf 4362346521)) (node (lf 57729259986953) (lf 76972189843468) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150697582724241866934) (lf 91264028819476) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1135014318682636312))) (node (node (node (lf 13356032135) (lf 927847087293972544) (lf 13356032135) (lf 13356032135)) (node (lf 11745452199) (lf 8855256909476329340980) (lf 11745452199) (lf 11745452199)) (node (lf 14430052505) (lf 127556167467076) (lf 14430052505) (lf 14430052505)) (node (lf 3260675) (lf 8560199068592405823526) (lf 3260675) (lf 3260675))) (node (node (lf 1187857) (lf 7379400270195359711248) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 900822186498523194) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892455) (lf 738665112927502344) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 1044943972449714246) (lf 3457353) (lf 3457353))) (node (node (lf 3959660571) (lf 8855247886883911794712) (lf 3959660571) (lf 3959660571)) (node (lf 434205) (lf 963883576398102606) (lf 434205) (lf 434205)) (node (lf 16175194319) (lf 738667311950757900) (lf 16175194319) (lf 16175194319)) (lf 3506559)) (node (node (lf 1351843) (lf 9150404801462079504412) (lf 1351843) (lf 1351843)) (node (lf 50033081278475) (lf 122607894986772) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389615707) (lf 111055641018388) (lf 8389615707) (lf 8389615707)) (lf 963877533110681628)))) (node (node (node (node (lf 286739) (lf 1080971124630487086) (lf 286739) (lf 286739)) (node (lf 1035927981531652258) (lf 963856087936237596) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1495254455082844172) (lf 122606552907812) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1056879) (lf 8560036937906308562980) (lf 1056879) (lf 1056879))) (node (node (lf 1138699) (lf 113262784528460) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 927840484519936052) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794205) (lf 111058459811914) (lf 1794205) (lf 1794205)) (node (lf 3391773) (lf 909820590465564714) (lf 3391773) (lf 3391773))) (node (node (lf 82814444134824463330082835) (lf 9297978747454954586128) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362543129) (lf 8855337980866691924032) (lf 4362543129) (lf 4362543129)) (node (lf 8121032805) (lf 8560090965708674318344) (lf 8121032805) (lf 8121032805)) (lf 3359067)) (node (node (lf 87971467575436) (lf 864774697781821464) (lf 87971467575436) (lf 87971467575436)) (node (lf 581699) (lf 1004393985495842824) (lf 581699) (lf 581699)) (node (lf 7986896979) (lf 828739301813977100) (lf 7986896979) (lf 7986896979)) (lf 864780748316999696))) (node (node (node (lf 1089541) (lf 1080971125033140276) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 810743595539005486) (lf 1400875) (lf 1400875)) (node (lf 16174932113) (lf 122606687240230) (lf 16174932113) (lf 16174932113)) (node (lf 2023663) (lf 891802890871013412) (lf 2023663) (lf 2023663))) (node (node (lf 42333143965709) (lf 119859854442586) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 8855274924974350483510) (lf 64324987412501) (lf 64324987412501)) (node (lf 1585337444088922144) (lf 6124949611188743929864) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3162419) (lf 1044932977333436466) (lf 3162419) (lf 3162419))) (node (node (lf 5838921751) (lf 1080943082923098128) (lf 5838921751) (lf 5838921751)) (node (lf 1116994424628740248) (lf 9298239982621621616704) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7315742795) (lf 891787500258377736) (lf 7315742795) (lf 7315742795)) (lf 3178857)) (node (node (lf 1564827) (lf 7896134288639582126104) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 74774039224328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121147507) (lf 1044912087149379596) (lf 8121147507) (lf 8121147507)) (lf 878304192119652376))) (node (node (node (lf 2617319431) (lf 878307492936286266) (lf 2617319431) (lf 2617319431)) (node (lf 892971) (lf 927837187193028654) (lf 892971) (lf 892971)) (node (lf 47834326425623) (lf 122607492825138) (lf 47834326425623) (lf 47834326425623)) (node (lf 8657838145) (lf 801732000385220646) (lf 8657838145) (lf 8657838145))) (node (node (lf 5301723147) (lf 684626313297985552) (lf 5301723147) (lf 5301723147)) (node (lf 12349513892) (lf 8855419040162426601526) (lf 12349513892) (lf 12349513892)) (node (lf 8929278100447367282850) (lf 891787497707831304) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 108859436351556) (lf 3178821) (lf 3178821))) (node (node (lf 10330428896601853558792) (lf 783709903146827800) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362559517) (lf 113256140750924) (lf 4362559517) (lf 4362559517)) (node (lf 8389501005) (lf 891789696731086860) (lf 8389501005) (lf 8389501005)) (lf 3375481)) (node (node (lf 6510092321) (lf 783712103512260636) (lf 6510092321) (lf 6510092321)) (node (lf 1646791) (lf 909804096918732812) (lf 1646791) (lf 1646791)) (node (lf 13872528070710259515496) (lf 1044928579017981972) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 878300893853155356))) (node (node (node (lf 1677795335) (lf 107215269396544) (lf 1677795335) (lf 1677795335)) (node (lf 16040452263) (lf 837768491838160948) (lf 16040452263) (lf 16040452263)) (node (lf 2039961) (lf 14966161476) (lf 2039961) (lf 2039961)) (node (lf 3326211) (lf 91267250405414) (lf 3326211) (lf 3326211))) (node (node (lf 1224996691971784716) (lf 9297861653864642740240) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 981886979388571706) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6912794663) (lf 6789149491433807593480) (lf 6912794663) (lf 6912794663)) (node (lf 3293515) (lf 1044946171472969802) (lf 3293515) (lf 3293515))) (node (node (lf 6107127819) (lf 819738700165857304) (lf 6107127819) (lf 6107127819)) (node (lf 532543) (lf 9298239990318203011150) (lf 532543) (lf 532543)) (node (lf 16040911055) (lf 747674508521160716) (lf 16040911055) (lf 16040911055)) (lf 107212852977692)) (node (node (lf 1351717) (lf 837755299040804892) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 122608834625556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255135803) (lf 7785185300) (lf 8255135803) (lf 8255135803)) (lf 1080953531236483100)))) (node (node (node (node (lf 1204357) (lf 819754099167117364) (lf 1204357) (lf 1204357)) (node (lf 3825524773) (lf 1134992876326453276) (lf 3825524773) (lf 3825524773)) (node (lf 12322920488879339946054) (lf 909817291058266148) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 974959) (lf 765702101170208804) (lf 974959) (lf 974959))) (node (node (lf 5033517067) (lf 138546787221539) (lf 5033517067) (lf 5033517067)) (node (lf 133602945179827) (lf 1116991671688069172) (lf 133602945179827) (lf 133602945179827)) (node (lf 1826911) (lf 7248535634) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 93466273873962) (lf 3522847) (lf 3522847))) (node (node (lf 15944596496389) (lf 9150422809263519252496) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115288719541) (lf 963875879145537600) (lf 106115288719541) (lf 106115288719541)) (node (lf 8121032777) (lf 7305739390291907379208) (lf 8121032777) (lf 8121032777)) (lf 3375457)) (node (node (lf 221199) (lf 900803493458673688) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 122604673859592) (lf 1663171) (lf 1663171)) (node (lf 16577880243) (lf 828739305035202572) (lf 16577880243) (lf 16577880243)) (lf 107212048171024))) (node (node (node (lf 4630585349) (lf 878304194132918326) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 8855256906177794457646) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131955221397648) (lf 122606687518758) (lf 131955221397648) (lf 131955221397648)) (node (lf 1958079) (lf 8560181053094384680996) (lf 1958079) (lf 1958079))) (node (node (lf 81000833945388945089052676) (lf 136352529055840) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 900819986133090358) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892581) (lf 630578719186059272) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 1044936275599589432) (lf 3359031) (lf 3359031))) (node (node (lf 14429659287) (lf 6641530511643681980440) (lf 14429659287) (lf 14429659287)) (node (lf 3959840811) (lf 109957605851208) (lf 3959840811) (lf 3959840811)) (node (lf 16040943787) (lf 1044909887320637448) (lf 16040943787) (lf 16040943787)) (lf 3408241)) (node (node (lf 1826967) (lf 8043744270026546003992) (lf 1826967) (lf 1826967)) (node (lf 8486466157489772093634) (lf 122604674252808) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986667575) (lf 801730896981164052) (lf 7986667575) (lf 7986667575)) (lf 927848735823216664))) (node (node (node (lf 9597689991) (lf 107214866743354) (lf 9597689991) (lf 9597689991)) (node (lf 7315169293) (lf 1116988373153349678) (lf 7315169293) (lf 7315169293)) (node (lf 16577650887) (lf 1044940129259290680) (lf 16577650887) (lf 16577650887)) (node (lf 17249018097) (lf 828753598149492774) (lf 17249018097) (lf 17249018097))) (node (node (lf 11745239183) (lf 684626314640162832) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 9298239977124063477814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258149) (lf 74774575480840) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 111058459639876) (lf 3293509) (lf 3293509))) (node (node (lf 10268893321) (lf 8855220865286147522584) (lf 10268893321) (lf 10268893321)) (node (lf 483357) (lf 1080981565829988428) (lf 483357) (lf 483357)) (node (lf 7584211047) (lf 76973598736396) (lf 7584211047) (lf 7584211047)) (lf 3539321)) (node (node (lf 10805780625) (lf 810733699934355484) (lf 10805780625) (lf 10805780625)) (node (lf 1646729) (lf 1044912086343999500) (lf 1646729) (lf 1646729)) (node (lf 13872528070710125199416) (lf 97861098684436) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 878304192388087836))) (node (node (node (lf 1677860873) (lf 1135014321366990912) (lf 1677860873) (lf 1677860873)) (node (lf 12953444497) (lf 864790089602433076) (lf 12953444497) (lf 12953444497)) (node (lf 50033349713947) (lf 122608834723910) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440913) (lf 801734196724121642) (lf 3440913) (lf 3440913))) (node (node (lf 9731956873) (lf 6715425569931664982032) (lf 9731956873) (lf 9731956873)) (node (lf 3825655861) (lf 1135009369000869946) (lf 3825655861) (lf 3825655861)) (node (lf 15638257831) (lf 747672312182259720) (lf 15638257831) (lf 15638257831)) (node (lf 3359055) (lf 127551134335080) (lf 3359055) (lf 3359055))) (node (node (lf 12550643867) (lf 8855256894083166552088) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 1135039055815114848) (lf 1581247) (lf 1581247)) (node (lf 1974385) (lf 6567806579146423091212) (lf 1974385) (lf 1974385)) (lf 13086851107)) (node (node (lf 125356406513826) (lf 7379562406379015110684) (lf 125356406513826) (lf 125356406513826)) (node (lf 1053962173398212802) (lf 14965948436) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980598971) (lf 108859436351508) (lf 16980598971) (lf 16980598971)) (lf 1134996726765027356)))) (node (node (node (node (lf 1204359) (lf 864790095440904244) (lf 1204359) (lf 1204359)) (node (lf 7046897703) (lf 9150566931048665137180) (lf 7046897703) (lf 7046897703)) (node (lf 13893198023) (lf 105014367256612) (lf 13893198023) (lf 13893198023)) (node (lf 2105591) (lf 765702104391434276) (lf 2105591) (lf 2105591))) (node (node (lf 13624254603) (lf 113262784675918) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 1080962874132398132) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778319) (lf 127550597431391) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 909824986230325298) (lf 3162411) (lf 3162411))) (node (node (lf 10182836931263069331474) (lf 9150449830861283524624) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 136902151184567) (lf 1116998268757835840) (lf 136902151184567) (lf 136902151184567)) (node (lf 136905372803301) (lf 828737105475076104) (lf 136905372803301) (lf 136905372803301)) (lf 3490145)) (node (node (lf 86441664369572614215221262) (lf 9298059816646293913624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940559313576148996) (lf 909801897895477256) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727597867109) (lf 76973599129612) (lf 68727597867109) (lf 68727597867109)) (lf 1135014318145765392))) (node (node (node (lf 2483200005) (lf 963877534855512118) (lf 2483200005) (lf 2483200005)) (node (lf 1053944579064422562) (lf 900815588086579246) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63228026216531) (lf 1044957720505810986) (lf 63228026216531) (lf 63228026216531)) (node (lf 8658067569) (lf 1044925280752042020) (lf 8658067569) (lf 8658067569))) (node (node (lf 85771571798154) (lf 1135043458626453624) (lf 85771571798154) (lf 85771571798154)) (node (lf 7852171301) (lf 100062001201206) (lf 7852171301) (lf 7852171301)) (node (lf 1876131) (lf 630578721870413832) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 909828287046959160) (lf 3359035) (lf 3359035))) (node (node (lf 14429642887) (lf 702645109854011416) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 963880277863219272) (lf 138001260109979) (lf 138001260109979)) (node (lf 1126030764498567338) (lf 1044909888126124040) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3506545)) (node (node (lf 2214830097) (lf 8855419023669752184856) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 1004392886252634124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880247) (lf 1044925280483049492) (lf 16577880247) (lf 16577880247)) (lf 107212585041944))) (node (node (node (lf 11208351879) (lf 1135009371618508858) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 7084369478396991160372) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761481) (lf 122608834625604) (lf 1761481) (lf 1761481)) (node (lf 3162371) (lf 1044926379994939430) (lf 3162371) (lf 3162371))) (node (node (lf 11745222791) (lf 6420169578360718196752) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 8855301948771138011194) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852564549) (lf 738665110243147784) (lf 7852564549) (lf 7852564549)) (node (lf 3227975) (lf 127551134302276) (lf 3227975) (lf 3227975))) (node (node (lf 12416458905) (lf 7084360455804573614104) (lf 12416458905) (lf 12416458905)) (node (lf 4362510365) (lf 138546787385420) (lf 4362510365) (lf 4362510365)) (node (lf 7449960495) (lf 738667309266403340) (lf 7449960495) (lf 7449960495)) (lf 3416479)) (node (node (lf 303139) (lf 7084369465202851627036) (lf 303139) (lf 303139)) (node (lf 50033081294923) (lf 122604942688268) (lf 50033081294923) (lf 50033081294923)) (node (lf 17249018041) (lf 1044936275599491092) (lf 17249018041) (lf 17249018041)) (lf 85767007526940))) (node (node (node (lf 79791760533807327459983364) (lf 981894683016511560) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12886327440) (lf 9150449850652492824628) (lf 12886327440) (lf 12886327440)) (node (lf 12765696389844703002650) (lf 108859436556358) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522835) (lf 828755797172748330) (lf 3522835) (lf 3522835))) (node (node (lf 1187981) (lf 810727102864588816) (lf 1187981) (lf 1187981)) (node (lf 8120639543) (lf 1135009369001033786) (lf 8120639543) (lf 8120639543)) (node (lf 16577781927) (lf 765686708007419912) (lf 16577781927) (lf 16577781927)) (lf 3490127)) (node (node (lf 14698111115) (lf 837753098675372056) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 630578720997998600) (lf 1581121) (lf 1581121)) (node (lf 1657395039200723052) (lf 8560054939110678544396) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 878285499884830736)) (node (node (lf 1368103) (lf 8855301932278463594524) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 12818743316) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250171) (lf 127550597431316) (lf 16846250171) (lf 16846250171)) (lf 878301994572759086))))) (node (node (node (node (node (lf 155653) (lf 107214061273134) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 9150485866255372320796) (lf 100617059360903) (lf 100617059360903)) (node (lf 1495254455082893380) (lf 860288694903832612) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 14020102025499227619436) (lf 747687702660694052) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 900803497552822404) (lf 1117002666804314147) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 32439284441139) (lf 8855337974269622157364) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407790235) (lf 1044957722653294666) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375385) (lf 8560181056392919564330) (lf 3375385) (lf 3375385))) (node (node (lf 3422724115) (lf 9297969740255699828752) (lf 3422724115) (lf 3422724115)) (node (lf 3825639449) (lf 7600959383852160712768) (lf 3825639449) (lf 3825639449)) (node (lf 66527500755017) (lf 765686711228645384) (lf 66527500755017) (lf 66527500755017)) (lf 3359063)) (node (node (lf 10477894764999764770828) (lf 864774696439644184) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1153027620231119008) (lf 738665112055087112) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2105585) (lf 8560090967907697573900) (lf 2105585) (lf 2105585)) (lf 878301992559493136))) (node (node (node (lf 1597579) (lf 963877534721294388) (lf 1597579) (lf 1597579)) (node (lf 7046897673) (lf 9298239962830412316700) (lf 7046897673) (lf 7046897673)) (node (lf 8781650092016033906830) (lf 1004403883113906214) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056431) (lf 8560118002699601379364) (lf 2056431) (lf 2056431))) (node (node (lf 13624500363) (lf 1080981571400237142) (lf 13624500363) (lf 13624500363)) (node (lf 3557187605) (lf 9298276004821570879540) (lf 3557187605) (lf 3557187605)) (node (lf 193520556818464) (lf 14966227052) (lf 193520556818464) (lf 193520556818464)) (node (lf 3457327) (lf 8560181060790966075442) (lf 3457327) (lf 3457327))) (node (node (lf 1677910035) (lf 1116971880478769168) (lf 1677910035) (lf 1677910035)) (node (lf 136902151184537) (lf 1116998268757999680) (lf 136902151184537) (lf 136902151184537)) (node (lf 1117024664621465800) (lf 74774039003144) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260771)) (node (node (lf 1826977) (lf 1080947480969445400) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 1044909887320743944) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13724936101522781798452) (lf 909804098328018956) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 878300893584719896))) (node (node (node (lf 11074117765) (lf 1135007172595253302) (lf 11074117765) (lf 11074117765)) (node (lf 2885984269) (lf 95663954690094) (lf 2885984269) (lf 2885984269)) (node (lf 12470512451469747699730) (lf 122607492546610) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8658034753) (lf 765703203366191142) (lf 8658034753) (lf 8658034753))) (node (node (lf 1140973575) (lf 6862873421732043227152) (lf 1140973575) (lf 1140973575)) (node (lf 101167217918116) (lf 8855364996966898057270) (lf 101167217918116) (lf 101167217918116)) (node (lf 1990891) (lf 801715503818244104) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 909835981346619460) (lf 3506497) (lf 3506497))) (node (node (lf 31337759285257) (lf 9297861658262689251352) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998013082) (lf 9298239987019668127816) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389533805) (lf 801717702841499660) (lf 8389533805) (lf 8389533805)) (lf 3309941)) (node (node (lf 6509830169) (lf 9298239960631389061144) (lf 6509830169) (lf 6509830169)) (node (lf 57729259970569) (lf 122604942295052) (lf 57729259970569) (lf 57729259970569)) (node (lf 2039929) (lf 91266713174036) (lf 2039929) (lf 2039929)) (lf 783715955829489692))) (node (node (node (lf 7305658333200028598407) (lf 927848738507571264) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 9150404814656219037748) (lf 11745452175) (lf 11745452175)) (node (lf 16711868569) (lf 127558314950724) (lf 16711868569) (lf 16711868569)) (node (lf 3285391) (lf 909818391442309158) (lf 3285391) (lf 3285391))) (node (node (lf 10035172900632860393480) (lf 702640711807500304) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 8855337977568157040698) (lf 135801968418983) (lf 135801968418983)) (node (lf 7449944167) (lf 738665113464373256) (lf 7449944167) (lf 7449944167)) (node (lf 3162443) (lf 1044943972986585158) (lf 3162443) (lf 3162443))) (node (node (lf 6107144219) (lf 9150395792063801491480) (lf 6107144219) (lf 6107144219)) (node (lf 1024053) (lf 1080977167783559246) (lf 1024053) (lf 1024053)) (node (lf 16175194287) (lf 6272640659568023879692) (lf 16175194287) (lf 16175194287)) (lf 3539327)) (node (node (lf 1368227) (lf 7084387479601361141788) (lf 1368227) (lf 1368227)) (node (lf 58829174300683) (lf 6375899156) (lf 58829174300683) (lf 58829174300683)) (node (lf 8389615675) (lf 5503483924) (lf 8389615675) (lf 8389615675)) (lf 981891931620196380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999921649516590) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 85768350040092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 891817740586237988) (lf 1695823) (lf 1695823)) (node (lf 1056863) (lf 747687705345048612) (lf 1056863) (lf 1056863))) (node (node (lf 2885787659) (lf 117660831105100) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 963869282075770932) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980336797) (lf 122609103437898) (lf 16980336797) (lf 16980336797)) (node (lf 3359007) (lf 93465736790058) (lf 3359007) (lf 3359007))) (node (node (lf 12013723795) (lf 7084387473004291375120) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 9150485886046581620800) (lf 8120705081) (lf 8120705081)) (node (lf 66528037642313) (lf 801715507710803976) (lf 66528037642313) (lf 66528037642313)) (lf 3391835)) (node (node (lf 270359) (lf 8855301930079440338968) (lf 270359) (lf 270359)) (node (lf 614467) (lf 860280996443275272) (lf 614467) (lf 614467)) (node (lf 7986896947) (lf 7453313345080875483148) (lf 7986896947) (lf 7986896947)) (lf 878307490117713936))) (node (node (node (lf 872488965) (lf 1135006073083625524) (lf 872488965) (lf 872488965)) (node (lf 3959808043) (lf 810743596881182766) (lf 3959808043) (lf 3959808043)) (node (lf 16174882961) (lf 1044957720237375526) (lf 16174882961) (lf 16174882961)) (node (lf 2023647) (lf 909817289648930852) (lf 2023647) (lf 2023647))) (node (node (lf 5167521805) (lf 1117012567442522202) (lf 5167521805) (lf 5167521805)) (node (lf 3825639461) (lf 7379562420672666271798) (lf 3825639461) (lf 3825639461)) (node (lf 942181) (lf 6272523563778688778248) (lf 942181) (lf 942181)) (node (lf 3277107) (lf 97864320385074) (lf 3277107) (lf 3277107))) (node (node (lf 10268893331) (lf 1116971880478933008) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780440) (lf 9298276011418640646208) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7315742763) (lf 891787500795248648) (lf 7315742763) (lf 7315742763)) (lf 3244397)) (node (node (lf 1826971) (lf 927825092565123096) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 122604674187272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147495) (lf 76973599457292) (lf 8121147495) (lf 8121147495)) (lf 900827138058944536))) (node (node (node (lf 4764803079) (lf 900827140340645946) (lf 4764803079) (lf 4764803079)) (node (lf 7315218445) (lf 9150512897748741242926) (lf 7315218445) (lf 7315218445)) (node (lf 12618104422856248672278) (lf 122607895085112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249050873) (lf 828753595465138214) (lf 17249050873) (lf 17249050873))) (node (node (lf 5301723143) (lf 7600743184681767469072) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 1080963973644025910) (lf 1499191) (lf 1499191)) (node (lf 7315726437) (lf 909801896485748744) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 111056177938500) (lf 3195205) (lf 3195205))) (node (node (lf 10330428900450345598984) (lf 7600842268271616311320) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 483381) (lf 1117005965339246668) (lf 483381) (lf 483381)) (node (lf 110016824881924623630630988) (lf 909804095509004300) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424633)) (node (node (lf 10805813401) (lf 6862999529118679597084) (lf 10805813401) (lf 10805813401)) (node (lf 15638012103) (lf 76972189958156) (lf 15638012103) (lf 15638012103)) (node (lf 13872528070710259515448) (lf 93465736462356) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 819744752848519196))) (node (node (node (lf 40133852209159) (lf 1080971125838446656) (lf 40133852209159) (lf 40133852209159)) (node (lf 131403384971431) (lf 837768493180338228) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711753881) (lf 7785406532) (lf 16711753881) (lf 16711753881)) (node (lf 3211529) (lf 1044926380263669798) (lf 3211529) (lf 3211529))) (node (node (lf 1224996691971784712) (lf 6641611572038928285712) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651826838) (lf 102261024456762) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040927463) (lf 747672309497905160) (lf 16040927463) (lf 16040927463)) (node (lf 3342667) (lf 1044946172009840714) (lf 3342667) (lf 3342667))) (node (node (lf 6107389979) (lf 7600878297068635340824) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 1080983764853325914) (lf 516155) (lf 516155)) (node (lf 16040911023) (lf 8560036924712169029644) (lf 16040911023) (lf 16040911023)) (lf 107214463729699)) (node (node (lf 434213) (lf 8855274910680699322396) (lf 434213) (lf 434213)) (node (lf 99740291179273090748661770) (lf 111057050353684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980599027) (lf 909835981346619412) (lf 16980599027) (lf 16980599027)) (lf 1080971123422527516)))) (node (node (node (node (lf 1335429) (lf 878301994975412276) (lf 1335429) (lf 1335429)) (node (lf 2617548809) (lf 927827291588378652) (lf 2617548809) (lf 2617548809)) (node (lf 12322848423038629232654) (lf 122606553022500) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 974911) (lf 7305676355290286866468) (lf 974911) (lf 974911))) (node (node (lf 9597722763) (lf 138551552344140) (lf 9597722763) (lf 9597722763)) (node (lf 133603213615283) (lf 1135006070465986612) (lf 133603213615283) (lf 133603213615283)) (node (lf 794719) (lf 14966161490) (lf 794719) (lf 794719)) (node (lf 3375401) (lf 828760192534904882) (lf 3375401) (lf 3375401))) (node (node (lf 29139004497941) (lf 7379562399781945344016) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107974297) (lf 981890277923455040) (lf 101717107974297) (lf 101717107974297)) (node (lf 108807751488355205487820872) (lf 7453313342881852227592) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408225)) (node (node (lf 516123) (lf 900803494800850968) (lf 516123) (lf 516123)) (node (lf 55530505183301) (lf 891817738707189768) (lf 55530505183301) (lf 55530505183301)) (node (lf 16846315699) (lf 891789696731480076) (lf 16846315699) (lf 16846315699)) (lf 1080971122617221136))) (node (node (node (lf 1409392645) (lf 900827140072210486) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 837765193303277614) (lf 102816082649227) (lf 102816082649227)) (node (lf 16107815056) (lf 860285396771553322) (lf 16107815056) (lf 16107815056)) (node (lf 9445859000902036996286) (lf 891802893421166628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 702640716170477700) (lf 138551552344160) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864357) (lf 8855337975369133785142) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925349) (lf 7305541231908302716936) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 101162318069816) (lf 3424567) (lf 3424567))) (node (node (lf 12282159251) (lf 6715317487938654404632) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 1080973869248512072) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16846250187) (lf 74774039117832) (lf 16846250187) (lf 16846250187)) (lf 3441009)) (node (node (lf 1564815) (lf 9150548914451132366872) (lf 1564815) (lf 1564815)) (node (lf 7896134315035445444742) (lf 76972189450252) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712130791) (lf 828752495148040212) (lf 16712130791) (lf 16712130791)) (lf 963859940656201752))) (node (node (node (lf 10134560903) (lf 1080966176089964602) (lf 10134560903) (lf 10134560903)) (node (lf 892941) (lf 1135002771931267118) (lf 892941) (lf 892941)) (node (lf 14430036119) (lf 1044957721445335096) (lf 14430036119) (lf 14430036119)) (node (lf 17249018049) (lf 828753598686363686) (lf 17249018049) (lf 17249018049))) (node (node (lf 13892722831) (lf 8855121781696298680336) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 7379562422871689527354) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852630117) (lf 6125057697579801018376) (lf 7852630117) (lf 7852630117)) (node (lf 3342661) (lf 127550328815684) (lf 3342661) (lf 3342661))) (node (node (lf 12416393367) (lf 9150368770466037219352) (lf 12416393367) (lf 12416393367)) (node (lf 1024059) (lf 1117012562409111628) (lf 1024059) (lf 1024059)) (node (lf 7584211023) (lf 6125057699778824273932) (lf 7584211023) (lf 7584211023)) (lf 3187075)) (node (node (lf 12953329817) (lf 810733701276532764) (lf 12953329817) (lf 12953329817)) (node (lf 15638012041) (lf 1044957718492545036) (lf 15638012041) (lf 15638012041)) (node (lf 16712130793) (lf 1044932977064558612) (lf 16712130793) (lf 16712130793)) (lf 864780749122306076))) (node (node (node (lf 40133852274697) (lf 109964249628744) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174817455) (lf 7600923348458071916596) (lf 16174817455) (lf 16174817455)) (node (lf 67626072694811) (lf 1044957722384859206) (lf 67626072694811) (lf 67626072694811)) (node (lf 3457297) (lf 8560090984400371990570) (lf 3457297) (lf 3457297))) (node (node (lf 1187983) (lf 6862999522521609830416) (lf 1187983) (lf 1187983)) (node (lf 4362543159) (lf 8855364999165921312826) (lf 4362543159) (lf 4362543159)) (node (lf 16040911047) (lf 747672312719130632) (lf 16040911047) (lf 16040911047)) (lf 3408207)) (node (node (lf 14698127515) (lf 9150404799263056248856) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 1135043453861691488) (lf 1564859) (lf 1564859)) (node (lf 13577380161132323242088) (lf 6789167508031340363788) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 117660831105059)) (node (node (lf 125355399856260) (lf 864776895462899740) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982089117834) (lf 127558314950676) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315739) (lf 1044946171204288532) (lf 16846315739) (lf 16846315739)) (lf 1135014318951071772)))) (node (node (node (node (lf 1335431) (lf 900827139937992756) (lf 1335431) (lf 1335431)) (node (lf 7046750217) (lf 1080949679992864796) (lf 7046750217) (lf 7046750217)) (node (lf 16040714443) (lf 90167738884132) (lf 16040714443) (lf 16040714443)) (node (lf 2105583) (lf 801730898189238308) (lf 2105583) (lf 2105583))) (node (node (lf 11476787339) (lf 1117005970372755534) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 1116991671688233012) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827035) (lf 127558314983528) (lf 1827035) (lf 1827035)) (node (lf 3326251) (lf 97862038356018) (lf 3326251) (lf 3326251))) (node (node (lf 10182836929063844724740) (lf 900799095412162576) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136901614297241) (lf 1135012667535753280) (lf 136901614297241) (lf 136901614297241)) (node (lf 136904835899593) (lf 828737106011947016) (lf 136904835899593) (lf 136904835899593)) (lf 3514795)) (node (node (lf 1319067) (lf 927825091357147160) (lf 1319067) (lf 1319067)) (node (lf 11953940561512599404548) (lf 1004413776705437704) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727597867061) (lf 8560181039900245147660) (lf 68727597867061) (lf 68727597867061)) (lf 702645107102547992))) (node (node (node (lf 4630683653) (lf 981891933365026870) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981793255562) (lf 8855337970971087274030) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033618214931) (lf 93466273767466) (lf 50033618214931) (lf 50033618214931)) (node (lf 8658067553) (lf 1044925281288912932) (lf 8658067553) (lf 8658067553))) (node (node (lf 85771370446980) (lf 5756068777307456864272) (lf 85771370446980) (lf 85771370446980)) (node (lf 7852171285) (lf 1080963973643862070) (lf 7852171285) (lf 7852171285)) (node (lf 1925351) (lf 630578722407284744) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1044936275599704120) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 7895909108658213191704) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 1080973869248675912) (lf 138001260044443) (lf 138001260044443)) (node (lf 68726792478797) (lf 74774576201736) (lf 68726792478797) (lf 68726792478797)) (lf 3539313)) (node (node (lf 4362346525) (lf 1080947480969609240) (lf 4362346525) (lf 4362346525)) (node (lf 1646665) (lf 860278797688422412) (lf 1646665) (lf 1646665)) (node (lf 16577781975) (lf 90167738400788) (lf 16577781975) (lf 16577781975)) (lf 1080971123154092056))) (node (node (node (lf 13355835527) (lf 1135014320964337722) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 7379517383576880857140) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 2040023) (lf 111055641018431) (lf 2040023) (lf 2040023)) (node (lf 3187075) (lf 91266713419814) (lf 3187075) (lf 3187075))) (node (node (lf 13892706439) (lf 6641530507245635469328) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 9150449853951027707962) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778560549) (lf 7305649318299359805448) (lf 6778560549) (lf 6778560549)) (node (lf 3260743) (lf 7785513028) (lf 3260743) (lf 3260743))) (node (node (lf 12416393353) (lf 7379508360984463310872) (lf 12416393353) (lf 12416393353)) (node (lf 8389140533) (lf 1117024657037197388) (lf 8389140533) (lf 8389140533)) (node (lf 7449731119) (lf 7305649320498383061004) (lf 7449731119) (lf 7449731119)) (lf 3506557)) (node (node (lf 319523) (lf 819740899189112860) (lf 319523) (lf 319523)) (node (lf 58829174317131) (lf 122606552645652) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712016057) (lf 101162317971476) (lf 16712016057) (lf 16712016057)) (lf 89620667269148))) (node (node (node (lf 110511187370119) (lf 109957605818403) (lf 110511187370119) (lf 110511187370119)) (node (lf 16107700398) (lf 9298023803242437673012) (lf 16107700398) (lf 16107700398)) (node (lf 12765696389844702937114) (lf 122608835002438) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178773) (lf 828755797709619242) (lf 3178773) (lf 3178773))) (node (node (lf 1187977) (lf 7600869285471334072336) (lf 1187977) (lf 1187977)) (node (lf 66524279136281) (lf 9150666026733141884986) (lf 66524279136281) (lf 66524279136281)) (node (lf 15503777959) (lf 7305676339897124077576) (lf 15503777959) (lf 15503777959)) (lf 3162451)) (node (node (lf 14698373275) (lf 837753100017549336) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 1004379691844468744) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1657395039200723048) (lf 765688909715030028) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 734172510832263184)) (node (node (lf 3691372583) (lf 9150449837458353291292) (lf 3691372583) (lf 3691372583)) (node (lf 59928551710789) (lf 14966226964) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846119099) (lf 127551134302228) (lf 16846119099) (lf 16846119099)) (lf 837765199141748782))))) (node (node (node (node (node (lf 286725) (lf 963877534318641198) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 9298059818845317169180) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495237412451287052) (lf 1004403882979688484) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17181942010) (lf 7305658340891777351716) (lf 17181942010) (lf 17181942010))) (node (node (lf 900803498022609030) (lf 1117002671837872200) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 63225610002451) (lf 9150485879449511854132) (lf 63225610002451) (lf 63225610002451)) (node (lf 1126021967331803290) (lf 111057922941002) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3424537) (lf 891806191956049962) (lf 3424537) (lf 3424537))) (node (node (lf 5570207763) (lf 6863008529720864587792) (lf 5570207763) (lf 5570207763)) (node (lf 8120639541) (lf 7896107289032050409536) (lf 8120639541) (lf 8120639541)) (node (lf 8121032807) (lf 801715505026449416) (lf 8121032807) (lf 8121032807)) (lf 3424599)) (node (node (lf 10537361549) (lf 7600923333064909127704) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 1004392885984198664) (lf 1597507) (lf 1597507)) (node (lf 7852679251) (lf 801717706734059532) (lf 7852679251) (lf 7852679251)) (lf 837759150552727568))) (node (node (node (lf 1597587) (lf 981891933230809140) (lf 1597587) (lf 1597587)) (node (lf 1333096278577676296) (lf 9298275991627431346204) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 16174932169) (lf 122606687125542) (lf 16174932169) (lf 16174932169)) (node (lf 2056415) (lf 828752498637864996) (lf 2056415) (lf 2056415))) (node (node (lf 1155085) (lf 1117010368419266646) (lf 1155085) (lf 1155085)) (node (lf 7852171315) (lf 837769591349788726) (lf 7852171315) (lf 7852171315)) (node (lf 1585337444088922144) (lf 630578715964833800) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3506479) (lf 909824986767245362) (lf 3506479) (lf 3506479))) (node (node (lf 3691192343) (lf 1134986279256686608) (lf 3691192343) (lf 3691192343)) (node (lf 864792845495992472) (lf 1135012667535917120) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1117024664621449416) (lf 74774575874056) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3309923)) (node (node (lf 1269911) (lf 1116976278525280280) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 1044957718224109576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13724936103172250566708) (lf 76973062373388) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 878301993096364056))) (node (node (node (lf 90169349832837) (lf 1135014320695902262) (lf 90169349832837) (lf 90169349832837)) (node (lf 7315218469) (lf 1116988373153185838) (lf 7315218469) (lf 7315218469)) (node (lf 12470512453668770955282) (lf 1044940128856637490) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8657969249) (lf 801731997700866086) (lf 8657969249) (lf 8657969249))) (node (node (lf 3154255887) (lf 7084234350616960499728) (lf 3154255887) (lf 3154255887)) (node (lf 12349513906) (lf 963870382258569270) (lf 12349513906) (lf 12349513906)) (node (lf 1925315) (lf 828737101985120264) (lf 1925315) (lf 1925315)) (node (lf 3522881) (lf 108857154650180) (lf 3522881) (lf 3522881))) (node (node (lf 84626873552489231146975240) (lf 6715398552731947221016) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362559541) (lf 9298276015816687157320) (lf 4362559541) (lf 4362559541)) (node (lf 7584194637) (lf 828739301008375820) (lf 7584194637) (lf 7584194637)) (lf 3342709)) (node (node (lf 4362346513) (lf 9298275989428408090648) (lf 4362346513) (lf 4362346513)) (node (lf 1477237857281687560) (lf 891789698409218060) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 66528440393833) (lf 91267250044948) (lf 66528440393833) (lf 66528440393833)) (lf 878297595318222876))) (node (node (node (lf 1122313) (lf 981891934036115520) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 7084387492795500675124) (lf 16040452267) (lf 16040452267)) (node (lf 2040009) (lf 12818677828) (lf 2040009) (lf 2040009)) (node (lf 3293443) (lf 909818391979180070) (lf 3293443) (lf 3293443))) (node (node (lf 10035172900632860393480) (lf 702640713149677584) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 9150485882748046737466) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047274567) (lf 6272640657369000624136) (lf 7047274567) (lf 7047274567)) (node (lf 3244363) (lf 1044946171204354122) (lf 3244363) (lf 3244363))) (node (node (lf 6107127827) (lf 7084369463003828371480) (lf 6107127827) (lf 6107127827)) (node (lf 8389042205) (lf 1117005965339394126) (lf 8389042205) (lf 8389042205)) (node (lf 16040943823) (lf 6567788564747913576460) (lf 16040943823) (lf 16040943823)) (lf 107212047671312)) (node (node (lf 1400995) (lf 7379535384781250838556) (lf 1400995) (lf 1400995)) (node (lf 58829979607051) (lf 14965833748) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255332443) (lf 127550328700948) (lf 8255332443) (lf 8255332443)) (lf 89620667432988)))) (node (node (node (node (lf 1106053) (lf 1135002774548742190) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 1080949679992700956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 43435743043599) (lf 1004411579561197604) (lf 43435743043599) (lf 43435743043599)) (node (lf 1007735) (lf 747687705881919524) (lf 1007735) (lf 1007735))) (node (node (lf 5033271307) (lf 13087014988) (lf 5033271307) (lf 5033271307)) (node (lf 102816619602099) (lf 98962489573428) (lf 102816619602099) (lf 102816619602099)) (node (lf 2072733) (lf 127550328922194) (lf 2072733) (lf 2072733)) (node (lf 3440927) (lf 1044928579286925354) (lf 3440927) (lf 3440927))) (node (node (lf 12013756563) (lf 7379535378184181071888) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 9298059838636526469184) (lf 66524816023577) (lf 66524816023577)) (node (lf 8121098345) (lf 801715508247674888) (lf 8121098345) (lf 8121098345)) (lf 3490139)) (node (node (lf 270351) (lf 9150449835259330035736) (lf 270351) (lf 270351)) (node (lf 680003) (lf 1004403881100640264) (lf 680003) (lf 680003)) (node (lf 7718199347) (lf 8560117989505461846028) (lf 7718199347) (lf 7718199347)) (lf 900827137522073616))) (node (node (node (lf 1409359877) (lf 1135014320561684532) (lf 1409359877) (lf 1409359877)) (node (lf 3154468875) (lf 9150395804158429397038) (lf 3154468875) (lf 3154468875)) (node (lf 16107815112) (lf 105014501408806) (lf 16107815112) (lf 16107815112)) (node (lf 2023615) (lf 1044925280483311652) (lf 2023615) (lf 2023615))) (node (node (lf 5167489029) (lf 1135026965952036954) (lf 5167489029) (lf 5167489029)) (node (lf 3825639445) (lf 864791189114060854) (lf 3825639445) (lf 3825639445)) (node (lf 942187) (lf 6567671468958578475016) (lf 942187) (lf 942187)) (node (lf 3309875) (lf 891813885987291192) (lf 3309875) (lf 3309875))) (node (node (lf 10268893319) (lf 1134986279256850448) (lf 10268893319) (lf 10268893319)) (node (lf 1116998273120764056) (lf 963880277192048712) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 7449960523) (lf 8560199052099731406856) (lf 7449960523) (lf 7449960523)) (lf 3285391)) (node (node (lf 1237135) (lf 8855364980474223640600) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 105012488208392) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121147479) (lf 747687700647411732) (lf 8121147479) (lf 8121147479)) (lf 89620398833688))) (node (node (node (lf 4764852231) (lf 102265520750650) (lf 4764852231) (lf 4764852231)) (node (lf 303117) (lf 981880382721572910) (lf 303117) (lf 303117)) (node (lf 12618104422856248573974) (lf 1004411580903374904) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249050865) (lf 7305739406784581795878) (lf 17249050865) (lf 17249050865))) (node (node (lf 5301985295) (lf 7895891089861657165840) (lf 5301985295) (lf 5301985295)) (node (lf 93694038668630720082395158) (lf 1116992771199860790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852597349) (lf 1044909887320129544) (lf 7852597349) (lf 7852597349)) (node (lf 3227973) (lf 1044946171204288580) (lf 3227973) (lf 3227973))) (node (node (lf 10330428900450345582600) (lf 8043564126041450856472) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959857181) (lf 1135020364117164108) (lf 3959857181) (lf 3959857181)) (node (lf 1957999) (lf 1044912086343385100) (lf 1957999) (lf 1957999)) (lf 3449251)) (node (node (lf 10805813393) (lf 7084360458003596869660) (lf 10805813393) (lf 10805813393)) (node (lf 15638012103) (lf 122604942409740) (lf 15638012103) (lf 15638012103)) (node (lf 13872496543863466164280) (lf 93466273333268) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 878301993364799516))) (node (node (node (lf 1140924421) (lf 1116998271643877440) (lf 1140924421) (lf 1140924421)) (node (lf 131403384938639) (lf 9150422829054728552500) (lf 131403384938639) (lf 131403384938639)) (node (lf 136353804779672) (lf 14966227012) (lf 136353804779672) (lf 136353804779672)) (node (lf 3326221) (lf 1044926380800540710) (lf 3326221) (lf 3326221))) (node (node (lf 1224996691971768328) (lf 6862972500923845558288) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653868811560468630) (lf 1080966172667117626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577798375) (lf 7305658325498614562824) (lf 16577798375) (lf 16577798375)) (node (lf 3391821) (lf 111058459918410) (lf 3391821) (lf 3391821))) (node (node (lf 10537361555) (lf 8043600154838469885976) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 1117012562409160794) (lf 516151) (lf 516151)) (node (lf 16040714415) (lf 747674511205515276) (lf 16040714415) (lf 16040714415)) (lf 107214597963811)) (node (node (lf 125906229436549) (lf 9150422815860589019164) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233316286277107722) (lf 122609103093780) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16980599019) (lf 108857154650132) (lf 16980599019) (lf 16980599019)) (lf 1116982328255512604)))) (node (node (node (node (lf 1597573) (lf 837768497676632116) (lf 1597573) (lf 1597573)) (node (lf 7046750245) (lf 9298086840443081441308) (lf 7046750245) (lf 7046750245)) (node (lf 12322920488879339945998) (lf 1044940127917113380) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 115457138689183988937637950) (lf 8560054952304818077732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10403029131) (lf 963883583041880142) (lf 10403029131) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 927840485727911988) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778331) (lf 14966227026) (lf 778331) (lf 778331)) (node (lf 3424553) (lf 828760195756130354) (lf 3424553) (lf 3424553))) (node (node (lf 29138736029701) (lf 864770298393133072) (lf 29138736029701) (lf 29138736029701)) (node (lf 136901614297269) (lf 105559559340096) (lf 136901614297269) (lf 136901614297269)) (node (lf 136905372803303) (lf 828737103730245640) (lf 136905372803303) (lf 136905372803303)) (lf 3440993)) (node (node (lf 188431) (lf 8855337958876459368472) (lf 188431) (lf 188431)) (node (lf 11953940561512800755778) (lf 1004411577682149384) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 68727597867123) (lf 1044912086343778316) (lf 68727597867123) (lf 68727597867123)) (lf 1116999919636250640))) (node (node (node (lf 2483134469) (lf 107214598144054) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 837765194645454894) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955221397648) (lf 891817740988891178) (lf 131955221397648) (lf 131955221397648)) (node (lf 2105473) (lf 8560199067492894195748) (lf 2105473) (lf 2105473))) (node (node (lf 702640716170477700) (lf 1117024662070427760) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864341) (lf 9150485880549023481910) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990885) (lf 7453115184498247565320) (lf 1990885) (lf 1990885)) (node (lf 3473719) (lf 8560181064089500958776) (lf 3473719) (lf 3473719))) (node (node (lf 14429642899) (lf 7084252369413516525592) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 1117002666804346952) (lf 102816351084699) (lf 102816351084699)) (node (lf 16846250155) (lf 74774575988744) (lf 16846250155) (lf 16846250155)) (lf 3457393)) (node (node (lf 8191210140627507527822) (lf 9298122867041077215256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 122604941901836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712130775) (lf 909817289648668692) (lf 16712130775) (lf 16712130775)) (lf 963877532842246168))) (node (node (node (lf 11208302727) (lf 1116994973108994106) (lf 11208302727) (lf 11208302727)) (node (lf 1351139264657915916) (lf 9150666020136072118318) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 135804116066455) (lf 105015709368376) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248952513) (lf 891803990382641190) (lf 17248952513) (lf 17248952513))) (node (node (lf 11745222795) (lf 9150269686876188377104) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 864793388137316410) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315693637) (lf 6272631650169745866760) (lf 7315693637) (lf 7315693637)) (node (lf 3162439) (lf 7248429124) (lf 3162439) (lf 3162439))) (node (node (lf 101715631349897) (lf 9297942723055982067736) (lf 101715631349897) (lf 101715631349897)) (node (lf 8389091357) (lf 131948912312396) (lf 8389091357) (lf 8389091357)) (node (lf 7584210991) (lf 6272631652368769122316) (lf 7584210991) (lf 7584210991)) (lf 3219847)) (node (node (lf 12953329809) (lf 9150395794262824747036) (lf 12953329809) (lf 12953329809)) (node (lf 15638012041) (lf 76973062479884) (lf 15638012041) (lf 15638012041)) (node (lf 16712130745) (lf 97863783038996) (lf 16712130745) (lf 16712130745)) (lf 878307490923020316))) (node (node (node (lf 4899086345) (lf 927851487487967304) (lf 4899086345) (lf 4899086345)) (node (lf 16174669969) (lf 864790090944610356) (lf 16174669969) (lf 16174669969)) (node (lf 12765696389844703002698) (lf 108864469827654) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3490065) (lf 801734199408476202) (lf 3490065) (lf 3490065))) (node (node (lf 9731940489) (lf 7084360451406527102992) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023607) (lf 1080966172667281466) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040911015) (lf 6567806576947399835656) (lf 16040911015) (lf 16040911015)) (lf 3440975)) (node (node (lf 12550627475) (lf 7084387477402337886232) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 9298276037806919712880) (lf 1564855) (lf 1564855)) (node (lf 13577380161132323242088) (lf 765688907030675468) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 119859854393379)) (node (node (lf 1026919682161262724) (lf 7600923335263932383260) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053955576127045770) (lf 12818677780) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315707) (lf 111057922768916) (lf 16846315707) (lf 16846315707)) (lf 810743601377476654)))) (node (node (node (node (lf 1597575) (lf 98961147322420) (lf 1597575) (lf 1597575)) (node (lf 3825508361) (lf 1116978477548699676) (lf 3825508361) (lf 3825508361)) (node (lf 13893197967) (lf 122606553301028) (lf 13893197967) (lf 13893197967)) (node (lf 2105567) (lf 8560090981101837107236) (lf 2105567) (lf 2105567))) (node (node (lf 13624270987) (lf 1135020368882270286) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 1135006070466150452) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827031) (lf 127551134302303) (lf 1827031) (lf 1827031)) (node (lf 3391789) (lf 1044932977064706098) (lf 3391789) (lf 3391789))) (node (node (lf 10182836931262867980292) (lf 900799096754339856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288703129) (lf 9150512907644345892928) (lf 106115288703129) (lf 106115288703129)) (node (lf 1117024664621465828) (lf 909801896486141960) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539297)) (node (node (lf 1319063) (lf 963853888912982040) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 105012487929864) (lf 1630279) (lf 1630279)) (node (lf 66528306044981) (lf 891789699281633292) (lf 66528306044981) (lf 66528306044981)) (lf 734172511369134104))) (node (node (node (lf 4630814725) (lf 107214598307894) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578863022218) (lf 9150485876150976970798) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63227757748243) (lf 122606955954218) (lf 63227757748243) (lf 63227757748243)) (node (lf 8658067521) (lf 90167738990628) (lf 8658067521) (lf 8658067521))) (node (node (lf 85771571798148) (lf 6420151563962208682000) (lf 85771571798148) (lf 85771571798148)) (node (lf 64324987297813) (lf 1116992771199696950) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990887) (lf 738665108095533064) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 1044936275868319800) (lf 3375425) (lf 3375425))) (node (node (lf 7896026202252887867526) (lf 702645111196188696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855786745484361882) (lf 1117002666804510792) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315742797) (lf 738667307118788620) (lf 7315742797) (lf 7315742797)) (lf 3424627)) (node (node (lf 6509830173) (lf 1116976278525444120) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 747674510333100044) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781943) (lf 765703198936973332) (lf 16577781943) (lf 16577781943)) (lf 1116999920173121560))) (node (node (node (lf 11208417415) (lf 105564055633984) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 819754093328646196) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761433) (lf 6376013892) (lf 1761433) (lf 1761433)) (node (lf 3195139) (lf 91267250290726) (lf 3195139) (lf 3195139))) (node (node (lf 13892968591) (lf 6715317483540607893520) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 9298023806540972556346) (lf 135802102669479) (lf 135802102669479)) (node (lf 15638241445) (lf 7453223270889304653832) (lf 15638241445) (lf 15638241445)) (node (lf 3293511) (lf 909835981883523142) (lf 3293511) (lf 3293511))) (node (node (lf 828750302635278472) (lf 810731500911099928) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 532509) (lf 1135039055815114828) (lf 532509) (lf 532509)) (node (lf 16175194347) (lf 7453223273088327909388) (lf 16175194347) (lf 16175194347)) (lf 3359103)) (node (node (lf 352291) (lf 819740900531290140) (lf 352291) (lf 352291)) (node (lf 43435877294091) (lf 122606686879764) (lf 43435877294091) (lf 43435877294091)) (node (lf 1153058410315186360) (lf 101162854842388) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 107212853313564))) (node (node (node (lf 684626317392527492) (lf 109957605818435) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16107552912) (lf 900818886621462580) (lf 16107552912) (lf 16107552912)) (node (lf 16846119115) (lf 111057050419274) (lf 16846119115) (lf 16846119115)) (node (lf 3277077) (lf 891806189405896746) (lf 3277077) (lf 3277077))) (node (node (lf 1319057) (lf 810727104206766096) (lf 1319057) (lf 1319057)) (node (lf 4362543157) (lf 9298239979323086733370) (lf 4362543157) (lf 4362543157)) (node (lf 9076870068535266164902) (lf 7453250292487068925960) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195219)) (node (node (lf 8043618171440365453450) (lf 8855274908481676066840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526433) (lf 74773166194696) (lf 12953526433) (lf 12953526433)) (node (lf 1657395039200706664) (lf 765688910251900940) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 878287698908119056)) (node (node (lf 3154436103) (lf 9298023790048298139676) (lf 3154436103) (lf 3154436103)) (node (lf 42336231399437) (lf 1004393987374891044) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298289549712696230074) (lf 7785512980) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 878304193596047406))))) (node (node (node (node (node (lf 155659) (lf 107214061436974) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 927827290380402716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495254455082893324) (lf 105014366863396) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1056887) (lf 7453232293481722200100) (lf 1056887) (lf 1056887))) (node (node (lf 900803498022609028) (lf 1135017070347386952) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 63225878437907) (lf 9298059832039456702516) (lf 63225878437907) (lf 63225878437907)) (node (lf 2072795) (lf 122609103372362) (lf 2072795) (lf 2072795)) (node (lf 3490073) (lf 891806192492920874) (lf 3490073) (lf 3490073))) (node (node (lf 5570453523) (lf 9150404794865009737744) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119897) (lf 900825485033406528) (lf 66524279119897) (lf 66524279119897)) (node (lf 66527500738633) (lf 801715505965973512) (lf 66527500738633) (lf 66527500738633)) (lf 3490135)) (node (node (lf 10805813389) (lf 7896071238244798824472) (lf 10805813389) (lf 10805813389)) (node (lf 565315) (lf 747672311309844488) (lf 565315) (lf 565315)) (node (lf 7852679219) (lf 801717707270930444) (lf 7852679219) (lf 7852679219)) (lf 878304191582781456))) (node (node (node (lf 7158066364012550996100) (lf 107214464090164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333122668064718884) (lf 7379508373079091216430) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 13893181585) (lf 1004411579695415334) (lf 13893181585) (lf 13893181585)) (node (lf 2056383) (lf 828752499174735908) (lf 2056383) (lf 2056383))) (node (node (lf 1946296333) (lf 1135024766928781398) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412517) (lf 837769592691966006) (lf 64324987412517) (lf 64324987412517)) (node (lf 1585337444088922144) (lf 6051162634893771505672) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3522863) (lf 97863783301170) (lf 3522863) (lf 3522863))) (node (node (lf 5838675991) (lf 9150548910053085855760) (lf 5838675991) (lf 5838675991)) (node (lf 1116998273120780468) (lf 9150666030031676768320) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925227) (lf 8560181037701221892104) (lf 1925227) (lf 1925227)) (lf 3342691)) (node (node (lf 1269903) (lf 1134990677303197720) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 105012488142856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023543) (lf 1044912086612508684) (lf 2023543) (lf 2023543)) (lf 837759151089598488))) (node (node (node (lf 1105927) (lf 864793393975787578) (lf 1105927) (lf 1105927)) (node (lf 352269) (lf 1135002771931103278) (lf 352269) (lf 352269)) (node (lf 1761367) (lf 105015306715186) (lf 1761367) (lf 1761367)) (node (lf 8657969217) (lf 8560090982201348735014) (lf 8657969217) (lf 8657969217))) (node (node (lf 5301739535) (lf 7379382255796850196496) (lf 5301739535) (lf 5301739535)) (node (lf 12148162724) (lf 981884780768084022) (lf 12148162724) (lf 12148162724)) (node (lf 1990851) (lf 74771354255368) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 108858899480644) (lf 3547567) (lf 3547567))) (node (node (lf 10330428900450345598996) (lf 7379481339386699038744) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 532539) (lf 963883575726948428) (lf 532539) (lf 532539)) (node (lf 7315693645) (lf 76970377510924) (lf 7315693645) (lf 7315693645)) (lf 3252619)) (node (node (lf 6509830161) (lf 783712102170083356) (lf 6509830161) (lf 6509830161)) (node (lf 1477237857281671176) (lf 1004411577950584844) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 66528306077753) (lf 828755793682972692) (lf 66528306077753) (lf 66528306077753)) (lf 810737553593761820))) (node (node (node (lf 1140924423) (lf 105564055797824) (lf 1140924423) (lf 1140924423)) (node (lf 11745419407) (lf 7379535397975390371892) (lf 11745419407) (lf 11745419407)) (node (lf 1646745) (lf 7248535620) (lf 1646745) (lf 1646745)) (node (lf 3318163) (lf 1044926379995054118) (lf 3318163) (lf 3318163))) (node (node (lf 1224988445433233416) (lf 9150287701274697891856) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925158) (lf 9298059835337991585850) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047274535) (lf 6567788562548890320904) (lf 7047274535) (lf 7047274535)) (node (lf 3260747) (lf 111057922834506) (lf 3260747) (lf 3260747))) (node (node (lf 3959644171) (lf 7379517368183718068248) (lf 3959644171) (lf 3959644171)) (node (lf 1024029) (lf 9150666037728258162766) (lf 1024029) (lf 1024029)) (node (lf 16040943791) (lf 6789149493632830849036) (lf 16040943791) (lf 16040943791)) (lf 107212584542232)) (node (node (lf 1466531) (lf 837755297698627612) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385855918146) (lf 108858027065364) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255266907) (lf 7248314388) (lf 8255266907) (lf 8255266907)) (lf 107212853477404)))) (node (node (node (node (lf 1138821) (lf 1135014320159031342) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1116978477548535836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197556239) (lf 909832139095752740) (lf 61028197556239) (lf 61028197556239)) (node (lf 1007727) (lf 6789167521225479897124) (lf 1007727) (lf 1007727))) (node (node (lf 5033287691) (lf 136352529055820) (lf 5033287691) (lf 5033287691)) (node (lf 100617462112403) (lf 1080962874132234292) (lf 100617462112403) (lf 100617462112403)) (node (lf 16913219740) (lf 127558314950738) (lf 16913219740) (lf 16913219740)) (node (lf 3490079) (lf 1044928579823796266) (lf 3490079) (lf 3490079))) (node (node (lf 15944596496403) (lf 837748701971038224) (lf 15944596496403) (lf 15944596496403)) (node (lf 8120639513) (lf 927847081589702720) (lf 8120639513) (lf 8120639513)) (node (lf 7584161865) (lf 828737102790721544) (lf 7584161865) (lf 7584161865)) (lf 3318163)) (node (node (lf 221207) (lf 9298023787849274884120) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 105012487815176) (lf 1630403) (lf 1630403)) (node (lf 111830139851395719213236274) (lf 828739304498331660) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 963877532305375248))) (node (node (node (lf 2483101701) (lf 837769597188259894) (lf 2483101701) (lf 2483101701)) (node (lf 7181033515) (lf 819750796135940142) (lf 7181033515) (lf 7181033515)) (node (lf 13826064528) (lf 91267250511910) (lf 13826064528) (lf 13826064528)) (node (lf 1958111) (lf 90167201792036) (lf 1958111) (lf 1958111))) (node (node (lf 5167620109) (lf 131954482479200) (lf 5167620109) (lf 5167620109)) (node (lf 7852204085) (lf 9150449851752004452406) (lf 7852204085) (lf 7852204085)) (node (lf 106994141370981130044981282) (lf 6789032397843495747592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326259) (lf 909828284765208632) (lf 3326259) (lf 3326259))) (node (node (lf 12282175639) (lf 6420169582758764707864) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 981894675969966152) (lf 1531963) (lf 1531963)) (node (lf 16040943819) (lf 909801898767892488) (lf 16040943819) (lf 16040943819)) (lf 3375473)) (node (node (lf 1564823) (lf 9150512885654113337368) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 74774576095240) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121147447) (lf 765702099425329172) (lf 8121147447) (lf 8121147447)) (lf 107212584878104))) (node (node (node (lf 4765048839) (lf 102265520914490) (lf 4765048839) (lf 4765048839)) (node (lf 892965) (lf 1080959575597514798) (lf 892965) (lf 892965)) (node (lf 103367511432038389123694614) (lf 122607895199800) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249050817) (lf 8560118003799113007142) (lf 17249050817) (lf 17249050817))) (node (node (lf 9731956871) (lf 8043465042451602014224) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 9150666024534118629430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7047258181) (lf 74774038609928) (lf 7047258181) (lf 7047258181)) (node (lf 3260741) (lf 111057922768964) (lf 3260741) (lf 3260741))) (node (node (lf 101715094462601) (lf 783709904489005080) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389091381) (lf 117654187327564) (lf 8389091381) (lf 8389091381)) (node (lf 7584211051) (lf 76973061865484) (lf 7584211051) (lf 7584211051)) (lf 3506553)) (node (node (lf 12953329821) (lf 7379508363183486566428) (lf 12953329821) (lf 12953329821)) (node (lf 1908937) (lf 1044940126306500620) (lf 1908937) (lf 1908937)) (node (lf 13872528070710259417144) (lf 828760191729549332) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 837759151358033948))) (node (node (node (lf 1677795333) (lf 1135012670153392192) (lf 1677795333) (lf 1677795333)) (node (lf 8781505959233624260750) (lf 7379562419573154644020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 108858027163718) (lf 1794139) (lf 1794139)) (node (lf 3375377) (lf 91267250618406) (lf 3375377) (lf 3375377))) (node (node (lf 9731956877) (lf 9297942718657935556624) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 1116994970222952506) (lf 1515577) (lf 1515577)) (node (lf 15638257863) (lf 8560036922513145774088) (lf 15638257863) (lf 15638257863)) (node (lf 3490125) (lf 127550597431378) (lf 3490125) (lf 3490125))) (node (node (lf 10537361547) (lf 819738701508034584) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 1117024657037197408) (lf 516143) (lf 516143)) (node (lf 8855513644349823500462) (lf 747674511742386188) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 109964249595939)) (node (node (lf 98967120789636) (lf 9297996768450533867548) (lf 98967120789636) (lf 98967120789636)) (node (lf 99740291233317385788735498) (lf 6376013844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980599003) (lf 1044943972181000212) (lf 16980599003) (lf 16980599003)) (lf 1116999920441557020)))) (node (node (node (node (lf 1138823) (lf 878304193998700596) (lf 1138823) (lf 1138823)) (node (lf 3825524745) (lf 963856088607408156) (lf 3825524745) (lf 3825524745)) (node (lf 12322920488879339913230) (lf 105014367191076) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2105595) (lf 765702103854563364) (lf 2105595) (lf 2105595))) (node (node (lf 11476770955) (lf 981897981551394894) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 9150512901047276126260) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778327) (lf 127556167499880) (lf 778327) (lf 778327)) (node (lf 3522857) (lf 891810587452407858) (lf 3522857) (lf 3522857))) (node (node (lf 10182728842672787832836) (lf 864770299735310352) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115288719513) (lf 1080969471202000960) (lf 106115288719513) (lf 106115288719513)) (node (lf 136904835915977) (lf 8560117987306438590472) (lf 136904835915977) (lf 136904835915977)) (lf 3473761)) (node (node (lf 516119) (lf 9150485864056349065240) (lf 516119) (lf 516119)) (node (lf 97926681079912863791333380) (lf 909832137216704520) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528306159669) (lf 76973062258700) (lf 66528306159669) (lf 66528306159669)) (lf 1134996725959720976))) (node (node (node (lf 4630618117) (lf 927848737836482614) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 8855274920576303972398) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16107765904) (lf 1044940128319766570) (lf 16107765904) (lf 16107765904)) (node (lf 8658067577) (lf 909817291930681380) (lf 8658067577) (lf 8658067577))) (node (node (lf 79174300680324) (lf 1135039058432458864) (lf 79174300680324) (lf 79174300680324)) (node (lf 3557072917) (lf 927841584031563830) (lf 3557072917) (lf 3557072917)) (node (lf 1876163) (lf 8559919828922833928200) (lf 1876163) (lf 1876163)) (node (lf 3506487) (lf 891813888537444408) (lf 3506487) (lf 3506487))) (node (node (lf 12282159239) (lf 7379400274593406222360) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 1135017065582264392) (lf 138001260109995) (lf 138001260109995)) (node (lf 15772246187) (lf 1044909887589253128) (lf 15772246187) (lf 15772246187)) (lf 3482023)) (node (node (lf 2214830105) (lf 981868288093667352) (lf 2214830105) (lf 2214830105)) (node (lf 8486466154191170060422) (lf 738667311078342668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712130743) (lf 90165456699412) (lf 16712130743) (lf 16712130743)) (lf 981891931351760920))) (node (node (node (lf 13355786375) (lf 1116999922454822970) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 9298239972726016966702) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 122607895478328) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1157563659344281792) (lf 909818389160558630) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 13892706443) (lf 9297843639466133225488) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 864793389479493690) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315693605) (lf 6789140484234552836104) (lf 7315693605) (lf 7315693605)) (node (lf 3211591) (lf 127550597431364) (lf 3211591) (lf 3211591))) (node (node (lf 10805780617) (lf 6715425574329711493144) (lf 10805780617) (lf 10805780617)) (node (lf 532533) (lf 136347495694412) (lf 532533) (lf 532533)) (node (lf 7449960527) (lf 6789140486433576091660) (lf 7449960527) (lf 7449960527)) (lf 3391869)) (node (node (lf 864779649611399312) (lf 9297969746852769595420) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1663051) (lf 76973599350796) (lf 1663051) (lf 1663051)) (node (lf 17249018089) (lf 97864319909908) (lf 17249018089) (lf 17249018089)) (lf 900827138327379996))) (node (node (node (lf 4899151881) (lf 963880284506996808) (lf 4899151881) (lf 4899151881)) (node (lf 16174817425) (lf 8855301945472603127860) (lf 16174817425) (lf 16174817425)) (node (lf 12765570287405265141786) (lf 108858899685446) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522833) (lf 801734199945347114) (lf 3522833) (lf 3522833))) (node (node (lf 9731940489) (lf 7379508356586416799760) (lf 9731940489) (lf 9731940489)) (node (lf 3825655833) (lf 1116994970223116346) (lf 3825655833) (lf 3825655833)) (node (lf 16577781959) (lf 6789167505832317108232) (lf 16577781959) (lf 16577781959)) (lf 3457359)) (node (node (lf 12550627467) (lf 7379535382582227583000) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 127558314950719) (lf 1564847) (lf 1564847)) (node (lf 1657386792662171752) (lf 7305676342096147333132) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 138551552344099)) (node (node (lf 1026919682161262724) (lf 864776896805077020) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053962173196812426) (lf 14966161428) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250203) (lf 127550328815636) (lf 16846250203) (lf 16846250203)) (lf 878300895061114926)))) (node (node (node (node (lf 1204363) (lf 107214463926324) (lf 1204363) (lf 1204363)) (node (lf 7046897701) (lf 1134992876326617116) (lf 7046897701) (lf 7046897701)) (node (lf 16040714439) (lf 860280998456541222) (lf 16040714439) (lf 16040714439)) (node (lf 2105535) (lf 801730901410463780) (lf 2105535) (lf 2105535))) (node (node (lf 11476885643) (lf 981902379597906006) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 9150666023434607001652) (lf 1482805) (lf 1482805)) (node (lf 1827023) (lf 127558315049064) (lf 1827023) (lf 1827023)) (node (lf 3359023) (lf 97863783186482) (lf 3359023) (lf 3359023))) (node (node (lf 10182836931263069331460) (lf 9150485859658302554128) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136902151184565) (lf 9298086860234290741312) (lf 136902151184565) (lf 136902151184565)) (node (lf 1080992019110461640) (lf 74772294172680) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162467)) (node (node (lf 1319055) (lf 981868287690899480) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 74773166702600) (lf 47834058006599) (lf 47834058006599)) (node (lf 13724936103172250681396) (lf 8560199054298754662412) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 878287699444989976))) (node (node (node (lf 9463472261) (lf 1080971125167358006) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 927837185985052718) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026183699) (lf 122607492431922) (lf 63228026183699) (lf 63228026183699)) (node (lf 8658034801) (lf 6789167522324991524902) (lf 8658034801) (lf 8658034801))) (node (node (lf 1171471) (lf 6641512492847125954576) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 1135007169977614390) (lf 101716973740197) (lf 101716973740197)) (node (lf 1892547) (lf 747672307484491784) (lf 1892547) (lf 1892547)) (node (lf 3440961) (lf 1044936276405190712) (lf 3440961) (lf 3440961))) (node (node (lf 1253401) (lf 8855139800492854706200) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 1135017065582428232) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68727060930661) (lf 747674506507747340) (lf 68727060930661) (lf 68727060930661)) (lf 3178869)) (node (node (lf 2214797329) (lf 1134990677303361560) (lf 2214797329) (lf 2214797329)) (node (lf 40136939708425) (lf 105012756250636) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577650871) (lf 801731996492808212) (lf 16577650871) (lf 16577650871)) (lf 1134996726496591896))) (node (node (node (lf 13355901063) (lf 107215269232704) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 819754094670823476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711868617) (lf 14965948484) (lf 16711868617) (lf 16711868617)) (node (lf 3219847) (lf 8560181054193896308774) (lf 3219847) (lf 3219847))) (node (node (lf 7600842263877932630150) (lf 7084252365015470014480) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669463) (lf 900822185156345914) (lf 135802102669463) (lf 135802102669463)) (node (lf 15571132580) (lf 8560027915313891016712) (lf 15571132580) (lf 15571132580)) (node (lf 3424585) (lf 909835984165224518) (lf 3424585) (lf 3424585))) (node (node (lf 1269787) (lf 810731502253277208) (lf 1269787) (lf 1269787)) (node (lf 1024065) (lf 1135043453861691468) (lf 1024065) (lf 1024065)) (node (lf 16175194343) (lf 8560027917512914272268) (lf 16175194343) (lf 16175194343)) (lf 3383707)) (node (node (lf 417827) (lf 8855256896282189807644) (lf 417827) (lf 417827)) (node (lf 58829979623499) (lf 105014769303572) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056315) (lf 108856349327380) (lf 2056315) (lf 2056315)) (lf 927848736091652124))) (node (node (node (lf 7379382255801213173892) (lf 109964249792584) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16107700368) (lf 7896107282434980642868) (lf 16107700368) (lf 16107700368)) (node (lf 14698504347) (lf 122609103159370) (lf 14698504347) (lf 14698504347)) (node (lf 3293461) (lf 1044928579018194986) (lf 3293461) (lf 3293461))) (node (node (lf 1543675923) (lf 8855247882485865283600) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542169) (lf 9298276008120105762874) (lf 35737953542169) (lf 35737953542169)) (node (lf 1908841) (lf 8560054936911655288840) (lf 1908841) (lf 1908841)) (lf 3277139)) (node (node (lf 1286173) (lf 9150422813661565763608) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 122604673466376) (lf 17248559289) (lf 17248559289)) (node (lf 1974511) (lf 801717704049704972) (lf 1974511) (lf 1974511)) (lf 878297594512916496)) (node (node (lf 6912598055) (lf 900805692481929244) (lf 6912598055) (lf 6912598055)) (node (lf 59928551710733) (lf 860280998322323492) (lf 59928551710733) (lf 59928551710733)) (node (lf 2072701) (lf 6272640672762163413028) (lf 2072701) (lf 2072701)) (lf 878307492130979886))))))
set_option maxRecDepth 524288 in
private def p25129 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19b635d866c8d5f1aec35746658e1e1992396c7370e691bde39b86f68dc31cdc37046a38e6e1a8a2c7c74d0b1d1c163a687048dbf1d3436f47278eb21d5a385c7590e151bb63ac86ec8d3b1d6434e47218ebe1c82334c75f0cd11c263af87088e071d7c38146f18ebe1bc235cc75f0d711ac63af86b08e4b1cb43a046e58e8e1b92348c7530d2119663a986588df71d4c37d46158ec61852391c7610c291c863ae86148b1f1cf42c744af8e4612ba38fc721095d1a4638f84ae8d1f1c9c257468d8e4a12ba0ccc68f03311a2e34881988cf31a340cc46698d160662084c6790211002e334800a8ccb199400546618cc2002a32ec65d0015196632c800a86670dac1994479892a11e2225c4970895113e24b844e889b125c22644138932104a208c4990821105e24c841687d30e2c1f443ed87160fb21f3c38b07cd11161c684448943124c25044a38926128a7d4c1e51f5112960e484a49f2f0dcc7cb4f7b86e23dea7bec3731ef93f1e18e8f0083df07840f74fc5838e129a7e1c6491e813d761c88f5c9ebf0e447af4f4b87223d2a791c3871e453c460f08f109ea70e447a9426f86ee09ba0f8c1e103e1108e24f8422846f079411b423b83ca08ea11cc1e504710fe61c883f887e70e441f943f187220fc2173c37505cd0bae1ba82ea85db0dd4176433f86e60cfa19ec373067908360f1820c8413078c104420f83c6083a11ec1e504790a560f382948533079c14c420783c6081a1dbc38f076d115e24e845685cb0dd417242e986ea0ba214ec1e705390a5e0f382968537079c14d423f83ca08fa1dac38f07690ec61c783b087670e3c1d943f587220fd21fbc39107ed0e0e1b88382890b126c2424039872200e21dcc38f07713dce0f28f729e530dd47944fc182060a247b1811c9f7f1c54342c74d0d09082e27d820a9f7b00ec1cc4fbb823a3ee67b583989f6f04147c246958e9a1a527dac6b70e0f1c6c38346b38e9a1aca7d9c171031107d61038209001a12c40fa4fb18b423ebe1cc8fad8da21d0a7d5c1031f093ea6131809b04753e9e0558ef89f4b19fc3a14fa389f213c42ee426d8c6609b40da43b980c213ec1dc40d983ce17c42f5829c81ab036406a802687330e1c1cc4fa1802a12dc0f94f9f897e00747aa44a58926192425249679f3e0c244b34f9f93020bdc5554f9d896207ca7cdc1e109e23bfc006820c9f3307440ae4f978be20cfa11ac235067d12a624984a89f2b13c4290455d8abe15742644f9386ea04bc1724f918e2a1d2e3a6874a9f1f0c3c17c830b12c93e36278851c9b470fec2008da29f0b0e1c01d811b1ed60e62557caaf1f092b6e56d89fb068e27b27c5c7bd00e21e521a0c37306813e260cd81a502b91a6e35d869a955f0c2417b8aae9f0f068c0d8815c9f0b25cc179898c9f07005400e807c9f0313e427a86328513077c1444f7f8396057256dc35106ba2b6a7bec5f106813dee327838292cf259c17989809ef3078c27882089e030dc40e983828d3f3c0434f4f77818a097a1a1c37306853dd61b985f106853dce29b80a30479159e2b5856709913dc648d80a713fd3dbe1e184cf07313db601b839b89aa0e6a368c70f0da119fe387867e83df010c0f74f6b8da61a0635d86809ed312ec25e85fc9a7b13ec69e4f678aaa0dbc062825c9ecb15542a18578894f124c32284a69ec71aa433d4f61817a192c3194f098b0e040c2d18f0905151aa63a986a88d97150c2a28b5885a30db4168466b8cd61b2a7a0c3691e81082e0f1806104d2082a7afc09907e53d760b9816f07e53d6e35e8f598ebe1a7a7abc493094e060c38986898eb21a2279fc5af1e7d02f62f685eb099102e605c800f01793d560f1820a9ea702641fa4d3d83c634f27a8c16308f53d3e2aa857a9e9b15540fd825e9e9702641fb4f498d861c6638d87189e8f13747a2c04303e53d0e1b682f31e8307241bd4f3f86da07ec2aa825f032a0b4a79ec3730bf215743194f3b89360dcc2fd86329e730aa4081811c8eab0c2417b8aac8cd71d543354f3781ee0f4c0404f3581f202da799c6c907313cc62f88632872b0e1c1ca4f2d807e3cb2797c38707351cae3a3872a9e5b03d405b4f2b897212cc11d4f258c02168a34ccf250d31198e33187410b453ca62df813b05d13c9e07d80808dc71b8c792c7530d913c8e26c803b07353c86082811c9e3f06f478ec199094a1a2c3af87109e370e342c28105088919f6396867c9e33049c2d6814b0b9e3c5e343871b0e9d0f561ea80849e2b0db409285af05a63c4e2e786b10ebe1d22788c4dd03e1021e04b80b2810b021c00680849e1f174c2eb86329e1b0e4429b80a307e93c2e04b826104753c2635487530e7d3c1e24f856d08453c16097831302b91b7638786dc9e07092473f4f018ebe1cba36ac7530dc5196e32d86d48dff198c37f46d789ca0e9a355c6630d55197e32f86d69dff13740f94efd89ba3b5a77dc5810a3d1ba60f081ee8ccf199c37441f383c207ca0fbc1e103ed3be60e1849300e2129c77bc0ed0ce71c5c09cc7370ce504d609a8139004d3bd609b8133004d04b6096812b004d3bce06280ea9d73152405584069a7b01841064cbd85fa0c141788aae807305bc0b983f6806b00d475c84011d5d00d61ff83fd1d6500be01c8035005600bc69e4035807232f401a8ca4807300b40198039194d) (q (ReplayFast.packedGroup 6 0x18c41ba8377212e12ec29c820f002e08da84bc37306ee091411c9095a0de2e2a60cc28520de2e02142c22118310246295838703be0dcc1ba83fb01220e5c36486910cb20a1c1428aa4a1270dcc1bb90918a6e028c11f508f89760fd27a1cf430d6d423625e829ca117126406681988cbb197c32e508986ea0ddc27d8061041d3de61ba83771ef1421e25d8017041d421603f9083802e02d2616c5810859307e20c8f0c874713941d146a780ae0eda30ac55504b61a9c30a4bbb9776420c60f82491859420e1b9837720f1420611c823720ff12cc00781f297772eec1298c2ca0fb0ddc1b880f904f141ee08d8fa50b4141e604b8236a0ef0f04272907580960ea2839c58d020e110a7dacfb5089941c62348324a0df0dd41bb8055040d41b62aa8578a0d70dac2f18720a0d3273c543835514cd16462c98590a033033480c50678dfe12ba3add0270eb53cae7958602a0cb049c831c64120c3070c82fc1470d0a1c542544fe59fca0dea536c1c714d941760e384a8a0b716c409482d2a0b3049c2d6844aa0af1c5438b874b0e5a173c3088572a08f0bec823505585f60494829c5af05a51b2e3658b710a922d52828c50d1d79413e28687529f9f14347e7504d8276115a825c1c3029541262d685caa08f049481f504582da0622821c545138541061e98522a07f19047dfc1c31f7d40f61b98171036940ee0b88342a07301cc8014f5b9eb609727f9c5e91fe52a160b88f7c8a4b1c8454245238a4612c42925037955e40d633980e8945b19140e38a2ca067071c818d00101d540be01f80b29e3b124c0938f1ca05b01cc0a5500b837a2aba343c6870d6d1bde37b87168e7718e40dc8543014e1cea37ad00b0de940ae34286788c7b18f47abcfd506f53cde79b807c9e573d5c2544f1f8d7e0dea551c4f7076d2a7e37481f1001e3caa54dc5ed04792a5e1148342952319cc809470b8e161c4a53cc1bf00e203aa536c0c701d128b62a980c70e7527563818711095118263048a91153609d413b8a79039218245488a9b06ba27541af8aa3068e29b40b88f75045219242148a97145a156c066825d1e861a92548ca91153e2a6c32286091e3e072453c8271145a15542a290298af21ce4813c719094140962aa8f4d0d3e15e278fca91153e2a6c322860909521c5c39685450af215dc2a98a97084e3c7a810c16d02de009a801c12502953f8e0da82e104dd1bce38586f2950b1cbc2bc49638a1e01d433b4901a00603aa304c96312022a6c0e39021152202ac3048a2d04e629e432484a91dee1c5c03a81391fc62a12304c1c7018a03a433781391eb21c5c25486090c7609745518229045629b4811c1711ee9408654d8433086e09f406e856d15222a7c2a2890101563f1438986ed080e0f5c80fc3c9084540763718398a0370f6480cc55b082916462c88632a02f156c12e50158072108a78fc50f1509298e06285550e75258e48089d5152202a454d8963153e160c2bf8f1f03720dc41398a2d018a03a433781391eb21c5c55784a91546182412e8741045208ac0fd8a6d14c617c47ba833f033606ac7bd82d90c65258e4b18f1f86ba29e24b1c1b901523f1438b813901d2065439687150d663c7c3228ef90a8a0d9c4b185790aee2a8c0e986110436088c7bd82d3062e298a809c0c501d14046314826ea01f1c5c39681390e223d6406285551e9e1d0410d80eaa01b08a47b346e18dc21c5a805c7050899402603980eaa00f3f342bc5005838e01cc7dfc4a91f7e052a801c6850ce1400633984a89fff06b40ae4ffd8bd20f6423d4fd59faa052a7fdc0cd082d3fe62fd84849fef16c4094844c9feb04bc1744ff382d611ea7f8c12f05d53fbe2788f549fdb056c0424feb824e052a7f4c55308293f9e27d83b68afb178423d45778afa18242bb4fe58cea1b0a7f1c0e9018e109454b4fe18e321a927a8c0c71ea13f7e09c80ea9fbb026405d4fdb8c8a154c7ecc4a90e2e1cb42a285789faf19643644fd58d0e1b0a7e9c15103693f4679b80809f9f154c2bd4fcd89523f2e38c87389f9303ec0424f8f8a1e3d3a7bbc55b04bd3dbe340868e8cef03ac33b857a9edb1bfc3674f658bc211e27abc7270e253d4633980ea9e871c642544f3f8e421c4279cc071014e329277bc1c701563bdc2544f3780a2014c0da4f338cca1a3278fcef71f891cee07485790cef19dc39d4f15802e01f2785c4d91f613c2606380ea9de701043744aaf8c7612a23b1c4d91e6509b61bb826c8ec3124c78f475f83be3c223aec1bd1ead1d6617c8f3e8eaf18e47b2475385f63c5211ac37704691d362008f6c8e8f00c47b7474186de3dda39ecf8f155d0e6e1c3839a8e6f12547a846d787121b5a39ac6491e851c6e01d8f388e1f00fc79b470d83ca3c2a1bdc36906f509761b7825c8463077411843ef87160fba363c1c51de50e8e1c483a287530e241d442d386da0b4a12fc36f04bd0fae1c583ea859f0db416742cd86da0b3212dc36f04b50a2e0ef828a872f0e1c1cb4443871a110a1d2c38907490e9e1c483a687570e241d54441871a110223bc49508ed11ee24a847a882b126420a4475892a11d2345c6c70d15042636381088d8b1b1c36246a78d8e1a9a34bc6c70d2d19de363867683331c6c0cc46ef8e361bba37cc71b0df11aee38d870c8ceb1c6c33a46878e361a1a005c6bb0015) (ReplayFast.packedGroup 6 0xe54016844917fa0ee409f8b951f62170c1e4846c972b13fc588c2bb07290ee62488c2317120f0c27f839518422f4a0a0c49118462e241e184ff072a30842248b950b0a05041dc8b1117a70aec7c24b11984e308c5c483c309fe30ac5e98395005a04fc0a18b11057e0b5419485c305763ec20a0c3870e8e1b2437d86a907860aa45ff8f85028230a25e9c49d093e2f4a248c49d093e1242615cc2304422e22614c58d0512110c82d85b11f69309616a832698470f4407d8f40984304145ca4bfd8b0a2e525fbc04103e5149e35481df0d220a2c293908897db00fc07a80808773127424f8c41077230825cac49d093e30a41dc8c709713127424f8b9507722e22588c49d093e31341dc8c229123005c05d403d8b4600f47d74883812e08ea206c0971e690e565fb800117ca2c4424f840d09362fec7af8bed07f614a41c58bfd0002133444186250c3a0e54302860111210e5634686d107292ff62c28bf0881b10345da4bf381f2021a588cb11077a2fa2083c10705152f760bf90a097a72ff41dc8c0c974b07243248b7786f63d24252443f8cb210fc3484b11893a127c1dd83c30766015c5bf4883893a127c27384e517ba0ee45f4470187a23f2230fc00f047914b60639032816301c40584491984a0ee462c4449893a127c61883b918f510361298bf68333161461c8f208003318c000909f193500060008c62811f03e421740019622327c26c8f2f0d9e1c94647858517e6000415d85a08003000464f8c8f0b0a136479786c90df62fcc0828443081a16b404782b50b36044c0cc81c3081f19041f5c4a91f22173a0cccb59091a282a047c49d000204fc2e1858509b23cbc36486fb020a110c23685ad024e1b3c39286d30d021b545bb84911e42168c0db85e10c6e023c2e7814307a22e92047c1630e9e1d2435d81990e421cdc047840f0a5a0faa206cc8f193e136479786c90df61614222810517e5045e09381c30c76417a003c30f1e3100065f98117000e000485386d30d02046c15d8c9e87db12cc11e4117a14e1b4c3408c6317e600ec3808bd31906326c29483fb0d921b541f68c8f0876045c23883eb0716187c5bb8c9f08ce11a46298ba5185631cc224839f00961034005887b110619043b04c2b893a127c1dc83b31856011c0ed800aa14f326c6318bd319060fec588839aa14b012432c46638cc61b3a851c3fd1e5d314e30f815b191e314c08282b50235318663086d287f3126c24f80a30a6e0fe2850c5ff091d187e24d90a10bfe123c0bf849d17e6318c6478c9f007613640828585022e19f433f86cf0e860e641dd846d0576187a850cc9b2142427c63150a18c4a187430289a6a13f427c1fd8c82a13b03240658658a02f1d2c2e74fa5823630e67d285a293530eec7c247019352314c6318bf30076323c64f8585020a0ad4380844297a7126c24f8f5f1e1a2f4c61c824b19353d6e06690169e83127c2174b1180762fca520cf6b022d26a684e89a921420bbc24e849f168e2d3c64d80f904ee09d45e98b111482092c3248f41019a156c7ad50a1a142320c64d83ff01f22f4a850d09f18c526a64d4849f08ce10ba84fc49b093e3d7c5e98401193542764d4849f08ce10b284dc6451f8a26c67e5857a9353127c24e89a9093626c44ce909b07b22f4c64d8c8304963c3461c509b893e12744d4849b13623d7c4ce83d9190542660828bcca12f17ec0bd8342a12b3e442544fe780c23f9a798c64d1e61424e08185870552046c7b1cf6305154226197823ca10f176c29050858486340283ec4c3047941be11d904d89763d527cec53707ed05660ac815303693de627283c100960e9a792c2bb172e06043a1867f1e41325e16a820c98eb17c430247018e023186340811a988f10041cb4c358b7e4132619c01707e93066145871b06aa168a60bc0f901711abe14586af0d1d303e321837a9817004400f8f34980f05fc05d4c018cb219ea5ffc14307863e125ddc011003e02da5d3c017016d2e7601f9084972f1614792409197763de4048466b8cd60e6230fc5c30b4102465dd861f01212e4e36e868c971f1b241cc4b818cc61b6a30fc37506ee081c006837506ee3e741044539801a07ca270c37306ea0ddc142c239210e08da048c091050a13442678c06850b318426d8c14812302445dd420f8c3e18b42ee409181223184603906f04422e3a048c28521122e9c2c38b9d0122302c110908918ea13841078b930a56424c61a4091973a024460b8221172d02465ce83bd09ca161c0ef838706e60dd41bb8c0120de2e040258031040e082400b84bb047e2ffc29580910d1a303c36e853907e930062c3837306ea0ddc1108207041241bc1078017097614ac11f8b8a8a7714ec3484ba7974e2f3e1b9837506ee3004103428586e60dd41bb8285174e2f3c600c019053a12f41044bcf86ea0ddc1034ba786ea0ddc6008c47040e2e9c25d837306ee005c11f824518652e9e1ba837704110a161428b9d982a325c83e8251179d14e620583a6850b0a1460c853920de2e3a29cc539172f41bc5d3453989c22e4c84985390a56425229cc20f0b1a14e25c9d06f172d14e68378b9c841f13841c3820f03be1c7c32f908906ea0ddc103820920de011c00b84bb17262e5c1fa83bd08161b5a270c3d70a71083e844837506ee1384272820f00aa2e4a29cc62706e6))) (q (q (ReplayFast.packedGroup 6 0x45a28abc24b04a233528a2d1451cd638e41098d36a28b4514670821519e14516110917e9dc7455c8a24d89995e0f0c6c44cb399660ef465b4e1187860efc7714d599c22091c6ac518f849a09046b1518d848232aa8c5cd5f042635aa8c4c1d51ef5461e6548215196d46166af821b1aa5460e082918189b23e1271ace350436381a8bfce0b043638e28bec2c905aa0b1a8bcce0922f2337c669821919ad45e68bc821f042233ba8bcd1791a2d38268be8223042e0874704517da2fa380410d8e22a2fb08841098e4e89af13542678e3889a3134426b84db1dad45ee27a8f54a2f30854674517780623c2a683c5850b0e341a71fce51048a38fa701ce2d1c06086c66c517599fe085467251738b0a168a8b8c30b160145be7118e4f0426345a827c1fb209d45b6288850f16b53906720821b044237fa720ce15042639028b5ccab048a329a8b4c2451ac5459e1218e8ca10b32e48428ce0a2cb00ec785514989aa3e128a2d14513ed27964f289f106a22b4a89ed149227926c632289b0a28b0d4456b49e586ba0d1c4f24fd98c8a3f6289ed1452279458e1a88ad4a2c30d741a389eaa2bf08ac7ad515d894e142c4d846478c8e0dea167c5af059d43be877915b9f9615da6cdc3bf1b35096e16986a304b545663229006a2af0d741a389e89e673e5c7998f7ca29345140e081bb1279450e37687128c63190484a8bd28c5f18c43178531047e450c04d81b48d6b190c8a446a38d461ad28aac36515f1454e0e081b711bd45460e484a8a1c319042d683ea809f013c870514f807e01fa8a6c1c7081d42c632190b0a2970d3c4f241078b0e041a8a4c6371649451e75e8d8d08023ac28a1c09f22851b8637083c4859b049416640cf87fa379a031c0cf00c545160e481bd038624d28a1c531047d450627983b08adf12c42b74e9585463a5289fc62908ad44f64c481b713ed15be259856ea27714bc1fa5139812a024c0da5137801a003c06f51358a6208ea899c09f036944c6094912c91230034448512f802e0ed279fc4931e7e3f1a896c1630ec144ae2988238a253150c2a28a92a24f010c04351258f060bec3bc46878d0e416a891c1fb20b51a1e343904aa2430e7c25486f71ff5434e25e84c30add04de17482e7026e3d5280dc33f20360d02799c17704750e861d08f328cf3434c33c511f82e20a341a0511d8c46186c302429385260d0205dc015004602ea857c129215d38c617a90a68ba338c41df8e2c8b9b174430385cca23716b42e751198c76128288bc0df036944560de88de9e83026c11d46f39e821bcc7a64c8b824a322a20bc0cd02520e7c2d88416a22730d4236511198b23962887c125221b18ec7df510b8c8212a2884c28d1e51441e09d82eca20b04a422551038c3618a4880c31f0bb91bd618c85dc882f1bd420b4f17824a0bec78b90a6a14718fc85150ff824a3efa87ec28d1ef943ee1468f7d21f3069417650f7824a323a87ac6411e8543ce1cf90f18b5a11327a1c1c31e8543be32284a0a1db1acc1694f439e864152875c36113f138a61e183c11c5143a62d782fb0b9d40ae8158146a1cf19247df4f179e2e052a872c6451f7d362e01a8d8f1b120fec6c550e39a6e34b41ff8cb6a1c313a41d550df87f60e6a86ec13b05d53b8669b8ed7077e3b8286dc1c70952039633980e49e273c4c82d50d98d620b4a86bcee91b4e0ff476b50d58bb6137a0a6c5db0a4505260a6818b0291434e3598c8ea1a3115c23650cf861e262a866c05d0419432e75e8d1907863aca864c3230109431e7178d6107fa38da862c5431635430e2a18545166d42e60308f549a73017485c4d2b9a5634e41de8d24a183017c22983b6a17f070c2d781250c8212a438a86850d661d2c64781470552172a85ec641038612a2841c00d210542ee2f08720a1730b6c10650b78d7e42d6359905a8dc31b8425450b3a13a1cfa858c1c907d542be1cf844ca15b36a46a682a91b0542ae24680b8a1530f041e18ec69e7f17a479f50a78b5e173a80bc5af202d428e2b985cf1c571d2c399426b84d615ba6aecd5d1c560ffc6ac4d5d88020fec6ae50a1812e02da600cc0102393bb676d8eed07fa36aa84fc343207605dc05d508b839a06227a9c41b1ea54226354828aa093161c081828a8513040c1445039802e08ea80dc09f0475325e25a84b105aa325c00c829c8ec70e1c3b14f1d83863c725cbc2bb172d3c962698f249ffb06fc81c475f85521d7a629c10d18a53f1e0de84a89857071c6154fb5806e428a5c4c4cf17113cc61b98f309f630dbc8454f4d819a406a7a0c16b1ff907d60f081f49e330dbc7a642358bf208d23a6c3870e991d1e1c38746993f010477f4c9b8c9e3f1a647c5af05a1322e03b82f72095320e02f83b298e7016c0da4c63839a033c0da4c5987860efc72f4c51812208541088c5098a706ac0d48c438b220a6a3dac49f01a606d23d9c7b30f6a1322620c1bb038a070445d4349868a0d244e94c2b818a40d47e24c298a8618e42bc4c27814211fc1fb4c21812e08f25ffc1cf07052ff62a9909a97a719048244bc38d8a3f0a5cac3890cb61a441ed8f7887f3322c1fc8c3c8513161c14449d58c82070c4ea905897130ef47de44918df6110a21ac49f01f210d2224c1050206310a1dcc24d178505060a084cd0891050624e81410922308c5c483c309fe) (ReplayFast.packedGroup 6 0x10463278c74874336e41518e1c872f00ec1cb40cb8b0e0a2a064c3d902c61cdc05784770c1e17942f384050306101c21d84150822135401d80c901960e82385c1630e15341617c8a588dff143c322902c8dbb071c88546db825e433208ccfb9023119962df91068a57074c8db44459d8239ec6c844318862100468284011d3610042228ea0887b012c1c6865b0cb210f483b4445880210c470d85850802391474e8445009613941c6802b09960ffc2008e9908de3e7473881dd011614ac38f868d0cbe199421d9076888b10047228e9d09ca0ffc74c92130b0a0e3426586db0dba1bfc22280090a7a1a32722c3cf086134161e88d049c370f2474b4c3f8832320a218c40107fe3a6421892111c8a386c5df8c3f0a6e3c34613841d0436341407d808502ae3f4a909d2131ef148461ff84011d32484412580a31ce1484e2058f0d1c35484620082611c37092c738443188023a742188e4509e2160428f84dd04a2386a8f4c53308fa0fda749c41900c110c620083ff1d323a4c20e921301e610c2749c4011d3a0ffc74c921108363a4c7388f9d08fa16045df8c3f1e1e148a051c0a30a6e08ea749c4011d3a16042008e9d24220ffc74c841b03f208a413791e91a0a053410b8e92a42710042c08e9ca42310046168e9ca41f11f48d8520d8b02148a29dc4d30b0a14ec8b9520b8b0210da6ebc2b70542375a18dc5b706353c063298f008e1706f4253870b08f1301e603871aa0f7164414e504d8b0a041483d470d84ce3d52076c261209a1c32073c0e7031a03b2345c36d024a1a2a29fc5990a7e180a904c1a50681481e1ec847b89521c2c23d51318c8244c2902c2170436173a149c5f5052540e61048207097640e2901c0cd204948068ad8fc49cf7092c73d51dd8ca64772899c237013644ca42ec303061e18223d7c85f10ba009a3d6c7af0f5a009a8cdc62923360baa6b0cd61048235ea8ffc2531aad47f61af834715e147ee26a84cf09b23bc2867c30b219d47e64e08309164d47de2a2854916e947d625d84b30a3947ce25f84b70a3947c626084b90a3940460f2901085d316dc17451ef851e0b92632d02103112efe1bb837104f203e45df825318c947b60e081c511a1436609783750c6643647f851eb825e0dd42df90dd0c6643661768313214f0ce462944178ab6105a1f5c6410a220be40fd90a707d61d240c590d8811f0eec04751e981f609f28f3cfb51f5a45ca8f2c58508893d267e28f490c8d478e18f8382a3c30ddc2b58632a3bf13bc1d851dd86322ffa8edc17b0bf60d02780c3231e0140367ac900c9ff306b422b45f782f63fe22f9c5f30bee1322220c4d90881476613090b89edb010c05947638746196c3b143e9893212541f4444187323db42c28495092e11028ebc495092e16141cd8f6d08810f9e24c84950a520f9a1d1c499092e0e8a1f4c08d07d119e67a38bd6823f033408f40ff820203fc0818678a3a7010402a80808d2f07ec85382270d2e1d428e8c3750b6e18ca003c1bf00e2001a7cec0a31f39018603091d29cfb16d42ee4e299cfa39fc1e08cf88ba3474471485d0a3ab256c03888f6a3a713ec1da51d199be33641de8cdaa39f01dc03a88bea39b12ec2598520a397164414b51c980e224da7a5c1b70372232248dc99100e2246a2fccf4b0bf214dc1a14f77819a3dda8e3c37b032a1afc342851aa38b194c18f8bfe9fcb07147f251c38a863af28e0c3210a450c6e18d8ff0a20307140388fe59fca03aa878c12721e140b67e68f4e8a3706fc81645178a2e146a872c07721c93ec632791008a37146c05e46bd861a3f0a239c55b06de125435f86c30d7a1c147d8872108e6112a8dfc4d90e36161c61c51bd876245048ddc4f70c65097e066825ea023078c137469f9ee609ba2bcd01105d9016e02d83b284bf15542bc869f04bd46be11591ae823f156c80c811f04bd46e67f280e8a36f04bc0ae51b5a36a29bc1af8a86a36b0d5c1b18b0ca367015c04051b18a660fc28aec31d17fd2dde31f915c8a33190c0e48b768a2b146428a80bca35f3d6c80c811f8df21a9208cc11f000604622b9c3d90aa618e42a085e10ae61ce435d86f908f646b60c88414a35704140818e9aa353191431d8b289e4b143c2bb4b9789a62e5a298c0331e4909ae298826a89af136c26b46b58c821ad28a9c1bf22a543de17d90f69ff7156c7fd50dd8b7e437285cc4fb21713d4e2978f52887f0e3421f4b9589ca2e52357c1df0d5d18561b78614a04b0dbc8124fe386ee3f8a8d3c56d0ac209ea55ad1a7156a2c628d3c2f306162af255ac2f9155926c64d884a695572ad417c830b15552ad655a82f31615468e8d391a31631469e185830f130546961288e0ea3470c244d251679c72459c6d34d5584a609241278d54a3430cc4849519f813e0cd4086817ca33b053c0da4aef95de0d44507519b80aa45ea8cccd53048e37fa6accd59048209346ba4faf89b200ec7d785a4a32f0c2c4de516ba2d24512814c645205113d627a820884d713d413544eb89d6137428f5169a2ae45a48b58e40995332dc10c8ca899e339ac69b821919e139ae11182171cd5465668c91939ca2086c75e5191a32638948c88ce0a327464c8c8821119e1464e68c82131ca1464610e82171c1545fe7128d8f048639e28b4c25122d145ae1259184a2af455c8b551698426)) (q (ReplayFast.packedGroup 6 0x412c0a3802d08da0eec25487150e221c143a586f121e241642c485cb0b9e139402581050b323c8433d865b0df61a4432c86d723ca0f9484e8557082905a618781c30c76124c1c2838f09521c54388874b02d21c2426b814b0f9a1db4090818f032e049c0918489107220d441d84570bc215f47b285a70e420f7c2c485cb0b9e138c221859920cd05a631d86b302d2140c87441698c7605a42c4870503860a7c1c287cd0eda1224254883510761c4c3768491020a00b408e867b0cfa19fc37d86cf0e86110c8788bd3223613945c485990a762e5420145898b1216542e54491838618ec25487110e120e3c1c88147022e04840c788390afa116422b83d9106618a441b80730846034c3c141698d661c140e1829f071e41640b48147024a20e422c8de31bda0efc4194169838618ec1c2802d09521c4435e8101023a19ec35490a5092205ac0b480cb0eda20e432c845900d620ca065c5af21ee032c2e550a5870a0e442fb84890fa21da43e68167214a415235ec7091eca12442448e970f9a173c281c21b20a912461c7889f10761164874887907820f0c7624161853e0e3c3e088b9038619043ff84a90e2a1c4438e86850e0a1acc3a586c502c21fcc4498489115a124435e8c3508b2211444382fb21ee135c87485032456051c8df83c11d89124614f816b10b6124445390590a06211414682c506224892281c7ff0c82070c17d84d721d248ac0a3802d099a0662248c16b02ca19041c2838f072230d422c8845110e0bec87b84d721d2141c281922b0b0e1abc1e083c307be3b0a0b0c3910922058c0b088ad0bee216a248c7c1038622e432084a90e3a1b1438a874b0d661a14388829f071e48b408786bd088e30d422c8845110e0bec87b84d721d2141c915858707820f0c2d18ec509221cfa35ec7c10ffe22e40e1849308da487c40786bd09fd487e1b78669018a033490f522d8386190425487150d0a1ffc0a382ef05f62114162828d06a2216a3ffc38f024e04943ff522b8c820e3c2e58bd30b5e1ffa914c38f0ff230d44024e97871e16b42d78e96a44f0d7c27f52258d7a1e2a911c4ff0f41488613b8790a43f1e64213889ca43b0e3c1c8921b885a10dc90cc0d30845485e1b4836f09fe201a90ac5530aaa484e44c8dd7100d200e06380c51005484618e82c091271f742468892a41310c46c051e788521e44054888c985702a4615518d862e0de427f8f9f1f253fe61b4836f1fb713fc3fb4fb5835618ca173c5b705cd3d5e36a86c91f69386e0b8833c90e313fc404486b80161bac1f740e5838e03942514869818e21a44108dd70fed21a606280cd0f02109c41042e5851a0b9c1728621241121960e086431ead200e4018dd71111218e2aa85531136375c405485f8c421812424cc3511491ffe4228c35114d1f5605390128f5f0db41b787f88f17386c4388fdb09fe1ffc3c5886310d221243ea81bd004a0074011801509461c443788f4d0f5d1e2e43488490faa06f43c584ff0ffe10a4435885f0aaa3f62424c8690f1613fc3ff884910c610a4435885f0aaa151481448499c3621c427f88651ff22122432c4ff0ffe386c438848b10ca009400e8023002a1bcc3d74ff98046131411d90229fb7121c4324e639ff2108a3c5c01d002a009401187af1c3621c427f87ff0f16031443481c709461c5c09c848d0faa02a40744e1d838e03a270dce1b0a92217a70dce1b10be3f6c70e911910d13876731886b1c3a1f5427f87ff0e221bc47a688631b7240d60d3819f03113f6e0528fdb01f21e2a7edc8690c7613fc3ff8ea1818a3a260e390350951386e70e8e1b0fa9398e43484ff0ffe38de2aa90289c3b05fc2ff839106aa2124643c5f7091d13fe70e827109fe1f546eb88631c3a21a40de885f190e10ac7ed886a990f375c70e8275085913fe70e82751c3a09c4731887110d6375c43181cd07223e8474485f702e2219442f84ff0a8612fc1c883d90ae6321c71b821f04c23a8407c917e9d1321c41a988489cc738741388391091621946eb886304ea21ac7d08e6310be09842a283d91c6e3a2407c82431b41398e1c8848b10ca03ec42f854507b2398c71b82131a5d13fe7d0886b10e2150c07d84ff1c37122443244ff90d6009400e8023002a451427f8e1a8cef18fc06385530a1a19da8c5c2dd041946160e39158a22f445c780879ea22f477478087a490970e4442585f710f1441e8c28221231543361c78125024e431e41e8c35114140b6445868b186a20d27e9c64109413ee67d0838f10523c1c4404fa39f4622c432288b49f4718fc32088ae9e0f07ac2e84ea186ee099c69c81b49c8b073c7bd4e1d9c8a387274bc7cd186a1f8273dd18d194d001e31f850d000d39c62a991589c8b375c717c273086538764348e2f10ca387431d848710e138763c58dd710c6071c7228e1d095139163c580ab10bd38be6eb886310be0f643c58023002a0e4405b8fa101561a9c1278da09c3b1c5c09c8a6c9c3715cc3d74dd78ada0e3c1c880dd084536e61c783910ac2108a6d8c0dd1e0d357614682e898eb13648f341378b6e0b9c7d181368e6f15048ac46e1839640f2353cd5d218d179e2f382b91bad179e2f38dbb054a36c22f3c2a30576387a27bc4f70b7e1a9a1f5c5af07d5179628886e089af049417d904a89a344e488b447789a2135c71784cb1c59) (ReplayFast.packedGroup 6 0x4e432085ff1006031c054875d07ca18c41ef90e087cb050c07343df899a2e0436b40ef824e09640a38447000a121c7fc87c901de20943c0882708da1904434912c81df051c12c87c9024e06dc223846d104e2754320876b1ff200142ff8385084e208407790630c624384088810f090e161426688250b4642cc8964259891a00120ffc5550aa61e846eb87b0828f051c002848d06c21e7a0a3c127060e16b40ff878b0c86070478f83070d0a1d2c0a382bb0b9507fe002848d03fe0c1c0939063045f0d843f341ff888e044c23687e70386044c11781ff0ef908be1bc84ff0f8a08bc13b87ea845f109c3ef855b1fb21f72116d157210907fe3208127060e04560388fbe816b06dc0df877c800b001405a882d022a07f61ab878a822b045401184c506f213fc11d80b5096e005400281f7105a22e41ef87c1060e0ca40f581fd1c320aec6d741fd905a12dc00a81f70f820e441bc84ff101e08ac42d85f7115a0e3c61a88a7092e07ac7cf87ff03fa07fc15d82491c7907fe1b783911b6a36b46db847104b240aa0fec1c31165045601184c506f213fc11d80b5101e12dc00a800503ee20b445c83df0f820c1c3bb8385071e0e447cf81eb1c4e383c7108e010b3a165c115822f045a07f40ff81fb10b61a3c42285f7186a22b4453843b001604546d943df800a02d441688b9060a117445385ad08ce22cc44386410a22173c813874e85ab15542ad8829085220820c9c4c7096e131425f838f0b5a16bc3d98c350f4903be42e87bd060a1e8a05ac005098e009401184c506be13fc3c5823b06c60d4c1b388170f9205c481d81cf067a185c312829917fe0b5c81e81890046005407780b6800b00140c980b508ce221a05ac1931172001422e88a70b5a02d432084b7097e0eec288852105aa1fcc0de841705de0c2c17c84ff0f16211440781d3025e14ac1f283df113a110e2ad9120882f06f487042d58a22117445385ad0c82105c16a85cf0f162f0c3a8441785de0c2c17c84ff0f1621147cf915d0c323fc21f2c5110776007400a87990102453478282f910890f7e6eb84292336487216ac3bb003a00541c7831d1d623ad41df8f271a2d064e0028fa106be0b2418e878a82d33e848bc40b582d2001422e88a11166119c43f87e7116218dc25b84bf0a4202d445781930f2203ec0e892150a220b54782883d05f2428c2a0888c832748540dc816512c502d643f85110fce008c00a838f03260f7c3c880751a4e0e7c44c91e7016a32da1efc1d108523c1444c883d082e09d4403419390fe144400e8015071e056c040842911320e7c75a830b04ee1e2a0b4c8b1000a22cc24488a905aa18dc4468169032622ba0b4c4430f1619548ae4005800a05a43f383df091222a21efc00507be22bc1f2844386be22ca1f2c88d0f72008c262801509fe1e2c13b8fa11f061e4405b823b015601c473d43e18caa2ffa1efc00511620b5445986370326223216ac38f0b5a16bc86341938bc212542a09215242e1c84391872f032622646eb906d100d064e37c86bb07b246b42be4169800a0d9c4594165818e0314909416183f64152002c16106ce0012091c311051a0b1208bc38f106e30d444a4101837a12a438e8493071e1d84345812710922102002c1610c76009400e8023002a00143cf84890f5a1edc2f081010f620f6425087110de21c247a6857d0f4206447f487bb022e09d43bc41178c76128438986ed1d7104063de8493098e12dc26284bf1bae1e841b7810108b2109c3d987790b5a071c25487110e42155421287ba8203375c3d0836f0f7a124c1c7839108da30d425087a50e221c5c2d781390e42153421180bf01a61de40e380ab01d100160b0863b071e070c00287ef091212a444788ab0e2a1a1408088a5186a11644208c8b110904060e1863b09521c4437887150d0a1784223812708da040430886130b62210408b889b240e0f648d641178386124c6eb842710161e54062866902d6215c14682c505de3e2c8254101888e11b431d84a90bc21c4424981011136375c405836f0e42218c21288b4820318ec25487110de23d34913880a800b0014004c6850e2a42f2002c1c302c218ec14f8385071e0e440b48c35061e0f942368489077612a438a87110e961c2400285a90b5616b43b9888b113e00242e685990246412c0a3802d020219ec33e865b0d221b3c1ef839920ea3b0a080c11d1e4205947b24009871e30d42d6888b0c1a070c31d84a90e261c9c2e285490c0500160e1863b09521c543a58705071e30d41c885cf0202001400481db03be1dd43b98771024e045c878904b023a19ec33e865b0d9e3de43a383d91d32395c16a8eae820318ec0e184a90e2a1d2c2e585990b2a173c38887090e0a0e140c9860f09c6048c8258147005a0f8482c888b113e3d9423a810107be3dbc08e43e1805a138c0828f210cf6196c37d86910886155c7bc90f082470e140c781270246222c44f8f650afa110c1ef9066832718ec0e184a90e2a1d2c2e785cb0e221c2438287190926064c26b83e10296065c093849089af070c31d84a90e22124c0a38117032e124685d889e8327416444f85e11eca064c39143e1805a165438a87050e320e141c881051e4219ec33e865b0df61b3c8f284430e8e1784878872300963de462d83e10cb10f960e1863b070a1da474b87e1024e)))) (q (q (ReplayFast.packedGroup 6 0xdbc00284871156032444284271136033424687ef02c6040413b8fa28193002405a87bd038609dc37f88b4816b0024002804d0f16326c304848d06c21fba026c009000a0d7424687ee801302d423380b508ba013400480050192032c3c781c70dba1c5c09c80e30a320c04411848d021d038e27f878b100a0c5c72287d50fc1032e064804d016a0014065830b0a31032e0e884c7004a13fc3c58c9b231a038c14d40c98012013405a845d10ee20e42d7851107d60be440290b109fd02ee0e38f510db902d60268009000a121c2ff838f016a30d405d8147217a1c44378845903260324214811104b242f438a874b0d6619041c782fb0b5e42fc87490f70b96141c1e083c30b0e168c762873f0df641ca064d0bd0e2a1d2c359871d038619341c78c350c82124c2ff82d5024a0bec7a190bf20c2076c024802d085e43dc87482fb071e30d424e83851bae36e42b080c90f5e02fc0d986330b4e1a2c2e580ff0b0e13342d1873f0d5219640b380ca85ab20cc039878283270014004804d071e02d461a80bb028e1164320904703261e0c2178db9106a02fc05590da8327121c823883b217a1c4437884290325096641d8193906e20d47a6922909fe12341ae87cc828f02d422c8005090e01341c780b5186a02ec0a3877903261e943d5822f8a220be48a64147885210ac0a385110221051e3208025003a008c00a87b70f4a1ec43d684a10e2a1c443a586f11c623d3491141118f5642f438a874b0c821eac41980ef8b5e3d0c902904681930e3c1c886210c46398a05dc0bb000a447490e40bb88b202d60268009000a131c25b84c5097e1ecc05a846d1146121c44f90bd0e221bc4445848d0fc202ec6eb8427100a30ac3c740bb911622547a68111100902d602684c5097e002425b84c70f66070c0028487113e1904236848d09521f84445871102c61bc421584250f1e225406383d9240e183c20a404d8012001445080b50176001422c911d009a10b205dc48d0fce09dc1ae878a816b11743dc838f186a20f417d8125090e22a43c881bf016a1a0c7fe845910fd02d63c88165092a485c358866901de323c0b58281150a2142004c005001202d406480bb08ce008c262848d0fce10bc6eb8db90476069c1a88f7510a102ee00480c90176119c43f40bb816a02ea088c35d09fd032632080c920ba1c5c09c81c7001200142ff848d021e051c1b08893022202ac27f90130f89051e0e3881f0f9202ac1ae90131fb5043e320905d0e3a1b1464d878b068e3f0c17a82ef06ba0b143e8828d0f99032605a8009000a12343be835d06c21e2c64d878081770eec21b40b58012119c05a887f016a001424380091152096409f85ff071e0e4405d80c9223a013444c888d073e0f6476e8edf1bd63b0c21c843b00760e4c7d240c986b21f9a05dc259016a0024002878b193608bc41340b58012001405a80c9021e02ec088848d0f91044632091510e3a1b140e4830106f502ee24380bb06b2209205dc64122a20d6408887f71bae208405d83d9103d04460e4864105aa110c410842916ee20a2087c641001207442d68005090e13fc3c580e30222123408788250f92205c3fb82d51e7d043e1b0834b0fa1038e2638025098a3ccc7bd83170531032605a8467103612341b087d681771c4437887150e0a032205ac641090e123464d911d0f1607248a884670e2a1c4438286f1009a02ec05a835d0fbe1f5c1ec80c9a1e60e7c0ca8412816b013432081d10b5a21e444b839f215e02d441d40bb809a19040e885ad111221cc1cf90af106a02d678280650bc901361c78391243100260028487004a00740118015071e0e4412c80090f6e1e7c05a86f10e121ee40de804d0e261a2437680bb223a1eb406492190f6103263b38385019102ee3cf8779014e1de43cf804d0e2e04e40de901306ba488a05ac7110f7201363208fc680130964002848700121f8c0db804d0e22121c88588a8809b0014243825900121f8c0a3870320b2121c45485ff061e19040db812720be18c4870810f23ca133437d873f22e5002612c80090176013405a83690cde1f9c3c8888d02ca02a40714369816a049c24b80ef8fce485c3c8816302ca19a2026c0bb001203bc223800506d20dac07d804c86d7049c43240bb80ca002405d80710f2102ee004800501de049c12c85ad088e0e441b4804d0c8607043f3846d111a109c44c83d906d609d445780bb015e15146d0436b900e11cc1bd404d800a13fc3c5827723120c442368f9f23e6008c262823b1f42109c4038fa3115e20f444c80f922d2480a004c005024e051c2d684470bfe19040e1804d08da0eec00483690296442c38a87110e3a1c143a58f590d8a416487885cb0b9e10e402583df085614349028fc31eee21c21b4c2ef061a46243c5404d81de09640a38447000a01341dd846c82230dac1b787fc809b070c09384972216013438a86b30e221df408883690cd2031c06287df1bae1f121b4c15f02d61f447be90fd050243dc3e6411186d20dbc27f87c4809b070c88587150e0a416421d84390e3a1904093849702c60134896868b06d20dac1b784ff0f161ff409187f8809b070c88587150e0a43c42ff83e50eca0134892830d0f16048c1a88786809b01340e18127070a418c31890e1022213341ef90b30b450f960e1910b0e2a1c14878804d0e2e) (q (ReplayFast.packedGroup 6 0xc7c18c90ff1025059603780cb800a119443f8025027e005400e8083096e12fc03485710a3e3e841c785d102ca01dc28780f9049a32da012c02505f61ee2012c02500de1e2c7808004804b3e8400480690ae201fc002801d096e12fc00a87a30202147c041806f0f5613fc3c5850f1f3e0c7c8b7402389b20e62004c2fb00d200243dc8645094200243dc8023037a06341ab878b000a01a427f87a10e223d6478c91168047002403487b903fe009400e8023002a3f643d6400980d20d5c27f82010386129c38e8645042a06540c78197024a049c0048fd90195085603f8fbf000a085423283de842b3e7c03281c30046131411d80690ae2001425b84bf01f2119428f821500ee200210ac069096e005414f81f70aaa45a48034201896e005414f81f700d215c4002801d097e0e3c232887f0106147c78341fd838e298a0b2d0cd10fe01fc3c8816500e606fc480851a82cf0f047564069840201a40fe807f04b20a0c0b382a709fe1e2c91082770f0608543c7877f0ef204a40fd8686854f059c1c2842904ea119c1b4883d100e07ec153436980fe07247e186bf0d0a1acc1b488391fd61e921b4c07f098e12dc26284bf06d21ecc89187a086d301fc801428384b2080403481fd05060da41c2c06f0f210da6214827506d201bc41e4369870a07ec1b4438580de201a1b4c06f100e0a9e03f8005071e22647bb86a10d0a1acc82d88a108c616d422b87b9024207040a542838f160a0c13b878c85071e2c27f801d097e08340028015071e09dc3c180810efe0e7c0fd85db19da33bc1de8cea84b3080400e81fd097e083400284b70f26096428f8283054e1e2c1918fa101f645e2153c06f115d0a0e12c81fd107e01a400e801501061eec1f5812505061e2c1b488ae850712dc25f851f000a0c7c7dc425983fa20fc034807f02ce119c45187bb115e16c4094904b0d061a1435886bf05a607ec404873509fd08562358004840304040708069003a07f400a8081040220cc41f838f000a0e7c2ed801d097e08347d085d1049e4512100c015003a0384040806903fa12fc106807f0402096467481fb1002085427f4259802a00740708081097e083400284c7004a12dc10a84ff0f16200418f81fb053207dc40d8cf319a60a9c673421581c2096443f4201802a0074070808100d207f425f820d000a0e3c14185db1a560e141008d2719da08547d08cda870b00142ed8d2119d608547d08cd8840301a400e81fd097e08341de8cef03b6080469b8d310b0a0e4469684d9070a0fec29486910d923c8c666428380d2005400e80e1010212fc03f84b7071e343c68883bd1df6345a034c00508d201a2037c07f174901a60028465003a07f425f820d072601a41f5827500de105403f838f1c9a0efc725406f803a12fc106827500fe008c2628833100207ec7d0823b1c7e3802034c393003a07f425f820d000a0e3c2ed83e511021eac419827500de01a440081fb0506397c1108fa11c090a0e4408275100210a443a887303fa20cc0fd876f07b60a0c72c84cd07510a0e0fe883303f600142e184c7004a0e4426c83a91cce39842c283d91e16212c14f82830532391a1d4c1fb00fe00142e184e50a261ca47bb865b0d4242d41d443db800a170c1c283911cca39a47368e5d07b60f7427284cf0a261ca421e869087cb00142ed801d03fa12fc106838f07ca09d4209841580ee1e840fd87a48827444462c83c11ca90f9603b87ba87270f7c1f287aa83fb00141c9831506320e3c61a810108261e2c03f81fd1046206c093807721ce209a209c393000a005417d801d0202020c2ed84b7062a07dc1c787ab1e0e1e8a1c9c2fb000a0e4c23283eb8f7601fc00e84b7097e00541c788810106147c03b831b1a1d0f9603a8778873f01fc1c78d0f073e34421efc07700e21e321cfc3bd0b02345a1c9c00506df16dc1b5c65101c90da603f90e6863734441de8d1685ab0efc1e18eb4836703fc0b4c19d070503962c085dc80ff05a41ae8357068e0bcc0d98fa100fe0b542f880e50f3e1e8c88f87a481cb06cc7d082ef000a0b2440987c90636039481142d5800a1ea440b883122fa0c6a0d9c16900fe0bbc00281b30f820bf4179882d108a0d1c0978d5d10b506ce1af816985aa13fc0d983bb05de007425b84bf002a3e7c28f82fb010605a217dc46900090b5627f878b1f3e00541778277003a06cc1dd80811f42045a12cc78d038a192425481110e2e21d409c8dd70d8e20020d9c07f000a040423487aa80ff01fc177825906f206ca12cc3090f1506ce002878b0327194c0ea838282cf117c002407f820201fa0a3c64b0bb90446063903080ff044413e8fa11f3e007400a813f00fe0bbc08bc58122f1044618484fe821f0f0c741410188ca001207fc5b705d503961308f9e81c73bb46d18ed107fe3662065c493071e3c7481640c98382191a05ad18f233101360e386dd01562a42004c5530aaa045c6eb9228800b00244588009111e002406487950196226c02684ff101602d43de81bf000a121c4558f4d0dee128a065c0cb1f4600240648795009a13fc40580c5016a1ef44478425110a01cc05580e48197002405a87bd01921e540df84a90e2e04e4004804d09fe202c05a87bd01921e540df888f0156404a064c00911620324405804d09fd0326064804d0f15032600480b50f7a) (ReplayFast.packedGroup 6 0xac414f8001072a0ad4779822317610ac61588c1d056a2f6a158c2b105662fea2e6c2a91f5516ce62b85b317f5172e2e185568b8b04fc2ab45b59762328c1df8143229116ce0a18bb08b6316c401d803116fd16c65f2802d172116ae1e785228b5303ec1ea459d86060bf44c0459989e2147a2cbc03b0231165624e849f079a477a2c6c5851825162615491be8afb1194233832a8acf41c4193455d9e4600ec6304557879e11b22a6c0f50a7700fc5d380808a57005c040452188d2119c291451d86c60d5c58d451b86c62a3228bc469141d0506024804b028114560068ba68a270bac17683130535141e10f821d21c50ea662883a88a0718ec80242e98b6244120b4c65302d20ba227fc31f231101f60078017013e01f40aa919c89ef00fc79b44f3856a050c826403d89b600f2271d097014617da26bc05f18e5013688f828d08260132264c1cb1f120622263c43f171d131606d80268983058c0de847a874f2e4c1d344bf835647aa25cc1bd1fb112de314861b0bb907de15f8c9703ed124629a83ea88eb13cc8dd4005800a17ca239c00518c911c6002902088af001428b4443800a145221ec0050acd10ee002855c887300147b040bd800a02f2209c0051de904b6002812c826b001409a4027800a009a1f5c00509910f961ff84011cad0f7e6a9824b1bfd0f7608185870d5d0f6e720917519a90ea60488c150432300a1cfc1a91f6908be2d7822e8723070c37f438583923d221b4c3170a550b9e32991e283fb07248f64133826647ba0f3c6492351035600282570222035205ac307217d013631082ec803700b484940138026123400d40218c8a07f2009c01303ce079400d8f97022208ac42781e703ca006c7cb811104561f3c1ae83df0482211c1f588550c8200843c2804d109900860f381e500363e5c1f588550222462413b82ef0622214c2868697105d004e0f381e500363e5c05a884f00260e44423401383ce079400d8f9703c2008400982e701660e7c6aa8d7a85cf079c0f2801b1f2e044413b81d510a63dec32283df19360fac18887a710aa413c41740b586a202d40f381e500363e5c08882e70fd215541a383df0fa6326c1f5918906221e743f682ef0f9607ec09285af04b50b9e0f381e500363e5c13b83910fa502d60f381e500363e5c08880b506a21f4c3f2877b07be0fac3f6804d0fb502d60f381e500363e5c1c8401b816a006c0f381e506be0d9c1c28e1b0fa502d600d81e703ca21bc1a3835d07b6216200dc36905ce04440f081e303ca006c2a181fb07b9006e00d8369022207840f181e510b207ec1158e43049e37fa00dc11106d2006c13b82e7075207ec0f381e51c361fc40f081e306c202d441580f507d610e48f89145049239021d4c1e703ca386c16581e103c6150c1d483dd9c160904721436983ce07941ee8e1b06d21f2c1b3884287bb0f7421d42a783ce078c15343dd83ce07841ee831105810b9e00d827705ce22da1b4c1e703c6079419f833d0c4243e2173c1e703ca0d4c4298e1b06ce1fa200dc11104ae006c13e42a786320b9a00dc2a70caa044400d801307ca0f74209807d06d207fc21c81fb0877210c1a9882e887307840f181e519a60904672436983c200840f2801301660da473d8353073d0f9608881e703c200840f181e50026386c19f833d016618840d280b505da0ea40fd8842875304441b381fb0f950a9e0f381e507521e5c1b38353054d0ea632a81e703ca01c41d487bf082620ac1ee836107b7386c3f843a986ce0d8c1a983a90f8e104c3ce43a983ce079470d83dd22ba1e9a1cfc7cf014e1e121b4c79703c200840f2801301661fc40538e7a854f1e1470d877a842b074c7bd4111822208541b4884f054e0d1c43342a7842a09c41cf4111842a0444068901104e20da4153911d07090a9e1a3835f223a2162088c215054e38bc08881e703c60f9432491510e3a1b147e182ef05fa0f6c17383a887cb08541b4884703ce07841a582c71031044610a82a703c2078c0f2839f087210ec3c4886110da071c32086dd0e2e04e408883e514d910ee0e4864909521c743628fc306160bf41ed8608887312e426085810a39105e286857a882b071c03881108827079c0f0921087d7079c0f0831f05850f961238e4087bf0f7c1a583610f9d0f7e40a83510f8d0f761ee881506a620aa1eec363069621621edc1e703c20bbc16043a985e620421cfc215054e38ba1c9cd79048a357a1c8c34706ba1f3a1c7c1c50c8d0e164378353108d0da60f381e5067a0cfc0d3862320210d068839187194d0bee1849100854f03742b690108507044c038814884b319541c1421583ce078410a82c70fe905160df80710289085610a834b0ff508560f381e51c361f0c10a8367101908560f381e51f2d08063218fe483ff0c445ff419786820cf40c7c53511050596130827a82033f9c065c4f71fe1020e2d984fc80ff00ec0828a41073101be5408ba514dd01a66838d0d0b1a34d2012c1bd037606e448b401d81ba034c13c4015827616fc868400984ee0caa002c00508ca0054065802500120014037878b003a0c7c03b881a803b032c034806f09fe3e7c00a84b7097e15c428f8fa11c110056012813f1f4201a42b8801d096e12fc00a816509fe3e7c03f81010a3e020c8bc407f82ca1e2c01280cb00d21914004807f000a))) (q (q (ReplayFast.packedGroup 6 0x3ada00fc017003d1146228846c8f430b7c047479f961a29bc2cd8b0a8b2b194c2ca479d80020eda3ccc05d040d1e5e18a85dc8f1f1e3c65983c31b35051e2db8315028d1e5632583948dff1ba40f8800d0dfd1e4e1898ff48f2306ac106478f9b2636541e08cb08beb0b7404743eb8bea0faa3c6c04321411e2e0e188c48eff12ec3bf47899bf2379c1e18cce819f033c6fa47879a8e353c1fd8d4a8f0b152482145bd8b7a379466683bf1bdd16f62de83c3077a33222deccc70782377a2dcc5bd0b720faa3c1c23d09860a723c0c0b7027a10d2299c533011d1dfe26185c08efb12cc610477b8c7e190459d401f803e04f23bcc5d50bb2023a3bbc88309663d1222ac05f08a91dd686e846c8ee727e41a88ad88ee3072c0c4476f88323d723b6cc3902391dae087876b177e022a3b5c76d186e022c3b58c828edb0f0c3b6846c8ed730dc3b5476d97161dae229808a8ed33b848548d23077a34a2087ce290ed2043c67d4769877a0efc67f4767815e02ac4704765814e27c23b0cd891b191cd637a8621028d1ca62f886f48e47025c0cb82368167025405946ff8962083237bc4f923151bd632586048dc3116c7f346c78c42185c2ee46bb8d8e1aec4f846c786be0d7450246bd830e061404546bb86ce2c32357c45307651a660aa814f08691a5e0aa814f01151a3e0a8815701151a2e21a80b68d0f02840454683821604f2315c5af0c5519a61368298848719a43418d9d04863a12341c24504a235da337c33b047908fe19d823e8cdb17bc0be417582ea022a334cd5b1c66092c709417582ee05d4013463394de0d1c533445588aa2a8a315c1fb05f23c4a0cfc19f1ffd18961ba812f011518760e880d1011518361898f7e8be7117400a42338466425a2e6c0d504dd172e13080a280bb017402c808a8b8b0cd404545b589b23ef2144c2a9051116ce38d8f6b004516c604f808a8b2b16dc37a4591839e3eca26bd0c3166615245a140018002135a27bc00109ed11d6000847480fb000403e458d8002472a268c00109a1155e00086e089b7000478741598002056224fc00122651276000907a893700048f044498002436221cc001188510d6000913887f300048de43b980023f421cac00123a10e360008c6285670004798426d800216420fbc001207906d60008fe28363000413641ab80023e020d1c001087104660008f3c811f0004319408b800206d203fc1fb023d00066118000807b12f425a851e800300f40478000807b000410e803c8003022c5c2803d0232068c0a185c300fe302415980010b2a303460e83bf0b1a45920d1c08b17b504660458bdb01162e1401e82ef00fe06c424e81a3028605742368c1d077630248c18c12807b022c0d58c09011606ac5c2811900fe00f42e185db000230741e1858d22ed00f604581ab170a00f45dc81f70002165460683bf17b601fc24e8c1d182613642e28fb683ef2f6c015838c835709340fb808f007a06ac1e183bf000216545e341ab807a046404781f7176a42640d584db00fe12747c28221027e155c00041ab8bb606aa0fbc03d0771023e01e824d16f500f60fb8ba1176216145c8808b170a01fc24f8395011e00f21cac601175507de04581f7000216c41ca8221071b01fc24d8c09099e1d1c60e8c130da61b3c2c681050d021c942d18bdd02390ace03f8c09099e0f0c7db8c1283ef0f3c0fb42b186a62bda0fbc581086904660d181b102ba2e3408c8b8d011630141e781ab844200020a0c4d90b99022e0a0808b189e126c03f81410116315c2c28c4b09b206ac5c68119077616c401186cf0e4a168c2ff8be1020a1b4c34081f68233315c03f861d093a18ac2368c4f17c2170c2ee8585189616548b283bf1899022e0a0807f0c3a18ac04585b105620acc2ee8595023231b464a8bfb18f604142da41198b8601fc08c8be517e22fa42c283bf1e150466315861d0bba13742e1807f0232317c82684d318d1046603f84d909e631c47a283bf179a060408c42b381160acc1118000856706ac24e8556856316c404581ab028201fc24e81430b660e545f28bf10b2a16145f483bf0b963c2a045c1410c3a18ac5d882b1000217742e38bb10356127423685b117420eec2c2808a8563127c1e78c2c83573e1c0a0c14103560e5400086250c3a16c4634860518da132c300807f0936123c0bf819918bd05060d58395000201fc312861d0936127c01d81410c0a0ac47af848f02fe0acc08e867d0d9e1d1c5d583fb17350ace0828c7f07f6324a158c1ab072a050415982b108910ace00084cf072a00ec30e86250c0a3cbc369868100fe126c0fb42b1857e07ba0fbc60d023906ae7a381418c4a18740d181ab09360624058c605091d022e03f8b911e162ec203fc08b00fe307415b8bfa811701fc15c82bb17b501fe33782b318920a7c788807f0cde02c41ca803303ee000464a8c3d176231b41c6810503ba022c0a08fd70e8d07de14f8ef281630a7c7798625035601fc1a1866f00020ac45ec8bb1008607dc10d8c3080ff19bc2f98001072a19a4114829f07f22f6403f8ef3176101fe0c08033011a325463684cf07fa1d1c1e186d300fe19b4058466f8be62c42334c29f03dd0ac61588c5705762f82323c6990731184e00f823c8c1b05fc24742b3854a0a8c5fd42b185620acc2f9c29f1e2117960068f548567) (ReplayFast.packedGroup 6 0x3caa29cc2090a72081a1f9c0a107e50fae1f5829c8fd301747aa463d824a18f23f3c2ef17491f9617e830b0c111f8e2f887ba8fc30c245d247df8b6e1772351c1fb20aa1a8c7bb47dd83f208240d5c09103551f5e33290b91869046625d84c30b8204621efc3df13020c2c4cb47d19c96086c68747cd8f6627341af89d68f8f0d444e647c5868e0d744f347c38672043414e47bf868e0d744e547bd858e3ecc14e47a1929e07ec4b7479383f63dda357c28d0f2518ce42e863305fa0c144c646338c6618222ddc5bb09f918ce187830b12b117961b9808a8a8f32f43e2424199c2090468044f38c3213b617582ed057e0cb2270c24f04923352215ce3519b910a66b08247049a385a209c1f10dd212c42f243f9805a13ca09ac135082613b21efc30f06122c2a1dac2411cf10ea629a8238867f1efc3e189e306a627f2142c2491ae909de1d4822d043a085c1ef919084eb45c459a4137951a2e945384131a32e2622030ccaf19ae094468c402f849a363a004c0f9026e160400481310ca210ac21480fb01e609dc2bf80fd072a00bc13a81f10dd212c400683b501620182017c651072a09d40178061a36a17c4319834b06ae2b4a017c651072a09d411685b706ea35548b383c10486018401781a5214e0bb213ac3150d8d04de09b80f9050904de09880090ca209d454f9081051a04da142c4290b02002409885b70ca210ac13b827501f603cc2bf80fd072a14d411c823b05660cdc3d08017076604dc3e391b4826f0c5409b413181f209dc1fc828503e21ba4214842b001e12cc1fa81310012159c19f43f982620a14004842b07f20c7c15f85d509c203f43ee44e18012194413a857f01fa42047d98f3b0566123a1fcc131050a0024215842904ee0fe423489670a8e05dc24390970f710fe6786833f8a8e11a44b341318b020a1407d842908560024328827501e615fc07e81310162116c2e2413182620e4a19dc22d067e0ea2142c42b08520cec142827501f6160413b822d22d6082410384bb002e0cfc1fa87af0d4e08843e7433f844608748b38d5f04963852142c0090ca209d407d85810afe03f414285d5067e1384047433f8a6a1f2411d8017040d0cee2158429067603ec2c087d10f8d0cee0048651085610a413a80fb01e616042bf80fd0f8e04c63de8373005e0cec1fc87791cf900be00086af01150026215842901f209d407d80f30b0209dc2bf858301fa00bc004813103e21ba454f84b1001a0ed47aa80b10f9a18948db84490c420b6419f87d68f9b0cb43ba413181fa03ec782846d015a018461a40ad8b7e04ec17582bf0cc90026214842b01f2160413b80fd005e02b40048131064e0afc3e687dd8fae425c7cb8fb3091d1f5e4f2848d0f711f566d38cb9043635b23e9c25304921f2c655821b1ac51f36214842b01f203ec2c0802f015a0024058845d0b891f2e129876b849235e22e2c3b1076614e625885388a8f362c3d7413181f603e409884bf897e363c1248d72897f094c1238e7882632aac0588f990262320a058c78f021e092c3b44009815a00bc07e82770b0203cc07d80f9085610a400480b088ef003c1fa40b1816205dc84b80b102ee1cf424387b908fe11b423b845301161dac1248c5482ef0fc483f83f281631cf46c587af0f9a1d8467b824b1a3102b601780fd0b0609dc2c080f301f609d407c842b085242041b98177015a3ecc0ac833b02f602c21c9c3930f1d02b654f8f0d053e11747cc8c83097e362c555878f0ed216f407180ad015e0ffc20085470a92066476544bf956a1ebc23bc7610727094c3b4417788523c3413b858101f603e4215873d0012362c3d787cd0ec2094c68c402f81fa160c2bf858101e603ec13a80f9085610a40bb837507261f4c312802f00c212fc2e28448805f03ec07c80e1085210ac13a80f30b0215fc2c180fd02ee0e4c3e9802f027e08b4121804b08ee35643e387ca8fa711b400a87d180c245aa2e2c62107f10e4e1ba83930b8a1e8423686250676023c16e87c88f9b1ebc03b89a5134214644c147a186ea04ec2df808b0676023a2e2c3750472127c29a87a0872746dc1ba839308da04ec2e28f2887270dd424f813b08d905de13b858101f609d407c842b085203840bb87cd07251f3e6aa91668f9b3564116803108ee0cac09f916b00c2081c3e380470f9719ac03c439381f603e41c947c58c120c2c682439387522ad45558d590f8a455c20083c307251f1684283c322cd0ea68bf83a9049646921d4cd57048a35ca0bbc0fd0b0615fc13b858101e603ec13a80f9075205dc270c4e10f9105de19587c50f9612ec11d817702b11f2e10487c9a28a093c1299107194d1f1611c84bb0a6a1f2404743a984ea03ec2c0858301fa0a168bc83a90f8a0a1419d87988f9308e424f84c3026217023e2d17907521f123e3c5d10ed209443c747c583560822276c4ed0b811f0e1a3835f13dd1f068fe8ad506a62c6a3dfc35d06ce0d4456e47bd847208dc25d912e8f731ee4586835315a51eee32686048f730d7c1a38ae68f6f09b416347b386ae0d841b189fc8de72db45b28af70de629423d8c60912ba40fc54647af96022e9459847ad837e23920d7cabf154a0d544ed41a1834206bc0ae47ab813e08f23d4c63f0b9d1e9e320863716e11e9604c842287d70dcc047811907d51e8e7598d19077e)) (q (ReplayFast.packedGroup 6 0x6ac2f8809183f2024410482070f3206ac00b80190cd90f066958e111d920f0476c45b1813e19ba270c535066e184c24e4117838e226a026c117009a13242d84117809a16c47bf812b09c2160400482790afe045a3e2c7c522c627ca2fbd0971e1a17da179c7fd06160bcc4f048899b3e0fec6ca47679242029c50545b18b62021c44c45c98b922c941b389f68b930d7c1ae8a1e8b631604043888689c3096402643f984f215fc13743b38c82425432085c8876315242d140bd817a18121b7c09b0b610c6e3b38f7085ab171c26683f8841f0ec41d984bb1865059e0b382d50635045e4449178821f1da408782450ba10136026836f0b02083c270811705e207bc1398a9f11190ace25b82b28fa3107404544e1822e1384107858103de1f42270c04d0b0213842c08117041e222c447889c911709cc0f78a9f097d138636387ba841f160402686510fbe1604026820f09c11d963b2891289c313842c0804d111622662c087750b3d13862c0804d09c21cd444c888b0fa2227658d8ba516b122662c0888e9117002425b86510d8e222a447c8990c024652445c0b91776222c81d849d0589222e3c682c88bfb0cdc2fe47a5821e09243b44761a196094c3b0477584a633c2270c04d238a13842c08cf1010e094c43744e1809a16048e2829f0b8600248ca886b1132180425587430da21d3405c859e84831384120423981261e92026c04d111e08e43ba873c809b223c139804d0b022234051811704e619545ff888a82cf3ac40b38d0e813b02741fb489b95221b7244ccebf1ca6086c68d489790ba257418289a4912b1eec24391b0847308e40268581112712fc446c86f048e094c7358d008473160c212804d0b023c3411c88930012362c18480ab10dd05e6446848f190e05e411b4893911e10942c182392345223e2c0804d110d08e6786827307062ffc0cd888d082208e429a87ba911b321c1d48484911742042088c86910f4654442c2530b3d18ce15282bb1b9d04ce31084fc809b1604043888507c209e439e86330ac604cc8bc804d110d22263c6888780861732442c581010e00241f082790ac622143c69178910b2eec13780d500860ed2441c1b911a122060e381bd117521961a88afe90230d9c1a989ec876b21941da430991020c244084881918a0c2c46a487f9006261243cc071133521de1268cb88bfb14d42fe47e983561fa243ac10b053109660e982588ff71154211442f801210ba3cec4ef0f391f963f28b0b060a29ba34fc56d1b62037434f47d1a28e167c3e887fb0802086c7284873a17a3f2c40b40db81b63fba438c56d10e1021e00480b8809b3d1425980430012004c04b8087047a0f84026873c90e30374137459f8b3e21be6548223042e35aa403c26110d209e40918239100e08da436c071124121ae3e88eb090d3098481c4867811e11d42e04079806201e2432c249049e383a431c03100763312429c8531345167e6c68caf0436359a1dac3b51c4900be2cf802f1c4921868628b1690b7042c14e4859866a05f22d2c27f0b4a09e233bc071037e19da2d2c0f304dd167e12791fe89571694255859e90af13747c6485584ca44d2178c2f110aa2564179895690ab0c2417b8a5890a7150c4d34851a2b6129a427caa10a922a3a426c0b9195d212e2778efa909321744cb830512b509ee1b8827a908f150c2bb48458aaa4562420c6531081210e0688f40821b04341a148418ca209fa41fc10b053520f63298bfe86ef354c0c08dac84f70ddc13cc27b04f120ee1268da690732c2c2868b08905f20bc1db4837849a093c6d3483588ca0cb2419ce9b0512378a214cd55085109ee004827a905f3da423a4821834a2082400c29b21a610e23f8c03b1f75042e08588008ee745843b947878fe239ba067c787019e0ffc2008de08107081404145338a6620ba1f8c52f07e120c65468a8f12ba0e44514482f92ba0c2453845e5821a042c2f28296904b1824288850d150520368b688248b3b14bc1fb42fd8a1a2692178c30305fa0bc44b2453386060bf44c1452f8a5e14ca0a4c1130291126e2ce880d14dd06c624d8d3903611e461ca8790905b0d9c1ae8a7a905735942188e4887cb396c1f28d68905314442878b26904f433c8fc451f897612cc28f4825966a14345994823941a143450742b79ed206aa150c2b70542374a3d8c7b11516049c4ae4821833a0622289c12f0a2511ce00984728f7f0d5c3df45b3807616ca3d3c63f0f4d18761bb861c8c1b04bc3064169863205a23e1c5930f8506ae0fc81aa903f13e4047481b871621aa40cc63f20ad205e31f8fce8a7f18fc29f481586da44c2409ca47138e0d545194811861e246215cc2b7057237723ffc00f1e2901f604d807c8a57003c29547558eaa1ffa407c2fd0606263a406c30912b51ad635a863b1655100e20191430951202e32c8b8e901320243f28305163120263f28a70900f12ec402c0171ea9200e1858309135d04c60988309061e2c8a248c491011d2006086808a8fff260c17989688bbb19442ee47fd93f60be44ec47fb9a1e100468c43498ff60d2453a834d15ad0d261a4835914d51fee4fb834913d11fe653e8adf069e2cda3fbc9c9019a284a240c481091d1fd60e189828fe7110c3dd47f19b860aa472447ef8fda32d41fd8cb88fdb10041fe8d2e890b121424747eb8c76) (ReplayFast.packedGroup 6 0x13d4200876a846b119c0e88009085a1f146d882350fa1006e004846701a647040a682bf063a0bbc00d44f59d1a369c6fc8ef11d5200cc8d0401b88ce1174234813f0012171420c82b909ea0a7c2ff8829003620ce129888880371f141978253196e35346d4801b1b0520a66d38eef1dae3bc463a8ee89027379476985311db11f1e6fc82bb1de1112677e88031b4d034e0a9846708ba05340e88009089209c445581f10dd22a7c25884b3001a0edc06987a506ca159e84b848e81a70dc40694449829a1ba4006845d08ce07c425883b70ace0dd425981d102a60a5c069c009223a034c216414d829a002423391c1062619b20a6c00908ce07440a9827b0f8e119c004814d08920c5c336444988ce002421681a703a209ec0a6846905de159c13c91a71026042c61282d910e211243e184870cad204e2f38429026e1f740b2854522891f1e3da842c8f7f1efc3e3481184f6022a3eeca77174a2a623e4cb57102e2d223e1c09f10b117de07c866c85730ae45d2882910710ae63d885f705711ec6288850d16751dfe1298d5e8cdb10a443487c88cd3381c70583ff1aa5043643a8f410219034e06987d1084517de2878b3c89a307f4334447783fa11dc0df891685bf05bc01c877f0b390ade0db8882832f08dc21440bd832e02f42338834832f065c855819708220f3c1e880bd04e61eec1d4866c832f0f3c1e8846508ce19541b88425017a0df4139832905be02e428a8489056e05c40cb82d709a10ade0f79079056e04ca16fc0bd08ce1194194827306fa15fc32a8371084a0b7c2c8857d891e13b679d82d923b50b7e233846506520b2c1e783d108b20bbc1dd82df091e05fc4108189093e314c1f984ed0afa179a276c5f709d90b7e2338465065212243d88f0d241e11fc04782df011644dc37484288f6305e43364781819e0aec071466d885215f620987d489db1ec447c807112b912464088865144911de0fe8669131105f623f817c817b119c05e43db87b6091c1298e750b663a021edc1af0b660a161428d96835f35c41248d84817b02f42be8375079e06bc26f83d100260b1c8be829105b21244099d14504920f6a05ec3cf035e0f2422c8425062219541b884df00260b1c2bf827306fa1edc3e180bd026602e428a86830cd904ce3de8476817b181409980bc88ef10a47868178835f116413d857f035e010c5dd878d08ee09e42be85cd05b61e2a23bc51517760c441be8780835f160c15f83cf07a21194212829f077606bc2be82cb08ee181424688950be21f142fb8ee315b60d741a880af0c8225d477c890a88ef06bc2be82cb057e0f3c1e88465084a0a7c1dd847702fe208424481771026201c2768621223e1f72409c17f1c361f763e085f781c6033c41991fb0fe216cc47781050a923a9a23bc1af084a11da27acc87067d11de2fb833e835f15fc2c1827b079e0f442328459084a0c44139837d08ee06bc84084110b22321a0d7c311035e123430987d4835f0c440d78591091213d43eac7d30fba091c3ea47dd9d1a390c10d8d00835f07a4232845905de17dc3ee81ae88ef05dc23e808f1026170426184b508ed204e25884bb08ef11dc0f945f78bee123a0d7c1af14160d9c5ac41af9026220425188a710f207ec0d747dd990e1f743e9890111721f52480c8810946229c38b80ab027235b4073821b1b4d1f763ee84810f3113f61fd842a892310ec1e4858309fa1242419c0cf0f6646ac016811d0cf619fc354874310660a245cb8e9e91df47ec2da86c90d9e1aa4392828922e6482475348ed849233e246ece7f04923b5a3d9cd231a3a0ffc658478b8172061c3454669838e1e2a14bc7b3052d0dce1b9866891b323d45d288fc81bf024c06f48cd83f643d2459c38707123b0a457cc41126918de2b1917a8bc7178c2f08ae88c0718dc301481f916629d227ac20909ea3da440f48798e223d6438a8695044a3ddc43c48a789461c5435988a711b222bc0fd88ed06aa23ba457c8af20aa416c46648d9920a0d5448448af924e416c48348a7914e237445d816111b115ae4578608810715ac04145698c8a3e3a1d7c569075d20b62c0889e874f0e241d347978b6e1e5a1eec2a907b91f3642a84e08f7f0d843df834b13c50a5e41687cc821b0a640868296917302bc05588e48f7b41143de44e189c2023a45bc3c91b6122060e188808f8f1efc3e38a64916b0eb46d842b996de2e9459342ab85720aac15782ad1b750ae615c8e27057636ca459c1c711e90f2e1e584229163071c88a48af939a0c3449847a79a7a36c43d3462f8c5e108a456d09707ed0dce1b9829491570c8c29146398c724092454c60f22b10d3e1a7834d22a9229e4f088e71282289450e8071221d229680f84329147142c2bb8e2b0f51228616b82d906720e7c0454365a0d20d948a58a0486cb0d941a68ae68f4f42e410384f500b2108a262c7a70c7619145ba40d781ae13122ddc10b09390ebe1d785ba8fa3309c3e8433981160ce441f42b7856e3d5244fc3cf0299227628685769137143487048198a1a20623e1cbcf0f8516362f8858c8f8708243cc87c3035522666718e3b04363832447c0a901cd223686987b6869f287c1a789e88bcb179414c488b90e234f46d8487f994e088c6af480387fa100477447fd825e3dfa337c803163a0c3c43f466d830e061426846138412))))) (q (q (q (ReplayFast.packedGroup 6 0x18640d5816e867f0cfc39a47b3818a190403a90308f5f148c7ca804c8edf1dbc70f824f1d551e6634c8f2c8f2b01545f6478f82fe305a3c2c3c91d251e0e18b82588ef7010479345398a7201323b7c76f1b0e094c75543cd89ba13bc1e690868edf03e40218eab0492428473b476d81ea02dc34cc6990ffd1dae2c285871d4d18ce3198e951bb91d8645284368ce703a470e84768cd707f41bd46638c32217a19fc013067d192e1e883b88c570da413c41ad835a1fea312c5530aaa292a30ecb15015e27da2fec01b064917de45085e48b9b2a045438a7d12b623dc2ddc63b1f4d140e07d8041236502f600480bc890318ec24085028afb1c5c0ca8fde8af31e5422185948a43161c081876c89e740fc240c195206511ce0df80730c860c348e38fe488af19147e68816887b006c004883114f910be1c686a704260936126824f1ad910b618c866c87cb3d3c51f433f88ae1bd20f2c303209507060f28b15038226820f2c1c90fe904b633980e681ab0794096823d047603542ab42d9885e10b215cc5810b550a461549048851f09844038a9e80bf114c02f420982b61c02040c011003202020c1c31d010905be16e8208822306e4054818281a321842a48520815b017437b40918122123404880f901a20c4413c908b02e605bc4109035039a3ecc0bf801b0012195c14882bf051e201c7b980ad08da0eec3e080e3071a033c088821b105616cc1f24111819e038c08885b31b2a204c76b428f8012195c177857905ba167415c83bb051e1f0215cc00905721f2c146429180260b1c8be829105b20cfc13784df08790cfe132847281a3024407c9035039a006c195827106fe144c06885390fa90a3e07183db019d0a366d382471d19034681a81cd10423ecc00d8009058e03442dd8427083e44fc23640d1911a1ef2048c091062209e4048828d01a203e424082bf051e0b5c19f842889030a34048801b06220bbc163848109e6006c89e80091dc62b6c3b984a30a8a2062279c01b06220b1c3e284819efa3e5c2f881a5100e13cc302433f81fa022c24387c281230a3400d832b03aa09c432784110122181407c83a90fa90a3614682bf067e0c4413880f90a721f542e69080867f006c195827901f203cc07e84810012195c3ea82650afa0cfa240c2790012195c00d832b05b605b4240808a851b0a3418885f6851b0b1c009801b00120cac32b917d05220a3416b82d904f203cc07e808b09be10f42d2808f0a6a1eaa2fac38d04421a9a2e6d1db091d103e308840e8b1b369476a83fd1dcd1576325911d0b1a1bd20bcc0a302f1017e02f813c8a43151459445139042127c41081f689970b5c095808a890b47dc5af854316b511d600d80090f0a006c004885288a31de4228447384da17f4047447188ea0eda04fc09f011501e60248078873f141c353438d8fde1eca1a0cf910f51095e20d80a0847f108c050c0a104ae0e7a0d4c5d90baa108c3bc80a10351027e04f839f0a6a08fa16fc54521dd0a6e1298cb684af120c1fb41d1845a35641e187ce8353120c2ce4197813e042c19a878282db09a42fa412b813e0cd483e883e80c7042c3b5401b81f603e4004846708d2148c00d80630991044675482351b05018e2348467003612240e8845d0012054c03183131f660c743b881a902de123432b82df001210b42468657022220bc006838c80c7018c23484670036122422e80090dd207c4006800f096212cc1db848d07ee044418b82710b222a7c058812b0f021fe2088c00904f236c4216406380c600242904063803607440cb91b705de0da4306812f08d2119c022845d001209e412b80d10c3a04442ab816f02da11c4101806301a61dbc11e84c30536144c2d385e700de209430481370fba228c11a8340832f006c264801b008a074423980170036054c0798557090a09c40cb44858012119c216801b02a603cc2ab8469008a122422e838d801209ec13c91a7071a132c3d3848505bd132e00c80090b9a018c11e84c30a6a219c242c48d0cad11568fd84551db2134c76b44558996133476d41a19a760aec667412b8c12209452d8a7f144e1dec31540f186ae0d844f8407980f200c4335401b81f2006c09581ad01e23e62095c0fb03a211a4233801b001204ac1b8827107063dec291861703423c147c48799090a028c44942f3814610a20d0c1d1003604ac1c1861b0c2e002423484670a463dec138845d085a3e647c481a10846028c1a187a506c9068661f848482570744331862508d2119c22e801b00121e3c7cc81a104f204ac32b82f308aa320c20f80d309c20b12179c0090a460e4c35d412b801211a4233852300363e64095829f027e121c162842d0aba0bcc7ce88711eea423436d42f38f4e1d8406782f3030221ba2aec523101a2ad42ae47619b161d843d7478f83a2198c312846908ce006c00485230a8e0ae46c682531d791dae43a90d306e5198e00d8f88848708b46ac83bf048515767588ebf1d763764082855c874307ac71142a185420e8200dc0fb00350fce23f83f2889320cc224423590060ffc766414d94ea0d744e940d39fce09bc43891408037053406982bf0012119c8e0801b05de0c740a9827b04f203cc11a815882831e3c6ca8d4d1b5205046c144f589b2198a11ac00908ce11a415c813f046a10b46d884f50b8b11fc7ce44f591ba) (q (ReplayFast.packedGroup 6 0x1861248f5a807b0b6407c827103aa0024030817909ae00f404581af02c22cfc1a9836715c23ecc5004161803600240d687150e2e1acc3968161113a2d0a0b0c271003600241a9889d132a28ec571812302c22aca0d7c01b001221240fa81af035907d659f8363150106be40c8b4306c62a0a0d6d119217a2662045cb41147a38dc59e403d84e20184004817909ae00f407980f901f6075400d83710b86194c0c983190baa0c7c22d882d0cda2a7c37481f108aa003400884b3096a04f42f2808b035e095c35480e30f021cfc3b585a082f307547bd864f01e603e407d801b06e220b40bc831f06321754243911d035a07d4045801f0b3a486421c866c83eb193c0ea8f7b02f20c64138848d0c2603e430285ed223a175418f803d01e603ec1b881a9014210e421741ad88b605e60ea8f7b105a03cc07d827100360dc42368091065204ec045864f0822447462987d680c3018432780f901f609c40ea837107263dec20881ad085215940fa4061807a018416f80f901f600240bc83c70a9211d403b81c309461c543428c8b15a20e4c8ee829b0a222dd21e3c03d00c205e41e381d501f203cc03b80fb04e20dc420dccb90a26091c68043c7807a01840bc82df01f2006c00489c306a616444be417985be03e407d8271003600240bc83c593860d9c49f417980ee070c25187150d0a322c0bc80af06c20d4465c854915a22a840918afc82f3288c4ef835313d6048c0bc8c87045a106426842df8a1e0b7a1c9c009078a148a0d6c0a3093e0ea489581ad011d018601e80f301f209c40ea801b00120dc403089bb129e143c2a28f250e661cbc3598f59072648344de8da70eb202bc236896f127a04ec0fb897b093e08ac7464393807a006c00480611376151428780f901f60e4c4af81eb078a38e40f88769083211221e2c82d03250e4e18f819280c300f407c80fb04e200241b88077087a01842878545072632e479287330dbe0f1c1e287ed073a028c20d824309b63bfc00791e880c3002407d80f9007a10f403b80e10ad201840c983190aca19b22b4c009063e46248e286cb143602bc65c40618f9e3c44181882d00c110f603b920d07262dbc3d8829a8727143c2a28d3683eb0e4c0488438807b09c407c80fb0036002401e843d166226445998a390aaa15a40c98319063e07d454f8f1103861f4c42245698036264459881c300122ccc40689b0887b00f413880f901f6006c0048565087a01dc4d08949134626942b487390e323f4a2b2c0f901f609c40c9831f08722a7c268cf11016110f6906880d05370a6c69b403d84e203e407d841f09a200f421e44d1863e0c44906866c883f03e421480fb0036064c01782b9112e04364039178807b09c407980f901f607540048371085200f413880a3083e486201ec4290c4644ac2b2901b0996043401e866c883f0dfc07981d506e2107c21c81e30bcd10e60ea837f01e60dc420f81e304e242e400d86e903e2003425883b70cca116c194429583aa3ecc822837f04e200241b888010872107c0ea90451f660a5418c801b084e444a23bc6e904e207541b890350a2610a220bc63f082d0ffe1278235846a0fec71683b1846a0fec1ff8d9507621e3478143b187f60ffc07c8d94846b0ec411a8d9e87ab15fc21b43b181f202e41d88eea80a70f4402943b19d9a05fc6f9803b09aa0aec30081991dc90af615e84d30b0a3c6c37d873f076102b631680ac856b189c15a405980b21c320d6c62903590dbe2688476856f06f415b4339871622ca0e4c1c9227a006c458428386060a0a15ac59306710aa615a918084770dbc11d42518afa40fa0ddcca5195a0aa465d41b9836e06e40dd88c4843314cc8d181470ea9085e10b86410c862c1a10bcb3d0c922c2a0f0c1c7200219ca0c1c60905f2297a0bac3c902ab106416c407b8fa236ec0aa807b051e371203dc7d11b7601ec668821b1bf613740ba41558fa236ec03d8cd11bfa37340aa8dc5043637ec7a387f482ab01ec66881550fa236ec0c1821103c237ea108c4dd0b3107866fe822303c237720c1c7d11b7601ec6688dfd079e1fba03dc3d10306354407b803f00f636ec7f68f2700aa08446e2417582aa0f3c2cc882d1b8a085c6ee415582aa05d466882210446086c6dd8dc51bba37f41478dcd03c3092c3b68d50830737f403d82511b7505d61ea8dfb00f636ec004821f1bba0f447f641558b0237ea06ac3d10a7501ee1e8807b07aa37ec07d827f1de6474c0c181551b8901ee02083d51bf603545fb84b303c22fe43fc8dcd1f520a3c6e2807b02ab08646ee407b801201f411e870100f605540a781748ff309246fe47f58496354206ac041001246cc6f8852b010202141ea8dfb1bfa37a41de8bf71e5a12cc6a8831b01aa092c6e64211842237721eac581208203ec23483d48edb010c6fe8bf90eda33447a387ef9bf6086c6e2828f049237323eec0990fab010c79a47d1849e37f2069c04b0cba41da029d14f173a014402986bc80b73f9c438805b01a50fe61fc827e8f9f2a6400488fc8f8700ec08e8f6b1e5d1eae61087ab03111a1e13182788bef006c19643a78b0a0e9a136c4d90b4506be0d782471b963a440c083da835f06bc6bd8d4f1b560cc414841e384da17da013c1e302160b843438026897b083425e885a8f832b340918af68f7b007c1b7416f8c42) (ReplayFast.packedGroup 6 0x1ba40f8800f096615bc1fa81e3019e0e34071844904361f4c1ed80af1ad9018603f803d084e03e407d83cf023e1ba40f8800f09660fd40308d8b071a088c224406180fe047c1388413007a03ec1e783bb00c2119400d8009134611540708897134a21ac2868d1700f2393a030c07f023e00f41e7845504e2104c54f81e9019a109c07c801b0012070c0bc817308ca111405a818d21ba01845a88b5b20ca166c0898b5d091a2832030c4a70e223d640308b4b11362d1a030c4571ce20184522418d95762adc22b8abc816b02d45ad8a4502c22d2a0b9c1c3151e2a24514845702c205cc3044179912e0c0c17b81738b2a297208fc03d01f60f3c07c82710676107c051839f1b15043607c8428819b00f407d80cd079e01fc21380f301f209c40ea83711ef6064c00486cb003604347d981890a260fcc20d82cd097e050c0678896821b047c00d80090c122a64086895e823f0d8c1b08a1e819b03e403f827103aa03345158361069627247d98a34819b03e403f82ef007a109c07d8271001203345b18a950aaa07ac08f831916ca105c31f850d0e661cbc34a874b1eb2089c88d81f902e62d8412e866506c20a543fb411f807a109c066807f152a07ac5a480f901e60dfc07d827103aa00241b88063158207ec07780a3153e21a433440ef88523c442098178819b03e4079807f06fe00f421380fb04e207540048371023e07e40fd80cd031a0c640318a5f0bce176c54f8178819b075400480ef019a46bc7d98af4831b156c0b98f5b0d4a3d6437c872f102e1f24614818d1e9a2dcc2458b6c82e708a40fa824902e614340d0860883eb3c44214417384520924146411f8ab63ddc08f8f590e5e00f403f80ef102e30a40b981f508ca06320fac0f9007a109c13881d51f6607d437987c882e703e40ea822b02e60622115c27100fe138c243834f153906363048361143903be0048b5507b22dac24480cd80122a641b08a1a80ff00f421382710036002414d807f019a2d8c52789bb01de0c443518aca81df0a6c03f801b007a002406689bb061e2d541388a4f084e2d8c07c80fb23120f3c3658ebd1b1634641eb821b023d033603f829b007a00240668123062246241e786cb021a0b32066c29b0c7e01fc01e842704e2006c00480ef019a46241e786cb021b0c3c82840ef934226ac4a787a10a8a097a066c07f0536170c01e842704e2033407785451486095c3e440ef853609c401e842700fe03342d7812506da0bbc31f85c300120dc444e87330e5e1acc1128c8f14920a0424c85530e42177c0778a35203647d41c940efa0d617a452984871499033655c8ac1145e154c40b80cd0e721cbc37c8f591e9a097456382290456425c553407f853600f42138271021a4624188807f031a070c85e87170e5a03bc44e84570a8a2ada0c6c271007a109c14d810d23120c4403f86410036096c253818d037a0f1440b87390e5e1be41e38969128a24cc7a6848b12d90f1e112848d125d0f164a5899b12d61514812425b8e221c5c3968817129608944b5407f85de190400d8009078e0f144a8897100fe156c2d781fb12fa3ddc11586a504b61c640c584a8878b0f1c85e87111eb20f121e3c01b001226b40778ac2878b006c00483c512a21e4c4b843c5878e3ddc7ad822b03f60f1455443c781de28c2086c29b007a109c07c8271001204340e190bd0e2e1cb41f283c7087210bc51b835314ad10be85e87110de23d6418780ef085d10e65b4835315e510be7ad901904560f5c5768aa90622362a1e3c641078d0f9685e87170e5a070c3208123078a0f1e44e850d08ae15141f243c581de28c41e28aba81df42f438a874b0c8203ba1e2d0bd0e221bc47ac87150d660f144668ac31e9a2b221e2d09723b608a41408f5b21ee2b0a086c29b007a109c1388475021a048c00d807f113a1ce439787190df20f144a4822512d10f16286801b078a25544a5857320162534244892e878b3d64112896b1e9a3d6c4b68229212d01fe00d800912a2268c4d6897105f207ec03f8f7707b21a844dc86b323b60a04167410d88ea0a6c320801b0012043425087170e5a22741e2410d807a11d414d85c301e603e407d827103aa0dc408683cf072703ec048410d879e043484084bf051a088c20d429b807a109c13881d50036002414d81f5134a254c4d789bd138215140668645204a25cc09183111ef625fc1a989c4859b006c4bd8353137d0a6e01e842704e2002416682cb02460c448c48393078e13140e184a90e221c5c7ac872d053629545b3915f15f50a6e312829b18522d7a1e3cb7306a61f021c9c31103250b3601e842704e2002416683930d9611945b78a51159a2d945b980cd0c710e4e166803d084e09c40ea800905ce46245ab8b6f14a22b345b282ef0a8a04940fd80cd1eee4094350860721d90b3601e842704e2002423281c3059a0a6c52a8acf16ce049417b81fb1eee1a8435286b30e320b4c30384a8859b2d6c5228b4b157a129c0668fe11e310a6e2a2862522b1095e39782259eb21ac43ac41f588ca00f2086c10d0675058617b8160835f06b41278876835b329c1298ce082f305e43e981a18f8e086c0d041798fa61e1a0b0c125019a07ec03f8f1907161a8435286950d661be4113822505a60b3482d8ffb0a02181c2c581df20ee409432f85290e3d022e1e082bb0b79))) (q (q (ReplayFast.packedGroup 6 0x77c104829f08aa05bc0bc818103423b5c083811d1d0219ec32d808d1d8e0e2402584e51ef23004348840b07c63c34767408d800606040698033005a047c08181df053e041c0b0811d1d020b2c33e8c1f1a7a3b3c72d838b011a012433041a182f2060408187f10f86041c3b483c31006307c74641798b0e00b40818da71b2e0f0c3f8839900461b241aa81a080470f0c011416f81a6115408f800300660a7c3008587005a14842d1873f0d520d4414840d381a605e476d80031b560604019811f02060a7c416816e82f3034c3c780030066047c081829f1db63d1c0b7cef108aa05e2069c0d30fba05ba0b9c24904a635f2069c82d02e6000c019802d023e040c0ef816f00861e347a284b104f602dc5dd878b0112024c0a98d3907f20c4402f83390492007c2238e8f01a63a1a0b7c82d0066094c0b78da882e703e40d68003041205cc001811f006606b408181f5053e115412981791b5107d61298d98835b002444f409189ba212a034c0090a460242019c2090006047c115806903ea0a7c2c384d30c0223b401d8589049200cc136817f19561d0c02186d121be3f7467e40698456000c08f810304120a7c12b8d2509aa01a465d8181035901a61048bad045601a415f809f1e8a1e340f58f47096212cc0048a851086135c35e90c10781095e115811f053e161c269860104ae1cfc2d142578456047c10480030d520a44197809f04ae094c65842578c020d442c4422b823e08240018d3b1a46095c680822b0e3619ec33e86a90df61b3c1488f23065e027c1c68f9d08de3c6c6994257841234ec0018d23023e161c14f833105221ab4354867f0e7e1c6c1b3826c80d3047c1048003077601a469d82571a020cc414886ad0da216d46914257841201a41dd8003057e01e4115c17f030207ac65c40238076008a0fac2491a0507ae0218bf2835b10043e14033806606042904069877606b410482bf00d2000c08f8103053e11540f586011a4a00ec1cc87f10d920d5484441eb84120afc0348003023e040c14f81eb1a4a00ec1cc87f10d921aa41a8828a83d7082415f8069023e000c14f82490b461d7c3a1832f0da216d468f8cf90a62027c65841ad84120afc03483bb00060a7c0f58601035907ae001811f0206082414f8d2509aa1fc40c08f47197506b626985a30e861b442da8d1f0a623d1c658419985b202f4219411f905a0afc1048003053e047c7548d0b1d3e1dbc26687470d921bec36986810d9e1c94753802d020a4794790917308de2f7208fc2bf0ede18041048003053e047c6848c450332170c04881ad04a6360a0d6c78d049239ca0ccce9d1f5e12ac1df87431d461b440ba83b11e45047e15f82090332047c07c878d049233d20ccc003005a06b415f876f0c02134c001829f1d3614c40cc878f1afd075600d809106e20dd419541ad857e1dbc001802d053e0f0c26983990c0202d4366872b1f5e1614256850d0a9610c41fd8ea50fba36020d0c6a905210636197809e82f30f0c3f84173830236a465d816f849235f4147821b1add05862c38fc0823f32b41298d0a820f060401981030b0e0cc47b1811c81eb136408185871831008e27a802281df4724470400380f6000c15f8dd50b0e03bc1908701199e20b42e1829f1bce1e248bb40ef80062fd44168209012203bc0218df9199e3d14258821b1b8634e43c540ef8006353c4168df90412333c07788070436370a077c003048e372a04fc77d1e8901fe7ce91db1ee501f607d8fec800701fc129827b051e000c6e08d471e8e3d146f284b31842027c10d8cc6800701fc147827b04a601ec15f80030b0e01f2001c07f051e09ec12982bf000601f66a18dbf1e8e3d146e984b31842027c10d8cc2800701ec30084d3053e01f400180b58b463eb43a3400380f60a7c03f860109a6000c7a38f450966308419785a30e7e1aa40838df68007094c6a68eff001e094c03f828f1a7e01ec300829f000613a41e68d4880fb094c03f807d016a327c7a38ca4816b09ec6668d4d01ea1a647a2809f07d901f603f828f04f601ec3008253053e02d46528d3f09ce000c07d807c8007077c1c384d30b461cfc3a186910a4e1b4429e8003073502d603f828f04f601ec30084d3053e3d1404b84b3047a027c65f84e7016a14a43ee8cca816b077c1c380b4813f1ddc13180f5224e05c434b818709ed01fe124809f17be01fc66080cd81ea1e6205ac4af0e4a09b203fc09f1e8a12c47a3807f01f22f7c10d8dbd1a72016435e80b8813f09241298d4080ff09246e44079999e342c69d85b31a45018e81a851280c343b4350403d80c2033403f803d084e006c004807900c60c6404f8a8f151225744398608813f00f4213827100f201840318319016a03e4079807f06fe03ec0ea800906e207ac0778045085206b423b84cb0542086c411837702de09ac16d809e81df03e4079807f06fe00f421380fb04e207540048371153e07c4077856f03c5018e03f806100360ca403c80b5007a109c07c80fb04e2002422a8063151e2a24514895d14ba10b40f4816080c709c41b881d506fe01fc004803d084e03cc03180f901f6179c54f80ee80f300f41e78078816b0f3c01e407981f203ec03c80b501c31a9c2fa8836816b03e403c827105e501e607c80f300fe01841bf803d084e0eec07d827103aa00241b88a9f0826) (ReplayFast.packedGroup 6 0x98c11b402b80561492027c02b0c29012e02e820c808f1b1c136403b84f2020c192403783c6179a018c583011d00ae0188be318ce00ac24a809118b900c601b803b008e012c04c817523d200c45be83bf17cd00c67a98031077600ac24a80f7077a0efc5d18ba9173e068478d91d7057a1bf45c1865f09ba013c7ca8b8681ef05d4015849518ee31bc048cf1b0df61cfc5cb404b806e011c018803b00561254048804b17322fac1e18c8118fa475c15e8f471821012e018804a8123011c01d83bb05b22ea41df83c318ee326421084ef2182014e1548c16808f00ec1dd854c8077125c249803b01ee0f44029845d167100ee01584930062110401d8c6f079205d4598809107f6324201dc02b006211045f785b50d92196c1618b9e806300c401d8b7c806f00dc5e08bb3006e2f5401d802b00962f2424a8175178a011c5e883cf17963c6c8eb84410dfa0af41df865f176e2de402780fb23a62ef2025c2bf0dc6437a01bc02b0c16125c249811d09a60b7c01b840123ae3cbc02586c90cb631f40ba8b4f18de30d422d845d008e013c55c8b570ea62682178c0fb23a5013e24c8497009d0476633811d18ee00ac26c804b02ea321208ec11d05e232641bb83bf175203ec9054377806e00ac2208c9085e300dc023802a823b047416fc25318cd04761dd802b006e110464882df0d92196c08e83c918dd04761dd83a3058632341e98b9e8123110463e404b87fa3d5c1f44047877a1d8a015cca10056011c644824f18361f745eb8c1f049630ea023c04718d613541fd82bf0dca1b341cb807a808f00ac1278c1b0776024464e8047175e0f0c6354047877600ac1278503183500ae63c802b008e32741de8c6a808f093c60d867918f200ac0238baf077e31aa023cc7900560eec1278c1b0932125c02080fb1e4e31ac8e98047185e13a41d5865b023900ae1278c1b00562ebc178865b0d9231ac0258bd7006e0b7a178c0410932125c1d283a3008e32741e98f26809700ac5d78499092e01ec02586c90cb60e941d180470e1e3272025c03b09aa0e62015c24f1836126424b804b074a1b64372802b17ae31ac15f87dd191100ae24c849700960e9432d86c9005631ac16fc4d5188d0b0e24c849700960efc1d242bf87f60f9a121c11f05920c541a7406180c21d0207fc0fb01f2090c07f82778eea21ba07fc03d01fe21a469e824301f2073400d873d01e602c44b3842708be1d5411a8f5d00ba2044106801f211d090e07f80f90036002401e83cf12ce09dc0b28d3d1f36090a13bc00905de073407c803d079e147c00d80ff0e7a175c2e9827905e209dc13282bf05863bfc7d9861e84ef1694275827681ff00f407f42358a0e08d207fc0ff00360b7c23291a285bf109c00d800908ca0b7a11ac38d044608d216fc8270cde04c42a28553205103fe07f8279040a080c004801b06ee0edc22d882723460f7c16f813086ef073407c80ff00120594177801b06ee3ecc24682c90012084405887b886ef059424d84d1048503fe07c801b00120bbc1bb80ff104e15148d1437785de33c415c80ff904203fa1bad129109d0dc60fb8294846b08d486b41df838a46e20b0cdb102c1022646f808911e9052e03981bf0e2a1c5c3428139029606540ef42898c221ea213dc08f0bde0a22029c27b00a501a613d806886ab09ec34b434f84f6216a1a6c27b09790ce613d87bc804f09ec013406384f6018a197c27b0ab90bce13d8470859b09ec26541e384f6078a0d4c27b0351065e13d8196825709ec09542cb84f611420b6c27b02d90b1e13d878a858b09ec3e642bf84f61382154c27b0d790a8613d868a853709ec3f4429584f620fa148c27b0f390a3613d859c821709ec085428b84f614ba144c27b07e109b613d879084d709ec3db425f84f61a3a12ec27b0ef1017613d805c800309ec000415984f6056212dc27b093d095e13d849c847709ec21a422b84f60ee2107c27b0f69068e13d81a2811f09ec04740bb91c6283c50380bb141507d613990b880af015c5f641df837e40220dcc1b70ede0aec6e88cc30786374a0dbc2a3054a01ea0d6c5850b0e360475283fd1d35068613d84da831b01c44c14181838606dc505417996ee142c20741738832083a0b7c27b0036055c3254161a12218ba08fc2c700060b1208ec6c90e9900fe01f91b2823716041e78436819b09ec06641078636006c49b80af132103c60788a6f06ba273a081c279007a09f207ac1731d22091c6d540d384f608ea04fc00303dd02360dc9153115d02261a6890a80d7050c154404980923a0400181ef048e365a024c02d1dae00cc691828f0436396a019c0031de500b60018f108047246c03a80771191000e416811f01a6000c019802d053e023401184d30c021e3c2904023811a010c069811f0006115408380490112008c14886ad0cfe301a011c08d023e034c2c3803300060a7c1978331013e3a341e1802306aa16ca024c0d3000600cc016811f0206077c14f811d01ea012403586a905120a441658331031a3a1469e8e4280d700b433d86c9023601ac2da40f5870e040c0ef86590cc219ec39f86ab01e904761c3804b077e202a083c00301a6047c046811d05221aa422a8033053e041a08ec11f065e0cc404f8e80820f161c01681030cf61cfc08e83670b45023608f80d30b0e000c019802d0206)) (q (ReplayFast.packedGroup 6 0x232411c831112d208bc14489908473045c8c4828d04722692146c117231223243278e4500c226840de89a30c8a14342438605133e177c7e384c117fa403c1eb899b129236c41e484368513045c4d18465134a2324286864f091a01847a5863f05de121c302899f0bbe268484d84c117fa43842aa83d71336267445a89488503193c2088a9b0c0907964ae8361091a018208bc1e5022e25741a587e312f107964d3811706c6257208bc9a1050200244648289134a190408b848d00c209cc0538ea11291045e00481170512269446489a105020c444b482ef134e071c139894903f6079208bc289134a26841408655001223245ff806104e6029c08b89488513268414080091192471418f8061017609cc4d380a7129218ec75042819342260c14089a523461462140c58113060a0417787550b6e1772140cba513410256049809506a909f64a082ff13f509b616d8810813b158c2af8561100a44ea00fcc27051a027400f8810845b052c82e41e5955e1c5435982cf03470a0408f4181830220ec71c4181849e1dfa094c2610205049e0e4802513ed049615782ad00f504562eb85d3000900de14f8037055503ae1bf8656816703e405940979bb6094c6a2824f1b6603ac04b82491b8d03ae12987d51a89032632486b481771cd400987f280c302ec0f2806112720604504812713fe068c50540bb80c224e407580c90012238c03885c3017501860f28a0b024a032400480eb0b86045428889ff017603ac08a85090a0a14440648273138e002450588e303ca060450485ad0fb2019c10d878313b604a482d80610d6e1ac42ad85590e0e1d241748ff7074e2f4a08ac0c90012238c50581c701d607940c090e11411032607585c3104628340f28181141216b43d4874f0e3203244718fc51415032650681e501d6060450485ad0b86208c3d487510d8a032401e89f2819307941c780c9022a238a0f2c1e513e603ac11689ff04fa0b0c075422d845a119c49c422d861e03aa0f2c30b01d50606075818113e60794186826d127107960758a0b030214644f94181830227fc07581e511c6002400d8a0d057e0b7c49c41e59416060407581e5057e0af44ff41e5830227fc0758a0b038e05e415e8a0c834703ac320900505be238c0048a0c8177109405d41818302118449c418194160604471810b01d506060758009141a006c49c85c30302282c85e87150e960a2420b4181803624e407587390e3242f450540eb8302238c0758115803624e2075c11505de282c0758125974a27ca075c0eb141a282c08a8a0f0632276c09282ef21ca0bca0c0c11505de282c0758a0d0c8a283c1c2830113e504561bb85171272282c0758a0d141e0454138822d138d04564718a0b01d6283428b89390302276c092864505ee04520c0ca0f06ee16dc0d182eb033a048450580eb141a145c49c8181094e1c5434282f5138e09c4471807103ca0b9c4e842f5941603ac5068a0f045b0e4417941a386ee0c1450580eb141a145c49c8181094e1c5c09c87150d0a0ddc50785b70c8a1f6c038900f14f23c2407389c7032a281c052856d040a07944e882f514223ec40d182610b52137411643778a2e24e450587e113e503ae50783771416002447181c709460e4c00488e30e2e04e41c480ea87270024471807500e227fc23589388713031413989c686ef282c4f987e70b0227cc507835f0e6a28421b9c44303410a26507830f0ae2208c1444305807a238a180c2ef06460c6449c89db00e243fa17aca0d14163f1438b872d108e208c28782f388ca27fa16fca0b030205e215fc30f057e24e2161c30f12710afe4ff82bf04fb09f450542bf93fe283428585c3057e27fc00d88e3062e276c1178a0a857f006c47189ff141a148c03a8d17057e274477983a0857f326c8e18a1084fb006c47182bd141a09f418289d0857b071c13987b3138d09f664d8a110c82006c471905d0e2e1cb4285884684db0de42318a0f05ea0c044ed89d10b7e1abc3e2423b8d8e0e5211cc465086d06ae1ce8db0826725742a2896081ab119c16c845d01aa054c2c180090a2a04cc21082f3076e05cc2ab84891ed104ce06a8153055215fc2c180d502b6054c23382d9001214540d581cb0542010c5dd8581034e03740ad8279063a0c5c1b98723026506ae37b81ab083a037431587a68357072c11d842309120a3206ac1cb0b0615fc233845d05b203540cf804d1fce09b411c842323d206aa06ac00901a909b636d815c831f002429d403f825a1b7201dc26d03de09f4004803f21aa17542ed80d50ca2004c232846903320f5412e8239031e09cc6d8803b0009063e0f78bbb017209e40c78595091a0dcc2f3810f0b9909f600480d50a2a013431b858100121454328804701aa013206dc4231b62036a136c58104da194400484b708ca11a40428515008e0132136c4650ca2002418f803f05b20f5411c82791b62175412e847d051908de32181de82e70024855405f89fa380a01fc0090a2a160423282d90842116c0b98fe7001200fc32882f3076e12ec05c8bbb00be08dc1fc8337184108de02682ef023e07bc2f3823680bf11a42ca805f055108de8a2824f1c0610ac1fd8136823b004c21d83ea811f15fc0474005811e0014146410b8c8201c418784f281ef1a7c13e409181fa03cc0854083928224d4180893080bb) (ReplayFast.packedGroup 6 0xf5c082806b080901de22e83de80df160415f40699606002448980c7038e04bc17784a90a5a1c5c03281391efe1d94074403d8616247a01ac8a90fd5006e0378035007a01a42468077003501be041803d00d200d4037848d06ae0532041cba500dd006e0378035007a01a400d848d06ba020a037c03d003601bc4c4806901a2044c0048b21162a18742a280f91a9d01be00d803d00de01a44ac80d106c224d2037c03d00de01a40e180cf14e103462468034819f002401e806914ee15140b58e7114e6109c2878a6e80df00d4246806e8123094c06a406f80de00d401e806900ef050437a406f80de00d4246803d001243aa037c035007a01a400d809100de01dc0e184a70e2a1a1401a803d02f2052424689fa80df070c01a803d00d2006c04880cf084e01bc58c8457161d01be01e8069003601ba067c03d00d2006c580806f865a01ba048c48d06c2020a037c4a70e2e1cb407d85451a3215dc10d80f9054209f42e584be806b00d4037803d00d2006c299406f80de00d401e851c80df00d401e8069026d00d601e806901f6002404880d106ea033c07c82a11b1e12fc01a8f0d084e01ba067c0ff019d03461b180d9012200f407d800906ae034407c82a11b1e12fc01a8f0d084e2c3206cc03d00360d8c4074091819e024407c80f3039a00f403485d50bb2119422d85fd05b2469c0f1908b104206a47f382ec819f00f4034829681230b0c034c0cf01b203ec048806881b303e4071810d019e000c33180d900121194113831101fa10a40b290fb0f8903f607d80090d4e0e34109842902ca0932071c0e302aa024400d80cf2226089a048c0910219038e08680cf0cc6447421384651e1a0fcc13d82270c9e043488e800901e603f413685a4819f0434048801b01c6462424382d901f2033c20c8f9d22261cf425f40cf801204348c4809101c6006c236811f05b203e408180fd090e036489e911d2436114c107919f11164424067816e81c703e421382c9021a121c0bb80fb012200242d59189019e12fc0b28886819f002408680910b5603ec00d8219104e1514071858d057e033c16a838c82d71514428410d821a036401e85c8821b00f408680d906ce006c89e800906be27e42a180610e6e129c2a9871713ea1cb42138f2513e1043606c801b007a0af408689430fc227f2086c0d9007a006c89e800903ce12a438b872d06ba043458680d11e4904360048427163e034473840d981f2036407f84bf039a03e47d980d901fe08a47b98d8b01f212240e68fb3007a03fc00d80090382043458a834715d504365d28b1715aa2c4c25385e902d61c4435c81a30665036607c80d901f620b423281d481b3073407d800300d20c540c4811f032e0432048c0910e6a44740d085f101fa116c23284ff001203642d28f73054e0a4490d40d988ca002410882c88123447412e8315023e024406c42c3807a17da113c03d044d0afe1ff90d6857b0024511835d1651044e4fb811314e909f66b38e510802392a01ac3bb006a05543d141938b56046e2ed81930235020e2b58083060e09f2150c0f91b15096e06e83ca817302e40d7423f8aa608fa0f0c0c703c108fe31f857a84730c4411c4095a106453c04a902e83af0df40eb41ad86fa20420b7c7731dc627940bc8ada82831efc2f8829682330adc44087ac820f0e3406780e3057601bc03a88d881a7069c80a40b582a6041c18e80b50dd20c5c19182730caa074c214845d01a5041e05a81d30036054c15040b588ce006c7f680b481ab39d41238d84816b006c05a80d5017102d605a831706460c7408c81f108ba12c4233800d076e09cc008865503e212d425885c102de07c425a829909662a7c00d80b107aa066411f8771067a0d9205ac317063a004408c81f1096a0a64233845d001a12c41db832302de11541398a9f001e195400d813f0bfe44742468605090e47a40cc8423017e02c40838141016a2ac45978061166a2cb440a8b30816b033c071838d035a0aec05a8284823309cc18b81d308ba195419181530852034e12d811901a50abe1b18a1e806310dc1ea8030855b0df40f142a78a6a16c2152c2531b21087e43f821f043a32da151c22304360b4a0a1c48d00c20d44534835d082229c203dc07b0b8e34dc0a18df880f701ec0a18d3a85173bcc209804c83171c1c33a844b032a062c074412d825a128a0d8c1b100f60a946e941b185460aec3b740b7810e000c0268807044632e41248caa810f002402180b70126021c28a90a103de000c1f08f4507f212c4106811f05c20b1a0b7c4dd005a1eba056c0ad036104960b7870081430494319409b8516028202ec09b00b9065e0d381968257069c095429b807a4322146ca2111ce28747e287110e1227b47f98a18847f069c11f41a9834e06a2144c629059506c60d8829a84e30a9c2bc41978336065a095c19b0255091600d843684730d3c08f422780360caa112c0ab015e239a0f2d1cf23a9045e08b82251305045e4d081e5134e045c4d1803d11920d9c030854306c648044ae91c505f908960f2835f134d07ee1ae806083cb1234030804f06ba260a027c1171346013c286850f134a11944c8404f84720df402789a505ce0792027c1e5022e268c31f823905de193c18889690b5e0a2413889490aaa08940fd86930e5e089c2ba8245009e177c30242899342)))) (q (q (ReplayFast.packedGroup 6 0x79204ac01b0129046600d81188063006c01841d58036075a083c01b020d073600d828c824f006c11241158036049a009c013022903de00d80f68383004c1b941bd803621b2002c0130009022600d80888377006c42041a980360f520d1c01b07f1068600d8760833b006c1b7419980360ada0c7c01b103d062e00d876682f3006c28a40238036008a0bbc01b061104d6009813482df006c7b64169802616e2012c01b0049059600d88d282c3006c47941578036240a0aac01b11e9054600d88f0829b006c47e4149803622fa0a3c01b1221050e00d890e8283006c461412b803623aa092c01b1195044e00d88d68223006c495410d8036231a080c01b125103fe00d892081fb006c49140fb803623ea07cc01b11fd03ce00d88bc81e3006c47c40ef8036236a072c01b11a1038e00d88c081bf006c46a40d9803622ea068c01b11c9033e00d88c48197006c47440b7803610ca046c01b1229021600d892c80d3006c49240678036233a00bcfc902b6005c122401f816e1f2c6d340098b02033c004841104e61eec1d48173003e000c214404f80e2035a00fc41104e600243dd83a902e612fc3318fb11ef60674380804d03ea434421288951c8a08d4027830f15dd0026139841102e61eec1d48009051610a2004d11d04e61044326800906fa007c22c819908b60ca42f9813b0fae10846298810803f007c380911d00ce09c419785e70dfe179c374800d03e212c40b98009091a02f41db808b063642b40dd81b70436359200fc37d0f7617b43808663223a19342438173001201a41388085028602f400f81e50719021622d806980ce0ca43808173001211640a181990be6079420c838c80cf02f42364015865202d41934001802a0004177846904b200f200ac067003600544898b070196023200ac00105de0f8400a801b00d2280447080ef0c763bdc030406986ce005600d8001010a00544638937014e01a4091835112ed01a6177884900761604139828b043d005600082ef060600540918849150e16dc2c082b2802b0004181830f002a299c5738ae50b02051a00ac001061e19541778015168a16dc072401585de02ec1a88a02800301a4033801b0002244c583801501972604038848d161a18ec77b8b00802b019c000801b1226032c583806901aa11a41898b0b08ba2c14318848d0f3d00060348001016a0352000c0d900d2073c00d846d027600040fb801508420b62000c3e108da09cc32a81ff039e15fc00a87d718a6078c0c480010842037a034c0d100d2036618c803b097e1954139857f072a0ea419b816881a3034400d8069019e264c48e80711402021405380d90622213206cca0106c22a02068c06901a2280c067801b11c2071c077893701af094485e40d1803601a406880d706c223da06bc01b02460d4448640d181a2029c0de806901ae01c44cb86dd0e2e04e48098273128d035e05381bd0259034603480cf816a0962034c067160e27c4046806902721c5c23482171f8d01a603389f1019e01940468069062603c2034c08d1f121aec03480f0819f006c0678912811b006c03389f112262604038808d019f223c580408d80ce26044f88b070036244c33881390d0a1c5c80590bd161a2c2c2c08147050629ba033c01b06f2034403382ef019e0364046891d1326280403880d702721b041bd8359042e0c5454040cf819e0366068806706262a0406c8b3f0fc60d1457040d986260d6c54040cf81a22cc406880cf150212341ad8b3e819f034400d891d132601c40fe806705de0c5459e8c0f0d8619d405580e680cf03441bc80670b86190c01e80d901aa006c48e81fd132619ac03880cf05f50366068835d1401035e500888f1661019e0688b3d06d6034400d85b7123a2cf432180d701aa0de42db803d0b7e169c06881c505b2303c20586bf0d862cc443d887d16722804382874b0cea02a444781df00da019c0ca80c1012e173c0c5844d020a197436b40d5825e035206bc5b70b7e11b206ac0411efd03461bc80d10ca216dc5d282ef01c9034601e8ba4819f06547ea40cb838e2c1a041c0ab206d020600d827e80ef006c21b406b88ca1b82020c3d100a9005e035815705e201040048ef31e4e08ac028807704b2005a03bc00900ee09641fc4077832e047a02ecdc91a9a092c6fc4055831e0154035800904b201dc0658f93002e10a40ab805d02561a1c12f405d885204bc172805d1ee6058416c40178ef62fdc779801700a212cc172823d07f101de03b818f019e0104214806b04b209e413180810106097a067c077031e033c214806b04b202040418124819f01ac12c805500121dec7798051023e0fe40cb81248107151c0cb82c080ab01545f6800901060154130852b20dd020e178842881031534035815701060b642b0806b0012004c040815101a2033c06b40d1884620442e284be8107020c067c041005d020e00491b280ef11a4035c009010901a687e89e4807b01a41858b3d00d600240328069007a129438b813901ce02ac13a406b80d20f7c555812f05de3dfc1ae830b140501a61ef8aab05de01dc0348fe702020132034c00912262c1c0e38217161601dc254871702721c4c37686890e2a1c145828aab07be1f9403482750ac201ac4f8860d00ca02ac01f406b8b5a071c054888f01d2088c05f8191032a0ecc21181110896) (q (ReplayFast.packedGroup 6 0x45c0008009007a008c00f82ef16b22d7c034864100e214b4116802e8047007c01880bd004500c600f8363022e010400180f100622a32020c01d035e017c029403d8002007c0208061022e0c7c026803d00aa00c428d405580120074549834b0b222bc2018c01f05de00c431d852d06c62a242128a7c807b002401e404d8012045c038803d80d20d8c0784001822e007c177803f00aa00fc00f82ef00020cb45d28a8d06b600945ac4001807e045c00f82ef009a0c545d2803d16ae03fc21284730001013600f803f033a045c177832b004a2e9455c863d16b10106026805b0081017e00e83d1035d016e05e801e80ab2e940de404d86ba00fa020c01f001205fc029802306c2006c1b38003152500be59b84251699007e02a807d009a00742c08273003e0a3c043815a803f016c03e8041009a007c2c0801d08ce00bc44b8807067500be00e802e80ab015402dc465003d0156020801f00aa119c8d14055808200fc5d2807d01a60154020803f003e10945a480ff037a2d5c0638117046e03540444055808200fc00f807d009a07e402a80d3174a03fc0de8ab9038a045c235846116ae2d3c85b8c0e80ab007c0208ab508d61d5200fc581006601f4020804d05b21e9c046801f00aa034c8ec806b00b6202202acdb104f1007e019807d00820b640d48023003e067c211401f80aa00cc03e8041009a0b643d380230002023400e858123b211a40e8801f1011015603e804d00660b640d487a70002015400e91d9097d015606d8166808300cc00e8d8b00660074037822300fa00cc00e838c807b2d2407f8b57018e0c2c020403380aa0074214803d0ca200cc03e804d00be027437f8f110475017e019805e810f007c25f401389e23bfc26e800f002500f60198055007a007425f858100fa016e00e801f085100f602a801d006612fc02d842903e23bcc78886e9009a12cc007878507ea02c4212803c8067015400e842900b6015400e8033000600b40f886e90966003c1fa84250832107405880010dfe068a02dc055003a15fc2c0805b085200cc00181f10dd212cc00783f707ea109420c80b1017211f412e405b8b02015400e805b067601f61e8805280b709cc02d83d104e6056c02fc055003a12fc2c0801f803a007c12382531a02088c746405b80a6023429c4055814609cc78684251ee63e742fd817b083a307c2e5808f00aa05642ea911306550156026805380fa0152020cb57040203fa00ec05300820072029c0cd003900ee1358238803b160400e80bd00b50076064803b08da016c16c801d065204ec029401d85b200ec0648c1701ae12240c2805b18160c4404381a90caa09ac08f829d0bf211b40bc8273040e0ebc26f811d003a05cc8a2824f0ba2226402f8601166d035e02d80c900760cac236813b05b2014e889842100a5032660b805b002b119c00a405b8076305c1f0805b084a305c07687fd01ae05cc0528177026203240ef866e81db016c06b84670e79035e026817901da035a02dcc1707c201342c0808704f20984096803d021e013413c826704c2305c02d8d3d02760aa2096c04d04f2098406bc0870769005e1e8801681a7346406b812d01ae094c6578f4701a504b6124828f19ed035e1278cd681a745e46748d1709ce076c68784d5070e1f744318d131a3614a486f86c90d22161468a408d80ee02340e9812f00aa0572046c655011a1f7c1398fc9009a42e4889408d8b0201da01fc0d308ce00fc23480d2807f2c540468b011632034c03a822f007e01dc55680d700c2005406a40d7814e0232069c117011a2c540e380d3029604b458c91a301ad052e58a808d022e042c2328b18825b045c0468b151602009458d80310a661d5403b86510b021e5a039c073010102a684d84a70c220d02039c0a9025a29cc2128072825b0554096814b14f504b601280a912b20554038812c8297031c5388a7502aa02a44ac81bf010504b653a80a912b2182485e8717027205540df8f0880e701cc53740bb8a82101a054c0a908ce29ba054c15500ea29d405d818f02aa29c425487170272039c055815480e729d4538815512b201cc054848d026e29ea05dc6410c7618240128a7a815305544e6913d015229c2045c60f0e150226055818a804b009405d833f00ed009637a85eb004a1ca40018321063e123423281d5048609e406e82d8804b119403b84690dea17c488e848d001205cc0e080bb064a0bbc00080251f921f141a48107174a128c0ba80890296022c4ac40a9815204b20adc28b0205054e206909e827f13648b941378c763bda08cc56d04b5045609f811881a70634046403180e6120200ec6210511005623480b5002a061416c827901ba056200ac01500060c4c2c082090cd900560a9801d002a0b6421082a8802b056c41090350ee202d417781cb002a12cc25a8c2706e202e42c081b9022900562c080d30ee2309c81a80b9002a05a441080b505de072c08a81b9056a00c208ac609026e144415f40d3839640d441084c306e2473400e82d9016a0bbc20c80b90372041c09b401d816a0c9c16c8561003a1dc481a80d30846473429b80b904121e9200ec12f05b202d400e82a8811f160c0474025804a07240f0811483cb0d8c51241278a1643ba07ec12700c2029c07e41e1838a034205cc0010029006e00d80b883bf006c0f041d78036) (ReplayFast.packedGroup 6 0x2ac5578549206e1c4c05f80c5018e1bb4037806b080e15b4010400b801600b401789bc805b15142e1802b007e02ac60b850d005900fe00f800b007e12344df403f807e151401580ab001617fc024804d129e227439987390e621acc33a869d01ce013c1a9897a809f01940e785c30466425c42a822904c6098412a81f703d2087410981212322414c05a84ed12dd013601583530eae25ec397900d212d012600a800b136e178401f8545005602ac0bf800b003a143444e87390e620d8c33a86ef0e4e039c05d84090a7e01d41eb8597132604646fc403f801626f4005801f007e47141b18008807f26f401289be801700ac055801d002a00d4005803f009212344da40498a8a00ac0e38aaf06c60d7c38b8009130e1cb48e2889d136500fe0158031007e1c0c3888fc4807f00ac1dd8545145a071c3228fc502d63bdc74491850e26065406080c300da18442a8854f0d3a1bb40248409080e133c02683d70356113a005c545001500d622c8030801700ac055800a80430f5c047400b805600841b3836100150086018801500560084497879b0776102c0e386451f8a05ac77b91851d121c5438986110aa2153c0ca80c1018601b438286ed0812101c26783d7009a36c41ce83ad089e24ea015c0810056036401f806702c6045c07281990c8a129c38986ed015e151401a816b0eba1024267810506c226a4018403f807e121c089403f80560d9c06c402b805600be23280308057020407286450056002406f848d0226166c08b85410912019c2f0875b0c0500ae015848d022500ae040811701ca19142a2835f019e073c8e280df024e04341a98141024605c42c880e30912302c0bc836d0b5e019c2fc85e10056154c2aa812501e636c406e83ad027a07da016c2b91b4d002600f800900aa00b4017804f0c120094780803f0b76014a027c00900aa00bc055802d0b86013c029864100aa071c36e87150e2e1acc3a5813901ce03a4032819506d201f42d782f90546173a027c1c710ba013a004c0090a8a03c402b8051004a1824004802d0216028a02bc057001215142338a7c80af00242a280f1005a014401286090a16071c05482ef042a007a028d1290013014400480570c1200945494057805a015c7e287170e5a227202bc0f100a300b4004800b02ae0094304850d21dd00d604584b8801719140e38fc5230a48040558ef70e2a1c44389871d201e184430785530aa2153c74487090d3a1bb40c881950182030c036840708120e2c1e184cf0092013423c83ef10361bac33380350d1a0a1c005858e809b131c80e83ee809307640ee82548017133c1e1838b009200d4110825503ba0cc4005804d07de1b9c36a87250d9204fc2da8108809b11e421f873f027d0126375874507de04fc23c40358d3608c402b4009805a19141b385430092071c0268fc5230a480401a87150e261c5c80783530c22154c2a8854f099a1a14359869d0dda1cb400480ab026e020c20480c100da0f0c028805784420952028c64704610026030881d145229a400481cf01ba07dc44e81210c123c0441e91dd022e0bbc52e814507ba0b42026c35f00e50126016836701de150c88c8353205243bc38a871702c218442a985550d661cb407d812b06be037403981cf03ee048444e86091e0220f48ee814905de0544151910c805b007c01682ef00922a740268a2b00ae20f4028404d80922a7401682ef009a05342aa80c50eae0d4c39d872f14d6274c7ac8bff02e23d9c30b8a9680af012454e802d05de060c42e895f03a604bc1c186191fe2099c1a98a6b0aae01461b389d2809300b41778215004a21744af402d80ae01441dd80d3009a053403f81ef003e00b4374800f00f2182428680490a86021c3e54049805a11540248da71a6e37e405380710b2d01e603f86e9002207c425a80d3003e015c02883bb009a0534012832306322a744af82990a8601c41b38078810f0a0454e407f803e01fc0268a8d0a8a034c4af83230c12013431f850d062e297c44e90170e6501fe00f80d306fa0dfc00e804d029a015c0288071012a090454a808704ca098c0f18a8d00fe151408c9144812b05340df804d0aa619dc78486090cea009439c8c291539015e1e8805181a6035c540804d0a1e007c06480511a6e094c1278cb703de337a028c01f01922a04026850f029a005c14d8fc9029e060430480a517da015c04a879501ce01442ab867501621ce411f8a9481af2a0403a814c81a7035c069814d01b601c44af40db88ce053406b80d300ea2a0206bc3d1006103561e880d2819b165412b40c98236483205ec0030dfd00060008192817300040e640b78002121205ac00101d502c600080f681470004099409d8002215a047c0010341022600084c4810f000409440818002059203ec00114c101de000897c80df00044a8406b800226b2034c0011435017e00089ba80b700040804055800203e2029c00112c101360008a988083000449f403f80022a8201ec001131500ce0008a228063000403b402f80022a3a011c0011385007e0008080803b00040814015816e000600f80bd003a00cc0008015003e08242c080e0802b00740198001003e08241c68003002a00740008033003e082400182ef020d005600f80b5006600743c081d68003007c00080b5007e07ec00f8015000100261b18a888003))) (q (q (ReplayFast.packedGroup 5 0x6a00bc00d002e119c49e4017801a03440348459142e01c40038a1d002e035418f8025055e002200bc653001a001417782f703662772009c00504ed003601381cf002e00340c4400f854a3b02006c013001e000c5ff8619000a069417581970019005e00b8013001e000c5ff861b000a00ba00bc027039e005a007c027039e003c00bc1a70311003e0138429003a099400b800e8027004c01381cf031205c400a4013804e004c21481cf00c5004e0138009039e07c425984b5002e40d43d58295002603d2013c01d0046005600a8031000a21c47b988b6804300c406a800523250036050800c80330d840f2401780461642009c1b7012206dc15d8d42802314340194005802213ec02c820b000a023a008c005005a0052007c02106fe0df4007400b88ce002a007c03700760022006c11f0011001601e801d04d20014009809c800b00f400b80050dd2000c3ee8029003a09a400f85cb097e00341c1819b03a6003c36380470686006401a811e801f002c14f801f061e0044208848700620eec00740118ace1242007c00b01ea0f5c24780410bfe02e407e828506a23ebc79c8146801b00f400f80050dd207cc25984b1003a099c1c0800d0406009c08f400d803e0e04613804a800b00f43ee8029003a099c134801f002e172c006800f002200141bf8381037600e437f820d023e12ec456834c807312fc00e801f06d2002c42e811f024605f40da4005807a0044007800d0fba00741338269003e172c01c800b007e081400281f10966010c16d816d07ee0df424188108087007413484bf008e2172002c00f023e07b41718004807f1bfc106811f097613e412b8f3b07ed00e600b836903a602f41c14029807a005c01f84c90016172c00f81cf0706185c81d8635107a03d425f8e45003a099c1eb818908fe057c01c84b303e207cc14f811f001a00a41a6808d0776010405b804300920ac45b940498942070c38984030dda3c2c2038585048e3a2a021cb5316ae2d7c2f181c308f5010607a84550b8e01743e58eef1dae01ec7db403f803e073c00e8269013e0dfc05e82dd0136062201ec03d0b9610a201ec099182e06148f481870042007c1bf80ac806b194c88180cc805b36c400e402380463d1402181ef0962048c016889103d605bc059820d0686024c311802f84de0072016c023013e010c5ff861702a5008e01884670062119401a8021182e05c40e78179005a048c08f8683004607da016c00900460a7c2f3832905ae06b2015c2630039008e00e80dd0029008615582c90011002e08b800b0042008c246800b0042008c020835d007a0d442088076804300ac005805f038e) (ReplayFast.packedGroup 3 0x8c0008021000a2212001c00906fe0df40018339005601141628811026a19b2007c0230822002c14f8017001e0df4194802b0599005e14f801d0056099400b82bb012d005e1bf82ac8017022400284bf01ea10a4001801d001221c41b080190b36002a00ac0150039002e0658943082a2852003c01706ce001c005846508ce26f2005c007002e00141e8801b014e0d84038800b0012008c0d780030002167a00dc111004a0212005c35115ee009457c40078016005c22c800d07a20d9c00d8115000e021420883510285001e187850d0c7e0d8403880070012035478b83111589006e02d836100e20c3c00480d50006)) (q (ReplayFast.packedGroup 1 0x4a001c465002a10440068003023e00242f3836100323c440d883630021000e0068007002a008c2328411001611641e88335001e002409182930006) (ReplayFast.packedGroup 0 0x7c0188467002a000c01183d10002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25129 : (runProg 6 (evenMask 217) (s25129,get4 s25129 0) p25129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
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
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h30 h84 h86 h88 h94 h102 h104 h106 h108 h110 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u108 (R u104 Z2491 104) 108) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25129 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4332,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z926 20),(R Z5153 u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1943,Z6182,Z1943,Z1943⟩,⟨(R u30 Z3195 30),Z7176,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R Z190 u84 84),Z4580,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1235,(R Z5547 u112 112),Z1235,Z1235⟩,⟨(R u110 Z2331 110),Z6619,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3420,(R (R Z7451 u98 98) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z411 1),Z4824,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1407,(R Z5708 u102 102),Z1407,Z1407⟩,⟨(R u20 Z2654 20),(R Z6791 u118 118),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3706⟩,⟨⟨(R u30 Z688 30),Z5002,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u88 Z1652 88),Z5962,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6965 u105 105),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4392,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z986 20),Z5190,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z2010 104),Z6244,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3253 127),(R Z7232 u105 105),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4680 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u30 Z1293 30),Z5585,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R Z6711 u118 118) u122 122),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3539,(R (R Z7596 u98 98) u122 122),Z3539,Z3539⟩⟩,⟨⟨Z512,(R (R Z4872 u102 102) u112 112),Z512,Z512⟩,⟨Z1436,(R Z5747 u112 112),Z1436,Z1436⟩,⟨(R Z2697 u84 84),(R Z6845 u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3767⟩,⟨⟨(R u79 Z745 79),(R (R Z5025 u102 102) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1782,(R Z6008 u105 105),Z1782,Z1782⟩,⟨(R Z2989 u42 42),(R Z7014 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4464,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R Z5475 u102 102),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨(R Z2104 u42 42),Z6416,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3270 63),Z7304,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4738,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z5628 u112 112),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u113 Z2533 113),(R Z6733 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3617,(R (R Z7687 u118 118) u122 122),Z3617,Z3617⟩⟩,⟨⟨Z567,Z4919,Z567,Z567⟩,⟨(R Z1496 u94 94),Z5786,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2767,(R Z6886 u74 74),Z2767,Z2767⟩,Z3847⟩,⟨⟨(R u15 Z764 15),Z5054,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1828,(R Z6063 u98 98),Z1828,Z1828⟩,⟨Z3068,(R (R Z7058 u74 74) u98 98),Z3068,Z3068⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4522,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),Z5518,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2277 108),(R Z6558 u98 98),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3323,Z7374,Z3323,Z3323⟩⟩,⟨⟨Z353,Z4758,Z353,Z353⟩,⟨Z1381,(R Z5668 u112 112),Z1381,Z1381⟩,⟨Z2594,(R Z6762 u118 118),Z2594,Z2594⟩,⟨Z3656,(R Z7794 u118 118),Z3656,Z3656⟩⟩,⟨⟨(R u15 Z621 15),Z4976,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u30 (R u22 Z1517 22) 30),(R Z5824 u112 112),(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R u127 Z2840 127),(R Z6915 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5125,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1886,(R Z6124 u74 74),Z1886,Z1886⟩,⟨(R u63 Z3127 63),(R (R Z7129 u74 74) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4360,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z965 u84 84),(R Z5159 u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z6196 u98 98),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u63 Z3234 63),Z7185,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z194,(R Z4592 u102 102),Z194,Z194⟩,⟨Z1259,(R Z5551 u102 102),Z1259,Z1259⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6627 u122 122),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3452,(R Z7466 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z429,Z4837,Z429,Z429⟩,⟨(R u20 Z1411 20),Z5714,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u20 Z2662 20),Z6815,(R u20 Z2662 20),(R u20 Z2662 20)⟩,Z3733⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z5008 u112 112),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5968,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2926 49),(R Z6972 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z4006⟩⟩,⟨⟨⟨Z35,Z4412,Z35,Z35⟩,⟨Z1023,(R Z5422 u102 102),Z1023,Z1023⟩,⟨(R u104 Z2066 104),(R Z6272 u105 105),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3257 127),(R Z7248 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z262,(R Z4696 u112 112),Z262,Z262⟩,⟨Z1298,Z5595,Z1298,Z1298⟩,⟨(R (R Z2479 u40 40) u44 44),Z6715,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3553,(R Z7630 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z531 15),(R Z4898 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1444 u84 84),Z5751,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2706 49),(R Z6854 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3793⟩,⟨⟨(R u79 Z749 79),Z5030,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,(R Z6023 u118 118),Z1789,Z1789⟩,⟨(R u63 Z3019 63),(R Z7035 u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4472,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 (R u22 Z1085 22) 30),(R Z5484 u112 112),(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨Z2204,(R Z6448 u122 122),Z2204,Z2204⟩,⟨(R u63 Z3274 63),(R Z7330 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4742 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),Z5644,(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2540 113),(R Z6739 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3632,(R (R Z7740 u98 98) u122 122),Z3632,Z3632⟩⟩,⟨⟨(R Z589 u44 44),(R Z4957 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u30 Z1503 30),(R (R Z5792 u102 102) u112 112),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u22 Z2773 22),(R Z6892 u74 74),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3858⟩,⟨⟨(R u15 Z768 15),(R Z5098 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6071,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z3092 u44 44),(R Z7079 u74 74),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4136⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4540 u112 112),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u88 Z1162 88),(R Z5523 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6564 u98 98) u118 118),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3327,(R (R Z7387 u105 105) u122 122),Z3327,Z3327⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4767,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1390,(R Z5675 u102 102),Z1390,Z1390⟩,⟨(R u49 Z2610 49),Z6767,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3668,(R Z7815 u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z633 15),(R Z4982 u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5836,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2849 127),(R Z6922 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3902⟩,⟨⟨Z864,(R Z5134 u112 112),Z864,Z864⟩,⟨Z1893,(R Z6136 u74 74),Z1893,Z1893⟩,⟨(R u63 Z3140 63),(R (R (R Z7136 u74 74) u98 98) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4370,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z972 20),(R Z5164 u102 102),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1998 u40 40),Z6203,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3241 63),(R Z7192 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4617 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1265,(R Z5557 u102 102),Z1265,Z1265⟩,⟨Z2401,(R (R Z6667 u105 105) u118 118),Z2401,Z2401⟩,⟨Z3467,(R (R Z7488 u118 118) u122 122),Z3467,Z3467⟩⟩,⟨⟨Z470,Z4847,Z470,Z470⟩,⟨Z1421,(R Z5719 u102 102),Z1421,Z1421⟩,⟨(R u20 Z2667 20),Z6820,(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3758⟩,⟨⟨(R u15 Z732 15),(R Z5012 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5992 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2953 113),(R Z6981 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4424,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,Z5440,Z1049,Z1049⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6292 u122 122),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3261 127),Z7262,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z269,(R Z4716 u112 112),Z269,Z269⟩,⟨Z1302,(R Z5608 u102 102),Z1302,Z1302⟩,⟨(R u113 Z2525 113),(R Z6721 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3572,(R Z7649 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z545 79),Z4907,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u30 Z1452 30),(R (R Z5757 u102 102) u112 112),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2739 113),(R Z6871 u105 105),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3827⟩,⟨⟨(R u79 Z753 79),Z5042,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1812,(R Z6028 u122 122),Z1812,Z1812⟩,⟨(R u63 Z3037 63),(R Z7040 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4500 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1095 22),(R Z5504 u112 112),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 Z2223 108),Z6482,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3295 127),(R Z7341 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4747 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,Z5651,Z1364,Z1364⟩,⟨(R u49 Z2545 49),(R (R Z6747 u74 74) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3639,(R (R Z7747 u98 98) u122 122),Z3639,Z3639⟩⟩,⟨⟨(R u108 Z600 108),Z4963,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u30 (R u22 Z1508 22) 30),(R Z5804 u102 102),(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R u63 Z2811 63),(R (R Z6900 u74 74) u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3864⟩,⟨⟨(R u79 Z789 79),(R Z5106 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6091,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R Z3097 u44 44),(R (R Z7097 u74 74) u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4144⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4552,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 Z1216 88),(R Z5533 u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2313,(R Z6580 u105 105),Z2313,Z2313⟩,⟨Z3394,(R Z7413 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u88 Z385 88),Z4813,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u20 Z1396 20),(R Z5679 u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2624 113),(R Z6777 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3680,(R (R Z7852 u118 118) u122 122),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z647 79),Z4988,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5870 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2859,Z6933,Z2859,Z2859⟩,(R Z3938 u102 102)⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z5138,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1918 u102 102),(R (R Z6148 u74 74) u105 105),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3154 127),(R (R Z7144 u74 74) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z979 20),Z5185,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2004 104),(R Z6230 u122 122),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3249 127),(R Z7201 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4636 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1285,(R Z5581 u112 112),Z1285,Z1285⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6703 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3517,(R Z7589 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R Z482 u42 42),Z4857,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1427,(R Z5723 u102 102),Z1427,Z1427⟩,⟨Z2684,(R Z6827 u118 118),Z2684,Z2684⟩,Z3762⟩,⟨⟨(R u15 Z741 15),Z5020,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1736 u42 42),Z5999,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2976,(R (R Z7000 u98 98) u122 122),Z2976,Z2976⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4448,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1071 u86 86),(R Z5464 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2095,Z6340,Z2095,Z2095⟩,⟨(R u63 Z3266 63),(R Z7290 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4732,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u30 Z1306 30),(R (R Z5621 u102 102) u112 112),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u113 Z2529 113),(R Z6729 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3589,(R Z7665 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z556 79),(R Z4912 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R Z5775 u112 112),Z1492,Z1492⟩,⟨(R Z2750 u118 118),(R Z6882 u122 122),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3831⟩,⟨⟨(R u15 Z760 15),Z5048,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,Z6036,Z1817,Z1817⟩,⟨(R u127 Z3057 127),(R Z7050 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4108 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4510,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,Z5510,Z1141,Z1141⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6536 u98 98),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3317,(R Z7359 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z343 79),Z4753,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,Z5660,Z1371,Z1371⟩,⟨(R u49 Z2549 49),(R Z6754 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3645,(R (R Z7767 u98 98) u122 122),Z3645,Z3645⟩⟩,⟨⟨(R u108 Z610 108),Z4968,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u30 Z1512 30),(R (R Z5813 u102 102) u112 112),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u63 Z2821 63),(R Z6907 u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5116,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1873,(R Z6100 u122 122),Z1873,Z1873⟩,⟨(R u108 Z3116 108),(R Z7115 u74 74),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4153 u102 102)⟩⟩,⟨⟨⟨Z163,Z4572,Z163,Z163⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5540,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2318 u46 46),(R Z6599 u122 122),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3410,(R Z7432 u118 118),Z3410,Z3410⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4817 u102 102),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u20 Z1403 20),(R Z5704 u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2635 113),(R Z6783 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3686⟩,⟨⟨(R u79 Z659 79),(R Z4993 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,Z5955,Z1606,Z1606⟩,⟨(R (R Z2883 u24 24) u40 40),Z6943,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3976⟩,⟨⟨Z917,Z5145,Z917,Z917⟩,⟨Z1923,(R (R Z6166 u74 74) u122 122),Z1923,Z1923⟩,⟨(R u127 Z3165 127),(R (R Z7170 u74 74) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4336 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z960,Z5155,Z960,Z960⟩,⟨(R (R Z1945 u40 40) u46 46),Z6186,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R Z3198 u46 46),(R Z7178 u98 98),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z191 u84 84),Z4581,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1236,Z5548,Z1236,Z1236⟩,⟨Z2341,Z6620,Z2341,Z2341⟩,⟨Z3432,Z7458,Z3432,Z3432⟩⟩,⟨⟨(R u1 Z414 1),Z4825,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1408 20),Z5709,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2655,(R Z6792 u122 122),Z2655,Z2655⟩,Z3716⟩,⟨⟨(R Z693 u46 46),(R Z5003 u102 102),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1655 u94 94),Z5963,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6968,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4400,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z990 20),Z5191,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2029,Z6248,Z2029,Z2029⟩,⟨(R u127 Z3254 127),Z7235,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4684,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1294 30),Z5586,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R Z6712 u118 118) u122 122),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3540,Z7602,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z513 15),(R Z4874 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1439,(R Z5748 u112 112),Z1439,Z1439⟩,⟨(R Z2698 u84 84),(R (R Z6846 u98 98) u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3771⟩,⟨⟨(R u79 Z746 79),(R Z5026 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,Z6019,Z1786,Z1786⟩,⟨(R Z2990 u42 42),(R Z7015 u122 122),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4466,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1082 22),(R (R Z5477 u102 102) u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2107 u42 42),(R Z6428 u105 105),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3271 63),(R Z7305 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4739,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5629,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u113 Z2534 113),(R Z6735 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3618,(R Z7733 u98 98),Z3618,Z3618⟩⟩,⟨⟨Z579,Z4920,Z579,Z579⟩,⟨(R Z1497 u94 94),Z5787,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u22 Z2768 22),(R Z6888 u74 74),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3848⟩,⟨⟨(R u15 Z765 15),Z5055,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1834,(R Z6064 u98 98),Z1834,Z1834⟩,⟨Z3071,(R (R Z7066 u74 74) u118 118),Z3071,Z3071⟩,Z4130⟩⟩,⟨⟨⟨Z139,Z4524,Z139,Z139⟩,⟨(R u88 Z1158 88),Z5519,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2278 108),(R Z6560 u98 98),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3324,(R Z7375 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z374 u24 24),(R Z4759 u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1382,Z5669,Z1382,Z1382⟩,⟨(R u49 Z2595 49),(R Z6763 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3661,(R Z7795 u122 122),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z622 15),Z4977,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u30 (R u22 Z1518 22) 30),(R Z5832 u112 112),(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨(R u127 Z2841 127),Z6917,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5127,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1887,(R (R Z6131 u74 74) u98 98),Z1887,Z1887⟩,⟨(R u63 Z3128 63),(R (R (R Z7131 u74 74) u98 98) u105 105),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4364,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R Z5161 u102 102) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z6198,Z1977,Z1977⟩,⟨(R u63 Z3235 63),(R Z7186 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4600 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1260,(R Z5553 u102 102),Z1260,Z1260⟩,⟨(R u110 Z2384 110),(R Z6628 u122 122),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3460,(R (R Z7477 u105 105) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z446 65),Z4838,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1412 20),Z5715,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2664,(R Z6816 u118 118),Z2664,Z2664⟩,Z3735⟩,⟨⟨(R u15 Z727 15),Z5009,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5970,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2927 49),Z6974,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4418,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1025 22),(R Z5427 u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2075 104),Z6284,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3258 127),(R Z7249 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4704,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u30 Z1299 30),Z5598,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u49 Z2511 49),Z6716,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3559,(R (R Z7632 u118 118) u122 122),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z539 79),(R Z4899 u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1445 u84 84),Z5752,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2707 49),(R Z6855 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3813⟩,⟨⟨(R u79 Z750 79),(R Z5032 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,(R Z6024 u118 118),Z1791,Z1791⟩,⟨(R u63 Z3023 63),(R (R Z7036 u118 118) u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4476,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1086 22),Z5486,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2212 u44 44),(R Z6456 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3291 127),(R Z7333 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4743,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1341,(R Z5647 u112 112),Z1341,Z1341⟩,⟨(R u49 Z2542 49),(R Z6740 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3633,(R (R Z7742 u98 98) u105 105),Z3633,Z3633⟩⟩,⟨⟨(R Z590 u44 44),Z4958,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u30 (R u22 Z1505 22) 30),(R Z5794 u102 102),(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨Z2774,(R Z6893 u74 74),Z2774,Z2774⟩,Z3860⟩,⟨⟨(R u79 Z785 79),Z5103,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z1850 104),(R Z6079 u105 105),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z3094 u44 44),(R (R Z7080 u74 74) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4138⟩⟩,⟨⟨⟨Z150,Z4544,Z150,Z150⟩,⟨Z1168,(R Z5528 u112 112),Z1168,Z1168⟩,⟨(R u108 Z2288 108),(R (R Z6567 u98 98) u122 122),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3352,(R Z7395 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4799,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1392,(R (R Z5676 u102 102) u112 112),Z1392,Z1392⟩,⟨(R u113 Z2621 113),(R Z6769 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3670,(R Z7816 u122 122),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z634 15),Z4983,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5863 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2850 127),Z6929,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3918⟩,⟨⟨(R u22 (R u20 Z875 20) 22),Z5135,(R u22 (R u20 Z875 20) 22),(R u22 (R u20 Z875 20) 22)⟩,⟨Z1894,(R Z6139 u74 74),Z1894,Z1894⟩,⟨(R u127 Z3151 127),(R Z7137 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z973 20),(R Z5168 u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1999 u40 40),(R Z6212 u105 105),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3243 63),Z7193,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4620 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1268,(R Z5558 u102 102),Z1268,Z1268⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6668 u105 105) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3508,(R Z7568 u98 98),Z3508,Z3508⟩⟩,⟨⟨Z471,Z4849,Z471,Z471⟩,⟨Z1423,(R Z5720 u102 102),Z1423,Z1423⟩,⟨Z2668,Z6821,Z2668,Z2668⟩,Z3759⟩,⟨⟨(R u15 Z733 15),(R Z5017 u112 112),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1724,Z5994,Z1724,Z1724⟩,⟨(R u113 Z2956 113),(R Z6992 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4432,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,(R Z5445 u102 102),Z1063,Z1063⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6298,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3263 127),(R Z7263 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4720 u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1303,Z5614,Z1303,Z1303⟩,⟨(R u113 Z2526 113),Z6722,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3575,(R (R Z7650 u98 98) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z550 79),Z4908,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1473,(R Z5758 u102 102),Z1473,Z1473⟩,⟨(R u113 Z2743 113),(R (R Z6872 u105 105) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3828⟩,⟨⟨(R u79 Z754 79),Z5045,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1813,(R Z6031 u74 74),Z1813,Z1813⟩,⟨(R u127 Z3049 127),(R Z7041 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4502,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u30 (R u22 Z1096 22) 30),(R Z5505 u112 112),(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨(R u108 Z2224 108),Z6484,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3297 127),(R Z7342 u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4748,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,Z5653,Z1366,Z1366⟩,⟨(R u49 Z2546 49),Z6748,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3641,(R (R Z7756 u98 98) u105 105),Z3641,Z3641⟩⟩,⟨⟨(R u108 Z601 108),Z4964,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u30 (R u22 Z1509 22) 30),(R Z5809 u102 102),(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R u63 Z2814 63),Z6901,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3866⟩,⟨⟨(R u79 Z790 79),(R Z5111 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z1863 104),Z6092,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u108 Z3105 108),(R Z7104 u74 74),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4146⟩⟩,⟨⟨⟨Z159,(R Z4556 u102 102),Z159,Z159⟩,⟨(R u88 Z1217 88),Z5534,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2314,Z6592,Z2314,Z2314⟩,⟨Z3395,Z7420,Z3395,Z3395⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4814,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u20 Z1399 20),Z5684,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2632 113),(R Z6778 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3682⟩,⟨⟨(R u79 Z648 79),Z4989,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5871 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2880 u40 40),Z6934,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3950⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5139 u102 102),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1919 u102 102),(R Z6160 u74 74),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3162 127),(R Z7149 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z980 20),(R Z5187 u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z2006 104),(R Z6231 u122 122),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3250 127),(R Z7217 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4644,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,(R Z5582 u112 112),Z1286,Z1286⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6704 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3525,(R (R Z7591 u98 98) u105 105),Z3525,Z3525⟩⟩,⟨⟨(R Z483 u42 42),(R Z4859 u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1430,(R Z5724 u102 102),Z1430,Z1430⟩,⟨Z2687,(R Z6828 u122 122),Z2687,Z2687⟩,Z3763⟩,⟨⟨(R u79 Z742 79),(R Z5021 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1737 u42 42),Z6000,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2978,Z7006,Z2978,Z2978⟩,Z4049⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4452,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),Z5470,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2096,(R Z6347 u122 122),Z2096,Z2096⟩,⟨(R u63 Z3267 63),(R Z7291 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4733,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u30 Z1307 30),(R Z5622 u102 102),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u113 Z2530 113),(R Z6730 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3613,(R Z7675 u105 105),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z557 79),Z4915,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,(R Z5783 u112 112),Z1493,Z1493⟩,⟨Z2761,(R (R Z6883 u118 118) u122 122),Z2761,Z2761⟩,Z3832⟩,⟨⟨(R u15 Z761 15),(R Z5051 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1818,Z6038,Z1818,Z1818⟩,⟨(R u127 Z3061 127),(R (R Z7052 u74 74) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4512,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1151 u24 24),Z5511,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6537 u98 98),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3318,(R (R Z7360 u98 98) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z344 79),Z4754,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,Z5661,Z1375,Z1375⟩,⟨(R u49 Z2551 49),Z6755,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3647,(R (R (R Z7768 u98 98) u118 118) u122 122),Z3647,Z3647⟩⟩,⟨⟨(R u108 Z611 108),Z4969,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u30 Z1513 30),(R Z5814 u102 102),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u63 Z2826 63),Z6908,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5118 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1874,(R Z6104 u74 74),Z1874,Z1874⟩,⟨(R u108 Z3117 108),(R (R Z7116 u74 74) u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4154 u102 102)⟩⟩,⟨⟨⟨Z176,(R Z4573 u112 112),Z176,Z176⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5541,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2319 u46 46),(R Z6600 u122 122),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3412,(R Z7433 u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4818,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1404,Z5705,Z1404,Z1404⟩,⟨(R u113 Z2636 113),Z6784,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3697⟩,⟨⟨(R u79 Z660 79),(R Z4998 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),Z5956,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6944 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3978⟩,⟨⟨(R u20 Z922 20),Z5146,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1930,(R (R Z6168 u74 74) u122 122),Z1930,Z1930⟩,⟨(R u127 Z3166 127),(R (R Z7171 u74 74) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4348,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z961,Z5156,Z961,Z961⟩,⟨(R (R Z1946 u40 40) u46 46),Z6188,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),Z7179,(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R Z192 u84 84),Z4584,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1251,Z5549,Z1251,Z1251⟩,⟨(R Z2347 u105 105),(R Z6623 u118 118),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3434,(R Z7459 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z415 1),Z4826,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1409 20),Z5711,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u20 Z2656 20),(R Z6808 u98 98),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3719⟩,⟨⟨(R u110 Z706 110),Z5004,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1659,Z5964,Z1659,Z1659⟩,⟨(R u49 Z2920 49),(R Z6969 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4404,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 Z991 20) u24 24),Z5192,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R u104 Z2062 104),(R Z6256 u98 98),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3255 127),(R Z7236 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z247,Z4688,Z247,Z247⟩,⟨(R u30 Z1295 30),(R Z5589 u102 102),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6713 u74 74),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3542,(R Z7606 u105 105),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z518 15),(R Z4875 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1441 u84 84),(R Z5749 u112 112),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R Z2699 u84 84),(R (R Z6847 u98 98) u122 122),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3773⟩,⟨⟨(R u79 Z747 79),(R Z5027 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,Z6020,Z1787,Z1787⟩,⟨(R Z2991 u42 42),(R (R Z7025 u105 105) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z4072⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4468,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u22 Z1083 22),(R Z5479 u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2108 u42 42),Z6438,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3272 63),(R Z7322 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4740,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z5639 u112 112),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2535 113),(R Z6736 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3619,(R (R Z7735 u98 98) u105 105),Z3619,Z3619⟩⟩,⟨⟨Z586,Z4953,Z586,Z586⟩,⟨(R u30 Z1501 30),Z5788,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u22 Z2769 22),(R Z6889 u74 74),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3849⟩,⟨⟨(R u15 Z766 15),Z5056,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6067,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z3073,(R (R Z7067 u74 74) u122 122),Z3073,Z3073⟩,Z4132⟩⟩,⟨⟨⟨Z141,Z4536,Z141,Z141⟩,⟨(R u88 Z1159 88),Z5521,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6562 u98 98) u118 118),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3325,(R Z7376 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R Z375 u40 40),(R Z4764 u112 112),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1388,Z5670,Z1388,Z1388⟩,⟨(R u49 Z2597 49),Z6764,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3665,(R Z7805 u105 105),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z631 15),Z4980,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u30 Z1519 30),(R Z5833 u112 112),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u127 Z2846 127),Z6919,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3894⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5128,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1891,(R (R Z6132 u74 74) u98 98),Z1891,Z1891⟩,⟨(R u63 Z3136 63),(R (R Z7134 u74 74) u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4174 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4366,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R Z5162 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1990,Z6200,Z1990,Z1990⟩,⟨(R u63 Z3237 63),(R Z7187 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4608 u102 102) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1262,(R (R Z5555 u102 102) u112 112),Z1262,Z1262⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6663 u105 105),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3463,(R Z7486 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z449 65),Z4839,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,Z5716,Z1413,Z1413⟩,⟨(R u20 Z2665 20),(R Z6817 u122 122),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3739⟩,⟨⟨(R u15 Z728 15),Z5010,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5984,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2932 49),Z6979,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4420,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1026 22),Z5429,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6286 u118 118),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u127 Z3259 127),(R Z7254 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u22 Z266 22),Z4708,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨(R u30 Z1300 30),(R Z5599 u102 102),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u49 Z2518 49),Z6718,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3560,(R Z7643 u98 98),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z543 79),(R Z4900 u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1446 u84 84),(R Z5755 u102 102),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2712 49),Z6860,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3823⟩,⟨⟨(R u79 Z751 79),Z5033,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,(R Z6026 u122 122),Z1796,Z1796⟩,⟨(R u63 Z3024 63),(R Z7037 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4478 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 (R u22 Z1093 22) 30),(R Z5499 u112 112),(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨(R Z2214 u44 44),Z6460,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3292 127),Z7334,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4745,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1362,(R Z5648 u112 112),Z1362,Z1362⟩,⟨(R u49 Z2543 49),(R Z6745 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3635,(R Z7745 u98 98),Z3635,Z3635⟩⟩,⟨⟨(R Z591 u44 44),Z4961,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u30 Z1506 30),(R Z5795 u102 102),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2806,(R Z6898 u74 74),Z2806,Z2806⟩,Z3861⟩,⟨⟨(R u79 Z786 79),Z5104,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z1852 108),(R Z6080 u105 105),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z3095 u44 44),(R (R Z7081 u74 74) u122 122),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4140⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4546,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1174,Z5530,Z1174,Z1174⟩,⟨(R (R u108 Z2293 108) u112 112),(R (R Z6568 u98 98) u122 122),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3380,(R Z7396 u122 122),Z3380,Z3380⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4801,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1393,(R Z5677 u102 102),Z1393,Z1393⟩,⟨(R u113 Z2622 113),Z6770,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3672,(R (R Z7817 u118 118) u122 122),Z3672,Z3672⟩⟩,⟨⟨(R u79 Z645 79),Z4986,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5864 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2852 127),(R Z6930 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3922⟩,⟨⟨Z910,Z5136,Z910,Z910⟩,⟨Z1896,(R Z6140 u74 74),Z1896,Z1896⟩,⟨(R u127 Z3152 127),(R (R Z7139 u74 74) u105 105),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4374,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z974 20),Z5171,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2001 u40 40),Z6222,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3247 63),Z7199,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4628,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1282,(R Z5562 u112 112),Z1282,Z1282⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6672 u105 105) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3510,(R Z7577 u122 122),Z3510,Z3510⟩⟩,⟨⟨Z473,(R Z4850 u102 102),Z473,Z473⟩,⟨Z1424,(R (R Z5721 u102 102) u112 112),Z1424,Z1424⟩,⟨Z2678,(R Z6823 u105 105),Z2678,Z2678⟩,Z3760⟩,⟨⟨(R u15 Z735 15),Z5018,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1733 u42 42),Z5996,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2966,(R Z6998 u98 98),Z2966,Z2966⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4436 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,(R Z5450 u112 112),Z1064,Z1064⟩,⟨(R (R u104 Z2081 104) u112 112),Z6314,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3264,Z7269,Z3264,Z3264⟩⟩,⟨⟨(R Z295 u102 102),Z4724,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1304,Z5615,Z1304,Z1304⟩,⟨(R u113 Z2527 113),Z6723,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3577,Z7657,Z3577,Z3577⟩⟩,⟨⟨(R u79 Z551 79),Z4910,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R Z5759 u102 102),Z1490,Z1490⟩,⟨(R u113 Z2744 113),(R (R Z6873 u105 105) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3829⟩,⟨⟨(R u79 Z757 79),Z5046,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,(R Z6032 u74 74),Z1814,Z1814⟩,⟨(R u127 Z3050 127),(R Z7045 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u22 Z1099 22) u24 24),Z5506,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2235,(R Z6486 u118 118),Z2235,Z2235⟩,⟨(R u127 Z3299 127),(R Z7353 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4749,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R Z5654 u102 102),Z1369,Z1369⟩,⟨(R u49 Z2547 49),Z6749,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3642,(R (R (R Z7757 u98 98) u105 105) u118 118),Z3642,Z3642⟩⟩,⟨⟨Z608,Z4965,Z608,Z608⟩,⟨(R u30 Z1510 30),(R (R Z5811 u102 102) u112 112),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u63 Z2815 63),Z6902,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3868⟩,⟨⟨(R u79 Z792 79),Z5113,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 Z1864 108),(R Z6095 u118 118),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u108 Z3107 108),(R (R Z7105 u74 74) u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4148⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4560,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1218 88),(R Z5538 u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2316 u46 46),(R Z6594 u118 118),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3397,(R Z7421 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u88 Z391 88),Z4815,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1401,(R Z5702 u112 112),Z1401,Z1401⟩,⟨(R u113 Z2633 113),Z6780,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3683⟩,⟨⟨(R u79 Z656 79),Z4991,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5872,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2881 u24 24),(R Z6936 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3954⟩,⟨⟨(R Z914 u84 84),Z5140,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1920 u102 102),(R (R Z6162 u74 74) u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3163 127),(R (R Z7150 u74 74) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4387 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z984 20),(R Z5188 u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 Z2007 104),(R Z6232 u122 122),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3251 127),Z7224,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4648,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,(R Z5583 u112 112),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6707 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3528,(R Z7594 u98 98),Z3528,Z3528⟩⟩,⟨⟨(R Z484 u42 42),(R Z4864 u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1432,Z5730,Z1432,Z1432⟩,⟨(R Z2695 u84 84),(R Z6840 u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3764⟩,⟨⟨(R u79 Z743 79),(R Z5023 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z6006 u105 105),Z1765,Z1765⟩,⟨Z2980,(R Z7007 u118 118),Z2980,Z2980⟩,Z4050⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4456 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u86 86),Z5471,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2099,(R Z6348 u122 122),Z2099,Z2099⟩,⟨(R u63 Z3268 63),(R (R Z7292 u118 118) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4736,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1308,(R Z5623 u102 102),Z1308,Z1308⟩,⟨(R u113 Z2531 113),(R Z6731 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3614,(R Z7685 u118 118),Z3614,Z3614⟩⟩,⟨⟨Z562,(R Z4917 u112 112),Z562,Z562⟩,⟨(R Z1494 u94 94),(R Z5784 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u22 Z2763 22),(R Z6884 u74 74),(R u22 Z2763 22),(R u22 Z2763 22)⟩,Z3837⟩,⟨⟨(R u15 Z762 15),(R Z5052 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1821,Z6039,Z1821,Z1821⟩,⟨(R u127 Z3062 127),(R Z7053 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4518 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),(R Z5512 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6547 u98 98) u105 105),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3319,(R (R Z7361 u98 98) u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z346 79),Z4755,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,Z5662,Z1376,Z1376⟩,⟨(R u113 Z2571 113),Z6756,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3649,(R Z7770 u105 105),Z3649,Z3649⟩⟩,⟨⟨(R Z612 u74 74),(R Z4970 u102 102),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u30 (R u22 Z1514 22) 30),(R Z5815 u102 102),(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R u127 Z2834 127),Z6909,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5123 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1875,(R Z6108 u74 74),Z1875,Z1875⟩,⟨(R Z3119 u122 122),(R (R Z7117 u74 74) u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4575 u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5542 u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u110 Z2329 110),(R Z6607 u105 105),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3417,(R Z7444 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4822 u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u20 Z1405 20),Z5706,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2645,Z6785,Z2645,Z2645⟩,Z3699⟩,⟨⟨Z669,Z4999,Z669,Z669⟩,⟨(R u88 Z1649 88),(R Z5959 u74 74),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6945 u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3980⟩,⟨⟨(R u20 Z923 20),Z5147,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1931,Z6172,Z1931,Z1931⟩,⟨Z3175,(R (R (R Z7172 u74 74) u118 118) u122 122),Z3175,Z3175⟩,Z4324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4356 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R Z5157 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6194 u98 98),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u63 Z3233 63),Z7180,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z193 u84 84),Z4588,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1254,Z5550,Z1254,Z1254⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6624 u118 118),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3437,(R Z7460 u122 122),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z426 1),Z4836,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1410,(R Z5713 u112 112),Z1410,Z1410⟩,⟨Z2661,(R Z6812 u105 105),Z2661,Z2661⟩,Z3722⟩,⟨⟨(R u110 Z712 110),Z5006,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5967,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2921 49),(R Z6970 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4408 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u20 Z992 20) u24 24),Z5421,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R u104 Z2063 104),Z6260,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3256 127),(R Z7237 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4692,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1297,(R Z5594 u112 112),Z1297,Z1297⟩,⟨(R (R Z2478 u40 40) u46 46),Z6714,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3543,(R (R Z7621 u105 105) u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z519 15),Z4892,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1442 u84 84),Z5750,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2700,Z6853,Z2700,Z2700⟩,Z3774⟩,⟨⟨(R u79 Z748 79),(R Z5028 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,(R Z6022 u118 118),Z1788,Z1788⟩,⟨Z3018,(R Z7034 u118 118),Z3018,Z3018⟩,Z4074⟩⟩,⟨⟨⟨Z88,Z4470,Z88,Z88⟩,⟨(R u30 (R u22 Z1084 22) 30),(R Z5480 u102 102),(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨Z2189,(R Z6442 u118 118),Z2189,Z2189⟩,⟨(R u63 Z3273 63),Z7329,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4741,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z5643 u112 112),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2537 113),(R (R Z6738 u74 74) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3620,(R (R Z7739 u98 98) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R Z588 u44 44),Z4956,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u30 (R u22 Z1502 22) 30),(R Z5790 u102 102),(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R u22 Z2772 22),(R (R Z6891 u74 74) u98 98),(R u22 Z2772 22),(R u22 Z2772 22)⟩,Z3854⟩,⟨⟨(R u15 Z767 15),(R Z5093 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6068,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z3086,(R Z7070 u74 74),Z3086,Z3086⟩,Z4134⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4538 u112 112),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u88 Z1161 88),Z5522,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6563 u98 98) u118 118),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3326,(R Z7385 u105 105),Z3326,Z3326⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4766,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1389,Z5671,Z1389,Z1389⟩,⟨(R u49 Z2598 49),Z6766,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3666,(R (R Z7806 u105 105) u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z632 15),Z4981,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u30 (R u22 Z1520 22) 30),Z5835,(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R u127 Z2847 127),Z6920,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3898⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5129 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1892,(R Z6135 u74 74),Z1892,Z1892⟩,⟨(R u63 Z3138 63),(R (R (R Z7135 u74 74) u98 98) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4176 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4368,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R Z5163 u102 102),Z969,Z969⟩,⟨Z1993,Z6202,Z1993,Z1993⟩,⟨(R u63 Z3238 63),Z7190,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4616 u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1264,(R Z5556 u102 102),Z1264,Z1264⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),(R Z6664 u105 105),(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,⟨Z3465,(R Z7487 u122 122),Z3465,Z3465⟩⟩,⟨⟨Z460,(R Z4845 u112 112),Z460,Z460⟩,⟨(R u20 Z1414 20),(R Z5717 u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u20 Z2666 20),(R Z6819 u98 98),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3756⟩,⟨⟨(R u15 Z731 15),Z5011,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5990 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2935,(R Z6980 u118 118),Z2935,Z2935⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4422,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1027 22),(R Z5439 u112 112),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6291 u122 122),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u127 Z3260 127),(R (R Z7255 u98 98) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4712 u112 112),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u30 Z1301 30),Z5606,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R u49 Z2524 49),Z6719,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3561,(R Z7644 u98 98),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z544 79),Z4906,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,(R Z5756 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2738 113),(R Z6861 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3826⟩,⟨⟨(R u79 Z752 79),Z5034,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R Z6027 u122 122),Z1808,Z1808⟩,⟨(R u63 Z3025 63),(R Z7038 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4088 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4498 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u30 (R u22 Z1094 22) 30),(R Z5503 u112 112),(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨Z2215,(R Z6472 u105 105),Z2215,Z2215⟩,⟨(R u127 Z3294 127),Z7340,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4746,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1363,Z5650,Z1363,Z1363⟩,⟨(R u49 Z2544 49),(R (R Z6746 u74 74) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3637,(R (R Z7746 u98 98) u118 118),Z3637,Z3637⟩⟩,⟨⟨Z599,(R Z4962 u112 112),Z599,Z599⟩,⟨(R u30 Z1507 30),(R (R Z5803 u102 102) u112 112),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u63 Z2808 63),(R (R Z6899 u74 74) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3863⟩,⟨⟨(R u79 Z787 79),Z5105,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6090,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R Z3096 u44 44),(R Z7095 u74 74),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4142⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4550,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1181,Z5532,Z1181,Z1181⟩,⟨Z2295,(R Z6579 u105 105),Z2295,Z2295⟩,⟨Z3392,(R (R Z7397 u118 118) u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u88 Z382 88),Z4812,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1394,(R Z5678 u102 102),Z1394,Z1394⟩,⟨(R u113 Z2623 113),Z6776,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3677,(R (R Z7840 u105 105) u118 118),Z3677,Z3677⟩⟩,⟨⟨(R u79 Z646 79),(R Z4987 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5869 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2855,(R Z6931 u122 122),Z2855,Z2855⟩,Z3934⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5137,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1897,(R (R Z6147 u74 74) u105 105),Z1897,Z1897⟩,⟨(R u127 Z3153 127),(R Z7142 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4376,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z978 20),(R Z5179 u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2002 u40 40),(R Z6226 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3248 127),(R Z7200 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4632,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1283,Z5564,Z1283,Z1283⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6702 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3515,(R Z7588 u98 98),Z3515,Z3515⟩⟩,⟨⟨(R Z481 u42 42),(R Z4855 u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1426,(R Z5722 u102 102),Z1426,Z1426⟩,⟨Z2681,Z6826,Z2681,Z2681⟩,Z3761⟩,⟨⟨(R u15 Z736 15),Z5019,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1735,Z5998,Z1735,Z1735⟩,⟨Z2969,(R (R Z6999 u98 98) u118 118),Z2969,Z2969⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4440,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),Z5451,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z6338,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u63 Z3265 63),(R Z7270 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4726,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u30 Z1305 30),(R Z5617 u102 102),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u113 Z2528 113),Z6728,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3578,(R Z7658 u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z555 79),Z4911,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,(R Z5760 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2745 113),(R Z6881 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3830⟩,⟨⟨(R u15 Z759 15),(R Z5047 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1815,Z6035,Z1815,Z1815⟩,⟨(R u127 Z3051 127),(R (R Z7047 u74 74) u105 105),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4508,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,Z5507,Z1129,Z1129⟩,⟨(R Z2241 u105 105),(R Z6492 u122 122),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3316 u112 112),(R Z7354 u98 98),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z341 79),Z4750,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R Z5659 u112 112),Z1370,Z1370⟩,⟨(R u49 Z2548 49),Z6752,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3644,(R (R Z7766 u98 98) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u108 Z609 108),Z4966,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u30 (R u22 Z1511 22) 30),(R (R Z5812 u102 102) u112 112),(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R u63 Z2820 63),Z6905,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3874⟩,⟨⟨(R Z810 u112 112),Z5114,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1871,(R Z6099 u122 122),Z1871,Z1871⟩,⟨(R u108 Z3114 108),(R (R Z7106 u74 74) u122 122),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4152⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4568,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 Z1228 88),Z5539,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2317 u46 46),(R Z6595 u118 118),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3399,(R Z7422 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u104 Z392 104),Z4816,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u20 Z1402 20),(R Z5703 u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2634 113),Z6781,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3684⟩,⟨⟨(R u79 Z658 79),Z4992,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5942,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6937,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3970⟩,⟨⟨(R Z915 u86 86),(R Z5144 u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1922 u102 102),(R (R Z6164 u74 74) u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3164 127),(R (R Z7160 u74 74) u105 105),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4388 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z985 20),(R Z5189 u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 Z2009 104),Z6234,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3252 127),(R Z7226 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4676,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1288,Z5584,Z1288,Z1288⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6708 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3536,(R (R Z7595 u98 98) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R Z485 u42 42),Z4866,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1433,Z5731,Z1433,Z1433⟩,⟨(R Z2696 u84 84),(R (R Z6842 u98 98) u105 105),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3765⟩,⟨⟨(R u79 Z744 79),(R Z5024 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,(R Z6007 u105 105),Z1770,Z1770⟩,⟨(R Z2988 u42 42),Z7013,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4460,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R Z5473 u102 102),Z1075,Z1075⟩,⟨Z2102,(R Z6412 u98 98),Z2102,Z2102⟩,⟨(R u63 Z3269 63),Z7295,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z300,Z4737,Z300,Z300⟩,⟨Z1316,(R Z5624 u102 102),Z1316,Z1316⟩,⟨(R u113 Z2532 113),(R Z6732 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3616,(R Z7686 u122 122),Z3616,Z3616⟩⟩,⟨⟨Z565,Z4918,Z565,Z565⟩,⟨(R Z1495 u94 94),(R Z5785 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2764,(R Z6885 u74 74),Z2764,Z2764⟩,Z3842⟩,⟨⟨(R u15 Z763 15),(R Z5053 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1822,(R Z6062 u98 98),Z1822,Z1822⟩,⟨(R u127 Z3063 127),(R Z7055 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4520 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),(R Z5517 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2276 108),(R (R Z6548 u98 98) u105 105),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3320,Z7367,Z3320,Z3320⟩⟩,⟨⟨Z349,Z4757,Z349,Z349⟩,⟨Z1377,(R Z5663 u102 102),Z1377,Z1377⟩,⟨(R (R (R Z2593 u98 98) u118 118) u122 122),Z6761,(R (R (R Z2593 u98 98) u118 118) u122 122),(R (R (R Z2593 u98 98) u118 118) u122 122)⟩,⟨Z3654,(R Z7775 u122 122),Z3654,Z3654⟩⟩,⟨⟨Z618,(R Z4975 u112 112),Z618,Z618⟩,⟨(R u30 (R u22 Z1515 22) 30),(R Z5816 u102 102),(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u127 Z2837 127),Z6914,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5124,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1879,(R Z6110 u74 74),Z1879,Z1879⟩,⟨Z3124,(R (R Z7128 u74 74) u98 98),Z3124,Z3124⟩,Z4160⟩⟩,⟨⟨⟨Z189,(R Z4576 u112 112),Z189,Z189⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5545,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u110 Z2330 110),(R Z6608 u105 105),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3418,(R Z7450 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z408 1),Z4823,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,Z5707,Z1406,Z1406⟩,⟨Z2647,Z6790,Z2647,Z2647⟩,Z3703⟩,⟨⟨Z671,Z5000,Z671,Z671⟩,⟨(R u88 Z1650 88),(R Z5960 u74 74),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6961 u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3992⟩,⟨⟨(R u20 Z924 20),(R Z5148 u102 102),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1934,Z6174,Z1934,Z1934⟩,⟨Z3177,Z7173,Z3177,Z3177⟩,Z4328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25129 ok25129)
