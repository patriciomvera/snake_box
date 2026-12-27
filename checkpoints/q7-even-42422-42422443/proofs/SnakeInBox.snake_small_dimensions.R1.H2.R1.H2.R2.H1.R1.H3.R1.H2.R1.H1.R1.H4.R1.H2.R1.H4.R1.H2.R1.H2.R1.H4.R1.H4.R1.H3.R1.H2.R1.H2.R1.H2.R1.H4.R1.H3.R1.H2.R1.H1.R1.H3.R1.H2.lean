import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s20594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95663283355664) (lf 57349) (lf 57349)) (node (lf 12617883818) (lf 990896930777956364) (lf 12617883818) (lf 12617883818)) (node (lf 7852630117) (lf 909804095509299212) (lf 7852630117) (lf 7852630117)) (lf 3162439)) (node (node (lf 7453250302387237781643) (lf 9297942725255005323292) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1531963) (lf 860285396503117862) (lf 1531963) (lf 1531963)) (node (lf 16175194319) (lf 1044946171204288532) (lf 16175194319) (lf 16175194319)) (lf 3219847)) (node (node (lf 10537361555) (lf 819750801236213806) (lf 10537361555) (lf 10537361555)) (node (lf 1613957) (lf 1098986069003329604) (lf 1613957) (lf 1613957)) (node (lf 16980598971) (lf 8117450191423830261802) (lf 16980598971) (lf 16980598971)) (lf 864783491727163427)) (node (node (lf 1315106069458231330) (lf 981884780768084022) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 134155184259268) (lf 74770549080072) (lf 134155184259268) (lf 134155184259268)) (node (lf 3260681) (lf 990902975944425546) (lf 3260681) (lf 3260681)) (lf 927848738104918074))) (node (node (node (lf 7158066364012550996100) (lf 102262634922000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362461225) (lf 122606955347988) (lf 4362461225) (lf 4362461225)) (node (lf 16040911047) (lf 9002920912068589207564) (lf 16040911047) (lf 16040911047)) (lf 3490127)) (node (node (lf 774704907278172292) (lf 783720904437121064) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 68723839311931) (lf 891817740988891178) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990771) (lf 93462246801444) (lf 1990771) (lf 1990771)) (lf 89620666875920)) (node (node (lf 85837127663781805736280076) (lf 1135009372222488634) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 180324605132808) (lf 990902975072010314) (lf 180324605132808) (lf 180324605132808)) (node (lf 114852675792889672658288700) (lf 990899676335603768) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 102266125443130)) (node (node (lf 127005338427527) (lf 9298140903429819285568) (lf 127005338427527) (lf 127005338427527)) (node (lf 9224371956382669815962) (lf 1098953083654176776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359007) (lf 113262784675918))) (node (node (node (lf 2617319431) (lf 138546787385360) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 12818677780) (lf 12282388627) (lf 12282388627)) (node (lf 1080992019110461608) (lf 846767993437601812) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342685)) (node (node (lf 1204243) (lf 9297942731852075089960) (lf 1204243) (lf 1204243)) (node (lf 16980091053) (lf 107758515421240) (lf 16980091053) (lf 16980091053)) (node (lf 68727597867123) (lf 891820483057057828) (lf 68727597867123) (lf 68727597867123)) (lf 119859854393360)) (node (node (lf 1319063) (lf 1135039059036438640) (lf 1319063) (lf 1319063)) (node (lf 13624713357) (lf 1098993770618060882) (lf 13624713357) (lf 13624713357)) (node (lf 2105567) (lf 1044956066809086008) (lf 2105567) (lf 2105567)) (lf 13087637624)) (node (node (lf 3825541157) (lf 1135039055815114848) (lf 3825541157) (lf 3825541157)) (node (lf 778327) (lf 945830695786921992) (lf 778327) (lf 778327)) (lf 3359023) (lf 837755296490422288))) (node (node (node (lf 9740061023700435124228) (lf 819749700650844188) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339772796951) (lf 111063492804644) (lf 31339772796951) (lf 31339772796951)) (node (lf 68727060930661) (lf 891816085010481172) (lf 68727060930661) (lf 68727060930661)) (lf 3244397)) (node (node (lf 3691175955) (lf 864783493874843688) (lf 3691175955) (lf 3691175955)) (node (lf 106115624304800) (lf 1004411581708681284) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577880247) (lf 1098993765584617508) (lf 16577880247) (lf 16577880247)) (lf 878307490923020316)) (node (node (lf 6509830173) (lf 8855301942174068244526) (lf 6509830173) (lf 6509830173)) (node (lf 63228026216531) (lf 6936606350433440595976) (lf 63228026216531) (lf 63228026216531)) (node (lf 8658034785) (lf 8117477227315245695044) (lf 8658034785) (lf 8658034785)) (lf 1080971124630487086)) (node (node (lf 10994736874783047434250) (lf 74774039224328) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1925349) (lf 1098955282677137420) (lf 1925349) (lf 1925349)) (lf 3391803) (lf 92367030124560)))) (node (node (node (node (lf 155655) (lf 1135002771930857488) (lf 155655) (lf 155655)) (node (lf 12617883788) (lf 105012756578316) (lf 12617883788) (lf 12617883788)) (node (lf 7852564517) (lf 1098955282677432332) (lf 7852564517) (lf 7852564517)) (lf 3375433)) (node (node (lf 9887580933094851559428) (lf 9297978754052024352796) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 94905178124558541550600218) (lf 945860936248999974) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911055) (lf 120953527566356) (lf 16040911055) (lf 16040911055)) (lf 3539325)) (node (node (lf 12550627475) (lf 95669055045678) (lf 12550627475) (lf 12550627475)) (node (lf 5302181895) (lf 945864779774967878) (lf 5302181895) (lf 5302181895)) (node (lf 16846250171) (lf 9002893911361545863218) (lf 16846250171) (lf 16846250171)) (lf 107213658701864)) (node (node (lf 1368103) (lf 864793388808405050) (lf 1368103) (lf 1368103)) (node (lf 12618104422856248672278) (lf 74774038741000) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244301) (lf 107215269314624))) (node (node (node (lf 2483101701) (lf 981890277923356688) (lf 2483101701) (lf 2483101701)) (node (lf 7583834159) (lf 107764957872148) (lf 7583834159) (lf 7583834159)) (node (lf 15503777959) (lf 91262015537172) (lf 15503777959) (lf 15503777959)) (lf 3277139)) (node (node (lf 5301985295) (lf 94569274982440) (lf 5301985295) (lf 5301985295)) (node (lf 106115557187757) (lf 1004423674591936554) (lf 106115557187757) (lf 106115557187757)) (node (lf 8255332435) (lf 107756703383588) (lf 8255332435) (lf 8255332435)) (lf 11543273488)) (node (node (lf 121508719730829) (lf 105564659777600) (lf 121508719730829) (lf 121508719730829)) (node (lf 58829979639883) (lf 111057922941002) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153060609606779068) (lf 909835981346619448) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 105564659540032)) (node (node (lf 8486285992611741450374) (lf 1080969471739166784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 68725718605853) (lf 7453367386077380771848) (lf 68725718605853) (lf 68725718605853)) (lf 3195173) (lf 13087211606))) (node (node (node (lf 10134560903) (lf 774711505353768988) (lf 10134560903) (lf 10134560903)) (node (lf 102816619585683) (lf 105014500835364) (lf 102816619585683) (lf 102816619585683)) (node (lf 1925227) (lf 846770192460890132) (lf 1925227) (lf 1925227)) (lf 3440993)) (node (node (lf 82814444134824463330082835) (lf 8855256902879259574312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 532543) (lf 115455096930360) (lf 532543) (lf 532543)) (node (lf 16980549875) (lf 1044942872669356068) (lf 16980549875) (lf 16980549875)) (lf 131954482479120)) (node (node (lf 1269911) (lf 819750795464851502) (lf 1269911) (lf 1269911)) (node (lf 1810573) (lf 120953527591004) (lf 1810573) (lf 1810573)) (node (lf 2056415) (lf 1099005860212703288) (lf 2056415) (lf 2056415)) (lf 837765199141748782)) (node (node (lf 57728185999397) (lf 860264503768612872) (lf 57728185999397) (lf 57728185999397)) (node (lf 1585320401457348640) (lf 1044909887589253128) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3211569) (lf 1080949679992307728))) (node (node (node (lf 1138699) (lf 981879287236476956) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855638) (lf 122609640030244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1639378441399517284) (lf 103361341259796) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3457393)) (node (node (lf 1237139) (lf 927833888658145320) (lf 1237139) (lf 1237139)) (node (lf 1597507) (lf 945863686705791044) (lf 1597507) (lf 1597507)) (node (lf 66528306077753) (lf 134148204101668) (lf 66528306077753) (lf 66528306077753)) (lf 1080971123422527516)) (node (node (lf 1319069) (lf 1080959575597432878) (lf 1319069) (lf 1319069)) (node (lf 12470512451469747699730) (lf 8559919828922833928200) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17249050865) (lf 945863681135755332) (lf 17249050865) (lf 17249050865)) (lf 1135002774548742190)) (node (node (lf 129204361732267) (lf 105012755988492) (lf 129204361732267) (lf 129204361732267)) (node (lf 1990887) (lf 882782497342259212) (lf 1990887) (lf 1990887)) (lf 3350935) (lf 102266124582928)))) (node (node (node (node (lf 1138821) (lf 100062001020944) (lf 1138821) (lf 1138821)) (node (lf 91277957943849737030778894) (lf 1098955282677751820) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134155989721284) (lf 8117450174931155845132) (lf 134155989721284) (lf 134155989721284)) (lf 3162443)) (node (node (lf 1206980094371930116) (lf 8855301932278463594524) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 102816351084699) (lf 1044926379995160614) (lf 102816351084699) (lf 102816351084699)) (node (lf 1974385) (lf 134148204101652) (lf 1974385) (lf 1974385)) (lf 3441023)) (node (node (lf 14698373275) (lf 95669055324206) (lf 14698373275) (lf 14698373275)) (node (lf 1035941177349128326) (lf 1044943972181205062) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727732084845) (lf 9003056040948131495986) (lf 68727732084845) (lf 68727732084845)) (lf 1080971124227833896)) (node (node (lf 88859811120685952352403462) (lf 102262635233338) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 104576584825608357357961242) (lf 9002812823478508863496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3457297) (lf 1080969474624847936))) (node (node (node (lf 4630618117) (lf 1135012667535654928) (lf 4630618117) (lf 4630618117)) (node (lf 7583637521) (lf 122608834625556) (lf 7583637521) (lf 7583637521)) (node (lf 8121032805) (lf 108856349065236) (lf 8121032805) (lf 8121032805)) (lf 3424599)) (node (node (lf 13892706439) (lf 1135001675372658728) (lf 13892706439) (lf 13892706439)) (node (lf 16980091067) (lf 882810542271004722) (lf 16980091067) (lf 16980091067)) (node (lf 16443662547) (lf 120952453529636) (lf 16443662547) (lf 16443662547)) (lf 102265520603152)) (node (node (lf 990895282651873420) (lf 113261241368654) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12175328513094792527882) (lf 1099000918181838922) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1056879) (lf 108858899480632) (lf 1056879) (lf 1056879)) (lf 119859855065178)) (node (node (lf 2751782949) (lf 981897974907617358) (lf 2751782949) (lf 2751782949)) (node (lf 1810651) (lf 8117459179931387346952) (lf 1810651) (lf 1810651)) (lf 3326245) (lf 13087211616))) (node (node (node (lf 11208417415) (lf 7084306414808068325404) (lf 11208417415) (lf 11208417415)) (node (lf 1540274) (lf 105015977410596) (lf 1540274) (lf 1540274)) (node (lf 7315742763) (lf 107756703383572) (lf 7315742763) (lf 7315742763)) (lf 3539297)) (node (node (lf 14161436819) (lf 7600896320263237877800) (lf 14161436819) (lf 14161436819)) (node (lf 1581247) (lf 7248535608) (lf 1581247) (lf 1581247)) (node (lf 2007269) (lf 108858899480612) (lf 2007269) (lf 2007269)) (lf 878294296783290396)) (node (node (lf 1237135) (lf 7084387489496965791790) (lf 1237135) (lf 1237135)) (node (lf 43435743043599) (lf 127550597431391) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958111) (lf 8560172059089269456956) (lf 1958111) (lf 1958111)) (lf 878307492130979886)) (node (node (lf 7046766601) (lf 1004400582565707784) (lf 7046766601) (lf 7046766601)) (node (lf 843877) (lf 76969572204556) (lf 843877) (lf 843877)) (lf 3162419) (lf 783718697226534928))) (node (node (node (lf 9597722763) (lf 1135001674567352348) (lf 9597722763) (lf 9597722763)) (node (lf 855784546461073558) (lf 127556167467044) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7584211023) (lf 1044942872669356052) (lf 7584211023) (lf 7584211023)) (lf 3309941)) (node (node (lf 12282159239) (lf 981877084186689576) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 990899676537126980) (lf 680003) (lf 680003)) (node (lf 2056315) (lf 990883183661088806) (lf 2056315) (lf 2056315)) (lf 94569274826792)) (node (node (lf 303139) (lf 1135002771931267118) (lf 303139) (lf 303139)) (node (lf 16309182611) (lf 74770548949000) (lf 16309182611) (lf 16309182611)) (node (lf 3162371) (lf 9003056050843736145988) (lf 3162371) (lf 3162371)) (lf 107214598225974)) (node (node (lf 129205167022219) (lf 882810539720867852) (lf 129205167022219) (lf 129205167022219)) (node (lf 1925315) (lf 990868890009763852) (lf 1925315) (lf 1925315)) (lf 3506497) (lf 119858310889488)))) (node (node (node (node (lf 1204359) (lf 864793387331960848) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260774) (lf 14965571604) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040927463) (lf 8560181039900245147660) (lf 16040927463) (lf 16040927463)) (lf 3342667)) (node (node (lf 95118293049477) (lf 1134992876326535196) (lf 95118293049477) (lf 95118293049477)) (node (lf 9224227824150619963546) (lf 1099000915765919782) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13577380161132323242088) (lf 990883183660941348) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 107214061027363)) (node (node (lf 51129237069837) (lf 1080963977670688822) (lf 51129237069837) (lf 51129237069837)) (node (lf 4765294601) (lf 1099000917913403462) (lf 4765294601) (lf 4765294601)) (node (lf 68727329366109) (lf 1044938474622779448) (lf 68727329366109) (lf 68727329366109)) (lf 1135014319756378152)) (node (node (lf 100616656707719) (lf 1080969471202082880) (lf 100616656707719) (lf 100616656707719)) (node (lf 9224371956933029675210) (lf 909801896486043656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293461) (lf 107215269593152))) (node (node (node (lf 9463472261) (lf 119853210615824) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 122609640030228) (lf 1466419) (lf 1466419)) (node (lf 8121032745) (lf 127550328438804) (lf 8121032745) (lf 8121032745)) (lf 3391835)) (node (node (lf 1140973577) (lf 783718699910938664) (lf 1140973577) (lf 1140973577)) (node (lf 16980123837) (lf 1044940128856637490) (lf 16980123837) (lf 16980123837)) (node (lf 16846315731) (lf 882808885621522468) (lf 16846315731) (lf 16846315731)) (lf 107215269134352)) (node (node (lf 221199) (lf 1135026964408533082) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 1044950575089516626) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 115457138689183988937637950) (lf 111057922768952) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 131952939393136)) (node (node (lf 3825541159) (lf 1135026961187029078) (lf 3825541159) (lf 3825541159)) (node (lf 1810589) (lf 8117477194329896861704) (lf 1810589) (lf 1810589)) (lf 3195179) (lf 138551552344184))) (node (node (node (lf 1122313) (lf 8855193845887406506012) (lf 1122313) (lf 1122313)) (node (lf 16376103090) (lf 108864469516324) (lf 16376103090) (lf 16376103090)) (node (lf 16846250187) (lf 127550328602644) (lf 16846250187) (lf 16846250187)) (lf 3309923)) (node (node (lf 151734014066692) (lf 837761897721184296) (lf 151734014066692) (lf 151734014066692)) (node (lf 1581121) (lf 1044940129527726140) (lf 1581121) (lf 1581121)) (node (lf 8121147479) (lf 111057922768932) (lf 8121147479) (lf 8121147479)) (lf 878297595318222876)) (node (node (lf 8191210140627507527822) (lf 9297996778346138517550) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893198023) (lf 134155384815724) (lf 13893198023) (lf 13893198023)) (node (lf 8658067569) (lf 8117459212916736180292) (lf 8658067569) (lf 8658067569)) (lf 95668451147822)) (node (node (lf 15570641062) (lf 945830694914506760) (lf 15570641062) (lf 15570641062)) (node (lf 876647) (lf 909804095509004300) (lf 876647) (lf 876647)) (lf 3424567) (lf 927833887449874448))) (node (node (node (lf 13624270987) (lf 8043564128240474112028) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558569) (lf 14966161444) (lf 35737953558569) (lf 35737953558569)) (node (lf 7449927727) (lf 1044943972181000212) (lf 7449927727) (lf 7449927727)) (lf 3449251)) (node (node (lf 1269787) (lf 1134999473396383784) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 107764958199876) (lf 1728707) (lf 1728707)) (node (lf 8255135803) (lf 8560199068592405823526) (lf 8255135803) (lf 8255135803)) (lf 878297596123529256)) (node (node (lf 1368227) (lf 7084387493895012302902) (lf 1368227) (lf 1368227)) (node (lf 2007251) (lf 1044909887320129544) (lf 2007251) (lf 2007251)) (node (lf 3252619) (lf 1044943972449714246) (lf 3252619) (lf 3252619)) (lf 107214598504502)) (node (node (lf 8633913990596238000266) (lf 909832137485139980) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1876069) (lf 8560036924712169029644) (lf 1876069) (lf 1876069)) (lf 3227973) (lf 138550008840208))))) (node (node (node (node (node (lf 90117) (lf 95663954444304) (lf 90117) (lf 90117)) (node (lf 11611226252) (lf 990868890211549196) (lf 11611226252) (lf 11611226252)) (node (lf 7315693637) (lf 990868890009927692) (lf 7315693637) (lf 7315693637)) (lf 3211591)) (node (node (lf 1155085) (lf 7084369465202851627036) (lf 1155085) (lf 1155085)) (node (lf 94902964506261946789871642) (lf 882796792805621798) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16175194287) (lf 111057922768916) (lf 16175194287) (lf 16175194287)) (lf 3375485)) (node (node (lf 10537361547) (lf 837765199745728558) (lf 10537361547) (lf 10537361547)) (node (lf 15369543813) (lf 1099000917779185732) (lf 15369543813) (lf 15369543813)) (node (lf 16846315739) (lf 882803388063350834) (lf 16846315739) (lf 16846315739)) (lf 864783491928686632)) (node (node (lf 10773348921001831055364) (lf 100063611977782) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 65426781003847) (lf 882780298319003656) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293449) (lf 9003002010946742485066) (lf 3293449) (lf 3293449)) (lf 107214866661434))) (node (node (node (lf 1089541) (lf 1135009369000722448) (lf 1089541) (lf 1089541)) (node (lf 3154452497) (lf 122607492284436) (lf 3154452497) (lf 3154452497)) (node (lf 16040911015) (lf 945832894810177548) (lf 16040911015) (lf 16040911015)) (lf 3162451)) (node (node (lf 1171471) (lf 819749701456150568) (lf 1171471) (lf 1171471)) (node (lf 68723570860061) (lf 909832139498405930) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852679251) (lf 882798990016725028) (lf 7852679251) (lf 7852679251)) (lf 107212852920336)) (node (node (lf 103914386186381) (lf 927847087897952320) (lf 103914386186381) (lf 103914386186381)) (node (lf 180326886850568) (lf 1004423676739420234) (lf 180326886850568) (lf 180326886850568)) (node (lf 114852675792889672121417788) (lf 1044942872669356088) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 107214867365946)) (node (node (lf 127005875298439) (lf 1080969471202164800) (lf 127005875298439) (lf 127005875298439)) (node (lf 1810525) (lf 7231970428395444469768) (lf 1810525) (lf 1810525)) (lf 3408159) (lf 113262784872526))) (node (node (node (lf 4764803079) (lf 131949449314320) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 7248535572) (lf 16308953267) (lf 16308953267)) (node (lf 128108541542568) (lf 990883183660941332) (lf 128108541542568) (lf 128108541542568)) (lf 3318163)) (node (node (lf 3422724115) (lf 6863008542915004121128) (lf 3422724115) (lf 3422724115)) (node (lf 16980091037) (lf 122608700391480) (lf 16980091037) (lf 16980091037)) (node (lf 68727597867109) (lf 909834881834975268) (lf 68727597867109) (lf 68727597867109)) (lf 10939531280)) (node (node (lf 1319055) (lf 138550008840312) (lf 1319055) (lf 1319055)) (node (lf 14832722061) (lf 1099000918718709842) (lf 14832722061) (lf 14832722061)) (node (lf 2105535) (lf 120953527566392) (lf 2105535) (lf 2105535)) (lf 138550009159804)) (node (node (lf 2751766537) (lf 138546787582048) (lf 2751766537) (lf 2751766537)) (node (lf 778319) (lf 9002956938666584981512) (lf 778319) (lf 778319)) (lf 3408175) (lf 864776894657298448))) (node (node (node (lf 11342520455) (lf 864785696924631068) (lf 11342520455) (lf 11342520455)) (node (lf 31339772698647) (lf 111057050353700) (lf 31339772698647) (lf 31339772698647)) (node (lf 13429788193594314408036) (lf 909830483788398612) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309933)) (node (node (lf 5838659603) (lf 8855301938875533361192) (lf 5838659603) (lf 5838659603)) (node (lf 1153027620231151776) (lf 909834889686761540) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781943) (lf 1044956066809085988) (lf 16577781943) (lf 16577781943)) (lf 107212853395484)) (node (node (lf 4362346513) (lf 864786794020339758) (lf 4362346513) (lf 4362346513)) (node (lf 63228026183699) (lf 7231754255613330292744) (lf 63228026183699) (lf 63228026183699)) (node (lf 8658034753) (lf 8560199085085080240196) (lf 8658034753) (lf 8658034753)) (lf 95665565057059)) (node (node (lf 10994736881380117200906) (lf 1098953083654496264) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1990885) (lf 747674506507878412) (lf 1990885) (lf 1990885)) (lf 3473723) (lf 1134999473395925008)))) (node (node (node (node (lf 155659) (lf 837769590141796368) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 76973062479884) (lf 1433647) (lf 1433647)) (node (lf 6778560549) (lf 7231970430594467725324) (lf 6778560549) (lf 6778560549)) (lf 3424585)) (node (node (lf 1206973497100812292) (lf 7084387479601361141788) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 94905178124557991190806554) (lf 945847187588923430) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16040911023) (lf 1098999263142838292) (lf 16040911023) (lf 16040911023)) (lf 3359103)) (node (node (lf 14698111123) (lf 981880387821846574) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768159698950) (lf 1004418178912763974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846119099) (lf 9002902918560800620594) (lf 16846119099) (lf 16846119099)) (lf 107213658783784)) (node (node (lf 30239724216359) (lf 864793389479493690) (lf 30239724216359) (lf 30239724216359)) (node (lf 12618104422856248573974) (lf 1098953083654012936) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3260685) (lf 981891934036115520))) (node (node (node (lf 4630585349) (lf 105559559241744) (lf 4630585349) (lf 4630585349)) (node (lf 7583686673) (lf 107758515421204) (lf 7583686673) (lf 7583686673)) (node (lf 9076870068535266164902) (lf 3758391316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293523)) (node (node (lf 11745222795) (lf 94569275064360) (lf 11745222795) (lf 11745222795)) (node (lf 106115557187741) (lf 1044940128319766570) (lf 106115557187741) (lf 106115557187741)) (node (lf 7718199347) (lf 108856349229092) (lf 7718199347) (lf 7718199347)) (lf 13087637520)) (node (node (lf 846764701413228684) (lf 1080969475228827712) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 50033081278475) (lf 122609103372362) (lf 50033081278475) (lf 50033081278475)) (node (lf 1139548161054572732) (lf 945864778902454328) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 107215270019136)) (node (node (lf 8486322021408760414342) (lf 9298239982621621616704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 68725987057693) (lf 8117450172732132589576) (lf 68725987057693) (lf 68725987057693)) (lf 3227941) (lf 138551552344150))) (node (node (node (lf 11208302727) (lf 6420223628153316507676) (lf 11208302727) (lf 11208302727)) (node (lf 133603213598867) (lf 105014769303588) (lf 133603213598867) (lf 133603213598867)) (node (lf 7449976939) (lf 882798990016725012) (lf 7449976939) (lf 7449976939)) (lf 3473761)) (node (node (lf 12013723795) (lf 819747499211669544) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 122609640030264) (lf 516155) (lf 516155)) (node (lf 2007283) (lf 107759387836452) (lf 2007283) (lf 2007283)) (lf 13087211536)) (node (node (lf 1269903) (lf 819750796135940142) (lf 1269903) (lf 1269903)) (node (lf 120959836651660) (lf 122610311331932) (lf 120959836651660) (lf 120959836651660)) (node (lf 2056383) (lf 134148204101688) (lf 2056383) (lf 2056383)) (lf 878304193596047406)) (node (node (lf 57727112224777) (lf 122604673466376) (lf 57727112224777) (lf 57727112224777)) (node (lf 12987084341976450695200) (lf 9003056017858387312648) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3244337) (lf 85769960259600))) (node (node (node (lf 2885787659) (lf 94568469757980) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407757334) (lf 120959097602084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1639378441600868452) (lf 891820483057057812) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3482023)) (node (node (lf 1237127) (lf 927833890268758056) (lf 1237127) (lf 1237127)) (node (lf 565315) (lf 945863680263340100) (lf 565315) (lf 565315)) (node (lf 13872528070710259515496) (lf 9002812839971183280166) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107212853674012)) (node (node (lf 12953329821) (lf 981880382721572910) (lf 12953329821) (lf 12953329821)) (node (lf 12470512453668770955282) (lf 630578721870413832) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17249050817) (lf 8560280149878373056580) (lf 17249050817) (lf 17249050817)) (lf 1135014320159031342)) (node (node (lf 102815948431499) (lf 76972189581324) (lf 102815948431499) (lf 102815948431499)) (node (lf 1892547) (lf 891789696731217932) (lf 1892547) (lf 1892547)) (lf 3375425) (lf 105564659515408)))) (node (node (node (node (lf 1204357) (lf 1080963973643681808) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 1099000914021089292) (lf 96218744414351) (lf 96218744414351)) (node (lf 1892455) (lf 8560172032700990390284) (lf 1892455) (lf 1892455)) (lf 3195211)) (node (node (lf 95118293049483) (lf 864776898415689756) (lf 95118293049483) (lf 95118293049483)) (node (lf 138001260109995) (lf 105014501408806) (lf 138001260109995) (lf 138001260109995)) (node (lf 7584211053) (lf 91263223513124) (lf 7584211053) (lf 7584211053)) (lf 3506559)) (node (node (lf 8043618171440365453450) (lf 1135002775152721966) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 126457193447558) (lf 108864469827654) (lf 126457193447558) (lf 126457193447558)) (node (lf 68727732084829) (lf 1098976173398786098) (lf 68727732084829) (lf 68727732084829)) (lf 92367030124579)) (node (node (lf 100617059377319) (lf 927847082797678656) (lf 100617059377319) (lf 100617059377319)) (node (lf 104576584825608357357895706) (lf 846751500763332616) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3391763) (lf 1080971125838446656))) (node (node (node (lf 2483200005) (lf 113256140750864) (lf 2483200005) (lf 2483200005)) (node (lf 7583834129) (lf 111057050353684) (lf 7583834129) (lf 7583834129)) (node (lf 8121098345) (lf 111055640756244) (lf 8121098345) (lf 8121098345)) (lf 3473751)) (node (node (lf 13892968591) (lf 6715398561528040243240) (lf 13892968591) (lf 13892968591)) (node (lf 139100906021037) (lf 1004410480989077554) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443662515) (lf 127550328602660) (lf 16443662515) (lf 16443662515)) (lf 107214866432016)) (node (node (lf 990895282853224588) (lf 131952938975318) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12175328519691862294538) (lf 990907379560972370) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1007735) (lf 1098987168514752568) (lf 1007735) (lf 1007735)) (lf 11544060000)) (node (node (lf 31338833174565) (lf 9298140911126400680014) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832853149) (lf 8560181037701221892104) (lf 14832853149) (lf 14832853149)) (lf 3162407) (lf 138551552344160))) (node (node (node (lf 13355901063) (lf 7600815248872875294748) (lf 13355901063) (lf 13355901063)) (node (lf 16376103090) (lf 107764957872164) (lf 16376103090) (lf 16376103090)) (node (lf 7181262891) (lf 108856349229076) (lf 7181262891) (lf 7181262891)) (lf 3162467)) (node (node (lf 945853788618670227) (lf 837761895439482920) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564859) (lf 134155384815672) (lf 1564859) (lf 1564859)) (node (lf 2023543) (lf 1098987168514752548) (lf 2023543) (lf 2023543)) (lf 94568940011548)) (node (node (lf 1564823) (lf 837765194645454894) (lf 1564823) (lf 1564823)) (node (lf 12322848423038629232654) (lf 1099005865245966440) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1958079) (lf 7748524327043827548220) (lf 1958079) (lf 1958079)) (lf 927848737299611694)) (node (node (lf 57728185999369) (lf 882810539452432392) (lf 57728185999369) (lf 57728185999369)) (node (lf 876645) (lf 846753699786293260) (lf 876645) (lf 876645)) (lf 3195187) (lf 819747494782369808))) (node (node (node (lf 10403029131) (lf 6715398554930970476572) (lf 10403029131) (lf 10403029131)) (node (lf 1107989974220161190) (lf 127550328922148) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7584210991) (lf 107759387836436) (lf 7584210991) (lf 7584210991)) (lf 3252619)) (node (node (lf 1237129) (lf 9298140890235679752232) (lf 1237129) (lf 1237129)) (node (lf 1614019) (lf 1004423676336767044) (lf 1614019) (lf 1614019)) (node (lf 8389615731) (lf 1044926379994841126) (lf 8389615731) (lf 8389615731)) (lf 107213927809064)) (node (node (lf 319523) (lf 1080959576134516782) (lf 319523) (lf 319523)) (node (lf 1089990970752647314) (lf 846751500763037704) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3187075) (lf 1098986069003436100) (lf 3187075) (lf 3187075)) (lf 981891933365026870)) (node (node (lf 6862972516324592599178) (lf 882782499154460684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1990851) (lf 1044912086343516172) (lf 1990851) (lf 1990851)) (lf 3522881) (lf 11543511056)))) (node (node (node (node (lf 1597575) (lf 927843783054671888) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260750) (lf 105014500835348) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577798375) (lf 891789699281633292) (lf 16577798375) (lf 16577798375)) (lf 3359055)) (node (node (lf 10537246853) (lf 981870488727535644) (lf 10537246853) (lf 10537246853)) (node (lf 9224227823600260169882) (lf 860290894329774122) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175194345) (lf 1044926379994693668) (lf 16175194345) (lf 16175194345)) (lf 107214597963811)) (node (node (lf 51129237020685) (lf 100067101835318) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047012361) (lf 945866985240674378) (lf 7047012361) (lf 7047012361)) (node (lf 68727329366077) (lf 891820483057057848) (lf 68727329366077) (lf 68727329366077)) (lf 95669055676462)) (node (node (lf 127005875314855) (lf 1135012667535835200) (lf 127005875314855) (lf 127005875314855)) (node (lf 8191345281055680184474) (lf 990866690986672136) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326229) (lf 1135012670153392192))) (node (node (node (lf 13221568645) (lf 1135026961187029008) (lf 13221568645) (lf 13221568645)) (node (lf 11289920813158002606098) (lf 122610311200788) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132506789404841) (lf 7248052244) (lf 132506789404841) (lf 132506789404841)) (lf 3178845)) (node (node (lf 1140957193) (lf 783718700582027304) (lf 1140957193) (lf 1140957193)) (node (lf 106115557073053) (lf 122607492759602) (lf 106115557073053) (lf 106115557073053)) (node (lf 16846315699) (lf 891816085010481188) (lf 16846315699) (lf 16846315699)) (lf 113260637044752)) (node (node (lf 188431) (lf 131952938975328) (lf 188431) (lf 188431)) (node (lf 1663173) (lf 1044950569250971730) (lf 1663173) (lf 1663173)) (node (lf 2105595) (lf 1098989367538040888) (lf 2105595) (lf 2105595)) (lf 131952938975299)) (node (node (lf 2751782921) (lf 119854821277786) (lf 2751782921) (lf 2751782921)) (node (lf 16980353181) (lf 8560199052099731406856) (lf 16980353181) (lf 16980353181)) (lf 3260715) (lf 756690501989793808))) (node (node (node (lf 1140924423) (lf 756690507358601244) (lf 1140924423) (lf 1140924423)) (node (lf 1999036) (lf 108858027065380) (lf 1999036) (lf 1999036)) (node (lf 16846250155) (lf 7248216084) (lf 16846250155) (lf 16846250155)) (lf 3342691)) (node (node (lf 1243008891726479364) (lf 9297996775047603634216) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4362575929) (lf 105015977803836) (lf 4362575929) (lf 4362575929)) (node (lf 8121147447) (lf 1098989367538040868) (lf 8121147447) (lf 8121147447)) (lf 878301993364799516)) (node (node (lf 1318945) (lf 7600923345159537033262) (lf 1318945) (lf 1318945)) (node (lf 8781650092016033906830) (lf 630578715964833800) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8658067553) (lf 891820485607211076) (lf 8658067553) (lf 8658067553)) (lf 107214061436974)) (node (node (lf 127554691580040) (lf 1004423672310235144) (lf 127554691580040) (lf 127554691580040)) (node (lf 942187) (lf 945832893064839180) (lf 942187) (lf 942187)) (lf 3506487) (lf 92364748423184))) (node (node (node (lf 11476885643) (lf 783712103512260636) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023607) (lf 134153237332004) (lf 66524816023607) (lf 66524816023607)) (node (lf 7449731119) (lf 108858899480596) (lf 7449731119) (lf 7449731119)) (lf 3506553)) (node (node (lf 3959660571) (lf 1080956277599633448) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 107759388057668) (lf 1613893) (lf 1613893)) (node (lf 16980599027) (lf 8560280133385698639910) (lf 16980599027) (lf 16980599027)) (lf 819747495654899752)) (node (node (lf 1400995) (lf 864791190456238134) (lf 1400995) (lf 1400995)) (node (lf 16443400389) (lf 74774038609928) (lf 16443400389) (lf 16443400389)) (node (lf 3285391) (lf 9003056051943247773766) (lf 3285391) (lf 3285391)) (lf 1135014320695902262)) (node (node (lf 8633913991695749628042) (lf 909804096918732812) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315726437) (lf 9002812825677532119052) (lf 7315726437) (lf 7315726437)) (lf 3260741) (lf 819750793317302288))))) (node (node (node (node (node (lf 155653) (lf 1080959575597105168) (lf 155653) (lf 155653)) (node (lf 103365704237196) (lf 1004423672578670604) (lf 103365704237196) (lf 103365704237196)) (node (lf 7315693605) (lf 1044912086343680012) (lf 7315693605) (lf 7315693605)) (lf 3227975)) (node (node (lf 15944059559947) (lf 819740900531290140) (lf 15944059559947) (lf 15944059559947)) (node (lf 94905178124558541550665770) (lf 1004410480183771174) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16040943823) (lf 1098989367538040852) (lf 16040943823) (lf 16040943823)) (lf 3391869)) (node (node (lf 12550643867) (lf 864786797510000686) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 909835989198389318) (lf 1630279) (lf 1630279)) (node (lf 16846315707) (lf 1098976173398360114) (lf 16846315707) (lf 16846315707)) (lf 878307491728326696)) (node (node (lf 10773348921001831055364) (lf 1135007169977778230) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 47834326425623) (lf 990866690986508296) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 1044946171472969802) (lf 3178765) (lf 3178765)) (lf 107214866743354))) (node (node (node (lf 872488965) (lf 927847081589604368) (lf 872488965) (lf 872488965)) (node (lf 7583686697) (lf 6375800852) (lf 7583686697) (lf 7583686697)) (node (lf 16577781959) (lf 990868891083964428) (lf 16577781959) (lf 16577781959)) (lf 3195219)) (node (node (lf 3154255887) (lf 837764099965665320) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311901) (lf 1004418177033715754) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852679219) (lf 882803388063301668) (lf 7852679219) (lf 7852679219)) (lf 107213658325008)) (node (node (lf 121506572230797) (lf 105564659695680) (lf 121506572230797) (lf 121506572230797)) (node (lf 180326886834184) (lf 1044946177043005514) (lf 180326886834184) (lf 180326886834184)) (node (lf 1153060609606975708) (lf 107759387836472) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 105564659515427)) (node (node (lf 6715398561535624495238) (lf 105561170116672) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 68725987057755) (lf 7305757404690416893960) (lf 68725987057755) (lf 68725987057755)) (lf 3490079) (lf 1135020368882270286))) (node (node (node (lf 4765048839) (lf 1135039055815114768) (lf 4765048839) (lf 4765048839)) (node (lf 12550824083) (lf 14966161428) (lf 12550824083) (lf 12550824083)) (node (lf 131957033582760) (lf 91266713174036) (lf 131957033582760) (lf 131957033582760)) (lf 3375457)) (node (node (lf 5570207763) (lf 7084369471799921393704) (lf 5570207763) (lf 5570207763)) (node (lf 9298023808194401632412) (lf 122608834625592) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1675407238955417700) (lf 945863679390810148) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 13087014928)) (node (node (lf 1564833) (lf 6863008546213539004462) (lf 1564833) (lf 1564833)) (node (lf 1810629) (lf 1044956072647655516) (lf 1810629) (lf 1810629)) (node (lf 2056439) (lf 1098999263142838328) (lf 2056439) (lf 2056439)) (lf 138551552737404)) (node (node (lf 7046766629) (lf 1135039055815180400) (lf 7046766629) (lf 7046766629)) (node (lf 1827035) (lf 8560280116893024223240) (lf 1827035) (lf 1827035)) (lf 3457327) (lf 981870486713761808))) (node (node (node (lf 11342520453) (lf 927836091707932700) (lf 11342520453) (lf 11342520453)) (node (lf 30239992635415) (lf 122609103093796) (lf 30239992635415) (lf 30239992635415)) (node (lf 1639371844329750628) (lf 990895278289027092) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342701)) (node (node (lf 3691175943) (lf 864783495485456424) (lf 3691175943) (lf 3691175943)) (node (lf 1153027620231151776) (lf 909834883244310596) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 135805928259766) (lf 120953527566372) (lf 135805928259766) (lf 135805928259766)) (lf 981891931620196380)) (node (node (lf 6509830161) (lf 9298023799943902789678) (lf 6509830161) (lf 6509830161)) (node (lf 12470512453668972421186) (lf 7305541231908302716936) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8657969249) (lf 909834884116725828) (lf 8657969249) (lf 8657969249)) (lf 95665565229102)) (node (node (lf 102816082665643) (lf 1099000913752653832) (lf 102816082665643) (lf 102816082665643)) (node (lf 1876163) (lf 76969572335628) (lf 1876163) (lf 1876163)) (lf 3506491) (lf 95669054717968)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864791188308672528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 122604942622732) (lf 3154468903) (lf 3154468903)) (node (lf 16443580645) (lf 8560136003903971360780) (lf 16443580645) (lf 16443580645)) (lf 3457353)) (node (node (lf 1206980094371930122) (lf 8043645193033766928412) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 103916399648939) (lf 1004418176765280294) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040714415) (lf 127550597431316) (lf 16040714415) (lf 16040714415)) (lf 3383707)) (node (node (lf 12550627467) (lf 95669055127598) (lf 12550627467) (lf 12550627467)) (node (lf 126457663250626) (lf 1004423676470984774) (lf 126457663250626) (lf 126457663250626)) (node (lf 9298289549712696230074) (lf 9002920932959310135346) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1080956277062172707)) (node (node (lf 88859811084653856798556166) (lf 8855301948771138011194) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1794139) (lf 747672308692598792) (lf 1794139) (lf 1794139)) (lf 3293453) (lf 105564055797824))) (node (node (node (lf 1409392645) (lf 1080969471201902608) (lf 1409392645) (lf 1409392645)) (node (lf 4362412049) (lf 122608700391444) (lf 4362412049) (lf 4362412049)) (node (lf 1908841) (lf 103358119837716) (lf 1908841) (lf 1908841)) (lf 3342675)) (node (node (lf 13892706443) (lf 1080958479844114472) (lf 13892706443) (lf 13892706443)) (node (lf 12685107373) (lf 105014769844266) (lf 12685107373) (lf 12685107373)) (node (lf 16577896691) (lf 111055640920100) (lf 16577896691) (lf 16577896691)) (lf 107214061027344)) (node (node (lf 990879889489084556) (lf 105564659974208) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12175328519692063694914) (lf 1098989372571549770) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1153060609204125884) (lf 990900775847247928) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 113262785298510)) (node (node (lf 8486322024707295297670) (lf 1135012667536113728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1567320846489067610) (lf 882780301003620360) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3260709) (lf 119859854442586))) (node (node (node (lf 13355786375) (lf 6715371533333206204444) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 105015306240036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8255283307) (lf 1098971775351734292) (lf 8255283307) (lf 8255283307)) (lf 3490145)) (node (node (lf 12013756563) (lf 9297978760649094119464) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 127556167467064) (lf 516151) (lf 516151)) (node (lf 16980549861) (lf 1098986069003108388) (lf 16980549861) (lf 16980549861)) (lf 138549404860432)) (node (node (lf 1564827) (lf 8855256906177794457646) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 1098999263142862940) (lf 1695823) (lf 1695823)) (node (lf 2023663) (lf 7305793462074738245692) (lf 2023663) (lf 2023663)) (lf 864786790262095907)) (node (node (lf 3825541129) (lf 74773166325768) (lf 3825541129) (lf 3825541129)) (node (lf 12987084341976450695200) (lf 1098953083654602760) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3309873) (lf 1134992876326060048))) (node (node (node (lf 5033271307) (lf 1080958479038808092) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730988573316399126) (lf 120952655151140) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1957999) (lf 909834881834975252) (lf 1957999) (lf 1957999)) (lf 3178869)) (node (node (lf 1499287) (lf 92365419888680) (lf 1499287) (lf 1499287)) (node (lf 581699) (lf 1004418178778546244) (lf 581699) (lf 581699)) (node (lf 13872528070710259515448) (lf 882796790993584166) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1135014318951071772)) (node (node (lf 1581217) (lf 1080959575597514798) (lf 1581217) (lf 1581217)) (node (lf 16309248211) (lf 9002641686692668473352) (lf 16309248211) (lf 16309248211)) (node (lf 17248952513) (lf 990899677409542212) (lf 17248952513) (lf 17248952513)) (lf 878304194132918326)) (node (node (lf 129205167038635) (lf 122604942032908) (lf 129205167038635) (lf 129205167038635)) (node (lf 1892515) (lf 909804095509135372) (lf 1892515) (lf 1892515)) (lf 3408193) (lf 113261241024528)))) (node (node (node (node (lf 1597573) (lf 100063611633680) (lf 1597573) (lf 1597573)) (node (lf 131403384971431) (lf 12818087956) (lf 131403384971431) (lf 131403384971431)) (node (lf 7047274567) (lf 882782500026875916) (lf 7047274567) (lf 7047274567)) (lf 3244363)) (node (node (lf 10537246859) (lf 9298023790048298139676) (lf 10537246859) (lf 10537246859)) (node (lf 9224227824150620029098) (lf 91266713640998) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7584194665) (lf 882796790993436708) (lf 7584194665) (lf 7584194665)) (lf 3539327)) (node (node (lf 1286173) (lf 864791195556511798) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 108858899685446) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727732019261) (lf 882808885621522488) (lf 68727732019261) (lf 68727732019261)) (lf 92367030345768)) (node (node (lf 96218610196615) (lf 9298086860234290741312) (lf 96218610196615) (lf 96218610196615)) (node (lf 121510733439131) (lf 882780298319167496) (lf 121510733439131) (lf 121510733439131)) (lf 3178773) (lf 105561169854499))) (node (node (node (lf 4630683653) (lf 1135020364117164048) (lf 4630683653) (lf 4630683653)) (node (lf 1369155863667130408) (lf 122609103093780) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 66528037642281) (lf 115454224138260) (lf 66528037642281) (lf 66528037642281)) (lf 3490135)) (node (node (lf 927837190347636870) (lf 6862972514117985091624) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12953559213) (lf 1004418177570586674) (lf 12953559213) (lf 12953559213)) (node (lf 16577880275) (lf 7248216100) (lf 16577880275) (lf 16577880275)) (lf 105564055535632)) (node (node (lf 270359) (lf 119858310938714) (lf 270359) (lf 270359)) (node (lf 14698537163) (lf 990907373118521426) (lf 14698537163) (lf 14698537163)) (node (lf 1007727) (lf 990902974870536248) (lf 1007727) (lf 1007727)) (lf 13087637600)) (node (node (lf 22542605918217) (lf 1135020364117311566) (lf 22542605918217) (lf 22542605918217)) (node (lf 16980353243) (lf 891787500258377736) (lf 16980353243) (lf 16980353243)) (lf 3211559) (lf 131954482544752))) (node (node (node (lf 13356032135) (lf 8043537106642709839900) (lf 13356032135) (lf 13356032135)) (node (lf 16376103090) (lf 107758515421220) (lf 16376103090) (lf 16376103090)) (node (lf 16040943819) (lf 111055640920084) (lf 16040943819) (lf 16040943819)) (lf 3228003)) (node (node (lf 1243008891726479364) (lf 837761896110571560) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564855) (lf 882810542942093372) (lf 1564855) (lf 1564855)) (node (lf 8121147507) (lf 990902974870536228) (lf 8121147507) (lf 8121147507)) (lf 107213927710748)) (node (node (lf 1826967) (lf 8855274920576303972398) (lf 1826967) (lf 1826967)) (node (lf 12322920488879339945998) (lf 1099005860212703327) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9445859000902036996286) (lf 8560181066288524214332) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 107214061355054)) (node (node (lf 128104447402121) (lf 882780300131205128) (lf 128104447402121) (lf 128104447402121)) (node (lf 942181) (lf 882782497342128140) (lf 942181) (lf 942181)) (lf 3309875) (lf 837761893560287248))) (node (node (node (lf 11476770955) (lf 6862972507520915324956) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220161174) (lf 12818677796) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7449960527) (lf 1098986069003108372) (lf 7449960527) (lf 7449960527)) (lf 3375481)) (node (node (lf 1319049) (lf 1080956277062631464) (lf 1319049) (lf 1319049)) (node (lf 1630403) (lf 1044942878508122180) (lf 1630403) (lf 1630403)) (node (lf 8389615707) (lf 1098969576328593446) (lf 8389615707) (lf 8389615707)) (lf 783718697226534947)) (node (node (lf 352291) (lf 9298239972726016966702) (lf 352291) (lf 352291)) (node (lf 1810643) (lf 882780298318872584) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 8560280150977884684358) (lf 3219847) (lf 3219847)) (lf 107214598307894)) (node (node (lf 8633913991695816810658) (lf 1004410478438940684) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1990819) (lf 76973061996556) (lf 1990819) (lf 1990819)) (lf 3547567) (lf 131952938975248)))) (node (node (node (node (lf 1204363) (lf 102261024309264) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 91265840758804) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15638257863) (lf 7748542315054057996300) (lf 15638257863) (lf 15638257863)) (lf 3440975)) (node (node (lf 11610988677) (lf 85769960816668) (lf 11610988677) (lf 11610988677)) (node (lf 1548349) (lf 882810541734133802) (lf 1548349) (lf 1548349)) (node (lf 17248952553) (lf 91266713174052) (lf 17248952553) (lf 17248952553)) (lf 107215269134371)) (node (node (lf 51131384569877) (lf 864793394579767354) (lf 51131384569877) (lf 51131384569877)) (node (lf 7046995977) (lf 945866978798223434) (lf 7046995977) (lf 7046995977)) (node (lf 68726792364093) (lf 909834881834975288) (lf 68726792364093) (lf 68726792364093)) (lf 107214062059566)) (node (node (lf 100617059360903) (lf 981890278326222912) (lf 100617059360903) (lf 100617059360903)) (node (lf 9224371956933029675162) (lf 1044909887320424456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391773) (lf 1135014321366990912))) (node (node (node (lf 107761535877253) (lf 131948912312336) (lf 107761535877253) (lf 107761535877253)) (node (lf 11289920815357025861650) (lf 127550328922132) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506789388457) (lf 134148203511828) (lf 132506789388457) (lf 132506789388457)) (lf 3244381)) (node (node (lf 2214731789) (lf 8855220874082240544808) (lf 2214731789) (lf 2214731789)) (node (lf 139101174472877) (lf 1099000916571226162) (lf 139101174472877) (lf 139101174472877)) (node (lf 16309182643) (lf 990895278289027108) (lf 16309182643) (lf 16309182643)) (lf 113262784528400)) (node (node (lf 86441664369572614215221262) (lf 138550008840288) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1810635) (lf 115455969452114) (lf 1810635) (lf 1810635)) (node (lf 2105591) (lf 990907372917112888) (lf 2105591) (lf 2105591)) (lf 131954482970736)) (node (node (lf 7046766631) (lf 1135026961187078234) (lf 7046766631) (lf 7046766631)) (node (lf 794719) (lf 909801898767892488) (lf 794719) (lf 794719)) (lf 3309867) (lf 94568469200912))) (node (node (node (lf 1140924421) (lf 9297915703657241051164) (lf 1140924421) (lf 1140924421)) (node (lf 1499191) (lf 122608834625572) (lf 1499191) (lf 1499191)) (node (lf 15772246187) (lf 134148203675668) (lf 15772246187) (lf 15772246187)) (lf 3178861)) (node (node (lf 151734483853316) (lf 7600923341861002149928) (lf 151734483853316) (lf 151734483853316)) (node (lf 4362543137) (lf 891820491177246788) (lf 4362543137) (lf 4362543137)) (node (lf 7986798647) (lf 990907372917112868) (lf 7986798647) (lf 7986798647)) (lf 878304192388087836)) (node (node (lf 2214830097) (lf 864786791738638382) (lf 2214830097) (lf 2214830097)) (node (lf 1974479) (lf 630578717038575624) (lf 1974479) (lf 1974479)) (node (lf 8658067521) (lf 9002902928456405270596) (lf 8658067521) (lf 8658067521)) (lf 1080959575597105187)) (node (node (lf 15570641032) (lf 1044940126038065160) (lf 15570641032) (lf 15570641032)) (node (lf 106994141370981130044981282) (lf 990868890009632780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522871) (lf 92365419511824))) (node (node (node (lf 13624369291) (lf 8855220867485170778140) (lf 13624369291) (lf 13624369291)) (node (lf 66524279136297) (lf 134148203995172) (lf 66524279136297) (lf 66524279136297)) (node (lf 16175194347) (lf 1098987168514752532) (lf 16175194347) (lf 16175194347)) (lf 3539321)) (node (node (lf 6107144219) (lf 9298239969427482083368) (lf 6107144219) (lf 6107144219)) (node (lf 1459221259480481796) (lf 122608700719172) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980599019) (lf 1044926380263669798) (lf 16980599019) (lf 16980599019)) (lf 878301994170105896)) (node (node (lf 1466531) (lf 8855301946572114755638) (lf 1466531) (lf 1466531)) (node (lf 2007261) (lf 1098953083653881864) (lf 2007261) (lf 2007261)) (node (lf 3293443) (lf 8117513259410799607882) (lf 3293443) (lf 3293443)) (lf 864793393975787578)) (node (node (lf 103915460059277) (lf 945860934504169484) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047258181) (lf 882782497342423052) (lf 7047258181) (lf 7047258181)) (lf 3293509) (lf 837765192095219728))))) (node (node (node (node (node (lf 90119) (lf 95665565057040) (lf 90119) (lf 90119)) (node (lf 103365704237196) (lf 1044940126306500620) (lf 103365704237196) (lf 103365704237196)) (node (lf 7852564549) (lf 76973062160396) (lf 7852564549) (lf 7852564549)) (lf 3260743)) (node (node (lf 15944059559941) (lf 819740902141902876) (lf 15944059559941) (lf 15944059559941)) (node (lf 94905178124558541550665754) (lf 1004411579695415334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040943791) (lf 115455969345556) (lf 16040943791) (lf 16040943791)) (lf 3416479)) (node (node (lf 14698127515) (lf 927837192293302318) (lf 14698127515) (lf 14698127515)) (node (lf 5839118407) (lf 909835982755938374) (lf 5839118407) (lf 5839118407)) (node (lf 16846250203) (lf 882803390747803698) (lf 16846250203) (lf 16846250203)) (lf 927848736896958504)) (node (node (lf 1315106069256880132) (lf 7600923351756606799930) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12618104422856248672326) (lf 1044909887320260616) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195149) (lf 9003056054142271029322) (lf 3195149) (lf 3195149)) (lf 927848738507571264))) (node (node (node (lf 1409359877) (lf 105558888153104) (lf 1409359877) (lf 1409359877)) (node (lf 4362461201) (lf 14965735444) (lf 4362461201) (lf 4362461201)) (node (lf 16577781927) (lf 1098955282677858316) (lf 16577781927) (lf 16577781927)) (lf 3227987)) (node (node (lf 5301739535) (lf 864785697729937448) (lf 5301739535) (lf 5301739535)) (node (lf 12953559227) (lf 990896932791222314) (lf 12953559227) (lf 12953559227)) (node (lf 7986896979) (lf 1098976173398310948) (lf 7986896979) (lf 7986896979)) (lf 11544059920)) (node (node (lf 103914654638221) (lf 981890283426496576) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663051) (lf 111063493083210) (lf 1663051) (lf 1663051)) (node (lf 1153060609606975676) (lf 1098986069003108408) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 105564660326464)) (node (node (lf 8486322024707362447522) (lf 1135012667535917120) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53332555816989) (lf 8560136001704948105224) (lf 53332555816989) (lf 53332555816989)) (lf 3178789) (lf 13087014998))) (node (node (node (lf 9597689991) (lf 138546787581968) (lf 9597689991) (lf 9597689991)) (node (lf 16308920467) (lf 134155384815636) (lf 16308920467) (lf 16308920467)) (node (lf 131957033566376) (lf 1098969576328445972) (lf 131957033566376) (lf 131957033566376)) (lf 3408225)) (node (node (lf 5570453523) (lf 819747497601056808) (lf 5570453523) (lf 5570453523)) (node (lf 1564735) (lf 111057050353720) (lf 1564735) (lf 1564735)) (node (lf 16980549875) (lf 990899676335603748) (lf 16980549875) (lf 16980549875)) (lf 131952334995472)) (node (node (lf 1826977) (lf 7084369475098456277038) (lf 1826977) (lf 1826977)) (node (lf 1613965) (lf 120959097733212) (lf 1613965) (lf 1613965)) (node (lf 2056431) (lf 127550597431352) (lf 2056431) (lf 2056431)) (lf 878301994572759086)) (node (node (lf 31338833158153) (lf 127556167467103) (lf 31338833158153) (lf 31338833158153)) (node (lf 1827023) (lf 990866692060708872) (lf 1827023) (lf 1827023)) (lf 3178801) (lf 85768349646864))) (node (node (node (lf 92368171745412) (lf 94568469676060) (lf 92368171745412) (lf 92368171745412)) (node (lf 93696104730989123407855654) (lf 115461539381284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1639378441600868458) (lf 1044938474622779412) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3285391)) (node (node (lf 5838921751) (lf 9298023796645367906344) (lf 5838921751) (lf 5838921751)) (node (lf 140750441922720) (lf 1004413780731969604) (lf 140750441922720) (lf 140750441922720)) (node (lf 66528440393785) (lf 127550597431332) (lf 66528440393785) (lf 66528440393785)) (lf 107212853477404)) (node (node (lf 6510092321) (lf 927837187193028654) (lf 6510092321) (lf 6510092321)) (node (lf 12470404365078690807826) (lf 8117197971152999383048) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8657838145) (lf 9002920942854914785348) (lf 8657838145) (lf 8657838145)) (lf 107214061633582)) (node (node (lf 96218878664843) (lf 76972189450252) (lf 96218878664843) (lf 96218878664843)) (node (lf 1925351) (lf 846753699786424332) (lf 1925351) (lf 1925351)) (lf 3522875) (lf 100067101294608)))) (node (node (node (node (lf 1106053) (lf 100061329932304) (lf 1106053) (lf 1106053)) (node (lf 7449468971) (lf 1098983321835044876) (lf 7449468971) (lf 7449468971)) (node (lf 15638241477) (lf 7305793435686459179020) (lf 15638241477) (lf 15638241477)) (lf 3490121)) (node (node (lf 1206980094170578948) (lf 864776896805077020) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 138001394393259) (lf 1004423674323501094) (lf 138001394393259) (lf 138001394393259)) (node (lf 8855513644349823500462) (lf 1099005860212703252) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408255)) (node (node (lf 14698111115) (lf 1080959579624177710) (lf 14698111115) (lf 14698111115)) (node (lf 113263053914246) (lf 1044943978019749958) (lf 113263053914246) (lf 113263053914246)) (node (lf 2072701) (lf 9003001997752602951730) (lf 2072701) (lf 2072701)) (lf 1080956277062393896)) (node (node (lf 88859811120682653817520134) (lf 864793391090106426) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133398278219) (lf 8560036922513145774088) (lf 51133398278219) (lf 51133398278219)) (lf 3326221) (lf 107215269396544))) (node (node (node (lf 2483134469) (lf 105561169854480) (lf 2483134469) (lf 2483134469)) (node (lf 7583834153) (lf 108858027065364) (lf 7583834153) (lf 7583834153)) (node (lf 8121032807) (lf 107756703219732) (lf 8121032807) (lf 8121032807)) (lf 3359063)) (node (node (lf 11745222791) (lf 94569275260968) (lf 11745222791) (lf 11745222791)) (node (lf 12685107357) (lf 1099000916034355242) (lf 12685107357) (lf 12685107357)) (node (lf 16846332147) (lf 115454224302116) (lf 16846332147) (lf 16846332147)) (lf 100066497314832)) (node (node (lf 990895282853224602) (lf 1135012670757371968) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12175256455500754599946) (lf 1098989367538212938) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1056891) (lf 1044943972181000248) (lf 1056891) (lf 1056891)) (lf 13087637590)) (node (node (lf 1384489) (lf 113256140816462) (lf 1384489) (lf 1384489)) (node (lf 1567305453124927516) (lf 9002893888271801679880) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3309861) (lf 131954482479200))) (node (node (node (lf 11208351879) (lf 6862945485923151052828) (lf 11208351879) (lf 11208351879)) (node (lf 16443220147) (lf 12818251812) (lf 16443220147) (lf 16443220147)) (node (lf 7315742795) (lf 103358120001556) (lf 7315742795) (lf 7315742795)) (lf 3514795)) (node (node (lf 14161240211) (lf 7084387486198430908456) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 127550328922168) (lf 516143) (lf 516143)) (node (lf 2072821) (lf 990900775847247908) (lf 2072821) (lf 2072821)) (lf 138551552344080)) (node (node (lf 1826971) (lf 9297978763947629002798) (lf 1826971) (lf 1826971)) (node (lf 61028197556295) (lf 127556167499880) (lf 61028197556295) (lf 61028197556295)) (node (lf 2023647) (lf 8117450201319434911804) (lf 2023647) (lf 2023647)) (lf 864786790463569966)) (node (node (lf 7046897705) (lf 747672311309844488) (lf 7046897705) (lf 7046897705)) (node (lf 1585337444088922144) (lf 76968230027276) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3326257) (lf 94569274605584))) (node (node (node (lf 5033517067) (lf 94568469954588) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 122610311200804) (lf 135801968418983) (lf 135801968418983)) (node (lf 7584211047) (lf 990899676335603732) (lf 7584211047) (lf 7584211047)) (lf 3277173)) (node (node (lf 12282159251) (lf 92367030501416) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 990899682979577924) (lf 614467) (lf 614467)) (node (lf 13872528070710259417144) (lf 909818389160460326) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 94569274605603)) (node (node (lf 1335331) (lf 95665565466670) (lf 1335331) (lf 1335331)) (node (lf 14698569875) (lf 74769206771720) (lf 14698569875) (lf 14698569875)) (node (lf 141304157569216) (lf 1044942872938086468) (lf 141304157569216) (lf 141304157569216)) (lf 927848737836482614)) (node (node (lf 129204227498123) (lf 860280996711710732) (lf 129204227498123) (lf 129204227498123)) (node (lf 1990891) (lf 945832893064970252) (lf 1990891) (lf 1990891)) (lf 3440961) (lf 11543429136)))) (node (node (node (node (lf 1138823) (lf 1135007169977434128) (lf 1138823) (lf 1138823)) (node (lf 855780147877691534) (lf 6375637012) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6912794663) (lf 9002893890470824935436) (lf 6912794663) (lf 6912794663)) (lf 3260747)) (node (node (lf 11610988683) (lf 9298086840443081441308) (lf 11610988683) (lf 11610988683)) (node (lf 9224227824150620029082) (lf 1098969576328912934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657969261) (lf 909818389160312868) (lf 8657969261) (lf 8657969261)) (lf 107213658325027)) (node (node (lf 33537051025429) (lf 927841590339813430) (lf 33537051025429) (lf 33537051025429)) (node (lf 7047012421) (lf 1098987168514957382) (lf 7047012421) (lf 7047012421)) (node (lf 70926889558109) (lf 891816085010481208) (lf 70926889558109) (lf 70926889558109)) (lf 107213658980392)) (node (node (lf 127005338443943) (lf 105559559422016) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410684874907) (lf 891787497708126216) (lf 120410684874907) (lf 120410684874907)) (lf 3277077) (lf 105561169879104))) (node (node (node (lf 4630814725) (lf 131948912230416) (lf 4630814725) (lf 4630814725)) (node (lf 1369155862459121680) (lf 115455096930324) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 7584161833) (lf 120952453365780) (lf 7584161833) (lf 7584161833)) (lf 3359067)) (node (node (lf 1140973581) (lf 7084333443002902364200) (lf 1140973581) (lf 1140973581)) (node (lf 12953559197) (lf 1004423675128807474) (lf 12953559197) (lf 12953559197)) (node (lf 16577880243) (lf 134148203675684) (lf 16577880243) (lf 16577880243)) (lf 105557613084688)) (node (node (lf 221207) (lf 1080983768879988826) (lf 221207) (lf 221207)) (node (lf 14698504331) (lf 1004423677276291154) (lf 14698504331) (lf 14698504331)) (node (lf 974959) (lf 1044946171204288568) (lf 974959) (lf 974959)) (lf 131952938975267)) (node (node (lf 57727112241189) (lf 119853210615894) (lf 57727112241189) (lf 57727112241189)) (node (lf 2072797) (lf 9002902895471056437256) (lf 2072797) (lf 2072797)) (lf 3162411) (lf 1135039060579942512))) (node (node (node (lf 7305658333200028598407) (lf 756690505747988508) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1999026) (lf 122608700391460) (lf 1999026) (lf 1999026)) (node (lf 16040943787) (lf 120952453529620) (lf 16040943787) (lf 16040943787)) (lf 3260771)) (node (node (lf 151734483853330) (lf 8855274917277769089064) (lf 151734483853330) (lf 151734483853330)) (node (lf 1564847) (lf 1004418178241675324) (lf 1564847) (lf 1564847)) (node (lf 8121147495) (lf 1044946171204288548) (lf 8121147495) (lf 8121147495)) (lf 783715955829489692)) (node (node (lf 1564815) (lf 837765196256067630) (lf 1564815) (lf 1564815)) (node (lf 12322920488879339913230) (lf 134148204101727) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8658067577) (lf 7453376426261984362564) (lf 8658067577) (lf 8658067577)) (lf 981891932828155950)) (node (node (lf 11342758024) (lf 1004411577682149384) (lf 11342758024) (lf 11342758024)) (node (lf 827427) (lf 891789696731086860) (lf 827427) (lf 827427)) (lf 3359031) (lf 864783491727163408))) (node (node (node (lf 11476787339) (lf 7084333436405832597532) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220062870) (lf 7248535588) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7449927759) (lf 990900775847247892) (lf 7449927759) (lf 7449927759)) (lf 3424633)) (node (node (lf 10738647176) (lf 92367030583336) (lf 10738647176) (lf 10738647176)) (node (lf 1663171) (lf 1044942872669577284) (lf 1663171) (lf 1663171)) (node (lf 8389615675) (lf 8117450189224807006246) (lf 8389615675) (lf 8389615675)) (lf 783718698635870248)) (node (node (lf 417827) (lf 1135002771931463726) (lf 417827) (lf 417827)) (node (lf 1728709) (lf 891787497707831304) (lf 1728709) (lf 1728709)) (node (lf 3227907) (lf 990900776921169990) (lf 3227907) (lf 3227907)) (lf 1080971125167358006)) (node (node (lf 8633859947400709554314) (lf 891817738975625228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929278100447367282850) (lf 1098955282677268492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821) (lf 11543707664)))) (node (node (node (node (lf 1597579) (lf 1080966172666970128) (lf 1597579) (lf 1597579)) (node (lf 8781505959233624260750) (lf 122606686879764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15638257831) (lf 909804097791148044) (lf 15638257831) (lf 15638257831)) (lf 3457359)) (node (node (lf 11611119757) (lf 1134992876326813724) (lf 11611119757) (lf 11611119757)) (node (lf 35738222026781) (lf 882798991828877354) (lf 35738222026781) (lf 35738222026781)) (node (lf 140753663541480) (lf 1098969576328445988) (lf 140753663541480) (lf 140753663541480)) (lf 105564055560256)) (node (node (lf 85837127663781805736280084) (lf 1080966176693944378) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 180326886850628) (lf 990902981514461258) (lf 180326886850628) (lf 180326886850628)) (node (lf 114852675792889672658419804) (lf 945863679390810168) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 107214598930486)) (node (node (lf 127005875364007) (lf 8855419045659984740416) (lf 127005875364007) (lf 127005875364007)) (node (lf 9224371956933029609626) (lf 74774038904840) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522845) (lf 981897981551394894))) (node (node (node (lf 1105927) (lf 8053850128) (lf 1105927) (lf 1105927)) (node (lf 12550856883) (lf 7248273428) (lf 12550856883) (lf 12550856883)) (node (lf 131957033582820) (lf 91263223513108) (lf 131957033582820) (lf 131957033582820)) (lf 3277149)) (node (node (lf 10035172900632860393480) (lf 783718702192640040) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12684992669) (lf 107764957872184) (lf 12684992669) (lf 12684992669)) (node (lf 2007157) (lf 1044938474622779428) (lf 2007157) (lf 2007157)) (lf 13086933008)) (node (node (lf 1319067) (lf 131952939040880) (lf 1319067) (lf 1319067)) (node (lf 1663117) (lf 122609640243282) (lf 1663117) (lf 1663117)) (node (lf 2105583) (lf 1044950569250865208) (lf 2105583) (lf 2105583)) (lf 11544060024)) (node (node (lf 57728185999399) (lf 1135026961187274842) (lf 57728185999399) (lf 57728185999399)) (node (lf 778331) (lf 9002920909869565952008) (lf 778331) (lf 778331)) (lf 3326251) (lf 783712100156669968))) (node (node (node (lf 2751602697) (lf 783720903631814684) (lf 2751602697) (lf 2751602697)) (node (lf 31339772796967) (lf 111055640977444) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126030764498567338) (lf 882808885621522452) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3195245)) (node (node (lf 1237015) (lf 864783493203755048) (lf 1237015) (lf 1237015)) (node (lf 96718788228421268288241696) (lf 891820484734795844) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986667575) (lf 115455969345572) (lf 7986667575) (lf 7986667575)) (lf 864780749122306076)) (node (node (lf 4362346525) (lf 864786792409727022) (lf 4362346525) (lf 4362346525)) (node (lf 1966286) (lf 630578718380752904) (lf 1966286) (lf 1966286)) (node (lf 8658034801) (lf 7748542345840383574084) (lf 8658034801) (lf 8658034801)) (lf 1080959575597277230)) (node (node (lf 1400875) (lf 1044909887320743944) (lf 1400875) (lf 1400875)) (node (lf 1892581) (lf 76973061865484) (lf 1892581) (lf 1892581)) (lf 3359035) (lf 1080956277062172688))) (node (node (node (lf 13624500363) (lf 783712105122873372) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023593) (lf 134155384815652) (lf 66524816023593) (lf 66524816023593)) (node (lf 16175194343) (lf 990902974870536212) (lf 16175194343) (lf 16175194343)) (lf 3187075)) (node (node (lf 6107389979) (lf 1134999473396580392) (lf 6107389979) (lf 6107389979)) (node (lf 1876165) (lf 1098986074036666436) (lf 1876165) (lf 1876165)) (node (lf 16980599003) (lf 7748515309948968140842) (lf 16980599003) (lf 16980599003)) (lf 878304193193394216)) (node (node (lf 1315073083908046852) (lf 9298023804341949300790) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 2007237) (lf 747672307484622856) (lf 2007237) (lf 2007237)) (node (lf 3211529) (lf 8560280153176907939914) (lf 3211529) (lf 3211529)) (lf 878307492936286266)) (node (node (lf 103365704237196) (lf 945832893937762316) (lf 103365704237196) (lf 103365704237196)) (node (lf 7047258149) (lf 891789696731381772) (lf 7047258149) (lf 7047258149)) (lf 3342661) (lf 864786790262095888))))))
set_option maxRecDepth 524288 in
private def p20594 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4616a8df88d1f0b5c6f743cb8ac20f2a346c02d1b411a2e2008dc08d0f10046e2413389fa04ca342c2311bb91a061648de08cff05c46f4467985d637aa339c4531bbd19ae1df8dd48c9f05146cf4643806636b20c2c1710309049e01c81268c4300e4033417f82e205fa0f0c17503c109ae166826a831f05cc0c7418d82e606320c8c17303210cc6177833084db0b341364267859a099a142c2cb050908461678210830305c40c0423d82ee08f22fac2c91b110b7e16482de85fb0bac17e436985e20da2185c2ed06150d96178836486cf0bc41b34393877e0e4a1aac3c306a917ce2fa85f28bcf17d42f345dd8bea177209ec64f0279183e32786208bd3193c30745cf8bd2173a2d8c5e90b61163e2f4858e801b190c006458d8c861632315c6430c5519a633586688c3f19ac30f460d8cd618322e2c66b0b8918c633c86308c1719e430540c98d0e0322337c6870d0918e634386388bc31a1c2f046558d1a19522bec68d0af918de34686368c5f1a34317461b8d1a186a2efc68d0bbd175e34685d68ccf199c337463f8cce18fa31ec6730c79185633986148b9719cc2e545898ce616222e4c6810b91169633f85a48ae319fc2b846238cfe188a29cc6950a71196e34785388cb31a4c29c46578d2214e232ac68b0a710f7632b83dc8ca719541ee45a58ca60f722d0c65b07b9164e32c83dc827b169409e457d8b4204f2064c593019100362be800c8aef15dc00645718ae20032145c2cb05150a0e1658282850f0b2c143428985960a221c8c3bf07210e1e1e0838687130f041c4438b87820e2a1a9c3c306a50d5e1e18356865f0bbc197433385de0cca196c2ef06590dae178836a9c5f0ef41e543c9877a0f22710c1671c4138761698e1c9c0705e47014e0f82f6383a6fdc2d31bf50f360b283cc83c7114c0f14dd9897a37626d8c2eb1b6136fe2028dbe9ba30b2c6e8436d878a0db2235c2d708d5086616b8218843f0b5c10f435b878e0d6a0f9c17b03e507de0bd81f683eb05ec0fa4399878a0e6219cc2f7067109ce16a827284ef0b5413b429b85a60a6a14ac2d3052906ae0bc81aa834f05e40d341ad82f206b20fcc17b03f1363e03b8d8e86e70be41b941a582f20692189c2f5062509c616a827084eb0b5413a42ab85a60aaa126c17d049907ee0bd81fa86230bd4188430d85ea0c32187c2f5061d0b8616882e087430f141d0439d878a0e721cdc3c507350e7e1e2839e862b0bd418a4df382f637ca716c3490405168e2d1813c8c6b193c31a45d98cf21762715c483093d38a60b682e49c4f1664338431580aa10a418a4e25815e02ac0104e2387d6006c0d44e21877a159c1e54e1f81f6047a2cfc5f50b3d38762808294879f0ef41e74e1b883e110a23ec47f08fa0fda70cc2d501da09c270bc4eb1c2b192433bc6790ced384e29e85450a4938462b485269c1f0bdc22e83f6852f0b4c14b4e0d827e052407b4e0b88a201ac1ee81e10cb616fe2f485be9c13051c0aa80f69c0f37fc702c169029204ba701c04b0355380621384230aa908ee0bb823a9bff05a407b4dfd8456258a6fdc501052d04ce2b481328b07190c2c14df981da09da6fbc2f5083a0c426fac179083e069a171c2d102da0ae4171429985a60a626f9c45d00fe07e210ec2d7043937c6168816b05c137be10c848b8916121c1fb45598ab214826f6c0311bd5078e0ba806f03c537ae20182fc8bfb190c2fe4de9818a00cc6d68de79b4a03622ccc6430b3137962ff859b8bd2166a6f1c3e707d214326c9c4291b2537862ae82de879b0ef42b283cc8c0710043014ddf80de07822e8c67f0ba13776112822f0ffd376e6ed8409080a35ca6edcccb080233326ecc0d106e509a616682688b831a342e04dd78c8e1676343859c89f713f427d83f6835305e40d44d9382f2364a173c2d105cd375607e839286db140c1b6839c9ba717c4326c64f0c99374627c80ff050d373e1698509026711f42aa4131826204fc0994dc387ba370c234418587fe06126e6c07b07da0fac1f381fb021200822d4c5a90aff1a042bf418782e2061a6e5c5010aa937262b485249b8f19842d54dc58a3211a26e1c65d0cfe194a2bcc5790b55370628c84c49b7f05c401781869b7b113c2324dbb88a211926dcc5f90cc319cc3304127824e02822bdc57b0cde1312308c6110cfe17da2bcc5790cc236de24a84649b6b046c0474db38c2219fc2d34db1880e00d417e4daf818a036a6d6c409030d36ae0b0813d0796168434686449b530bc425180c506d5369e06d8da58b5a165e33385969b47184433f85849b43046c0484d9f8286050410e854d04ed11ae241821c88cf11ac1e984669b3b113c234421b85ae086a296c3c7091a0d6a295c52b0a7614b2314c0ed01ed180633f86108ae715cc30045b78cfe16da301c51b08d1174e2bd86288aeb15d430145b58b6a1a042e94d9b8c2219fc32e421785ae085a2dcc5b50d0216e22d9c67f0b65366632585918cd616426cbc0f101de00826cac0eb01d20082172c2d105c9364e02a81aa85570aac0b582e49b1f05e410981f2830705c40c147618ec21e4c35c822b0ea11d866c78761044e1b226c8c22904661ff26c7c22904661ab2028c04f00a205626c6c2290466201a6c5cd8b1b1a00940148bce9b1b362c5b7802f16b5362e013802d00662d726c4c16705bd) (ReplayFast.packedGroup 6 0x129e0e28182892f286c16389f907fe129c75e81af092e0602253c9f9005200bc01b82c71dfa272224bc9f9005e00dc16385ab0cc2104c1a389ef1411104e4fc82c707fe2be46db8451089e3bc2163ca0714360b5416b89dd009606b420989f91bea2d3c202817114b23b7458782ed1d7a06bc0c085a70b4a16ac330846909e61194249849707d20f9c56689c705a60b1c1688ab91d9a093459c801d0946129c0fd8b530a72093c2ee820115b20b6c492891501ce09b2503cdf514360b5416b89dd009606b420989f9169e10140b88a591dba2c3c1768ebd035e06042d385a509562ce4252837916a527766fa89dd1df60d1c6fa8b4f1bea281c4fc89dd0052101452c8aab164a01b477285a70b5e16ac300858d0cc20ccc047846907522d141a28efb9df62bd2772cdbf13f12aae6fa89f9140e10144ee80291dca2aac7818f058386060a781c06b0b5e1634780c0bb01152966228844f15563b9459249f994b227e44f4802d142927be7638451089e27ba77eca1b1dba0d1c77e4eff8686298252cceff13f329641a38a5293df27bc77289f89dff37d42a9854305ae0b4453889e914ea0fec7808a4b08a2080c24f8495121e24ac23282271dfe198a780cdf514e2125452c8a531bea29c47728a61089e0d14535806d07f61194331858d011e046c50a4eff8b1a3ba277ec9d306362b7252ccdf514363b74538831714b13bee6fa8a1b1dba0c7418c8b0e9df3031406c4df585aa286c16b8df503aa3b22777c44f1ddd3bde28c8d9c9deb0fbc0fd4b41818a0b4c16a8ecd049a12cc5a04ef3818603145268ecd14cd3bc654e8ee515c53bbe24884649db70b4c16a82d703ea3b6c0f94b059142089c4534aa1960a11447728aa09ddb07ec1004eeb80ea07ea774c06b01152c1676e8317160915e622780370af2061a773c3e703593b9616982d71dc7117403f81fa9dc33afc3454edf8b32036a76ec2d505ae10a402a81ac9db70f9c00b81ac9db310140c38dc71b393b5e01b840b05fa17fc2d881869dab01b45244ed3809a0c4a768c06f08a60cca549c06d011d2a262fe82fc9503379c0c34a498b5e16340474a1b9492286c2028a929437292450d8033030e16bc2cc80d9018a030c5448ecd15013b3e01980d89d9b0b4c16a8ecb81a212f412644638cc2118a764c153028a03da760c2d305ae3b02763c3fb1b6d3b163438e6d011d3b0e2c485aa9d8301d40f94da5806603646d281829d7f199c2d64ebd85aa0b5c0d2c04b03493aee16584f70ca93a460a1814b1d211e7e0bd817904311e063c0879f09f203fc1454e6b8ada36b225dc4bb1cd5148e27b85228963091c06984b104ad39f60108e251cf93ae6019817e9d6f086c10e81e9032e0fda75ac4d909d53ace48e829d0c670d24104435581520d5230fc53d0a9a127a298c0a70c6618bc30f864506ae14c47534eb182da0b82757c5a90305142e088850b073916fe2ad85be9d5b03ec27b82869d57156c1d28e2e9d53159c753c165079d3a9626f80e704d53a8e1d581209d433a840e881c319653a865ce81c5170137be6cb8021048209d249ccdef1c5d21a64348939074e21c2434c3a5075621a274fc4d909d93a762b682e69d370adc6f84e9387520cca742c105055e04aa726c3b91c9a3a4c0104e3b81ce3a122f6c5e10bd9111e27c8e3a888b11141ef84469d3302bc0ce821c9d2f00e40504e89891a3a2274ac61f0c953a4e080812c9d23027c0954e8f846222ba2dfce2f0b7e1482746ce2504393a2e17c82f707353a26059821c9d0f04140974dab8772052407580e91c1639346d54e8589be09a2741c337021e0e7a727ce4f0c393a0608581589cff0b9c29e853f1cf11a2634481208b8717842e14e7d83ce086a73dc2cb0bbe15f414380df047209d273bc1930432085c2a68e769cf3064c10e8e7782a209da72bc42900aa0c4a154c2a91cad37560598dd48b7b163c2ff400d801a16f272cc5bf1c5d18e631c86469caf39640f282e5027e050c72b4e758c9a38ba739c1df1cab03ec72a4e718202040c0104e5585463952737c53d0a8a14a2736c58f0cc90d5623d83549cd712dc2aa4e698ada0b92733c5f10c9a0f3a732c45b03f5398e2b885a7030d398630583229cbf05746d0811f8546047a72ec55b1c5d396e2b58e289cb3079429d853f0532052c71f4e579c7e151c14c4e5589ee0a22729c3cf064a3946306864a9c9f18c41c54139814604e46fc4e4d813604b2725c15101ed39260f4845e9c8f365c13b4e4581520d5a721c50b07411376183847989be039c1c5411f89ee03ec16583ab0ab605841de86450c8e177c2ce866f05120a1c08f81210a4614846c4806b08a2129406184650cba16dc2e885a503c208ec26e84790ca9390607682749c7f079410d46898b3e1a2271ec0ff09f20a2271dc0ff072538e60fd82029c6f012c0d44e35883e06a2719c4051b7e38c66e38468879b05841e64e0b82d204b26fcc28903be086a1e6c3cd1bdf375c0904deb881a110a6f4c471060e0d5a6f0c3070645377e02480669bbb120c10d4dd5891a086a6e2c5d30bf516fe33786468b4316fc2d04dc182d60b9a024c047009205622c9c00d0b2536b60b682e6827b04f432c4dab812a0082335c4f50cd536862ad83ab1c5d367e24182188bcf179c3284d898a421004291469582ea382a349c3bd1b55)) (q (ReplayFast.packedGroup 6 0x1a02705c3b91c153ba60178ee91d86060a6d9cdb306653d1e11c8e3a9e8b0e8c1a54f1b8a7e36b2048c091109116e62dc88ad0fea088c4874e159c2a22b478d87f49e870a3412b48c991c609ec4644f41839e06e464d4f3f9e7e2e740de8b8c9e7f07440dd8cf296ff07340dc8b7e824701cc0914f078ac23af2750c3b50a492f2e02a81a8970f2dfc0de8b86976f2edc5e58317175d17be16f85ef0cee13ba728cf071d4122866548e511701048e09180a08b73228411282310fc906362dc818c91431f3c11588a09e4f14fc6d68f269cc3398430e4f3d860e2492793cf271e5d3cee1838de1071618bc3044e51863232aa33ec4d105fe10422ebce51079d09ae33a867d0bae17cc135813505bd3ce60b38ebc9e6f0c1c1c54e8f9d1e1fda733c1671ccd3cd66d6892a9ab70c6c18e8d5a9ba738846e985f49ccf159c73385f49e6708cc3fb4f3184562442797cf2f045608a43f54f2f920a08cc3f24ebd9d7a0f3a796c1930d213cae2c68aee812308c43de408d89b613ba001c09100060232794c04d1bed3c9e246835e9c2b38543f5822f0f9d38561188233114d19a670a83ce8933192c33484989e4b089c4874f23914e22c415088a49e4301341884f1f81b6002c0474f1d818608ea78dc22d125527e64fc85fe9e331ef43f482a30ff128a62a3853f1451125e2028496964b00bc5924e7d8f3e39f275bc48b1d6d3a8e0b08ea29b5705046d54f17805e060a78ac03303052d061698b409e2700c417e43cb877a0f2a786c1d51e19066607881989d5b0a8c7564f1182c236826f6c2eb1bd919ce0ba86728c8705c432145f58ace17d2171c56b05c53a8675081c1039e2e1a787c06b08a20782786c40d1c353c2e20c841b0aa909a626d826880a7014c1874f09829205040964199833209da783c059039a3a82781c0a706a5121624283f69dff2ba4227834d1dba119277ec07503f13a061e28e809bf303e40a58df89df705840904e9f8ac23a7a6ecc0331bb12abe5988385155d08ee252823a8bbb03142ee4ef38c460da2778c0c501862ad26d3c0331b4e060a775c0c51b492cb64f6811b14dd14e61c78b2d0a713b96216849e9d7f3afc0c144a7805e0ffc25345bd931a08ac4a845a585fa16f404743638ae20d8c2d24edd89220d7a766ca8f062a2c320f1c38f03c53b0627586770cad37662518dd91b5d3af670a84ee9d6712942624e278c2219e26fac44f0c4e174c30a85fb0666000c33c4de78af617ea55cc08f0b16165c06e4385878a0f1c1c1c07f08ba0ce206ac02d018a0bc406a8dec86a300d455c413d870a0e0c1a8834f027937961e28b529bb3389c2624dcb84ea09dc121819b07ed37165a983809b7336e41e3835e81ab379406a4db98aa2150424f45898b1215da6dbc135079d2d4e17c8dd8969f01341874b47889e286e2018a1a968b0ac46fd4b418ad2372a59cc04503192cb61ed836a895312a42558286964f036c2cb858a964b369c6df4b1f8b360352589c5b11b7d2c3e27f839895ff080c10482ad03f52bbe036808a95d301b452cc44f066127be4f7862c9483151429e8a29899a149a4e4cdc505f90d0e01b840b05f904a6094834308162902094c343025228a40198ae914b22722574cab114522b660618a9d8066379a53dca7b15392aae00e81fa954338c40c14a8983fa3b020f1c0c709560daa006c00d03c529ee10682c692430a9449043438252294c1a18a4e942b101c01a89f90bfe0bf24fcc0c313dd27a6228846886872a841a145dd871e0daa1a1ca15068629322eac41d1da50d0e163825f0686299c01a80c301b216542e8823b094a0de453d4343806a030c163825f095608ec54485d482530d0c5558a5313d204a453d824f142a293c52889f90bba292c56c82c705a60b5c168820d05b6254443b82a3099e259256cc145029a0df409745dd806a0b4c16885dd14ea112416d82fd0bfe17e42cd866101b611a408e82a31d6629aa094c34314a62aac4f48129142a00d416982d5049a030455c49ef8b360362094ca7502523bcc50a4129942a3b3453384a313de19c4262850f07de091c1f9817d02a60b4c0a282d10a3614645288a6b02520b1404b8ad9007203da56cc2c70bba292c106803505d605cc010803f1dfe01bc0068672959b16cc0c64ab981b2165c2fd8db095570d0c5298aa1880629d21a1c343081629662028af8868729041a149c99392060a520c9c9140d286e17e8db908c9281e01b857893f303045a049ef8bfa36c24e4c1b1058d0d0e4f88a2900660b1c0d889c9030616ac3308343153a07f42ee8ad515f211244eec4690a3a0d245774343858e06c40198ecd15d227240c185ad0cce16bc2cc85a70c4616dc062817303be08343398ae313ba128c6d784c506d60ea41a18aee93bb2bfc127820093930b1c16a82d705a23b0454e820d120a2404488827b157d271e0d881828bbb0b4c16b8eea8af3060c54485ae8a7301b41c7833289e7007412644978302104e6e38464858f104c1a38497058e07144fc4497858e13cc24b89f907fe060c2d586611d8e1254227846708260cec1a28b1f0a320dfc59644f39412104c24b89f9058e0ffc0e281830b5e163419d8345164e2d1c036808f02362902209c49713f20b1c1ff818713f20b1c1ff8a1b1dba16ac3308413062e2c4c76385791541104e2d586610825) (q (ReplayFast.packedGroup 6 0x6241328691102d121620c87ed0406115c10482ad03f6007c7008ee303be0a744238fa31f3214fc6d6854712e625a44b688371f6225c427b848f12ee12146db88290f860a241d385e79cea1792247c419091e1fb2242c5ef090a0bfc7a285e68bdf14fc6d6854d1eea1fec4ae84db04f610b42f745e789a2095c11c8e2f0bce0a124bbc3b1073d25c64c4881e92af1b8411386d8908f0b04104479792ee211a0c7c045031d1e564d3822712e11d964bf8227129d1d8e3ca82270eca1d8c08f89568f2b1e543cb811f131d26266c88818902726643e182a310311fee3fd88128a2326244a880a51c9e261a20cc4190a7e36b428887ed1f3a3eb6362875b044e1e3a7d3c5631f4d25be05380a512cd252e4bd8227129520fe4b7883e92d70e7c4b54db7905203f43e1499985420a943e049759f72089c4ba4753855a0a62288c53f0fda144420c87ed1b6e3eb40b289990ac2020c1e7864b0b221d4c05f805903b91d4e24080a7014a1d4c7ce4fb3874a22327d6c7ed013e3eb27d7c167079d3eb620c8db7133215843f68fb1079e191430d86490c6212042368f9d0d7a3d4435f4db788321fb429f8dad1b6d20de41b88309b6f15347d7895d83ba07640258db68ff71fec119895c93331fb420c853f1b5a26647ce4103820607727cec1dd03b2018c7ce8db6933326643654f9d8a9a3eb243fc893044e21fa4bbc977044e26b27cdc5471f363ecc23e4ebd8ac2136475e4f0784521efa4a6cba10632349a3fdcf0712f910663f6853f0832144615a8e288833126c3f6854d0ec23eb43f68f9d1e72106421f8fb312e610b423687fb129a3ee428889689eb70ab47ad45118aae3ce47de83bd1d4e1914288897d09b63aec4c682ad04b514462ab822b128e0b3426d8510929b08cc1138163129a25d47db887c8ff725cc216846d12da1fec416880d10621f0c16684db12e614444b44f39857e096a288c3bd02c23c4424c86490c8a19dc32a851109d51fee4b9842d0ff6136c13d897312da3ce44b44fbd91223eee11588769f1f08fc7c782969f7326ac11589649f6f0a947dac4db04f617ba7d9c2c114513c9e0228f269f5f1d847d6cf7b012e02740cc4813901a1fee3fd88129e0f08ac4a34dfd82ca3c1a6c6c5631e7126663cc82270ecd25b62b1855f10591b1e36382290d692576113894c8ff708a43fd4837901208a4422480192ba20dc400496992d236324aec95d0456089c4cc496992da08cc7d9495d92ba08cc4b44d8d9f5e20f241bc827045220da4b7c96f044e26924b6c9a3044e25b24b9cfad1b1a26a411389729b1b36346fe4fad9f5a210a7d9c22b12bd3ec60b38f70901f13644074faf900608a44154fad9b1a20ba7d5c83f108e0eac3e54fa9815208427d3c557134d3e960178e8e9cb30eac72c4fa3857e0822247c20308ae123a700c07b1f3d123e700848f084607622ebc5d706450b7e2b182de9f4315842b189a28bdf158c2f74199833237ba7cfc45703f53e7620684889343103c244442188420c3244ac895074e26827cdc2c1099238427ccc17b040538062a985470aa214fc785848907c2123a6dbc5530a8e154429f8e009aeb35d418c8d6a8c3b0c1c1ab861d0c3618c43228db71e6d3e5e039807102b13d4626c83071ea20e2a7cac07b02b1380670081ac9f273d5c3df410380c606b40ec410182d2381c097806500c6040408180211f2305f41284f5f81ce3d7a7c7c14904e9170e0c482390422170c1414f5f874e03f43494ea387563d7c7514f8b860e3e2c1e74f8d883211027c5ce951c893e264808f87844e1f9a7c2c2270e3903c613a827301e206a27c1cf3d12593e06113885e827f04fc1724f7f820a0abc11f82969efb0ee40984f7b82f205f41394e7f886613ba244c419087d121624484848e8308ac481473f81ce3cda2dac5b5047912f60be82f9097a0fda327ce7f0326193a39ac73f0e820fda399c7330e6a0fda7bcc24304e93dde13d808c9eeb090c7204e8f880a060a487c3cf0c92176433b8ea5037a0232486ce8f127d1fb63f68f1b121e120c483c90d0fe51fb648387ed121e120c79ec911044e1fda483c7ed1e3624b23f6c5611e36243c240846d1e7a059c48382270fda0f3c322861b1c8a0c1c3f749078902120c23687e5120e029c75486450c360d5c18389089e7b1584240848308da241449187eb1d4e191430d8f3d1c893dce05a81589ee305843e14f5d9eba0f227b7c07703ed3db60548e4f81ce393a7b5c4f70509396672c85229c9f0c1c26f8e4e9ed307140d88b8e993710e419241d183a206ec0e18c9a921b24a4113890c9ecf0a340fa4f658ac20f3a7b1c01d003202d2582cb051ec61fac11087e49ec71f3c582cb05045a088c4824f61847e1f521c4c0e707113d7e6eb8e2e9ebb375c77d4f5b849a095a7acc2a7123d164e3f9822b12190cae19585929c9f393c1ab4f5787560a946e94f55832607625a2c23f168909a611c82689ea715941e74499886612627a8c13b06ad3c9679787f51e4a24aa757ceaf00c13d3e01b82fc9e9b095c12282c48933159424c83ce9e6b13442084f27882e0c2a487c35f091a3c9c29f87f5121e089c79a4497889e125a60dc31918353d2e01b8182959b2b342d34f498ac236626bccbc91ade0c646bc446388c616aa6ccc165079e366405f4b39882e2ce2340c15f054a) (ReplayFast.packedGroup 6 0x3cf413d8f888ae311ec7b6404194de010476b834715e50f4e1e38e44831b012c310404180823b5c57940418082276c0c681af0076019c0d8804b151d06360c68af307a60cec59143d3956e281401781830b5619841e3835f1dde2d2a0c6ca05005e102c2bc4041940a00bc0b881c30176063458682ed15522c8c036808b008216142b883d314752aa61c28aa91dd22ade2028b4a831b070c020802f078e0c545478ab716460e14554820d03192ade03680bb005e022c2c685af12a62d2a020c3c70082010c76643d988123afc34143d3818a030c55b8de5166d0f46251836a831b01ac0c641e18216034a0c6c3d907a60f440c681e087b3060c56685a707b216dc0f04acd959a060a72dc56d093d393e1d581610b7d24e60b089389c8b10741864e01821e3802344c6890a41390e0ea844495b32b6475c4e0182160082088c1111c8537661da83988a07140c28383f69b9716c47d24db781823692315c62b0ce118ee6bd863b075933d61e183bf19e9368e1df83c109460d921d6c3bf077a14641d64d7b87860efc227832c9a67072478a44a7894e284267ac06d065d33ce08d83ae98330efc1e080c506cd2f2e197863b8c0218ea4e3c44f0665114e20589c6835b05d4229405180a206b25b4c48308d62da410c4b8787ce0f842214897860e26ca25cc307112d12d625c84b50aa92da605581f896cb107c0d544ad895e12b42aa4a2995de368c57449a58aca3a9a4cec12d1333020c09448bd845222f43ef822711c5263e4bb8444929b25346994229931e08cc11487d0931f22dc11587d68843395c10e848d0841262e3cf80211c4a012c10e498991ca1f8411988fa930f06c40e08cf2930737cc1a5421f82f2087a4bcc2f705e60d2a1fac3f307e912c631a860f1ea10fd61fa84b1004125de0eb841f087d25d626c8f3692e30944259824c92df0134033496d857a396a4b5c5470a76127a4b3c4cf076e14aa4aec09f02612566160852a89f710ec21e84fa8b53102c77540dd817616a403040d781ba001406b495383863e924a5c44f1d8d213e150884e928b214447382a3119d108e10a84229193223c4d383a91339231e47c83a910ad22362048dd8903707ac40d476388161d8a445c5611f4d22062af8fa090ff13847bc487b88f6391243cc4e11ee90d8e2148bca85e30bc41b1413d878604f243acc0517fe0c5c5fe4835806a2d1a0dfc1bf03923262419ccf11a8206dc658482180f60a4406681128847012c211463d8c7a17e21cbc07d072e044a40dc10d0ea5022608d80db001602220c8c045032119ce1608e108b43206c13c827f1305114e22985a10ce5207645388af04f6228a40dc9a504fa25ea40bc8e1118e09ec47b480b914e399c45547fd96ca0c5c5b447cb863a0c646bd45bd8b7a24aa3e0c1c7036a33d23cbc17b040116a62d4817e8f2b09fc13e891483a307447b48b868ecb1c5c37e827b0e091d8e20183fd19cd1d7e1ff8405081635ba211c42303511a0e25184c48cb705847ae45ef899a17ba2fac5470a7e149c51485ef899211f22f5c8c911f5179e761817e8bc7100c6ed45e1899a10421aace9506a916f62de886c84cf136c13345c5863230622dec29f123d15467bd8dca870f13641c345119bc217a42f244e783ca0ab4100448f9eb6096a20cc5610cd23a7a141c813106109964ba82331f71084620c87ed0406115c10482ad03f601dc7008ee303be0a744238fa31f3214fc6d6846d0a9a0994141848f09ce124424085e70aae144416584f70aa2223c4b7895f132639541e185e30bc2171432d821109b60624348894a8aa3155c29f8dad0a8e0ef42a886450b7a0e8c1d583a5073e22322dec1651c5d154627b855708da15342ef8ebb1caa0a1426d82391c82220a288c557090214fc6d6846d0a9a261c445898b12a2029c0ae83ab1c5e19142e0821103121a44288897889cf25a47de85c30b79123e29f8dad0a8e11b4164822702c608cc2ae848f0902179c2a8887b12a6259c72a84f70786177c2f085eb0d06196c16f84e70a420e8c1d4896a8aa3058c00f854708da15442f783a307560e9474188788bdf13dc1de855d0bdd15462ae81630aa615442a68875075638bc32885f30bea09ec4a280ed1eea056423e843d0ebb03d40ee45e7907e21fc3b18f10891f08cc11389690ebe1d7443e8955090b047c78842838a7e36b423687970f2a15840b282831f72259424089951f16266a141c5610a7e36b42a682271102256407d8e671d4e09ec32287650bbe390411c828284cb10643f6820303be0824156829d108e3e8c29f8dad090a1204132848f0f8620ac40c85c382c239541d5855b0bcd123e3f684191f46211c104829d055a080c0ef84850902099422b81fb0a7e36b4236854d0592157424785c309ee1f043e38803106639541e180a90bc617842e2865b0422136c0c4869110211f067d185470f820e8c1d583a51d061f123e0c53f1b5a3e8c104829d08da13dc2ae83bd1f6217be71786450c8e194475d866f0be6148427385f48b8711b42a687c1103a206c3fe8f110152191432885c10be608442fa818904f61a44405448f8aba20fc3e58fab10423ec42f38e5484cb14fc6d6846d0a9a1f343cb88411062202441a882302c203ec1de82c9015209942f585f504f6205c34885c31c810996236854d0b82177c2be82110506)))) (q (q (ReplayFast.packedGroup 6 0x10b421882f10ace0ba43bc876f0d361dcc3b88165079e191430d86490cee18c430583071ea225d475a838701c63c0c18f847508ee101c1b0832a886315a4715842d1e86159c7bb87a30a621ea2194cf430f4a0bc43bd83098a621eaa178c19303ad0af615e879d0d720edc19489790f16020c3c781650b9e1b8407e83a71eba0a74267852a857b0af43c784310dc20e8c1d28308857b1e3c2ad86b902ca38bc322878f046a1d442ad83bd0b9a0b3c15e865505e21e622e7c09f0e5510c6218878e8b9b0bdc17c84f71eb510c615e87990aae0bc411a8751059e0bdc17c83bd02c20eac71786450c9a196475d8f5a857b08d43a8847308f61e4c1ae8786846b08d415e83919d3638e436a42bd846a0e4421882bc8b93020c09042bd9c720af22e3c3bd07861e8215ec2bd02ba3d0c1f983e507e20fac39687450786029c2e3864f0e3e0b343998f110c8a17242be80e70e5d172617b82f901fa03ec39881110e45171e15e86f3046239ac39e443185c608d215ec6c51d361a8c15e86c90d5610c44b686ce88630aa435985c303be377415a81431cd10af6365856507463a6c35181611e861af4717864d08e20f0c21886b305961aac15e865909b21afa15ec2f705f213c427b84f90d9e1b042b582bd027e0e82218c2a90d5505ae0b58e9c872308d474d8390885f0ad453d4391846a007c00a89791c720282194c2f705f22c3a190c32107520eac3d643218dce0e9437242f189b21e2211acf6509221ae47a1878704160bcc17b878f02ca0bc41a580830e56027c37082350f3a0c841d586470b3a1dfa11ac2f705f2143c11a83a71ebd08d60b280a70792192c2c880bf00be0ca411a84670b92197a194c2f305ea35dc18c8d6c86433c447558f448613041c3c54253847e094a178c2f106923e8c39542f187461ae41a485cf01763d943c786b902ca3d0c3c386e11836192430583a30692173c04380850922082c38281af046a171c2e685fd05e238ac2168bba85e31e643c786e11836191431b86490c1615a43ce8bbb085e10c41d1869d07620bf43c5832101fa13d4335832907220c241784bbb9bc21e22382cf650922006c1f283eb002a0bdc38280670f32110c21c8c9b17762d1c5e44c1b87460f222e7c72b0dc23d0c3c386b91eca1e3c0b280a70b9e1c1402f80bf0b22192c1e445cf9e861e1c0b28491014e082c0d787990ac2366471786470b3a08d42e7866518361dfc2334c1b85e60bd460d8c149ecb3d0c1af4f5f961e1e2a3bfc12109ce1dfa291c2a30a45376617b82f909fe37627a1c48d1e853d6e3bf84f502221e2a7a2c78b020e1b82298c3070a6213727a1c2f505ee02cc1ad46f98df208b411086ac8df31a9411386f89e830c1c745c35d0f41041e0838e8a9ab30c6c6ac4f3d9f0a1aaa296c0b30a592d3e0b4812e957f2d3c55f4df9854213dc6fc4f339e86096a787c35d0629215e46a88e111f2215c2f6ce550bda1a0274fc701119e239c08f8850969f395c7448b4e9ceb08cc4704cf9876e0e0255fce9f157e16e471c8804957f39ac1b1804d00ce00e474f8f0f160a08242488f33007600e45fc81bd0ebe080c55f8ee308920f9c67c84651e4201b473a865c9e670ab45824f0f86ba3ca2777cb4714c13a7e74f85b91cd62c1274fc04d00ce00e474f8e39009a019c45e8abf07ce0d747904eeb8fba3b4e45d822711c13b3611388b49d8f10947694e619cc221ea761c4390bad38a622d828f03f5261e4c38f411c5139d6300834d06612fe65fc81b11ce92fe65fc81c517c53afe45b887b11b93a7e15682089d2b3d5c3dd4e839f2e3dca4d5c845045a26aa4d1c22d134539fe15f81309be3084c14d47638f92089c43e475f8ebe1d8c66583fb19910aee15d8df0908726244218231045e20ba421c843045a26a267ec92d1e6624fa0deccfd037a071464e4cfd99ce06c467e4cf99cfe07140d88cf89cff335c0de8c968d1f0fbc3474e75837a2fca402c685100a088c110882c900b201411689609c730ad47584e29930e324c0de8cb2930f07144c34de9890608425a5c7d704f61f4a59bc20900ea0802591c11b18712c360538de91d2a269257cc1651ec92bd62b48e2a95e71fb424f4ae382da18a2347c1e90d1d2b761ac831487c70fa41f1843e86230d641884ad583260872566c4d91cfd048607d82a302412afe00880391c712ade55b87e30466239a55bc22f046220c2558c20d1e1d2aa61f483e308852a3e04f8fa286df12ec126410b82160dbc1cd451f8986118428f463982920a5a1c9ce2f0c720e4a544c5611ebd29ee2b68e2894df0a9c1704a5383e601dc7ca4a3b87fe06024f8c40b07fe348a10fc17b043d2776120827093a739c409544f388fa127a0c5c129031613cc04182028af30d64794418b94a615e44f889dd0176274c51d818b05ae0b4c7718ae315f2113c1638fa5140a169c24a85b30c022bd459c8ae915ba0d3479449dd93ba28ee16381b114a5062e16382d505a228ec11182210316203251dc2d705a63b8c5718af90af227c422789dd0456294c502c40508263e924eec57913e20b5c1698ee315c62be45298fa5005e276e79585ae8af30b1c52981b115122b5457c8405030216ac33082d705a63b8c571844f13b913ce55f8579058e0b4c16a82d705a2241448a8a7b04be07d40f98ab107de13ca2bcc2d505ae) (q (ReplayFast.packedGroup 6 0x5ec04f820687cb05f415b8250876705841d586511cb90e460be817b0562387209fc5450a7a0a9c09f8296870f0c1c30d862f06ae14dc79b408d8ac202321b0c41f03aa380a1a9c03b00cd0c860b0815f02ba20aa17cc80511790bde17b8ba30636354217bc319062e2e9a179c31b1a350bc6602831717fd0ba65cb831717390b8618c831d1a5d0b260768dfe85130754220405b82d2016c5a74255847e390211ac34d06bd06b62fb8db0820f136c13d84ec81ff3ab411c825680b70d24095401f97562ec418b8bc4803710e413e8dfc802b005417982f9099e33e200ac0ff002a006c02d81071e8606b411a83f307ca007c1f883eb0e6a399c13d871f0326386411f81f91ced08d60b3855b053a0a9415086d50e5e1cb439181690d820f3c1be864904aa18c411f84dd0e3d06b608381670ab606bc11a81ad053a0a94150825b06fa0b241b0828885930bdc17c86b30d460c82144c2f305f2348469e8c570b5232c211acf430f521e8c1e786490c8a182c31885df09ba0b243bc41ad82ce06b413d8e66835b156c1448e2f0c8a19242ef81ad0ee20af40c98e77046a1e0a144c2f705f20e8c1d586b306421b6c1cc85451e5906b6318860b1e86082c2ad82e91c5e191432385df0c3619bc164876f060e25d47a88387076604ec09b853508ee1db41a98d89051212a40d642c99e860bdc17c82bd1e5a064c7aa82f11cee15142a68e19043a10b402c81df0472052c6f083a10f0108d670c81df04723daa083cf3d05b2156c3b08491059210b417087670eaa1a6435684d91d4e37f4083827b0eae1d1c11a82bd0e950b860b382270ab60b82164c2d91e7a1d8424881670ab60b2411382e18d7e13a41ae86bc85930fac08182bd0ab61a64356874b1d4e08d40838756857b0ab411f8250846b0e94323866f05b20ba408f82a112ae1484088c4bf1e71041e34c82e905ee0be408881070e96047c36c405b803603fc15e816d05c2016c15e8e6b046a0a9c15a873d0ab60ef41f983e507e20fac7a9864d0e6a1c8c27b847280b70af40b08390803703fc00a86cf00b608cc00d87b680b708d415e876b1cd608ac3db401b8d9e089c3b5805b0e89005616487b90f56136407f87190872006c376847104fe0af40b6801489d311ec7c5447182c23af200dc7ab09b205a400ac7190872006c00a86cf00ce37f4314827d0ef50b2607f801b002a0b240b484710e12019c35286290de61bf429887070c9e3d0c37c447189d211c415e822d0d9511c616c8dc10ada11c2274c3e507d610e422184e904fe09f411a82bd1c46370429e856d0d221ddc112874689d3045474d82bd02ce0be469f8c59018a035c6c68ebd0b2a135477942c981fe0b2436886eb0dc613a421c816704fe3af2274c6d1046a0af436c816d044a3a7437444718c7208943da42c981fe0fcc1f283f107d60b243d487350e2e11c43d18f430ece088432744718756156c0b08e2f0c8a186c324860b060e21ec3b382351eae073c0e68de0859303fc1f583e508860b24379864f05b23d5c3b280ed0d4a1a5c37983ab0ab60584717801b05d2005411980670df2047c38880f709061bfc0a18e3e85930b2411a8e23130d0bd61d88380859309fc7ab40ff81fe1b9c3d387b307e60f941f883eb05ea197c16442f58f620f941f5870b08860bd43d782310d890bd6385843905ea149c362805f1e822eca164c0ff0dce1ecc3d887a707e60f941f883eb059211c42748e6b057a057c7da835d0eea1e84314830700b239846f087330eb618241d98e770bbe39cc3c244e98f5e19ac11a869a88e30b240ad816d01ea0af47da877505e23eb2164c7a708661ebc1ae87a1060e0b241f983e507e20fac39983b3835e0bcc17a82f9055a32ec6a98c610b523532164c42d0f66155c373878505460d742e387a1035e03ec27b82f305ea0be418382c909d2314c68d8d2b0b5232aa07fc7b30f62155c17982f902d2041c3d683bf09ea0ee41c086c1097e1e143d380ff07661ebc238842d08721c2c73582bd05423a2c164c3b30f5e39ac15e87850d920b24276827b0eea1b147aa82270eb50b2636482c90cf619d431a85df0caa25d439f828708f6037c3ba82390eb6064c13844718f66155c3d683bf09ea0ecc3d781690d9213ac33d86350bd20d743d0873f0eea18a402c8de087671b24164847108663b02083c3b3020d1b2626c87a68d830abc74346b98546387a239c71d059e11cc32c84d90e5d1ace08383a50e621aae04f8e7e8d47044436e42c985920b3c11a875a8d3b0c1c43d469b8eb608ac362466b84661b12238c47108e61e847a1875a8cbf0a94399864f9c720af231cc2350ecd148627a855d0a41173e0a785548b9b102c7a54527803600540334361853a0d8223ac171005e01b473144318816281a1b0c2db1d620af2195c029080a104c0c143298ab63a8a184c23f04e609c42a28638831f105c0c740e38a8a149a02dc1650ace0f3c32585910c9219dc7a1805b01c60c24715842d1eee1e8c19480a7010602fa194c8470f710c267a1856906121e92071c05b09063d0c0b28567079e192c2c88329017e020c071842d093e14f42b48f2d0ef5038e2b383cf0c92182c07183228653120c7a180a3014e2b543b740e381c6211c3d540e3860e211c3d2405b80b23d0c0b28567079e192433b805d00b60ca42b48dd91c56) (ReplayFast.packedGroup 6 0xdf4020415581860d24020414f81860d140204147803a07e2061cdb902aa051c07b80c306ee05c45348171071212ac1d9814e82e3030c17f83c506ee0dfc1e98171158a2c645188b0b150e00cc1c481b307b105c606182ff078a05c41c2838906d212aa1c2c0330a9e055413b80c306ee0dfc5658b43151a2cfc20481b30a32060c1f885af0b5a16ac56b85990cce1984262838513d2128455a8aa51d9e0a34060824c82e3030c17f83c506fe05c21e2c1d51c350da61d980c306fe15042a483a30a4a0da45988aaf068211447198a1286d303141e384a3111a1a2c336862307a20da41d384de8767030c1bf85410a920e8c29283d3078a0f1c1c789b313720c1c58c8a3109461774315868a829f030c1bf85410a920e8c292838901860f4c1d18147029e29745328341025a0ecc25c44ab8712030c1bf8b59148a128c53c8409111a1a0c08d866d141a188c1a085dd16550e262558519071229e2255c38901860dfc53f438981860dfc25580c306fe0bfc1c48ad3148e03146d281af0366386c54c43898a3219fc522423b8c02188c29c40c38c060e8c1c483810d3a030c11d80351bca1a7c55e89f90cf22d6234fc0351bca0f1450a835101820dcc250816f157508ee0aa854f1bca09d41b08a27148e288c50f840704be08ec7a78a1884770f142fb85b30ba2063c11d81af01822aa41b940c38d3a0e8c1c483810c06030c18c89ca8187379434f80c30632274234fc3510632279234ec3a307120e046f28a2d16062acc06184a50d3e03642cc86710d162bf21c4c3890d3a1a7e516803314ad1a7601a803714310e261c48a57071228b41bc8aed018a2b0c7048ecf1e1a165c54285ad03663a3c57e438987121a742058f4f140e17fc2cd81af081a0de470d86a11d9e093c778469d86f229a450c80c501b2165c2fd869c87130de47048f0d0d3a17fc2cd85b10d3e102c0c183890d43289c0d98a1e87133b3c06b80c507111a7e5348ef914311a7617e8679081629e2301c3d314ba0f4c570840b140e0f4c56283a302aa153c1e281b3038e2a1c4eb8f0d06c2371413a45c783860caa220c41f088112e61e384b9113116d61d288548afb271c00583d0870b10247594171948a0bb40b885410a920e8c29283c5078e10141bb8a47143e28e428c841709460e1444b89b8870b28e41c78a35070a28842288dc289bf0c1c4da44ab880a10245ac43f1830216b42d586670cc213141ed860287d71f343e283a50f8d0f961fe803505f90ece5968a188717005c0334389823a2b5a172c4df1c7605041c584ab0b6a2ce215cc48b0029050626f8388827f04fc7c782750a7605020bcc227045a22ea0b7c4070a32379c33c40a99f2202a40b786cd05821a9a0b7c0a9043e089c0b78f91056a0b043cd416f9f220ae439340a9843e02a4115822702de1a7439c416f843e02a4113817904563e440b782b5055a1a7c36f877d1cbe1e320bccf91057e0fac7c840a981523e4435382b506ba0eca06fc9e91b363b42054c0a90922037c35385c70765037e10f822b015302a406f81791f220b9415a8f91055a1df20bcc0df02f2087c113872682f302a47c882a70e41037e05486b10d4e0ab47c840a98dae0f9410f8f910152089c0bc80df056a1e320bccf91056a1b7a06fc6d71f220ad410f80a9044e1b5c0b7869f07e212143cd40a98dae0f947c8821f0d761b0c1e180a90b8e037c16086cc81bf1ad435080fb02c23e4414e821f059e05f40bc8f1104c2191435780df0af9171e16c85c68daf1b5c353821f044e1a7673587268c1f17c4307869c87cb3e4410f83e50db2089c15f87268db33e4415f86a68daf3e441d982b50e711b560a6814513391b46356812c80ff01fc22e81f68d9f05a4706812a8d9702c401046c984f60b7a0f6c2b103da29041fb4253855e094a1c9c0fd02c20e4a363c0bb0052276c4a940018002002406c436b818a0daa362c47b1f5115c64c9895f12f615c44cb426b8ac611c413d84db04d504ce1fb8133087d0a2620f8288802b0054746468f802a1a3a281c0150a0513ce00a84f28d7f005470046bd802a274a359c01513151ab600a8e7089f7005427d46a5802a391a2f7c0150bdd17d600a85f48aa300542a846a3802a3e6a0ccc0150331040600a81008d37005473e4699802a3ada34bc0151bdd1a1600a8e4c891700542454675802a36aa23ec01508f919ae00a8d968cbf00546ca4021802a00821fbc01507ed193e2198eb48c7314642334635842a080c3f6462f898a0f6c34345e99b7a119c6b385191ac1173e0198a808b8f3e4415a86b485730ae43a1459f98b206dc615456d829a173a239c16108e50ca60b083288037136c00d45378abe2b3227fc4ff1d41114e01b845284531a1411445278ace3eba290c48315a913b62038f1289530ffc69940ef81de277223bc0150416087c7124089805a0222239c55b1cb111c62b18f7687d70adc39343b3843e0ecc113822b0f210ece363821e85cb089c10f414182820b9206fc0df04e10a1e10b853f02860b9a10fc3b3043e0fac1af426189ee059c16683bd01f63c441d586451ba6177c2be8261050d0fae0bc817b1b3d087e059848d043d0ece38d817b04020ecc160876887670a741f586d7055a1d2407d875907563e640418efb0b3e0eca1f5c2bf07d50fce0be81791c310fc6160879687d7))) (q (ReplayFast.packedGroup 6 0x1394372c3d10dc91c4600e81f28e170d74022470988be0fda277c55f09dd178e2b0855713811426203840b0bc633a2282c29b0a0a1422383c23f05891bae1698159070a1baa37ec5450df91c166928b9f063234c237fc3ab1f651bf622f86de8df33b2c1c046f38ad2127a028cedb02863dbc1f380508ddb050c314462f802e18ba2e2c6ed0ffa0c742e2421f8416087c16b8159043a1b7c21381aa8dd31ba45f446ed981e304c18d8b628dd714141fb462f801e18ba374cbeb062e2fca373c9a712fe2654298899a8dcb0f4c1c045098a120fda371c3b706951b863708c7116f20c6463c46e18dc20c7418b8b768dc32dd418d8c6a8dbf138c27083f68dbb1afc1cf46db87de093222cc45902b11b66059835e8daf0d241c046cd995232cc18b8caa8d872e4c68a83191a2d1a765af8bfd06322ffa347c07701691a265ff831b18091a1e6bc8d5b175a0c5c5da4683862e34c227ac2f709ea3532329c56915e517d67c885690bea127a317c0190d6518765c381f8825f052c0a1812e8c070f441c482588b2f011409e8e888163011455f80b089eb355418e8ba4896f302c5b0831d181912b607a80f302a9092e122802084931ab40aa41f18ac2136430e40fd81fa13d4344408985a609141f88020808b0d7c735813d008a180c1af80a90876103c01d808905ae367c241846b002a052c0a8807706ee034c0f8824907de092c0fc424987ee116c25641f1896e0904272408986be126c24e833b027a011430180a90876103c01d806301120b5470c80ed0d220e242a283f708be07c407a84a083e309240f8802081130224022842d00b20bec2ca8597125224b40b285611ca5165e11385971221168e54e8eb88b2f09ec11389008b2b1fac3f3827b0fed14e635f839c8a2f0b1412d44758a060e62022c347008905fe0fe825a81d303a406940c9805a16642c68f1e808b0d1419d835f1f32080c09e80451e52103c01d8603093a126c21d85a300c606bc10482ad1f32080c2078517003a07bc1fb84cb10f21a7423a80c902fe031458d86531665145e0d7803b0042197c07784750a2e03341bf82568a2f0304069824f01ea05540bf80c98192145a0bfc02d01b216542cb86010c4616b40bf8a6114ce14e453545a382960544023807707ea02d434783f681930b1c5078a0913fa280406489f68a2f30745f68c1f018a10146d245138b5e05fa23ac37b1d96095a1eec0ed07b911a6524817e87bb09dc20d843e86db200c110882a811302240d7860282330f9c57f40bd871a2d4a044c33b068a02f409e80451e5202246568cb1068e2f942a78cb5005a01b42278ec4811302240c785ab0cc216bc2c680330232350c1a38c0700da36d208cc409089e11a408c8519068e300a044c18f0b5619842d7858d0b32169c2d98d2919de34d459c8347180234e4044822b0c71063e2048f14817b0cec05e41818706383c285836d1dc610fc0a5846a82e70314592413d809607541a940bd808a0d141bf8cb71a76351401983471812352c0368fa502362922022cf290c0606bc0ea8045027a0d1c1a2833b18aa30ac05e8bd0827b011430181d5035e3ca419d8c55068e0d146158bd118b60466227802f1f4a28142d385af0b5616cc2c6866115de1a1c1158d2d167233c2064c173082e0f72022c60303aa06bc7948347068a0cec0228c37186230a46198c3b082e03241bf8c3c819305cc1ee8377186901160228c7f19062f642028fa50b5a16ac333866106fe321428c862e808b011405e837f17c102f605e837f0d7502f6036802f0306169c2d785ab0b6618042c686610d62023c05e844f1b7a271c234822b07521b3205ec37f1921011617784090302169c2d785ad0b5616cc30086230b1a199c33086c3005e01b467a86b1011e02dc05e86d7191231ec6228a3f023201140c7847504c6097c2d180c9071e128c3418365065e145c289813c8daf113c6de868704561b3663b8b3918851b0e5ee8ef717bd1aee202840919211ad63008623138e002c1b346b1805e2bba357c44f14091a9e2278db28d43089c45c469f805a2c9c001469d84ae096c1c4828d049919b622c83388c57110c20d86908c070d1c1a9804b008e005c207835f093a11ac301862b08860f141018e290411194e036811b005a2ae2315c347002e103c2a585550405180e1af849d1b5a0d4c02580470afb11ac582455588862e1c1e282d303f50f76200844f05de0e3c251865307ba18542e9857c8a9f2f94658811b18550cde19b839a821b043408480208163103c2a7803b06760d6c05880668a9f12047c64549804a3c021aac3551e2115060a18e4a89bf0b540768154898b15840b2805f1d8504fe11f82a7027d12ee03d8154897313dc1518e4e896b08547cf44ad893a0562099c4050301010602081328957010474144a18082294a1b7c04106dd0fc60208f9687a7010425a43d1808212b2028c04100a10f1e0208dde878b010478543b380822d021c4c041097501260208048870b01046e74159808215520aac04102b1053e1108223104d030e0058005011501060a781551dae030c020833d14c905560aa8385029e3b5c4f64385829e3b5c01883c706be12445a38a7886d3012c0ea8e3482e31244220414f829e295c0aa89f502e22c0c0618041078e10241af833d09222b9c57e8dbf05ff371c6de41718186) (q (ReplayFast.packedGroup 6 0x12de115881888f705947b842838506204c411829f0f9911ae1198fba8843012c1a94397956e26ac47e42e9832a0ba219bc1950d350c6e6a7843119790c3e014806084cb099441b42f7884202bc059830e85d3085434d42e18f5a270a166c161079d0a5647f88f70756216a149c02b006a2dba066c189058e05ec109819503ce0332130c0bb17ed092e23b821a83b70cdc2ad85651389074605686ca819f033c1cb41cd997a30b408d8be682ef08fc12a8545052905265db87cb1aba0c6c6b8414788b60a4c0a3836e817f113c209405385d2014a05bc1d10e41014e05b80bf058202dc02985f4817f014c32980b780a6076c73580bf0922052430f835d0d220b840e6873f0e3a205c39081651e220eac32286470bbe186c2ce846b016e0b3414e82ad0eaa092c756826102ee1bec08f42cd8c360ef42ad873f040a077c2e1875503ca024c3d488c511ba3afc45b82cd09b611ec18282f70caa1454343446b8b8a04841828755055a081425b81e5054a3afa131c5af0bfa37b20a4c0531cd605240ed861f04c505260ed8f3f0291098e348871e83a31d4413f8279110d045e41883ab0f8502fe05f856909f2014c05486a3093d02fe2a08e0d09f239ac02981db0692020c0e882e108d625ac30f86910e3a1c8440b873f02ba156c78883ab0c8e192c2ce859102421d5415687531e6612fc04987a9116e231416780a509b602fc38c831d18de33dc6a7811704c61a4a170c05303a2150473581db08d6024c17083050f663b4c1ae8af90c8a186c75f87a7044e3d5c46044f980a6076c33a439389f20e4a1e4c5610cd202762b084ea81271e743f040538ffa02a4029805781262132029c7fd03ae39ac24d8e0d0a8211ac02b8e190d2208fc314862b0472151420d815b081a19cc04e8425053a014c1e4838116a6180c1cf424b8e06092a1e4c3a306ea0d2410181df1dc61dbc1d0835b11163bac1e487750c8a177c6e88f6b11e5143611387ba87373b343ea424b89223a7a02bc7fd1cd6126c24e805707360ab41608ec903ae2aa45c3871b02b213c4286824b04ae0a7425f84250e42197c40b439b9d9212743fe81d7013a0f142a0846b170e126c1cd82508cbf393c38e439b87360dbc00e8eec87370a4c10040578ffa015c15682c11d92075c5548b870936127438d81590a1a092c12b87fd055a15042358e0d06fa0de41cd86039dc61e82125c2ad049e3b2c17a409d9bd6096a02bc1d704a23b2424d849d0c061c6c0ac854108d61ff45c38057040a0a4c3dc405790a639ac2a087fd0d8602a404b809d12ce1d1432f874b00ae092a429c35d1c890ba60b480a905d1114622880351435213e482827b1201213615f86ce90731b7c348481d88f2237a3fec1d70ceb39ac2a0857c8127026404984bb8cbe37fa179c0770975025604d80950cbd0ba633a80f685c30bcc17082e88f8b13ec6e447c1899e37220e6c1cd0372073c5c747b995560dba3dbc2930f251ed622785c68f671f5c3ee8e950fc51ec63eb87bb054a1f8a179cd2305e62e523d7c031143502060a880808f5b0ea44dd47ab86fa096a2dac3ab0b691ea6113827b11651e9e429887b10951a8635088de8827101420981868f4b103c70d47a389061daa3d0c33f04051e7e45b80a51e91014e1ae80528f3b239411388be8f37027401e4799890600523cbc44f06551e5623181828e3f1c7c40e479388b61432029c31500a51e4620e835a8f1f3774582473f96961f82212c7450e7e2dfa029c30d00a6109413b42738dbe09ca3c6c0cb04990a4614881128f171f0465b4789875220e23c3cb9b0a322e7a3c2c11b01911e0e16089668ed31ddc0c346fd8a9a1bf2066c0210197032c066442b88fe10aa2bec57d1c2911663b4878288ab115422c4777806e1dda3b4c4390ed226a23c1c76911c51e0677a824c8eff170c46746bd83d21af23becdd51be614b23bdc4e31c6d1de615a82088e0f096c38382568ee708c43b9472780621c9a3bbc02f00662f523bac8d311a213a445a4773845e20aa3b8c849115622c423988a48edf216c47b88ff0b862362245c48b04391db668b8d19062e34523b5ce990d351da621b843311c91af60cf83f687270e9c1c946999f221af206ec1c301b901461098050820f158c083464f8abe193a00ac79f0029178e0548698866f157c2f1410f821e0cda3b3c5611d85037601480dc8a3f157c28f4765859a2a2234bcf7b0d2d1c260e081cf19c50e2e0548708802300441c5456d893612742b647619116156c4d6475b840607ec3acc203051a0822352cf7b0d491d1e3a38d2c819b03340aa475795de39b46de4751912609f4441474b8ea21d2a3aac8cf118609ec46c4751928a0a9414f88da8e97217442788508e930fbc22d871b02b11c2623e87088e8f0c5c6a04473854611ca3a2c73f170206ec6494743876e14a62b485288e7f06c40e181c117191cf665481b119d91ce6361851b12991cd6151891c8e670a7c49047318a023842397c5630aba250a38fc795125a09e448d41498292229a335c6ad0e3d0e161f383ef09ca0e120a4c8ab11623d5c424408182920204335472d84aa0b12395c03717c91c9e01a8bce8e4700a4757472190b6213413d88508e3f043416246bf80fa1afc19c471d919a239c13d88fe8e37106c27241359e760c1c09a85d68e33158470b8ea68e2f) (ReplayFast.packedGroup 6 0x172410141f785e607da1acc40f0e16011419d8486847b25dc0ee423782d21b4211ac0230142362a0dac2571e663b2a02acc3d00aa1a920d9c41d06b20c32061c23515d1019e1ac8f2080ab30f419d8c85068a322c648834717c2015435d80c280ab019c3698b7d081e01540d781b50882311a033c77f0eee30f464880671f4a169c3008c8f07fe1a4a061c06d1f4a030c353406780ce2df461e8c8f035e06dc2108c468187113c0d983a90dfd01a61ff86190c0216c432e8185086e36f2033c77f191e324424a83fb017600943ab877680ab019c5be872717c202ec0128c91092230f40e186bb12a6169c2d785ab0ba216342e582370416171c77480c301160f6c2248c4d00d207ec0fb82810eb208f402a4727987a019c5be81c30d7600a40c185ab0cc232442488dbd067e3212033cc3d0da6323c033804b188e06dc0268c7d0e4e12443bd8c9080cf1dd463e8727192200ec03381af187a12443bdc77b140a1dfe1a38be08ef732442278777867632123bacabf1e1e1b4c0ec472798ea1b4c18b8c8e8dfb18bc03346d38da631d41a3804501620cec5f08c91069a06bc6428ae9187a372c30c46d38da630f40ea84dd188d1b4e36984448dbf0cf429646d38e1630f4352cc5d18ea07042184693889e01b40d986ff06660d141d48c8a8287052c0a1812c8cb304c4048448987561e22243c4890f2210fa16fc48705bd18f6448846b0f85183e24f82f88bb73b9c0fd45a987ee066e0cd88388b4b00c42d24095815202522aec675119114fe52086de8a6f1dcc41e452981060822040c0810dfa09da290c1c70b51144e206843e89c3111470d80528627102401481c703050bfe20282ff08a50156653805519d60c4c68484dd836210c2189c05519d6329c0d8834706760d145fd8d131a1a343c09ecfa5080a113c03681b30b4e1bfc3008e9280ab0154688813d092a344a09ecd1306260cec686844f194e015468881c5140a04f2189cca700aa34440e283ff1a1217342d586611b7a0c5c6868add1a1504f61a38bfa80ab329c1898bfb005e04f45c881c30a26163402a8d0906262fec09e8b910176329c19d84dc80ab0c4c5fd813d172202ec65381c30b9a16bc2c684e10632342c02a831089c32fec26e8ca6827b0c4c5fd8ca7027a342420584e11e2e16bc2fe8ded1a25138665381c11a090c4e29084e11a16015420f831289c30c642704521972213f60ea818c89d3012c03344e1868e342226ec6b11a1912c64278f8288f3046c0d9407d80fa12b223bc0390246004409383c688e315ac2b48e1485bf13f472440e38a7a038a15cc4050f2903c607882fc855718f417e41b3805e3b5478b410583a20414352413b836620ca082c54d1d8e0d6a048c86b012221b40828e6b10c5041609d87bd02ca041443886930ca217cc324867710c21ef40b2886f04f6041c16f84bf053a096a09dc13b10c61ef4048886d045a21247c082698326148407786ed00ca11da09dc0911cd621b2082c105012221b473588630a4e192433b85690f7a1fb4113885f10de3b9473588630ad21fb4369847110c2064c796852109c2127c21e80ef0dda019415c41058f7a212411682e310c50246433810510c21ef41158b0d10be21943348090820b21bc3de81651ea6192433b863110ce11e4182853704f6218c3de822b161a217c4328eb1054e1df2078c7770e4d039e3ed87e10fba158407387e30ad239ac24f8e2b0fae12043e8816709d21f62073c0e706ba1f62073c7dd0a1e039c72d87d70a4e1f3c322861b0c9218c43f081670782187c26e89751ea214a43e9813b026e14d412a8e7b0fa9039e24187d1059e14fc23687e312d6041407387bb1e3603c2082c4b10fc1039e3f084d90aae0f042ed865909ee1f5415581050fc23dfc15787d30e7e0a5c073826881e31f8426c87d70aba120c3e882cf09021f6423f846d0782187c258860f0cb21cfc27b8f6101e112c624087d908da12c2307c60f0d0114a614e8a7b0a520a742fa4529853a25ac2948f7d0f6114a614e809f069214a43d84311883a0c423a9c3bb0261004e009801900cd02d64808f871229011e02380b48ea3052c0a8474b903a23123a4c8510efe239a3a2c3bb0a551cd61b98cf88e430d24295471987121edc0ac47178e6a24ba336c38f01bd149627f866d0a4909c6138877b1c811bfe2028e311f491bee6b584951ad914262848dda8db727bc6d44505849e1412365c27b12451b0e12282508a370df412b40cf819e0d2a283c51b0d0d137e3aa871d016e170c2c8429185aa137c06582908733261444283a913010a3614686db1ecd0a4603d8290837f142c6f981f90a0e0e620d9c1bf19c606cc67d46a383821c722a8c8690aa11a6e26d880e82a3054406981d08d27156c1e746758dfe2252329c6530f7919ce3f68ad51e4919a60c98e888cbf1fdc798893e8ca71f9c3f887f30fde1d943fb42ed80e202d2175c2eb05da355a301c3bd07820f0c4d745c58446258a0d1c1a30d2d1686109868e89172dcc63381cb1859115e054848a80a3052c02843918a7a1c5a0c0c40d03010b9607382e482fb115c3a440fd875203f2044c17d011107b61c881ec8b23168440b4551927a24d41d4886a85c30b8444e889f074a226a27cc6df09f1145648987f904562502234c02f08d10b8617083ab074e26fa27cc0810aa1))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c58a804d01e603d41e281570041154e50b807d006e0aac521454b83a604a41d6803713d513ce19f8b208557101c15543ad80fa101c0948a0b14060aae15583ac865b389c6bd41d3825201f41a4833d141627cc4fd8d7b0c0217dc6d889e6825304a403e832d0802074c279854b067a28ca2a5c03108020bf42fd863f075a17fc2d88dbf14d913ce03e832d025200c420082fd0bfe16c432185fb0c7e0eb4279833d14d913ce018840105fa17fc2d8864303a6298a094c32d00fa13cc2a5833b068a2c841d686410b3604a4279854b067628ca2a5c4f315ca150c19a86028a870efc1e083bd136d13ce03e832d07862ba430c85b109e636fc52a44f3868a0f0c57486170c7e0eb453684a78786129a276c4ed067a2b92276c3c314aa129e5748b130c310fbe1e183c11e4d098e03683c3077e2f2c131432d865a2bec19d8b2900da0cb457d83c3077e0cbc30b863f1486098c1a28b48865b00c403e8407065a2cf44e48da2865b0cb41ba8b48865b01f41df83bd09da17ec31f83af0236290a131c3bf077a33ca0e9ccf50c223c4a0e3c1c5086106ce0d989cd03a629ca0d9c1c9038e277a0bcc17911c2088c4af407d96ae29f403e8263160206cc18c8b1683670cb4508807d00520f0c0d98b2f15d228a430c805f1b9506ce03e826316020c740d98b54865b0cb42d386011af60fba196c07d00521014782426384c60d1c508426380fa0cec3638b2e80fb278c03e8b5504c63b5c5804263865a284419d834501622cbc5a681af027901f61968a1100fa2c041a2833b169a2cbc09e81af036e108454b407d865a2844131832d094d01e603c807c865b0cb41a38b00865b0cb41f7c33f165d0cb601c83c3077e0f04227832d0c32184c2d885750b9a06bc4b78621162e00fc025830b082e2a5a1a8c2d704ad05f61f083ef02fa13ca092c039024a0d42292c0a900ca018c0fb40fd82ba03f20f6c2c110f205dc0f682548a0f0ad412d45058196095a266c405154112b63f6821b1e49128620284a089572dec35e8b6a8943100465b448b8122057c0ae87ea88ef30e401a8cc8803b00743c6407d803a01f2179c01d05e5115600e84768853007438c4147803a051a065c01d0195109e00e845482fb00740be43f1803a1b921c8c01d07210f4e00e84ac8083007402043d1803a12aa1e3c01d09410dbe00e836e878b00741f84389803a0f4a1acc01d07a10d4600e83c6866f007474042ff803a0f1216bc01d0711012600e804882b300740ac4155803a055209ac82f085a016416b88251056209c2b084d902690b5e1ae844485ab0eac0b08f111bae0482169cefd13050b4600e82f303f50b1e19a852c84bf08b43fc424981221ccc38b420d8292141c27a41a3884e068a0ffc4c9099a0fda0fbc01d02d2092200ac337002907d626b869483e70afc3d581008363007407a83c683170cfc1c5415781820d4203fc5050589019e0338c5f068e055c6338c2d00ce317c6348bd303162dcc02280b1069a08240d781d50b2e3e9462085a70b6e18045588ae900fd062e61681c300ce317c292806718be31a4616813d0676318a0abcc69092a10b40c5848b185a31a40d88c63089e055c5028bd28363019c19d8c5e831730b40338c5f18d20d1c19d834517a6318c632813d035e06dc2108c4082af019c1a38c5e80cf30b40d88c670316055c5b98c69092a071418b85cd18c216ac21480670cc214ec63141b182ae2dcc0c58f0d04b5062e6208c4f037210c46164157828a30b20a9c05305f10536398861c828b070c218407f989201fc631412b803a07da07bc06301ed04360318065021904a608d80d681870cec1ad401d803a054c0a280f7018602c400e82c70312055c1ac81d6803b007421680c3858e06242a9854305ae0b440ec860e803b030c094801d1332082200ec01d15360b5c16382d103163cbc5258453155a16ac17f86611546119c19e851d154d007616b82d305aa07d40f983ef003a093412841298362077c06182c705a605140a682d705a204a4041812b03fe02441068903120a0a7c56d41b183be030c0c58145029a080409480830256024416382d305ae0b441068ab1120a240c2db829f0b4e114c52840c38db61b54094808303160b4c16a82d705a2080c77181b1100a1fec061824f0862097a061c5090252020c16b82d1100a062c07884310bee29d45308601018506c616b82d30daa04a404182031dc6062c01882c709221c9c2a5850901e21c8c2fc81b10cc229d46de8a608a97103416381890a96150c16b805300221552393c49105ae0b4c36a81290106080c771818b006206bc391c4311dde29d236ac12901061b541a582d305a20edc1dc82c48dff018c03280208dab0b5c1688f250a960b4c19e86d50f820b1212fc2c7149a097c52746db83163b5c538459f8b3e30fa368c6d1178d1b4e6f48e5a8da302ec61246bd82362f1a102c1df04091aee07387de8193032433146a7818a1b6a1c1c34b06ba0e0a352c6a51da61e7c3ce46a58446258c4a3801b12bd1a4e4b288e7044620c22e5c1db1c5d14961a28c6487d314941a541ab87d221e40d545c9838e3692004cda500121c8a29dc4031b79051e29d81468b43013c2d042eb85de0baa23dc16708f50b961728ea48a8f09fc3d441478a8e051a0bdc17b0d7911061d583fb9e22170c32381df0b3a) (ReplayFast.packedGroup 6 0x80c6ee848b1f060f2448340d399a201fe665831917110126029804786fa0354024804700fe00140808e9680ff011c06a804914f610ec1bc837d1e1a0dfc05484bf085a04c41a5848b1bd201fc24e8d9f009a3e0c483842709a60f22023c37d0092257406a8b370402082421d83790152103424e849b067e0d74026847504a207a4410804707a5012606a843b0152103402480d303fa03a426384fb031503a60698005081a0de406a8049057e048c78681fd1b3e00e4041829d08760df41bf80a9097e093c26582b508fa018c01080f31c320784074839101f210b41ae856d09e2049c07e883f08f616fc32d889e81fb222c07e847b12720f242df84db111103f6445857104f62604442881101fa2612093c2e1024e0e6413d8570824f11ec33a83c91f6a1a6c26c82271291048e02480d306fe07f47868491049e098a069c37d06fe0d2c06a8049040610ec20684cb1c1d01fe1a5835d03010126267840d06f20354024843b06f20df4054806500c603d40798e6b00fa19ac0aa84cb049e01fc23e80d302a20bcc359868e809302a401c80050246049c0248021049e03a206ac37906fa3c341bf81c9049e04d422a80d5026a1034786862b1cd61c7a09ac37f081a3c346f5862b039239ac127847f09220934041803903fa1bf40d98263037604d2131c263196a32a461584511941093620684cf03920afc1bf84bf1e1a0df43158e6b049e0a740088b8706f2074c57f84f11d12093406ac26317ca153c65a8ca9195e035461542639dae1cf46818ad918a1093605b8591026a393c38e822d0dcd0726554840d099e0de46f58f0d0c56004c1be8251049a142c1288a7b083611fc24e84290402367c58241bb8a8e069a09ac73f026a09e413f8814836701643528134835b11ac78341a78f3a08b42e2412f84de075a035c1a700d613241618251077605a41618e6f1c0a04bc3608e07078a007401c8697009609da0d3c2c30ea500060008eba82e7000473d41578002195a096c0010ca904a60258629034d01f60b4812d1e12052c2928e0c80e71e3c70a40718fe608b4455406b85861d12026c40d06b20fda000c157009a000403e840d083a10fc094804d0152000420e807d081a01ac1e183bf077a0cfc1ae8475136100060008a5b000201f40388379161101c6000806b068e2b7c1a185f70c463064517404d825201c4026817300e62b3c59d8521147901ce039807082e701c4026831d14e504a61bc807c80e70c74026c07100d601f41df804d067e2b1c512837915a22b246fa8c18809b01c402689cd036610c2026c12900e200040268a2f02520004038804d14b612a42d785fd00e20f94094404d80d60014054803900fa013419f896f004206bc060837900e600d40b98a63065a29da039c06b015200e450b8073146d05ce1fe8da4825301c4000806b1622277c539804d0072102c4b780a9000a06bc51e8db7004101c603e837f00e101ce000806b07860efc1e0833f068617dc300862306ce002c060832f00420134583400180fa0de4000407195ee2b0452a8a2b0952169c3008070800304a4000806b00fa2bac18b8319167627647868b3d15160fbc30286151af60cfc58e407180d60cfc0d68afa800b01c403983d2800301ac1a38005145600140628c190c5a18942cd857507de2a0c1e183c102e62bdc20a8001061505ce03e8f0d13aa2bec5608a55080a17220abc34900d504a61a3806a800b00142fb85ff0ae6188c2d88c19025100161df83c102ae0d9c1b2800507aa0bf20abc62d0c4a16c42ba815702530c5c1f7807d02e604a451e417387de0c644e78173062e277a0b9c07d081a386c4f089cd035e00dc74741578c4a15d41f783190c5a16c403e831702ae277c4e7840d1c3627840d784031e2a27320abc035062e18942ba83ef0c5a16c403581571522012c5398621081606bc78a415787de01ac27e8679152904a67868a1c80d7150c1d8806b06ba180a035c06b066a0d7a035c06b05f60d2a035c06b067601ac0948157165201f451983451642046c1bd8b1d02e6298a0abc1bb068a055c52141bb80fa0f0c1a2837b04c62cd460c86270c2a2ba45a44157894e285c1318a6c80d704a40ab8af700d6174c0e4406b80fa10342c085ad0c0e185c67a8ae500d62a7c0dd841f1c1e12bc57d807d081a0aac4ea81d503a60a22155c95314a906ee54183ef15be0c442bc803f13aa009405d81bb00c101ae2dd806b15062ac457d406b80d6162c155854913a90aae786807c82af055c57d41c980fa0de45158c1915d5055e0ab8af102520efc1de81c90c7e0ebc08d8a2a839304a42d68a551f4a0724560415782ae2bea0e9c40d093a0bfc221415789da04a64f38a0b025227cc01a807d0cf217dc3118c1906f227fa094c07d06f627fc60c86270c2a0cec4fd8d7b141501f6094815703a601f41a28a0280fb04a40e98a0b02ae01f431d833b13f5074e1a38156835b35ec572415783a606b40ab802b075a13cc03e8407067e0bf42ff85b106260aac5a4832d16410aae03e82ab15a113ce03e8a6d055629da0d6c1d3025206b403e415783a604a403e8157035b27cc57d8af10c760cfc57241578a96074c0ab8b4914da00dc19684f282af152c03e8553006a0aac4f0807d006a0aac0ab8b5109fa2a542ea8b1507de15cc0d64157807201f401a82ab0152)) (q (ReplayFast.packedGroup 6 0x1c205ec29d0542096411f87e88173097c497409b8fee08b4496402986be0c540144099857e3e8c59b80990331022e05484cb09a211f203fc00303a6095a03ac5670ec101be0bc836d0fb9018620b819080ab1b7c1af404f8c6a0842021c7991cc9010602782ec80573c8c40540299e52014a012c02502690026202818f0a32118a001c0410006014c014800906ba0c540694009801201040148293005610f421d80a9092202e450d402b80c200a4015804319a100ae2488003001200a402a80610a1201bc01582fd0bf2198431c804319a501be2488041001200a4037805480c31244020800900520154030831900df2e2c31c86630bfa36c45b740618082000c014807e80ab0024020802900c22e140218319199d010e21d835d061900a600481af086100260308003008210f421d81af0086332c6b68bad005231cc02a85091ae6060c06485a715b2168c6b480090c02341c00584bd0176112460a833f1aca02f419940558086000c6398ccb035e022a021c00300ea142405480611bd2010421e843b035e1244021849d07e20fdc707845b0bd2056432e86650ba216c40748c2f199a0e4412e812f1e3a3292021c055000601d428480611bd201040d78491093a214c19f82eb0bd2199433085b101d2331c5c18c2f199a328c6608cc3004e14640ba80430cda037c0378cc5071a15dc1c480c106e50156001804100a901d6001807501aa000c024407586f2000c24881af0082018404d80750202093c65280db08ce197431180d881b7000c1278ca5185e331406280611946331c06c862d0c4e166c30a80db07523b4408e40db800601045c1802701b5036606c811d867e330a080c40501d2169c2d586230cc236ec23384651a0233fc62583db018a0dac1d48da6813701840018041087a10ec0d780a909220de404d840501d216ac33084650173112405c40e983063c540148b748137331c5c18c2f19723314013851d023a03142338edf0cc501d603a8de900c2000c020843b035e02a424881fd0136143c2b4806b049e119c02682350cba0cfc311837908920ae46628cc7194a078c66140d9998e078c662409b81b207f403a8061000601040d780a906f206fc0998cc70aa2026c25d40d980c2000c24885a70b56188c330837901b2112422e846507aa10146638c2f198a177466140d9887a10ec05480b989960fda045c3790b4603146b440818b5a0f6c2bd4061800601041a4805581aa014a001c35d000601040d7849100aa0d1424e849b068e0cec42983771b1601845c28b670d5e2ee2030c06117ba31fc3638c3680c310ec0d78491011602e4177844f00c20cac1eb808117e233746678aef00da03140218588817302a42488d8301d23352045c40100c2335433f8d7c80c3113c6de832b0cc602047958bf080ab0d14020800300aa06bc5e38c89004e0d1c19d8c251b0201b404585870afe018401f80431bee35da02ac345068e1b42001c347020202e402a8027000606bc2488377024e04c40018055020202e419d80c50946009c35380d9071e1664338868b0176307a05cc377068e040402a800306760d7421d843d074602a423a84bf0f8a124405d80b917be2f6c5ec88530a3218e41c78bd70cba26fc4d989bd0d6a0d3c0f8410180aa000c1bf833b02020d1c130410186ee0dfc02a8003008206bc2488347017605443cb8c20819300cc0804055868e0dfc1d18041035e01542558b7b179a2dac016833b177a2a4c2c685af031e2e2202ac49100820dfc02a81af02aa18e406486651b962dba0aacb8b027a0cec5df40c9892201041bf80550236032431c4055835e2d6c5b684010c7219942d88f1516b9000e1bf804106ee000c1d1843d087602a40aa8055091205f41a0847480ab0ddc020800300aa2f045bd8347018a1a7c5b5405582aa01041bb80030a3201545e18347018a1a7c5b6417d874612ac28c8b6d023601520aac0a907461f1400182fb085a2104192860d0c96149c7358830826b04d41f5400386ee0e8c21e843b035e02a4248800306fe1f141a3833b08ea04d41f581550a322a3c3fc415580aa05545fb87b51841055634685850b1a16bc7d28ce119b6031411d400386ee0104001837f035e0d1c0a8cbf517be309c6c58101184504d6244883b074e2102012c09f0ff21fc41d28906800706bc012800306fe05440d780551876102478b85af0b1a1ac419d813482a3031408d869e8007337c643811b0bce000a09accd90202320a098c0bb17dd049e08080bb031e16b43338c230a321a2c1ed82b88203063c2d785990b4e188c1ec8da9075236ba040c0bb17e1010602380a90e1601940318041000a0d24010825701a20e02020c43b087a127424d806500c6011c12b81d501020b5c080825b015239ac0208123877208da080c0f301ea018c03280a90d2209a4077823f0a8a0f1c010807907150106054843b087a0fdc1c2871b00820b12040c49b093a1c2c02381d5087a10ec03180650152096c12b82ad05ae0fdc08080ef004201e400281ef010104060548ecb02fa38b41c040fd8eb20dba074c04d0892171a06ac49d03aa10ec06a80e91bd20d44272812f04ad03a60ea843d01aa39ac706849d1bd210ec05486eb02b2140c27d8e0b04ae10a4101851681ab07547358541093a37a421d80a9085a12fc026837d069601f4213845d09a6) (q (ReplayFast.packedGroup 6 0xb646e9800f053a05c40a089190612064c79241419ba63884324817105021764318802b0fea089c49980c79c76050406382e482e30b642de891f00d60a844a04155849e1be2092c6c1024a3a120a8ce13076504de09b82548263020c09840f7880a36ea075c0eb01ed05361f985a8827f0fb409f402b835e00aa078c2fb01e1052e7c8853e815f03b413840939c72003a02ec8f7115e034c42d805d11fe0a5404988d9015e052c47d87e101f60a8c1e680830b860ad4102414b81a6216c04988d900ba23fc38a871309221212057c05d11fe024c46c80d310b61c5438989890922397c3f04093815e024c05788bf0fc208ac73588fa815f017447f82a903ca26240578ddc80bb0174171884280bb034c42d8e6b11ca052c46c829f00b9052e457850105661d0a09bc4e303d9034e547800e80bb23dc3f085671d4e191430d86490c160b640d3816309220d7447580a711de0bdc2988387060e232c09b8f0306ae14d40a5842d0086378418f805900ba10c45a380d28297187c7208173047e2362057c14d015e003c28785410c42052c0ef81e50edd053600782bf1d21052e101800e828b1f54467823311ad04fe1ef83e7033e09ca09cc00303b9030e05480c306bd04d624184811ec504ce3f3891504662462098c3a302361962097c37f04b5011e023844481870744061412783ba0476001810f881a263a080c41d00fd03a623d8321111d037e0058da681b7101469240d9883e01fa06ac2c706bd026e1f383e100fd010e001840f1c3601fc24e80c906760d141a3809b0412080c147830106fe0ddc06a810b021e010a06ac9591bc5032617f807e817b082400740b99dc2063a044c0390111023e0ed83ce80ff110c001843e80e7090412b406d835e003a034ce5703ad00de003830e805b00e41044027805a0dfc013402d897e0cec1a38027005200dc6038d39005a0d146a1811b152616342d78643196900de1a28027068e00a42008037180634d4016844f1962061c20985a7092a18046a08ae9069a011201bc037180201a42c685af0c8632b2034c11b005a023c0058b25195900de28c84011b3a198c332858d0b62190c5f2811b005a2a4a013c0271742352c01483451a8a128465b8037035e07140588d48804f32dc0148027068a35140348d49068e103c604811b067634ec549858f0cca352c250813d1b7a06bc0b8878a80d30d146a2802907fe072c01bc33b1a760d1c23c8c08805300dc014834518a100a662d803700520d245e8402980d200c401b802909220cf45a38c54805301b45b882fb006e0c64629833d18aa37b42fb860115d20d34014406d888a075461f8c2b08a6169c300803706be0d3419e8ae918a901a66158031006e316418b8c53067a3154036844f00d20cc41a683150b3e3b745024037806e01cc62c80b918a20c5c629807f069502e6615807318b2071401b8bd118ae316c09e80bc80e7316c05c8b71185600dc5e886c700e602f619d8c54817330ac05c80b11dae314205cc03717a2315c62d8c2b035e04f462a833b0862314203fcc2b15ba167c2184037868e316c6158c51006e02e462c807f038a371c0c240b998a201cc5b884fd09ba30fa03fc49500fd026e001800e811b02a41ef83e7033501fe29d833f18a901ce0a28c5080e3144c0018dea801f01cc3e788ab02ca01c4248890d0abe16e400787ed134a19142ef807f05c604fc74d88b1114a1dc404882cb09ee0a8c09c849301f605cc269812c80ff01c40398491121a228c26d807100e61f3c45589a50c8a1244486855f001e0b8c7588e9b11620a9c452877109260002039c071092216e4105890d001e08c43f98435046201cc3f3827d011a0b8c33d8e9b0ff21934788809080e71aa42af82e3027e3a6c3fc87e91e32024407d8f11097211cc19486450982130c249800103ea170a038c00f005639ac456402b80e224ec49f802b1232006c3fa402b801e04fc01580911d36003a038ce6b001d00ae0078e6b123e003c0b6873b0e6e24ec1738471090a2502007c7ed01522c1470a802b08e201c45c3800f009a074c20f850116d1003e0388b8700e638540158b05001e2d942be8d9f16d202ac03f400f80e22e1c70a802b160a1fb400780170032092c0fc807f85620532039c073076e00aa039ce15005601c403f87a50fda02a42388b05170e067c026809b1c260ecc16986ed00e5026e554801309fe1cd203fc071170e15f40a58e15160a00ac5a28b6880e300ac70a847115e500ae06a802b00e209fc04d407181aa0364076802b00e20b743f68b051d321cbc05488b100fe02440b48dff0c42004474283cf114a19142ef8df90d0901fe37786f10f9e1fb470a84911cbe229411f82550a7a151403f849e8057036406a80b9115e22c401580c9012100ae45487cf02c601c420c802b097e094a05cc0d901aa026c05c822d0fde08b403881670832399c25f80bc81b30354397871f01b2036c04d822d0fde01c40b3890e81b7035406c871f0e5e1f3c45788a902c601c420c83cf1cce12fc324829d0bb23d1c12c40d9914608b43f340d5925a24bc2ab80d50fd624a40b288a7160a017c21c876700360c1448a83cf0c92182c33b89251d6a378425f892304a61df206ac929012224bc49687eb0e4a1ca44538e150922006c48a8485123a09542a2823f1c2a01fc30f40c99eae) (ReplayFast.packedGroup 6 0x8241a3806f009200b411181010456047c53d80a70bea042c0a980af041901be0078049005a088c115811f020208240418a7b00ba029402c8f4900dd02be024802d04460404115811f14f6029c2fa810b02a61a1c27a851d06fa007a016c02d014f040402fc04704b500b602f8101005a3ac43eb402d930e04040078b371ca200b471b81a30349017e02482d90442039c17c404980be201c0578101001e030c53d87ff04fe01242fa88090872029c0468057054a1efa024c05f100e02bc08080c314f61ffc13f80491012029c0638363083e036438280710e71031e4038a7b0ffe09fc0248809084a029e0158f931005017e0618e6b0186031c057822d0202003c0d3835d12b6029c02f85291e91034e01684e8818f030c735806e8187024c17c40af801e38e4057884b025a042c17c88b70fa222ec0b2805d1d52192432886310bb217cc06988b30a8e1b2415080c7018502be096810b116e08a445d86f70dea1f4402e8101090a3d5c45a854704aa08fc2a28297015e3832096c2f9020201242fa4101829e04b445d814f001e04b415a82c1021608a437b86f502861214080412d801e0ad4080814302be04b4113800f05821a4a0a1c14f001e0ad415f81428203003c15a814f001e0ab4080415f829e04b4115811f044e39ac3818701090a01ba096c14f00ba003c15a82bf055a0b040a187d70202042c2b187dd025a05463228f10825b01742ef812d1d5a134c26d82391c821f4a0a7c00f056a003c11482bf055a0b040a78151045a21dc349895100de1d3c3a6848482a3053c00782c1057e1efc3ff8809100e09fc340815f0be219346d0806e829f003c16082ad057e0884111869302a220644178557029e13640968645064201bc08b83ca83b70124379412d89ee0b3c2ef812d041e39520a1c84b0a1a2142085c8e71182089c3f141018736233a061c6a10fb502b6056811e816339d43ee40ad8f7608cc42840458676040402280b1000626841a3840f01360754744803b07ba121c0618345014602b40a1810b06ee076c3ad81410ca6024432f822b0b2624244808765121507b610985e282c7058c3e341e58a6e1dcc4d140a9815213e20c1c0a90305078e05486fe83c302a40ff409981520262026c0a900990436054810c820b02a408241db81521d420e8c0a90db906ee0548538836302a40e840578152015a0ccc0a90d7d061e054866a82d702a42f7413581520662010c0a9004104c605483f6824706c447985b511e104562ff800b163d028600280a081d7175472b81d881bf0d242678dc9009225aa069c0ed005637fa004c0b907b6002204ac207026102360978d511dae32fa03ec491030e331a02dc35d00ca018c00180a901e603d402d81d9040616840c180cb0a35016e054834b00f200841ae800303b2080c2d08337070501061ae8003062a0762015ca8f0056072c007402b81a62a3c0b480411d0a03cc015887f0096000c032807d01d61494046896b0c3e0d146c786971c8201e412781ba80570104547802b00fa003a015c361068a1d7c0208a8f022a124402d802906ba0c5436688750056037c234405b815201040258a8f02d61c7c0328122808300e40258a8f0152016c1578041012a363c0fb4041807213f419f896b0152012c0c686ad01e600141e983f500420d1c1ae81350082117c0cb8f3507ed016e01c804b01521ab402d41d389960e020e5c00303b106ce0d9825a839311bc34a418b815204340c58dfa803f007c6ba831d1ab1042608483d2837f011c12b41bb88220e2a0d9c2571e661c4414641b1871a231c2da83a710b906b67448afe833710cc21b805c81b3103c06c407f881e01fa0acce6502b1054e55f836302a506460238f32831f3a6c048417582ea254425b81751319062e122850110361bfa0c2c2870431011e0238003030a062c32f8e3912e506160388047000606120c5c0470006063c400818f03161584216804700060df425f8eb50cf6193479284cf0d5609947888178831f062c0238003097e10b46d68eb11c7215ac14e82b70a2a024472781610a660f220c5c071008e000c0c58185830a0d7a0c5c047000625a40c58e390281062e023800312d238e42c9404786fe011c0c5415190a2088c3e1411d823a0d141a3833b173e2e6c5af8b9900860544222411d823a062e20684e082a306bc09e8b8081b7102c06d406b858218cc29540498ad2000c04d8043031601ac024835d09fe014c00883390dc50126021804880d7062c02180490692010c035849b0ad2000c27f815100a600440098039022606c20c5c003001e211c20f807105821c820c3ccd5186e20d46724185832e3a22080c40f020103ae0b480eb0d9e019434c40d78b36035a0c1c0f505e61bfa034c5d500d1060619f835a823f047c0b688f5030223f40c1870f0e1a121453788d6823f060c0c088fd11c623d4387870d1e223d5c2f5800f05f2047c46b8177855a07940bb418382822a3c42c41818f06003a03dc07b07a505e60bc863c82fb245c365893082f306b43b141759b222554113881e82e709042ed417187fe173a0a0c93b02e2024474d814082e305c40a0c93f1e4a24ac0a0800f04f62464334835e82e33ac46d6856b12821cec39b84851eb1050616c814102e602441d3893702e20b64792417380d625041d289371e4a05c617b80d48283)))) (q (q (ReplayFast.packedGroup 6 0x93c05e402580120dfc1a584cb0cfa007c1018e0f04a20ab4771813f0706077c7d1829d0116396c014861f12d6000c17b842b03420de40dd839d007a03e401280b70b220104021804d8e3a170c3aa40438e1207040e78b228083002400183290d461ba2014c16b0de5009e0218052804b0164001835d004d007e001800e802b1a24004c009000600e40c68013014d002600e80df00060d1c029809f067e0d741a48315001225ac00f8e0d073e39440914009868e014c001849b083e026c24e804d005a15040bf8ddc8007005409c8003068e00141a480250cfa0022012c1e306e2074a004c13900c6005401c801d0692000c4b5833f03a20d7400281e3018201040ec802b01e603d41a3875f1bd21b4c06f861f035e016c098814d032e0f446e68029001201f401282e10aba09ec1138399129e0eac4394009801206bc24881c7147636942d58c4b18e6198407b4029805236dc366405b83b20f9c22f85a103da032c13a810280630ba42f182470996096200ac139002a016c00e40158062000c24181d90272007401d8203002a0196109837f01ea1412018c139003a080c031805b06fe03d4043835d0d1e1412004c35d00ca00c4248800900062fcc19f834719ae332422784771435019600181d9010604e400e82030b4203d404380cb04ae0dfc02d40318012000c673400980060024018801d0272080c0d78087191a03042d140318012000c0d78347086235ba004c491035e125c001800900623612004c009006300c419f8203003900c6001845d027207641ae804b0b4201940cc83d28013000c0048d7f06920d140188d628013000c6408003035e124476b80091ac60dfc6c34031800606bc2188bf3000606bc24880310862339a018c03108622d1c66b40278146029404a802705f61d7c01480f10bfe02a42a780a1086102a606b8028812b009c17d875f012a0c54014874705e2046c07881150b4900d61ae80a50146009c01a831505f6124404a86cd015202fc0554035806a00a204ac0310e5500d60518027006a124404a8cb5168e32b2055c6831a8d02a669b83171a5102562488431012a06f2052c0a3004e0bec017803912de0294248833f031a00a43668431037a00d404acb470129029619f802f007225bc1af852d0059028e01780a50145029e3cc802c814b13f401c8013005a1e6422240a3804e111424880a3196a2f9401887af168e0f6c6568047067a32dc0b78cb081473b5c013c02f004e32a405180a5088a126c01686fd0072011c0148bfd1a4e190c33f85af1a3e1e141ba8d20814b32a406d8d25035e07540e5835f069a02945fe8f170b4e16bc01486010f0a2ba4690833d1a3902960d7801d1952025c0f180c11b4a00a2051c0271a46349465481c513e200a478a85af0b5619844a58d1d067e0cf45fe87851a4101e628c807881432fe408d813a804f009c017409599de32b40db8d36805f2e7c5c080a3012a2e840528b5f005e02845ca834506761e1c76c8b98814b02841a38b94814702845ca80a3068e2d7a051c0a1172a02945cc813d01450296050833b1729028e1a28b9a81433b5c5c04095823a3942048c7730161021e0798182810b1034035402581be0092040c129035101e62028dbf010238ca033cfa3001d014646d8dd111e50076007801d03ba003c03c801d03b20654028896b15ea39ac3f680f300ca00ac03381830495019e0508091018202140438251048a0924033808d0f5605c40e64087858a061c1278df1021102167a6825a80a301e40288dd506bd0146007801d03b2395c03c800f003a3d540ec805101560f4c086877d06bd01e600e800f018e003473582e303ba01640c781410cbe10cc2c98515014e3c441d586490c8a191c30585df0b3a29bc19280c309723ab450a86b8801b0074792800f001a00ac0ee400d9e4a003c3f68907003a1bcc03a8f830c3e25ac04882cd0c92191432885d90b8217cc0ee81d900c603cc032800d00f20924128810d048a060c14c4079801e1fb4792801d0de625ac30f8f83120e01d404882cd0c92176432285c10ca217cc0ee81d900c601940068085001e00740ee8065014203cc031861f12d61fb4063825b04aa1a5c1e3807908be134405440859e4a003c00e81dd00821fb4379896b0c3e3e0c483807501220b3432485d90c8a170432885f303b2018c032800d025e1db403380a101e6016406381af0206165425883e7014a04ac7a487ab012a0c6a006c18900b2122c048829d0e5a0b140c380b505020f4c26d86c90146014439287290fd624144978f49053602140438239048a099c13681b102fa03840728355001a1b12063c01d0eba003a055c01d03ba003a00ec00f01561fb400e80c7030a086c0ea8540818f011c00780ab05c605b400181410b26145474d8a6f01223c4432285df01fe030e3a087e8803b02ac0b68a6f001e1fb4055801d015f36b429e8e7915c60da4348401d801e011c12b80ab02da000c0d986d9001e000c1f1801c8157003c0018141085a1fb479280ab095a19cc10e81df026606240ea80471c1a02bc6f98257036a051c1d0825b19fa0a7413587eb123a249c71e85e50c9a269449440af8156003c0018191095902ae2a0800f00063c943f681d5043202ac04d819103f1029e0b0815d0fe501be190847b02c603a2024c113072a033a016c101001e) (q (ReplayFast.packedGroup 6 0x3bfc6364019808e00a400c825b003a012479c82ad058200ae23d807d014e110402d40198012075400d4017806a077c0158017035e000400781c1045a08bc0338209055a211c00c4035802e080c036402b835e024a00bc1af031a00244c3400d801a005c014895e802f003416c8048801b00f4015800d0082005c48282c10069005e1198016808301ac04a403d899e003201ac00d0a560d24423800d8056003402d402b9c720b8c0068912802f003440487830fc9003600687e5001a005c54787be802f003400b8e390055005e0b081670f7e0aec3ff400d802e3a6c020800d012a005c0f9802c801b269432486770866005c2ad8e9b001a04440168e9b001a13ac26984db0132013200bc035005211ac00b403580520594015c00d00820eac287807f07f619240538677055a0af4026802b09b6041c04e8433006900ae25f825a805338e400e402784163b8a00cc029007a00642f6802a804b103c0228080804708b411980a2803f0ec405540018002014200dce8900290006000807300c20004021800f0116131400d830500f60094013802d002a05dc043852d0046007c19383928117003c004808b057e05a402b8013024a25c412d408b857e000405682c880c3018400480010fd620bc04582bf00ae02b60698986811700ac41587eb000201bc3e18f530c92191432386770c6e167433780ad044a20343ff8177103203ec05882c1015e0f2425f8959076a0e8c0458828815f3d4c32285df09a614cc7208239015e0a2a058c8190f8600ac2b286b71062045c14180b4811721e43f582c1026e2064223832705be052c348819f03c204c44ac83450bc101ee118800191be028c028800111ce23843eb822b116e229c57c86490cee18c432784bf12b20b0402a80e3060a395c348874a8003238405180510fae08ac45b88a702ca143c000849908da00540598dd51c7e077c54787488003229c0008a8f10a1000647080a300a21f5c11588b7114e0594287808b0c8e19bc2ce86450e06000427388ce80030eac23080010b8602c416a407780ee01ea05cc03f06b102de24680b3030100860f58020816b13dc00081210a46170c6c480b189ae135434a40018bbe159409084f71d5a148c00082a30b86147c2ac84a5039102be0ef8200815b136c13e843509dd02a621c80a88067146401980b907b61332038c19303aa013c20f807101360074076820300d637fc0ef80af057a016c03e80a705a239540ad85e50092193404540ab86960cd400a40a98336028a001c003021d029e00181748147000c08f40a1800608f204ac0030281023e00181448117000c047405580060152043c00301a90206001898e80ff000c2e5407d800605e203ac003072d01ce00181e480c3000c22c405b80060992029c0031c8501460018842809b000c3fd4049800625a2021c003110101060018972807f000c2b7403d8006207a01ac00312c100ae001882c8053000c3e4402780062242012c00312f9008e001898c803f000c4cf40198006211200bc00310f90056001835e802300440018015112208b43e44015846208bc3e14011800602b2004c4450007005400186910006004400a80530c3e138c03f40038006003c00b896b004a004400a8053068a37240018425001210bc1048203055a3e8c14e81df09be215c7338748802f00440138015802a000c00b819d0059005e00b80110c3e007c00a800904060094001802d03ce1a5c12b879b0606090c0bd4017803e00540048209055a080c00880250006026c06c80171c6a002401e80730f45005e00b819d03f50056004801f0406077c1048fa3055a211c2178011004a000c00a80b70b2201347288aa916ca006424740158006364c0088491005e008c728801501761aea011c011005e000c6c9800901b22d9401f869d01ba2282008c01f006a00a412e854d1cd6187c00180590146076c29e854501920fe417f835d1e42011404d842d005601bc0098011004a00241048203055a2bfc14e81df04161dac020802304ae08e40218049064a01d4304860d00ba177c325888b079e23e47b588d48093124476b82fd0bee17e42d98661009201440308c9f0c723272028c49119a218e46694049993201846674043804a000c01a861f0012026c0088aff04ae08e4014854d00261dac0118209055a0104105820303be0a7412e8e6b00b2028c0ed853d0a8a03241fc8045085a0d74269802b00de0e8c19e83b10086014402486090c16177c03a805b0a5e222c142899080eb06e40e08c9480b73b5c02d81b91939016e2488b471436297c225844d02ad0126004832500920c8a028c33d0746002403a8e2f0bae1924305832500933b5c17e85f70bf216cc300866100c22f8c64b8eff1939010e02e888b008638bc32486450c16177c0288f6b11a63784468404391e223a446a88ed0a223742014c0350c3e000c02c80a3155239ac0098025005100d67358003002600ac0088059004a002412b825b00861a4400f884704060ab424781df0f022aa4241862f130e0d4c0aa833d09be00d2021c0030026009402581ab0086123c0074043800610840128e6b00560044004825500821c1c2b483b706ba0fa2020c0030842009412b80f5002600ac00880090406010410983d30522012417a40418012000c08c80808053123c38f4025808e0df40048003004a) (ReplayFast.packedGroup 5 0x1de40ec802106fe08244238203009e0ab401f835906fa0d2c01384d1002500860118347040601dc10482ad0076076412b804b003e03d401040238046095c00281e301a21b5a011c25b058207640258507040601dc01f820303b2013c208825b055a095c01e82d70045006600c8089040d008e0098241001d006e105802a801b02dc006401383da0032008c0550019003e10585da8017375400640079966004c00580a3001e001c1288257097e0afc71c82ad058200440478ab709720242009c01303ba06fc003c0070036024a003c007068e008c00d80bc8047006c0008007004a08e40098e510146003c0118057055a0b043f187bb011e3ab42ef81510121006e00380250035008606685da8033091401040078032001c02f40198036003c00380190036096c2598029005a364c0098541166e082410084e7096a060400a402d84b60804268817a8053004c2a084d108ad006e00981dc803300b4009812704b6001e127800b003a001c00c801b0012001c1a482ad02fe00a473b815480530b0415a82bf055a020c02d807d014e0b54024401f84de04d200dc4310026077405183490df6395c0098687029200cc3704019803a004c0eb8541000e05fc10b802c802f02a4028400b8026070c0e0802e800f004c00381af00123942003ced70a121da42d7858d002e001c2c1800b0032152405d80368033006c5ea400b8a121da42d586610b4e180419e83750015001e60a8549000e037200bc5090032004c5d685ab0cc2169c300833d002d006e60b8033182100660098b63175a2ebc03c8baa801700541a685090026006400b800b17fa3bfc68e40199ae631cc33f83751ad1002e01485c90016031452c8d5e802f2d8c77f8ba88027007400f8347003e004c00b818d0035005e0098019003e00e40ec803503fa084c79a80308027006400f809700260b041288201005a0b040ec806303c6062c0b94013801a007c71c80970072005c02c80430026000402e818d014a005419f827b044e04143e94043803e38e404b809f03c600ac15686c2806b375400a401f8032005c10187790412211c7d182ad003e00d401d804103b20194174404180de028c0488011011e110403a403584120ab47d188470ef200ae0158048803f211c3bc803f04120ab41018019006a07a402080430036012c211821303563cd400f8793043d010e00c81d9032e085405c84d10261010610181e70ef2211c01f8209055a104412b8041002600f400d404183ce07640f1824703d900f610184b50822095c07e82d702f609bc0ac40358ef23e8c10482ad0406211c771834b074601bc024805b00fa0fec053402997aa))) (q (ReplayFast.packedGroup 2 0xab40f180ef02a9000e002800d00060014006820905820ab415f8779004a075c12b800f00e2006c76580110701003e0348004801b0014029809b01e603d410182f3035a0052002c1dd002607640758005001a0052002c0f301ea00e4002804b004208041288019003e003a010ce39057e0ab4160801a8027) (q (ReplayFast.packedGroup 1 0xb041568040800b000c71c801680070014023800304b607f4002800d0142021428382bf055a005400d800a801b000c1a4800504b6025c12b8053004a) (ReplayFast.packedGroup 0 0x740018009000a001c71c8a8f0002014416d827f011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20594 : (runProg 6 (evenMask 217) (s20594,get4 s20594 0) p20594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6201 := (m.poolC false [17, 36] [30] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h72 h76 h82 h88 h90 h92 h100 h102 h104 h106 h108 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u106 (R u90 (R u76 Z501 76) 90) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4807 u72 72) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z6086,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u49 Z2546 49),(R Z6974 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3642⟩,⟨⟨Z244,Z5101,Z244,Z244⟩,⟨Z1447,Z6242,Z1447,Z1447⟩,⟨(R u127 Z2840 127),(R Z7149 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3868⟩,⟨⟨(R u79 Z645 79),(R Z5314 u22 22),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6567,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u127 Z3154 127),Z7449,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4209⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5643 u112 112),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R Z6752 u82 82) u92 92),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3355,(R Z7813 u118 118),Z3355,Z3355⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4847 u72 72) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1187 24),(R Z6112 u74 74),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u113 Z2632 113),Z7015,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3686⟩,⟨⟨(R Z294 u72 72),(R Z5193 u22 22),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1504,Z6314,Z1504,Z1504⟩,⟨Z2912,(R (R Z7190 u82 82) u92 92),Z2912,Z2912⟩,(R Z3978 u72 72)⟩,⟨⟨Z695,(R Z5362 u22 22),Z695,Z695⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z6615,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨Z3200,(R Z7648 u92 92),Z3200,Z3200⟩,(R Z4266 u22 22)⟩,⟨⟨Z962,Z5746,Z962,Z962⟩,⟨Z2347,(R Z6828 u92 92),Z2347,Z2347⟩,Z3460,(R Z4636 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4900 u72 72) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1264 90),(R (R Z6162 u74 74) u118 118),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2696 u100 100),(R Z7057 u74 74),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3749⟩,⟨⟨Z406,Z5221,Z406,Z406⟩,⟨(R u90 Z1544 90),(R Z6455 u92 92),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2966,(R Z7248 u82 82),Z2966,Z2966⟩,(R Z4032 u72 72)⟩,⟨⟨(R u79 Z743 79),(R Z5416 u22 22),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1957 102),Z6670,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z3251 127),(R Z7682 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4308 u22 22) u124 124)⟩,⟨⟨(R u24 Z981 24),(R Z5870 u112 112),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6872 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3536,(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5075 u22 22),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1344,(R Z6202 u82 82),Z1344,Z1344⟩,⟨Z2764,(R Z7119 u74 74),Z2764,Z2764⟩,Z3813⟩,⟨⟨(R u15 Z524 15),(R Z5264 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z6536,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u127 Z3057 127),(R Z7282 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4148⟩,⟨⟨(R u15 Z762 15),Z5461,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2095,Z6720,Z2095,Z2095⟩,⟨(R u63 Z3270 63),Z7744,(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4360⟩,⟨⟨(R Z1046 u22 22),(R Z6023 u118 118),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u113 Z2526 113),(R Z6900 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3591,(R (R Z4782 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4812 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z6094 u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R u49 Z2550 49),(R Z6981 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3652⟩,⟨⟨(R Z269 u38 38),Z5126,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1471,Z6270,Z1471,Z1471⟩,⟨(R u127 Z2849 127),(R (R Z7168 u74 74) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3879⟩,⟨⟨(R u79 Z656 79),(R (R Z5321 u22 22) u107 107),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1772 36),Z6579,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u127 Z3165 127),Z7596,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4232 u107 107)⟩,⟨⟨Z917,(R Z5657 u107 107),Z917,Z917⟩,⟨(R Z2212 u44 44),(R (R Z6762 u82 82) u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3375,(R Z4532 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4854 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1191 24),(R Z6130 u74 74),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u113 Z2636 113),(R (R Z7037 u74 74) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3703⟩,⟨⟨(R u15 Z320 15),(R (R Z5202 u22 22) u107 107),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1528,Z6336,Z1528,Z1528⟩,⟨(R u49 Z2929 49),(R (R Z7228 u82 82) u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R (R Z3987 u22 22) u72 72)⟩,⟨⟨Z717,(R (R Z5369 u22 22) u112 112),Z717,Z717⟩,⟨Z1885,(R Z6623 u118 118),Z1885,Z1885⟩,⟨(R Z3227 u118 118),(R Z7652 u92 92),(R Z3227 u118 118),(R Z3227 u118 118)⟩,(R Z4271 u22 22)⟩,⟨⟨Z966,(R Z5750 u124 124),Z966,Z966⟩,⟨Z2358,Z6840,Z2358,Z2358⟩,Z3489,(R (R Z4688 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5057 u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1273,(R Z6170 u82 82),Z1273,Z1273⟩,⟨Z2700,(R Z7071 u74 74),Z2700,Z2700⟩,Z3760⟩,⟨⟨Z429,Z5244,Z429,Z429⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6471 u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u90 Z2998 90),(R Z7254 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z4040 u72 72)⟩,⟨⟨(R u79 Z747 79),(R Z5437 u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6695 u118 118),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z3255 127),(R Z7686 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4322⟩,⟨⟨Z985,Z5954,Z985,Z985⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6881 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3546,(R Z4765 u72 72)⟩⟩,⟨⟨⟨Z194,(R Z5083 u22 22),Z194,Z194⟩,⟨Z1364,(R Z6212 u82 82),Z1364,Z1364⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7126 u74 74) u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3829⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5288 u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1659,Z6546,Z1659,Z1659⟩,⟨Z3086,(R (R Z7292 u82 82) u118 118),Z3086,Z3086⟩,Z4180⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5496 u107 107),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z2107 u42 42),Z6728,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3292 127),(R Z7757 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩,Z4366⟩,⟨⟨Z1053,(R Z6034 u82 82),Z1053,Z1053⟩,⟨(R u113 Z2531 113),(R Z6907 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3613,(R (R Z4787 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4834 u72 72) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1155,Z6099,Z1155,Z1155⟩,⟨(R (R Z2593 u82 82) u118 118),Z6997,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3661⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5145,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1490,Z6283,Z1490,Z1490⟩,⟨Z2859,(R (R Z7172 u74 74) u118 118),Z2859,Z2859⟩,Z3883⟩,⟨⟨(R u79 Z660 79),(R (R Z5325 u22 22) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1814 u100 100),Z6591,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3182,Z7631,Z3182,Z3182⟩,Z4244⟩,⟨⟨Z943,(R (R Z5703 u112 112) u124 124),Z943,Z943⟩,⟨Z2318,Z6817,Z2318,Z2318⟩,Z3395,Z4542⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4858 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1201 24),(R Z6136 u74 74),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u36 Z2661 36),(R (R Z7044 u74 74) u82 82),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3719⟩,⟨⟨(R u79 Z344 79),(R Z5207 u22 22),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1533 90),Z6410,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2946 113),(R (R Z7234 u82 82) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4002 u72 72)⟩,⟨⟨(R Z722 u74 74),(R (R Z5395 u22 22) u124 124),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1894 u38 38),Z6628,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3234 63),(R (R Z7658 u92 92) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4296 u22 22)⟩,⟨⟨(R u24 Z971 24),(R Z5828 u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6852,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3496,(R (R Z4716 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5062,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u92 92),(R Z6190 u82 82),(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u92 92),(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u92 92)⟩,⟨(R u49 Z2707 49),(R (R Z7108 u74 74) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3764⟩,⟨⟨(R u65 Z452 65),Z5250,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6487 u92 92) u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z7263 u82 82) u118 118),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,Z4124⟩,⟨⟨(R u79 Z751 79),Z5443,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1990,(R Z6703 u118 118),Z1990,Z1990⟩,⟨(R u127 Z3260 127),Z7694,(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4328⟩,⟨⟨(R u24 Z989 24),Z5980,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u49 Z2509 49),(R (R Z6889 u74 74) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3553,(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5087 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1388 u92 92),(R Z6222 u82 82),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 Z2814 63),(R Z7134 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3848⟩,⟨⟨(R u79 Z555 79),(R Z5303 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6555,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3124,(R Z7339 u92 92),Z3124,Z3124⟩,(R Z4191 u22 22)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5505 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u106 Z2119 106),(R (R Z6736 u74 74) u92 92),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3317,Z7767,Z3317,Z3317⟩,(R Z4448 u107 107)⟩,⟨⟨Z1069,Z6062,Z1069,Z1069⟩,⟨(R u113 Z2535 113),(R Z6913 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3618,(R (R Z4794 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4838 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1177 u88 88),(R (R Z6104 u74 74) u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2621 113),Z7006,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3670⟩,⟨⟨Z290,(R Z5182 u107 107),Z290,Z290⟩,⟨Z1497,Z6292,Z1497,Z1497⟩,⟨(R Z2880 u40 40),(R Z7184 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3914⟩,⟨⟨Z680,(R Z5349 u22 22),Z680,Z680⟩,⟨(R u36 Z1822 36),Z6600,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z3194,(R Z7640 u92 92),Z3194,Z3194⟩,Z4252⟩,⟨⟨Z951,(R Z5740 u107 107),Z951,Z951⟩,⟨Z2342,(R Z6821 u92 92),Z2342,Z2342⟩,Z3418,(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4894 u72 72) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1235,(R Z6148 u74 74),Z1235,Z1235⟩,⟨(R u36 Z2667 36),(R (R Z7050 u74 74) u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3735⟩,⟨⟨(R u24 Z359 24),(R Z5216 u107 107),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u90 Z1539 90),Z6438,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2955 113),(R Z7238 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u15 Z732 15),(R Z5411 u22 22),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,Z6662,Z1923,Z1923⟩,⟨(R u63 Z3247 63),(R (R Z7665 u92 92) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4302 u22 22)⟩,⟨⟨(R u24 Z975 24),(R Z5856 u107 107),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6859,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3519,(R Z4732 u124 124)⟩⟩,⟨⟨⟨Z141,Z5070,Z141,Z141⟩,⟨(R u90 (R (R Z1339 u74 74) u82 82) 90),(R Z6198 u82 82),(R u90 (R (R Z1339 u74 74) u82 82) 90),(R u90 (R (R Z1339 u74 74) u82 82) 90)⟩,⟨(R u113 Z2743 113),(R (R Z7115 u74 74) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3773⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R Z5256 u124 124),(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1606,Z6522,Z1606,Z1606⟩,⟨(R u63 Z3024 63),(R (R Z7270 u82 82) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4132⟩,⟨⟨(R u79 Z757 79),Z5453,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2004 104),(R Z6712 u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3266 63),Z7737,(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4354 u112 112)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z6007,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u49 Z2514 49),(R Z6893 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3575,(R Z4776 u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5097,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1399,(R (R Z6228 u82 82) u118 118),Z1399,Z1399⟩,⟨(R u63 Z2824 63),(R Z7142 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3861⟩,⟨⟨Z618,(R Z5309 u112 112),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6562 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z3140 63),Z7374,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4196⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5587,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6745 u74 74),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3322,(R Z7794 u118 118),Z3322,Z3322⟩,(R Z4464 u124 124)⟩,⟨⟨Z1074,Z6070,Z1074,Z1074⟩,⟨Z2541,Z6929,Z2541,Z2541⟩,Z3635,(R (R Z4798 u22 22) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4809 u72 72) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z6087,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R u49 Z2547 49),(R Z6978 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3644⟩,⟨⟨Z247,Z5116,Z247,Z247⟩,⟨Z1468,Z6255,Z1468,Z1468⟩,⟨(R u127 Z2841 127),(R (R Z7150 u74 74) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3873⟩,⟨⟨(R u79 Z646 79),(R Z5315 u22 22),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1757 102),Z6568,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u127 Z3162 127),(R Z7568 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4211⟩,⟨⟨(R Z887 u22 22),(R (R Z5648 u112 112) u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2203,(R Z6754 u82 82),Z2203,Z2203⟩,⟨Z3357,Z7814,Z3357,Z3357⟩,(R Z4492 u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4848 u72 72),Z35,Z35⟩,⟨(R u24 Z1188 24),(R Z6120 u74 74),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u113 Z2633 113),(R Z7025 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3697⟩,⟨⟨Z300,(R Z5195 u22 22),Z300,Z300⟩,⟨Z1510,Z6318,Z1510,Z1510⟩,⟨(R u49 Z2920 49),(R Z7192 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3980 u72 72)⟩,⟨⟨Z705,(R Z5365 u22 22),Z705,Z705⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z6616,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z3201,(R Z7649 u92 92),Z3201,Z3201⟩,(R Z4268 u22 22)⟩,⟨⟨Z963,(R Z5747 u112 112),Z963,Z963⟩,⟨Z2348,Z6829,Z2348,Z2348⟩,Z3462,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4901 u72 72) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1265 90),(R (R Z6163 u74 74) u118 118),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7064 u74 74),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3756⟩,⟨⟨(R u1 Z414 1),Z5235,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1545 90),(R Z6456 u92 92),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2976,(R Z7249 u82 82),Z2976,Z2976⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R u79 Z744 79),(R (R Z5417 u22 22) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1959 102),Z6672,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3252 127),(R (R Z7683 u92 92) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4310 u22 22)⟩,⟨⟨(R u24 Z982 24),(R (R Z5871 u112 112) u124 124),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6873,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3538,(R Z4757 u72 72)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5077 u22 22),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1349,(R Z6203 u82 82),Z1349,Z1349⟩,⟨(R Z2775 u22 22),(R Z7120 u74 74),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3816⟩,⟨⟨(R u15 Z525 15),Z5265,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1655 u92 92),Z6538,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u127 Z3062 127),(R Z7287 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4168 u107 107)⟩,⟨⟨(R u15 Z766 15),(R Z5462 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2102,Z6721,Z2102,Z2102⟩,⟨(R u63 Z3271 63),Z7745,(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4361 u124 124)⟩,⟨⟨(R Z1048 u22 22),Z6027,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u113 Z2527 113),(R Z6901 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3594,(R Z4783 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4826 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1129,(R Z6095 u118 118),Z1129,Z1129⟩,⟨(R u49 Z2551 49),Z6982,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3654⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5127,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1473,Z6271,Z1473,Z1473⟩,⟨(R u127 Z2850 127),(R Z7169 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3880⟩,⟨⟨(R u79 Z657 79),(R Z5322 u22 22),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1791,Z6580,Z1791,Z1791⟩,⟨(R u127 Z3166 127),Z7604,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4240 u112 112)⟩,⟨⟨Z922,(R Z5659 u112 112),Z922,Z922⟩,⟨(R Z2214 u44 44),(R Z6763 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3376,Z4536⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4855 u72 72) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1192 24),(R Z6131 u74 74),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2645,(R (R (R Z7041 u74 74) u82 82) u92 92),Z2645,Z2645⟩,Z3704⟩,⟨⟨(R u79 Z340 79),(R (R Z5204 u22 22) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1529,Z6338,Z1529,Z1529⟩,⟨(R u49 Z2932 49),(R (R Z7229 u82 82) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z3988 u22 22) u72 72)⟩,⟨⟨(R Z718 u74 74),(R Z5370 u22 22),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1886,(R Z6624 u118 118),Z1886,Z1886⟩,⟨(R Z3228 u118 118),(R Z7654 u92 92),(R Z3228 u118 118),(R Z3228 u118 118)⟩,(R Z4272 u22 22)⟩,⟨⟨Z967,Z5751,Z967,Z967⟩,⟨Z2364,Z6844,Z2364,Z2364⟩,Z3491,(R Z4692 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5058,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1280,(R Z6174 u82 82),Z1280,Z1280⟩,⟨(R u49 Z2701 49),(R Z7072 u74 74),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3761⟩,⟨⟨(R u65 Z446 65),(R Z5245 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6472 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z7255 u82 82) u118 118),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,(R (R Z4044 u72 72) u124 124)⟩,⟨⟨(R u79 Z748 79),(R Z5439 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6696 u118 118),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z3256 127),(R (R Z7687 u92 92) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4324⟩,⟨⟨Z986,(R Z5960 u74 74),Z986,Z986⟩,⟨(R Z2477 u44 44),Z6882,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3547,(R (R Z4766 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5084 u22 22) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1366,(R Z6218 u82 82),Z1366,Z1366⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7128 u74 74),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3830⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5290 u124 124),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6547,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z3092 u44 44),Z7331,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4184 u124 124)⟩,⟨⟨(R u79 Z787 79),(R Z5499 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2108 u42 42),(R Z6729 u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3294 127),Z7763,(R u127 Z3294 127),(R u127 Z3294 127)⟩,Z4368⟩,⟨⟨Z1057,(R Z6035 u82 82),Z1057,Z1057⟩,⟨(R u113 Z2532 113),(R Z6908 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3614,(R (R Z4788 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4835 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,Z6100,Z1167,Z1167⟩,⟨Z2594,Z6998,Z2594,Z2594⟩,Z3663⟩,⟨⟨Z281,(R Z5146 u124 124),Z281,Z281⟩,⟨Z1491,(R Z6286 u118 118),Z1491,Z1491⟩,⟨(R u24 Z2863 24),(R (R Z7176 u82 82) u92 92),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3885⟩,⟨⟨Z669,(R Z5326 u22 22),Z669,Z669⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6594 u118 118),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z3183,(R Z7632 u118 118),Z3183,Z3183⟩,(R Z4245 u124 124)⟩,⟨⟨Z948,(R Z5728 u112 112),Z948,Z948⟩,⟨Z2319,(R Z6818 u92 92),Z2319,Z2319⟩,Z3403,Z4544⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4879 u72 72) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1202 24),(R Z6139 u74 74),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u36 Z2664 36),(R (R Z7045 u74 74) u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3721⟩,⟨⟨(R u79 Z346 79),Z5209,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1535,Z6412,Z1535,Z1535⟩,⟨(R u113 Z2947 113),(R (R Z7235 u82 82) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4004 u72 72)⟩,⟨⟨(R Z723 u74 74),(R (R Z5405 u22 22) u107 107),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1896 u38 38),Z6658,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3237 63),(R Z7659 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4298 u22 22) u112 112)⟩,⟨⟨Z972,Z5831,Z972,Z972⟩,⟨(R u106 Z2381 106),Z6853,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3498,(R Z4720 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5065,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z6194 u82 82),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u49 Z2719 49),(R (R Z7109 u74 74) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3765⟩,⟨⟨(R Z455 u74 74),(R Z5252 u107 107),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6492 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z3018,(R Z7264 u82 82),Z3018,Z3018⟩,(R Z4126 u22 22)⟩,⟨⟨(R u79 Z752 79),(R Z5450 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1999 u40 40),Z6706,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3261 127),Z7699,(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4340⟩,⟨⟨Z990,Z5990,Z990,Z990⟩,⟨(R u49 Z2510 49),(R Z6890 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3555,(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5089,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1389 u92 92),(R Z6223 u82 82),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2815 63),(R (R Z7135 u74 74) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3854⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5306,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6556,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z3125 63),(R Z7340 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4192 u22 22)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5506 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2135 u107 107),(R Z6737 u74 74),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3318,(R Z7768 u118 118),Z3318,Z3318⟩,Z4452⟩,⟨⟨Z1070,Z6063,Z1070,Z1070⟩,⟨(R u113 Z2537 113),(R Z6914 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3619,(R (R (R Z4795 u22 22) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4841 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1179 u88 88),(R Z6106 u74 74),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2622 113),(R Z7007 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3680⟩,⟨⟨(R u102 Z291 102),(R Z5185 u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1499,Z6306,Z1499,Z1499⟩,⟨(R u104 Z2891 104),(R Z7185 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3922⟩,⟨⟨Z689,(R (R Z5350 u22 22) u124 124),Z689,Z689⟩,⟨(R u36 Z1828 36),Z6606,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z3195,(R Z7643 u92 92),Z3195,Z3195⟩,(R Z4254 u22 22)⟩,⟨⟨Z952,(R Z5742 u107 107),Z952,Z952⟩,⟨Z2343,(R Z6825 u92 92),Z2343,Z2343⟩,Z3420,Z4550⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4897 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1259 u26 26),(R Z6156 u74 74),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2680,(R (R (R Z7051 u74 74) u82 82) u118 118),Z2680,Z2680⟩,Z3742⟩,⟨⟨(R u24 Z365 24),(R Z5218 u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1540,(R Z6444 u118 118),Z1540,Z1540⟩,⟨(R u113 Z2956 113),(R Z7239 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4018 u72 72)⟩,⟨⟨(R u15 Z735 15),(R (R Z5412 u22 22) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6663,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z3248 127),(R Z7666 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4303 u22 22)⟩,⟨⟨(R u24 Z976 24),(R (R Z5864 u112 112) u124 124),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z2394 102),Z6860,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3522,(R Z4751 u72 72)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z5071 u124 124),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u92 92),(R Z6199 u82 82),(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u92 92),(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u92 92)⟩,⟨(R u113 Z2744 113),(R (R (R Z7116 u74 74) u92 92) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3774⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5257,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u24 Z1617 24),(R Z6526 u118 118),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 Z3025 63),(R Z7271 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4140⟩,⟨⟨Z758,Z5456,Z758,Z758⟩,⟨Z2029,(R Z6713 u74 74),Z2029,Z2029⟩,⟨(R u63 Z3267 63),(R Z7739 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4356 u112 112)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z6016,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u49 Z2518 49),(R Z6895 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3578,(R (R Z4778 u72 72) u107 107)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5098 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1401,(R Z6230 u82 82),Z1401,Z1401⟩,⟨(R u63 Z2826 63),(R (R Z7143 u74 74) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3863⟩,⟨⟨(R u15 Z621 15),(R Z5310 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R Z6563 u118 118),Z1712,Z1712⟩,⟨(R u127 Z3151 127),Z7392,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4203⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5604 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2170 106),(R (R Z6746 u74 74) u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3324,Z7795,Z3324,Z3324⟩,Z4468⟩,⟨⟨Z1075,Z6071,Z1075,Z1075⟩,⟨(R u49 Z2542 49),Z6970,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3637,(R Z4800 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4810 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6088,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u49 Z2548 49),(R Z6979 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3645⟩,⟨⟨Z249,(R Z5123 u112 112),Z249,Z249⟩,⟨Z1469,Z6256,Z1469,Z1469⟩,⟨(R u127 Z2846 127),(R Z7151 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3874⟩,⟨⟨(R u79 Z647 79),(R Z5316 u22 22),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,Z6570,Z1765,Z1765⟩,⟨(R u127 Z3163 127),(R Z7577 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4212⟩,⟨⟨(R Z888 u26 26),(R Z5649 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2204,(R Z6760 u82 82),Z2204,Z2204⟩,⟨Z3372,(R Z7815 u118 118),Z3372,Z3372⟩,(R Z4500 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4851 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1189 24),(R (R Z6123 u74 74) u92 92),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u113 Z2634 113),(R Z7032 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3699⟩,⟨⟨(R u15 Z308 15),(R Z5196 u22 22),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1516,Z6328,Z1516,Z1516⟩,⟨(R u49 Z2921 49),(R Z7217 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3984 u72 72)⟩,⟨⟨Z706,(R (R Z5367 u22 22) u107 107),Z706,Z706⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z6618,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R Z3224 u118 118),(R (R Z7650 u92 92) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R Z4269 u22 22)⟩,⟨⟨Z964,(R (R Z5748 u112 112) u124 124),Z964,Z964⟩,⟨Z2351,Z6830,Z2351,Z2351⟩,Z3465,Z4648⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4902 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1267 90),(R (R Z6164 u74 74) u118 118),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z7066 u74 74) u118 118),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3758⟩,⟨⟨(R u1 Z415 1),Z5236,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1550,(R Z6460 u92 92),Z1550,Z1550⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7251 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨(R u79 Z745 79),Z5431,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6690,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z3253 127),(R Z7684 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4312 u22 22)⟩,⟨⟨(R u24 Z983 24),(R Z5872 u124 124),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6878,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3540,(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5080 u22 22),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1355,(R Z6204 u82 82),Z1355,Z1355⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7124 u74 74),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3817⟩,⟨⟨(R u15 Z529 15),(R Z5266 u124 124),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1656 u88 88),Z6539,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7288 u82 82) u118 118),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,Z4172⟩,⟨⟨(R u15 Z767 15),Z5463,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2104 u42 42),Z6722,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3272 63),(R Z7746 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4363 u124 124)⟩,⟨⟨Z1051,Z6028,Z1051,Z1051⟩,⟨(R u113 Z2528 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3595,(R (R Z4784 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4827 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1130 24),(R Z6096 u118 118),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u113 Z2569 113),Z6989,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3656⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z5143,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1478,Z6272,Z1478,Z1478⟩,⟨(R u127 Z2852 127),(R (R Z7170 u74 74) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3881⟩,⟨⟨(R u79 Z658 79),(R (R Z5323 u22 22) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1812 u100 100) u107 107),Z6588,(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨Z3175,Z7611,Z3175,Z3175⟩,Z4241⟩,⟨⟨Z940,Z5660,Z940,Z940⟩,⟨Z2295,(R Z6767 u92 92),Z2295,Z2295⟩,Z3378,(R Z4538 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4856 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1199 24),(R Z6132 u74 74),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2647,(R (R Z7042 u74 74) u82 82),Z2647,Z2647⟩,Z3706⟩,⟨⟨(R u79 Z341 79),(R Z5205 u22 22),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1531 90),(R Z6342 u118 118),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2940 113),(R (R Z7230 u82 82) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3992 u72 72)⟩,⟨⟨(R Z719 u74 74),(R (R Z5371 u22 22) u124 124),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1892 u38 38),Z6626,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z3229 u118 118),(R Z7656 u92 92),(R Z3229 u118 118),(R Z3229 u118 118)⟩,(R Z4284 u22 22)⟩,⟨⟨Z969,(R Z5752 u124 124),Z969,Z969⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6846 u118 118),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3493,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5060,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1287,(R Z6182 u82 82),Z1287,Z1287⟩,⟨(R u49 Z2705 49),(R Z7081 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3762⟩,⟨⟨(R u65 Z449 65),Z5246,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6482 u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u90 Z3009 90),(R Z7256 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u79 Z749 79),Z5440,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,Z6699,Z1977,Z1977⟩,⟨(R u127 Z3257 127),Z7688,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4325⟩,⟨⟨(R u24 Z987 24),(R Z5963 u82 82),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2478 u40 40),(R Z6883 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3550,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5085 u22 22),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1367,(R Z6219 u82 82),Z1367,Z1367⟩,⟨Z2806,(R Z7129 u74 74),Z2806,Z2806⟩,Z3842⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5299 u107 107) u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6548,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z3094 u44 44),(R Z7333 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4188⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5503 u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u106 Z2115 106),Z6730,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3299 127),(R Z7764 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩,Z4424⟩,⟨⟨Z1058,(R Z6036 u82 82),Z1058,Z1058⟩,⟨(R u113 Z2533 113),(R Z6909 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3615,(R (R Z4791 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4836 u72 72) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1168,(R (R Z6102 u74 74) u82 82),Z1168,Z1168⟩,⟨(R u49 Z2597 49),(R Z6999 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3665⟩,⟨⟨(R u102 Z282 102),Z5147,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1495,(R Z6287 u118 118),Z1495,Z1495⟩,⟨(R u24 Z2872 24),(R Z7178 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3886⟩,⟨⟨Z671,(R Z5341 u22 22),Z671,Z671⟩,⟨(R Z1817 u107 107),(R Z6595 u118 118),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3186,(R Z7633 u92 92),Z3186,Z3186⟩,(R Z4247 u124 124)⟩,⟨⟨Z949,Z5731,Z949,Z949⟩,⟨Z2328,(R Z6819 u92 92),Z2328,Z2328⟩,Z3412,(R Z4545 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4882 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z6140 u74 74),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2665,(R (R Z7047 u74 74) u82 82),Z2665,Z2665⟩,Z3722⟩,⟨⟨(R Z349 u72 72),Z5210,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1537 90),Z6428,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2952 113),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4006 u72 72)⟩,⟨⟨(R u15 Z727 15),(R (R Z5408 u22 22) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1899 102),Z6659,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3238 63),(R Z7663 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4300 u22 22) u112 112)⟩,⟨⟨Z973,(R Z5834 u112 112),Z973,Z973⟩,⟨(R u102 Z2382 102),(R Z6854 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3500,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5068,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u92 92),(R Z6195 u82 82),(R (R u90 (R Z1337 u74 74) 90) u92 92),(R (R u90 (R Z1337 u74 74) 90) u92 92)⟩,⟨(R u113 Z2738 113),(R (R Z7110 u74 74) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3769⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z5254 u112 112),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6494,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z3019 63),(R Z7268 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4128 u22 22)⟩,⟨⟨(R u79 Z753 79),Z5451,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2001 u40 40),Z6707,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3263 127),Z7702,(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4348 u107 107)⟩,⟨⟨Z1006,Z5991,Z1006,Z1006⟩,⟨(R u49 Z2511 49),(R Z6891 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3560,(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5090,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1390 u92 92),(R (R Z6226 u82 82) u118 118),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 Z2820 63),(R Z7136 u74 74),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3858⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z5307 u112 112),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6558,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z3127 63),(R Z7342 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4193⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5507,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6738 u74 74),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3320,Z7791,Z3320,Z3320⟩,(R Z4456 u112 112)⟩,⟨⟨Z1071,Z6064,Z1071,Z1071⟩,⟨(R u113 Z2538 113),(R (R Z6915 u82 82) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3620,(R (R Z4796 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4845 u72 72) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1180 u88 88),(R Z6107 u74 74),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2623 113),Z7010,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3683⟩,⟨⟨(R u102 Z292 102),(R (R Z5188 u112 112) u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1500,Z6310,Z1500,Z1500⟩,⟨(R u104 Z2902 104),(R (R Z7186 u82 82) u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3930⟩,⟨⟨Z690,(R Z5352 u22 22),Z690,Z690⟩,⟨(R u36 Z1834 36),Z6607,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z3197,(R Z7644 u92 92),Z3197,Z3197⟩,(R Z4256 u22 22)⟩,⟨⟨Z960,(R Z5743 u112 112),Z960,Z960⟩,⟨Z2344,(R Z6826 u92 92),Z2344,Z2344⟩,Z3452,Z4552⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R Z4898 u72 72) u112 112),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R Z1260 u26 26),(R Z6159 u74 74),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2686,(R (R Z7052 u74 74) u82 82),Z2686,Z2686⟩,Z3745⟩,⟨⟨(R u24 Z367 24),Z5219,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1541,Z6448,Z1541,Z1541⟩,⟨(R u113 Z2958 113),(R Z7244 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4020 u72 72)⟩,⟨⟨(R u15 Z741 15),(R (R Z5414 u22 22) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6667 u118 118),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z3249 127),(R Z7674 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4304 u22 22)⟩,⟨⟨(R u24 Z977 24),(R Z5865 u112 112),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6861 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3524,(R (R Z4752 u22 22) u72 72)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z5072,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1341,(R Z6200 u82 82),Z1341,Z1341⟩,⟨(R u113 Z2745 113),(R (R Z7117 u74 74) u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3810⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z5260,(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨(R u24 Z1623 24),Z6534,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u63 Z3036 63),(R Z7279 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4144⟩,⟨⟨(R u15 Z760 15),(R Z5458 u107 107),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6714 u82 82),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3268 63),Z7740,(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4357⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z6018,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u49 Z2524 49),(R Z6897 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3579,(R (R Z4780 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5099,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1403,(R Z6231 u82 82),Z1403,Z1403⟩,⟨(R u127 Z2834 127),(R Z7144 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3864⟩,⟨⟨(R u15 Z622 15),Z5311,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6564 u118 118),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z3152 127),(R Z7395 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4204⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5605,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6747 u74 74),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3325,Z7804,Z3325,Z3325⟩,Z4470⟩,⟨⟨Z1110,Z6078,Z1110,Z1110⟩,⟨(R u49 Z2544 49),(R Z6972 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3639,(R Z4801 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4811 u72 72) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1127 u82 82) u118 118),Z6090,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u49 Z2549 49),(R (R Z6980 u92 92) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3647⟩,⟨⟨Z258,(R Z5125 u124 124),Z258,Z258⟩,⟨Z1470,Z6260,Z1470,Z1470⟩,⟨(R u127 Z2847 127),(R (R Z7161 u74 74) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3875⟩,⟨⟨(R u79 Z648 79),(R Z5319 u22 22),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1770 36),Z6571,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z3164 127),(R Z7595 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4224⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5655,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2210 u44 44),(R Z6761 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3373,Z7816,Z3373,Z3373⟩,Z4524⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4853 u72 72) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1190 24),(R (R Z6124 u74 74) u92 92),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u113 Z2635 113),(R Z7036 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3701⟩,⟨⟨(R u15 Z309 15),(R Z5197 u22 22),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1527 90),Z6334,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2926 49),(R Z7226 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R (R Z3986 u22 22) u72 72)⟩,⟨⟨Z711,(R Z5368 u22 22),Z711,Z711⟩,⟨Z1871,(R Z6622 u118 118),Z1871,Z1871⟩,⟨(R Z3225 u118 118),(R Z7651 u92 92),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R Z4270 u22 22)⟩,⟨⟨Z965,(R Z5749 u112 112),Z965,Z965⟩,⟨Z2352,Z6836,Z2352,Z2352⟩,Z3488,(R (R Z4680 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4903 u72 72) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1271 90),(R Z6168 u74 74),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z7067 u74 74),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3759⟩,⟨⟨(R u1 Z426 1),(R Z5243 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1553,(R Z6463 u92 92),Z1553,Z1553⟩,⟨(R u106 Z2997 106),(R Z7253 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4038 u72 72)⟩,⟨⟨(R u79 Z746 79),Z5432,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6694 u118 118),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z3254 127),(R (R Z7685 u92 92) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4320⟩,⟨⟨Z984,Z5943,Z984,Z984⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6879 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3545,(R (R Z4764 u72 72) u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z5082 u22 22) u107 107),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1363,(R Z6210 u82 82),Z1363,Z1363⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7125 u74 74),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3823⟩,⟨⟨(R u15 Z531 15),Z5267,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6540,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z3075,(R (R Z7290 u82 82) u118 118),Z3075,Z3075⟩,(R Z4176 u112 112)⟩,⟨⟨(R u15 Z768 15),(R Z5484 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2105 u42 42),Z6727,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3274 63),Z7747,(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4364 u124 124)⟩,⟨⟨Z1052,(R Z6031 u74 74),Z1052,Z1052⟩,⟨(R u113 Z2530 113),(R Z6906 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3596,(R (R Z4786 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4832 u72 72) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1133 24),Z6098,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u113 Z2570 113),Z6992,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3658⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5144 u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1482,Z6280,Z1482,Z1482⟩,⟨Z2855,(R Z7171 u74 74),Z2855,Z2855⟩,Z3882⟩,⟨⟨(R u79 Z659 79),(R Z5324 u22 22),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6590,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z3177,Z7629,Z3177,Z3177⟩,Z4243⟩,⟨⟨Z941,(R Z5661 u124 124),Z941,Z941⟩,⟨Z2300,Z6776,Z2300,Z2300⟩,Z3380,(R Z4540 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4857 u72 72) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1200 24),(R Z6135 u74 74),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u36 Z2655 36),(R (R Z7043 u74 74) u82 82),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3716⟩,⟨⟨(R u79 Z343 79),(R (R Z5206 u22 22) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1532 90),Z6348,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2943 113),(R (R Z7232 u82 82) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3998 u72 72)⟩,⟨⟨(R Z720 u74 74),(R Z5372 u22 22),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1893 u38 38),Z6627,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3232 63),(R Z7657 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4292 u22 22) u107 107)⟩,⟨⟨Z970,(R (R Z5824 u107 107) u112 112),Z970,Z970⟩,⟨(R (R Z2370 u38 38) u42 42),Z6847,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3495,(R Z4712 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5061,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1321 90),(R (R Z6186 u82 82) u92 92),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2706 49),(R (R Z7107 u74 74) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3763⟩,⟨⟨(R u65 Z450 65),Z5247,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6483 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7261 u82 82),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,(R Z4048 u72 72)⟩,⟨⟨(R u79 Z750 79),Z5442,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1989,(R Z6702 u118 118),Z1989,Z1989⟩,⟨(R u127 Z3258 127),Z7693,(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4327⟩,⟨⟨(R u24 Z988 24),Z5967,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6884 u74 74) u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3551,(R (R Z4768 u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5086 u22 22) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,(R Z6220 u82 82),Z1382,Z1382⟩,⟨(R u63 Z2811 63),(R Z7133 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3847⟩,⟨⟨(R u79 Z550 79),(R (R Z5301 u107 107) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6554,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z3096 u44 44),(R Z7335 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4189 u22 22)⟩,⟨⟨Z811,(R (R Z5504 u112 112) u124 124),Z811,Z811⟩,⟨(R u106 Z2116 106),(R (R Z6731 u74 74) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7766 u118 118),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩,Z4440⟩,⟨⟨Z1059,Z6042,Z1059,Z1059⟩,⟨(R u113 Z2534 113),(R Z6911 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3616,(R (R (R Z4793 u22 22) u72 72) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4837 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1176 u88 88),(R (R Z6103 u74 74) u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2610 49),Z7000,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3666⟩,⟨⟨(R u102 Z283 102),Z5171,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1496,Z6291,Z1496,Z1496⟩,⟨(R u24 Z2874 24),(R Z7180 u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3906⟩,⟨⟨Z677,(R Z5344 u22 22),Z677,Z677⟩,⟨(R u36 Z1821 36),Z6599,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z3189,(R Z7634 u92 92),Z3189,Z3189⟩,(R Z4248 u124 124)⟩,⟨⟨Z950,(R (R Z5739 u107 107) u112 112),Z950,Z950⟩,⟨Z2339,(R Z6820 u92 92),Z2339,Z2339⟩,Z3417,(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4891 u72 72) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z6147 u74 74),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u36 Z2666 36),(R (R Z7049 u74 74) u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3733⟩,⟨⟨(R u24 Z356 24),Z5211,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1538 90),Z6436,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2953 113),(R (R Z7237 u82 82) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4007 u72 72)⟩,⟨⟨(R u15 Z731 15),(R Z5409 u22 22),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1906 102),Z6660,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3241 63),(R Z7664 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4301 u22 22)⟩,⟨⟨Z974,(R (R Z5853 u107 107) u112 112),Z974,Z974⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6855,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3517,Z4728⟩⟩,⟨⟨⟨Z139,(R Z5069 u112 112),Z139,Z139⟩,⟨(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92),(R Z6196 u82 82),(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92),(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92)⟩,⟨(R u113 Z2739 113),(R (R Z7114 u74 74) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3771⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z5255,(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6512,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z3023 63),(R Z7269 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4130⟩,⟨⟨(R u79 Z754 79),(R Z5452 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2002 u40 40),(R Z6711 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3265 63),Z7733,(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4352⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5996,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u49 Z2513 49),(R Z6892 u74 74),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3572,(R Z4773 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5091,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1392 u92 92),(R (R Z6227 u82 82) u118 118),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 Z2823 63),(R Z7141 u74 74),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3860⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R Z5308 u112 112) u124 124),(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6559,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z3128 63),Z7358,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4195⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5508 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6739 u74 74),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3321,(R Z7792 u118 118),Z3321,Z3321⟩,Z4460⟩,⟨⟨Z1072,Z6066,Z1072,Z1072⟩,⟨(R u113 Z2540 113),(R Z6916 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3632,(R (R (R Z4797 u22 22) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4846 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1181,(R Z6108 u74 74),Z1181,Z1181⟩,⟨(R u113 Z2624 113),(R Z7014 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3684⟩,⟨⟨(R u102 Z293 102),(R Z5192 u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1503,Z6311,Z1503,Z1503⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7187 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3931⟩,⟨⟨Z694,(R Z5360 u22 22),Z694,Z694⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z6614,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨Z3198,(R Z7646 u92 92),Z3198,Z3198⟩,(R Z4264 u22 22)⟩,⟨⟨Z961,Z5744,Z961,Z961⟩,⟨Z2345,(R (R Z6827 u92 92) u118 118),Z2345,Z2345⟩,Z3458,Z4632⟩⟩,⟨⟨⟨Z88,(R (R (R Z4899 u72 72) u112 112) u124 124),Z88,Z88⟩,⟨(R u90 Z1262 90),(R (R Z6161 u74 74) u118 118),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z7056 u74 74) u92 92),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3746⟩,⟨⟨(R Z375 u40 40),(R Z5220 u124 124),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1543 90),(R Z6454 u92 92),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2965,(R Z7245 u82 82),Z2965,Z2965⟩,(R (R Z4028 u72 72) u107 107)⟩,⟨⟨(R u79 Z742 79),(R (R Z5415 u22 22) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6668 u118 118),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z3250 127),(R Z7675 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4306 u22 22) u124 124)⟩,⟨⟨Z979,(R Z5868 u124 124),Z979,Z979⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6862,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3525,(R Z4753 u72 72)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5073 u22 22),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1343,(R Z6201 u82 82),Z1343,Z1343⟩,⟨(R Z2750 u118 118),(R Z7118 u74 74),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3811⟩,⟨⟨Z512,(R Z5262 u107 107),Z512,Z512⟩,⟨Z1629,Z6535,Z1629,Z1629⟩,⟨(R u63 Z3037 63),(R (R Z7281 u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4146⟩,⟨⟨(R u15 Z761 15),(R Z5460 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),(R Z6719 u92 92),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112)⟩,⟨(R u63 Z3269 63),Z7742,(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4359⟩,⟨⟨Z1023,Z6019,Z1023,Z1023⟩,⟨(R u113 Z2525 113),(R (R Z6899 u74 74) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3589,(R Z4781 u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5100 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1412,(R Z6232 u82 82),Z1412,Z1412⟩,⟨(R u127 Z2837 127),(R Z7148 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3866⟩,⟨⟨(R u15 Z634 15),(R Z5312 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6566,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u127 Z3153 127),Z7447,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4208⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5607,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6748 u82 82),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3352,Z7812,Z3352,Z3352⟩,Z4472⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z6079,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u49 Z2545 49),(R Z6973 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3641,(R Z4802 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20594 ok20594)
