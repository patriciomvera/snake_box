import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s34952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 6979813424) (lf 57349)) (node (lf 2214830105) (lf 7084333436405832597532) (lf 2214830105) (lf 2214830105)) (node (lf 5436432453) (lf 1098983322371915796) (lf 5436432453) (lf 5436432453)) (node (lf 16175194347) (lf 7674611223571009454092) (lf 16175194347) (lf 16175194347))) (node (node (lf 11342520455) (lf 107212852920344) (lf 909824988512075826) (lf 11342520455)) (node (lf 15772115115) (lf 7822284270745919422504) (lf 15772115115) (lf 15772115115)) (node (lf 102158438002440724053245970) (lf 882810542271004722) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 747678906030800916) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520417976457) (lf 927820693310210064) (lf 114356457701436) (lf 88520417976457)) (node (lf 65424767508503) (lf 1080969471201902644) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1004423677276291154) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1958079) (lf 909808495837659156) (lf 1958079) (lf 1958079))) (node (node (lf 3825410057) (lf 837755296490422296) (lf 1098993765584830546) (lf 3825410057)) (node (lf 1564859) (lf 1004379691844468744) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 7231925392399170682888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260715) (lf 828755793683021866) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3260771) (lf 990902974870536240) (lf 1597575)) (node (lf 417827) (lf 9297978754052024352796) (lf 417827) (lf 417827)) (node (lf 7315628101) (lf 1004418176765280294) (lf 7315628101) (lf 7315628101)) (node (lf 62129454063665) (lf 7231925394598193938444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 138551552344088) (lf 891813885987225656) (lf 13624270987)) (node (lf 855780147877691534) (lf 864786790262145070) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 105015709368376) (lf 1744981) (lf 1744981)) (node (lf 8255135803) (lf 882786895388868628) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 756683905725431824) (lf 8117477227315245695044) (lf 5570453523)) (node (lf 1515577) (lf 7822257256844736544822) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 630578717843881992) (lf 121510733439131) (lf 121510733439131)) (node (lf 3187075) (lf 1098959680724369428) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 819750793317302296) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 1004418174752014344) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 828737105475076104) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 909820588183748650) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155205) (lf 3506545) (lf 134148204068912) (lf 1155205)) (node (lf 100617059360903) (lf 8043744272225569259548) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967755) (lf 909832139498405930) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 76973062193164) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973575) (lf 117660831105076) (lf 909828286778523704) (lf 1140973575)) (node (lf 11216124826914795094032) (lf 8043645202929371578414) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 7852433429) (lf 134155384815676) (lf 7852433429) (lf 7852433429)) (node (lf 68726792364093) (lf 801722104512135188) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 46731190542357) (lf 819734300642934800) (lf 107759388131396) (lf 46731190542357)) (node (lf 105565532897448) (lf 7896161328929044070458) (lf 105565532897448) (lf 105565532897448)) (node (lf 6241869853) (lf 9002677715489687502856) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 7674647266661679644710) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 963870381587218456) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106338197510) (lf 860288693293219852) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 7674755336560062316552) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 8117504234619358806058) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 7674728338052042227762) (lf 13355835527)) (node (lf 31339370061833) (lf 819747494782468136) (lf 31339370061833) (lf 31339370061833)) (node (lf 62127843434513) (lf 122609103093808) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101521842143284) (lf 909804097791148044) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1187857) (lf 963877535526600768) (lf 107759119401020) (lf 1187857)) (node (lf 31339638579221) (lf 864791188308672564) (lf 31339638579221) (lf 31339638579221)) (node (lf 990909030104334484) (lf 1004418178912763974) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007727) (lf 945837291111677972) (lf 1007727) (lf 1007727))) (node (node (lf 3691192343) (lf 8855301925681393827856) (lf 111057923014730) (lf 3691192343)) (node (lf 68723839311931) (lf 8855419045659984740416) (lf 68723839311931) (lf 68723839311931)) (node (lf 138553297944788) (lf 7674611221371986198536) (lf 138553297944788) (lf 138553297944788)) (node (lf 3440925) (lf 882796793678037030) (lf 3440925) (lf 3440925))) (node (node (lf 1319067) (lf 981901273039798296) (lf 1319067) (lf 1319067)) (node (lf 114362498449544) (lf 1004393986301149204) (lf 114362498449544) (lf 114362498449544)) (node (lf 16846250187) (lf 6789068428839538032652) (lf 16846250187) (lf 16846250187)) (node (lf 3260747) (lf 97863783039024) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 90119) (lf 3490139) (lf 936856480001851440) (lf 90119)) (node (lf 2214797329) (lf 9297942725255005323292) (lf 2214797329) (lf 2214797329)) (node (lf 6241738821) (lf 122606686961702) (lf 6241738821) (lf 6241738821)) (node (lf 16040943823) (lf 828739301008605196) (lf 16040943823) (lf 16040943823))) (node (node (lf 11342585993) (lf 13086654488) (lf 936846586007912498) (lf 11342585993)) (node (lf 1400973) (lf 7822347321140702724136) (lf 1400973) (lf 1400973)) (node (lf 118211795902611) (lf 1004423675128807474) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577650871) (lf 747678909252026388) (lf 16577650871) (lf 16577650871))) (node (node (lf 720655664502898824) (lf 1080943082922508304) (lf 115455969345596) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 981897974504865844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 696345) (lf 1099000918718709842) (lf 696345) (lf 696345)) (node (lf 1056893) (lf 936830093333495828) (lf 1056893) (lf 1056893))) (node (node (lf 6107144219) (lf 1080949679992307736) (lf 134148204101736) (lf 6107144219)) (node (lf 35738222010417) (lf 1004396184519131144) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876163) (lf 7748434226463977652232) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 936842186350526506) (lf 3506479) (lf 3506479)))) (node (node (node (lf 873778601320824964) (lf 3211625) (lf 945870276460675120) (lf 873778601320824964)) (node (lf 1368103) (lf 8855274910680699322396) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802479684) (lf 122606687420454) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 17181843694) (lf 7231952416195958210572) (lf 17181843694) (lf 17181843694))) (node (node (lf 1155085) (lf 963877533110681628) (lf 990893079265771576) (lf 1155085)) (node (lf 8781505959233624260750) (lf 7084369475098456277038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933397) (lf 107764957872188) (lf 5704933397) (lf 5704933397)) (node (lf 16980598971) (lf 945837291111579668) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161191059) (lf 7822176171160722800656) (lf 7748569367438147846212) (lf 14161191059)) (node (lf 35737953558569) (lf 8043645207327418089526) (lf 35737953558569) (lf 35737953558569)) (node (lf 120410684874907) (lf 7453115184498247565320) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 801731996492890150) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 963865983540641816) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 122604674187272) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 909801896486076424) (lf 2007269) (lf 2007269)) (node (lf 3178809) (lf 7453367404769078444074) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1613957) (lf 3277173) (lf 7305739413381651562546) (lf 1613957)) (node (lf 819750800968704134) (lf 9298140883638609985564) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131405666967695) (lf 105014769844266) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 7748515293456293724172) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 927848737836482614) (lf 936849884811231288) (lf 5301723143)) (node (lf 63225878470707) (lf 8855364992568851546158) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 1004413780731969604) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672121417788) (lf 7305739396888977145876) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 83418980840616371656237074) (lf 1080943082922737680) (lf 909835983628353606) (lf 83418980840616371656237074)) (node (lf 33539064422427) (lf 9298140900131284402234) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820701) (lf 7231871349203642138632) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 7674674288259443916838) (lf 3375377) (lf 3375377))) (node (node (lf 720662262378037388) (lf 1080966172666970136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13893165191) (lf 1004410478438940684) (lf 13893165191) (lf 13893165191)) (node (lf 1621357445551800420) (lf 8117504215927661133832) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178821) (lf 945849387216158762) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 878287698908119056) (lf 882803390747803698) (lf 7305658333200028598407)) (node (lf 12416524455) (lf 954855485616848936) (lf 12416524455) (lf 12416524455)) (node (lf 7583965201) (lf 12818645040) (lf 7583965201) (lf 7583965201)) (node (lf 16980549861) (lf 936825695286984716) (lf 16980549861) (lf 16980549861))) (node (node (lf 44531361882121) (lf 963883583041880142) (lf 936857579513495612) (lf 44531361882121)) (node (lf 64324987412501) (lf 981884780365135924) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653250196) (lf 1099000917913403462) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105591) (lf 1098959680723976212) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 9298086833846011674640) (lf 945870278205522000) (lf 12282159251)) (node (lf 35738221977629) (lf 8855401038958056620110) (lf 35738221977629) (lf 35738221977629)) (node (lf 138553297895580) (lf 828737101985349640) (lf 138553297895580) (lf 138553297895580)) (node (lf 3440927) (lf 909818391442309158) (lf 3440927) (lf 3440927))) (node (node (lf 1826977) (lf 1080981565829988376) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 1004400583371014164) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 8117234002149041668108) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408207) (lf 909828284765110320) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 107759387836464) (lf 286739)) (node (lf 270353) (lf 927827290380206108) (lf 270353) (lf 270353)) (node (lf 6241738765) (lf 1004403883113906214) (lf 6241738765) (lf 6241738765)) (node (lf 16040714415) (lf 909804095509233676) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885787659) (lf 105557613084696) (lf 945853785262669874) (lf 2885787659)) (node (lf 25841409253391) (lf 8855392010868080934952) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953375891) (lf 122607492759602) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753999134904) (lf 7453250299084138692628) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 936836693155233928) (lf 702640710196887568) (lf 7248609340) (lf 936836693155233928)) (node (lf 101717107859607) (lf 1080980466318344244) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694859) (lf 1099000919389798492) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056833) (lf 945837292588253204) (lf 1056833) (lf 1056833))) (node (node (lf 12550643867) (lf 819747494782369816) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 1004400582565707784) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 828737102253850632) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 1098971775351783466) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1098992666072973360) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 8855301932278463594524) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1695823) (lf 1099000915765919782) (lf 1695823) (lf 1695823)) (node (lf 17181843664) (lf 8117396131735627300876) (lf 17181843664) (lf 17181843664))) (node (node (lf 9887580933094851559428) (lf 92363473453096) (lf 7453367412465659838520) (lf 9887580933094851559428)) (node (lf 35737416622097) (lf 7822257252446690033710) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135158341) (lf 115461539381308) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250171) (lf 1098959680723877908) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161240211) (lf 783705503489703952) (lf 9002947964452679057476) (lf 14161240211)) (node (lf 35737953542169) (lf 8855392018564662329398) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029609626) (lf 6124985639985762959368) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 891803990382477350) (lf 3383707) (lf 3383707))) (node (node (lf 85837127537679366701088780) (lf 102258474123288) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 860278797688422412) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 74773770502152) (lf 7986815079) (lf 7986815079)) (node (lf 3506491) (lf 882798992701292586) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 891810587452342322) (lf 2617319431)) (node (lf 1035927981531652230) (lf 6862972514117985091624) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8781650092566125297806) (lf 105015306240048) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224480056519836713138) (lf 9002893890470824935436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 963877535123947578) (lf 9003002001051137835064) (lf 11745239183)) (node (lf 133602945163411) (lf 8855392014166615818286) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319301) (lf 107759119401023) (lf 134704470319301) (lf 134704470319301)) (node (lf 141304224719069) (lf 8117396136133673811988) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 117108525670547) (lf 8855256889685120040976) (lf 1098987168515031110) (lf 117108525670547)) (node (lf 102816351084699) (lf 8855365002464456196160) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369941) (lf 747672311913824264) (lf 8389369941) (lf 8389369941)) (node (lf 3178773) (lf 936839987327369254) (lf 3178773) (lf 3178773))) (node (node (lf 990878240020267148) (lf 963875879145439256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044231) (lf 1004418175020449804) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621357445551800360) (lf 945830695518486536) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3293509) (lf 828760191729549360) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79790579942186610048679940) (lf 878307490117713936) (lf 7748524321546269409330) (lf 79790579942186610048679940)) (node (lf 101166412513416) (lf 1134999473396023336) (lf 101166412513416) (lf 101166412513416)) (node (lf 16174948497) (lf 14966161456) (lf 16174948497) (lf 16174948497)) (node (lf 1135041812513980628) (lf 945832894810177548) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 82209907356971112272592904) (lf 1135024766928781398) (lf 936859778536783932) (lf 82209907356971112272592904)) (node (lf 64325524299797) (lf 954865381221548084) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426781003847) (lf 122609103339594) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056439) (lf 8117450179329202356244) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 9298122862643030704144) (lf 9003002014245277368400) (lf 14429905047)) (node (lf 11658900736126696767540) (lf 9298140914424935563348) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 761937) (lf 909801896485978120) (lf 761937) (lf 761937)) (node (lf 3162407) (lf 9002947947960004640806) (lf 3162407) (lf 3162407))) (node (node (lf 1826971) (lf 6420223628153316507676) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 1004410478975811604) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389533805) (lf 747674507178983436) (lf 8389533805) (lf 8389533805)) (node (lf 3539279) (lf 101162317971504) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 990900775847247920) (lf 1204357)) (node (lf 12953329809) (lf 1080949679992504348) (lf 12953329809) (lf 12953329809)) (node (lf 5436383245) (lf 1004410480183771174) (lf 5436383245) (lf 5436383245)) (node (lf 70926084186217) (lf 76972793659404) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403029131) (lf 116561319460888) (lf 97863783481394) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 9298140890235679752232) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8043744303020015894674) (lf 122607895019576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17181868216) (lf 9002776801278559600660) (lf 17181868216) (lf 17181868216))) (node (node (lf 1812111379) (lf 8043483056850111528976) (lf 891820485338775620) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1080983764853276724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696388745191374874) (lf 134153237332076) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105585) (lf 990873289130475540) (lf 2105585) (lf 2105585))) (node (node (lf 12550627467) (lf 963862685005709336) (lf 12550627467) (lf 12550627467)) (node (lf 140750441922744) (lf 882810539452432392) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876069) (lf 7674674271766769500168) (lf 1876069) (lf 1876069)) (node (lf 3309875) (lf 7674647268860702900266) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 120953259130928) (lf 10000343173)) (node (lf 96218610196615) (lf 7896161312436369653788) (lf 96218610196615) (lf 96218610196615)) (node (lf 12322785372643846045710) (lf 105014769451050) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7986896947) (lf 909804095509331980) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537279629) (lf 107215269134388) (lf 882806689014251576) (lf 10537279629)) (node (lf 62126769446953) (lf 9297996778346138517550) (lf 62126769446953) (lf 62126769446953)) (node (lf 7852499029) (lf 14966128700) (lf 7852499029) (lf 7852499029)) (node (lf 68727732084845) (lf 7305712375291212873748) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944596496403) (lf 7822203192758487072784) (lf 9002956971651933814852) (lf 15944596496403)) (node (lf 106115288719529) (lf 7896071256936496496698) (lf 106115288719529) (lf 106115288719529)) (node (lf 761947) (lf 7674512142180183867400) (lf 761947) (lf 761947)) (node (lf 3260681) (lf 91266713255974) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736230924) (lf 131948911951896) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026937276495052932) (lf 76970042195980) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 7674728314962298044424) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 8117477213021594533930) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 97863783120946) (lf 10134560903)) (node (lf 57727649128487) (lf 7895990182247599030312) (lf 57727649128487) (lf 57727649128487)) (node (lf 663631) (lf 14965768240) (lf 663631) (lf 663631)) (node (lf 13724936101522781798452) (lf 7674755338759085572108) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745222791) (lf 954868679756480547) (lf 909834881834975292) (lf 11745222791)) (node (lf 133053122240658) (lf 8855419035764380090414) (lf 133053122240658) (lf 133053122240658)) (node (lf 121510330671253) (lf 122608700719172) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754468946140) (lf 882786895388966932) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 116558232961156) (lf 9297996761853464100880) (lf 945866979402203210) (lf 116558232961156)) (node (lf 1126004372998013082) (lf 9298113881832055013440) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103053766869) (lf 6567806576947399835656) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326229) (lf 7453367402570055188518) (lf 3326229) (lf 3326229))) (node (node (lf 221199) (lf 954876376337989656) (lf 221199) (lf 221199)) (node (lf 14027382921) (lf 105012756578316) (lf 14027382921) (lf 14027382921)) (node (lf 7315742763) (lf 74774039298056) (lf 7315742763) (lf 7315742763)) (node (lf 3260743) (lf 936846584397054000) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740061028098951421958) (lf 1080971122617221136) (lf 7674755359649806499890) (lf 9740061028098951421958)) (node (lf 12550791339) (lf 7084387486198430908456) (lf 12550791339) (lf 12550791339)) (node (lf 63227757764691) (lf 1004403883919212594) (lf 63227757764691) (lf 63227757764691)) (node (lf 2023667) (lf 1098955282677825548) (lf 2023667) (lf 2023667))) (node (node (lf 82209907429036952849055752) (lf 79168327057424) (lf 111057922768956) (lf 82209907429036952849055752)) (node (lf 31339772796967) (lf 927847081589604404) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 1004423677142073424) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023663) (lf 891794097059708948) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 756690501989793816) (lf 990907373722501202) (lf 31337759285257)) (node (lf 516155) (lf 122604942254092) (lf 516155) (lf 516155)) (node (lf 942181) (lf 74773770403848) (lf 942181) (lf 942181)) (node (lf 3326247) (lf 990883184735125542) (lf 3326247) (lf 3326247))) (node (node (lf 1564815) (lf 8043537106642709839900) (lf 1564815) (lf 1564815)) (node (lf 981897982089117834) (lf 105013293416468) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 7674593209172499939340) (lf 7584211023) (lf 7584211023)) (node (lf 3293523) (lf 111055640952880) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 7248248880) (lf 90117)) (node (lf 2214830097) (lf 7822203199355556839452) (lf 2214830097) (lf 2214830097)) (node (lf 6241787979) (lf 1099000914557960212) (lf 6241787979) (lf 6241787979)) (node (lf 16175194343) (lf 765688909446594572) (lf 16175194343) (lf 16175194343))) (node (node (lf 92918464454789) (lf 107214061027352) (lf 9002920932959310135346) (lf 92918464454789)) (node (lf 15771984011) (lf 7896071247040891846696) (lf 15771984011) (lf 15771984011)) (node (lf 102158438020455122562727954) (lf 1004410480989077554) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 7231871355800711905300) (lf 16577880247) (lf 16577880247))) (node (node (lf 114908697043081) (lf 954842291477086224) (lf 1098992666072973372) (lf 114908697043081)) (node (lf 65424633258023) (lf 1135012667535654964) (lf 65424633258023) (lf 65424633258023)) (node (lf 712789) (lf 122609640210514) (lf 712789) (lf 712789)) (node (lf 9445859000902036996286) (lf 9002920916466635718676) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84626873552489231146975240) (lf 864776894657298456) (lf 120953527664732) (lf 84626873552489231146975240)) (node (lf 1564855) (lf 1004384089891045384) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 7305712368694143107080) (lf 1892581) (lf 1892581)) (node (lf 3309867) (lf 93462515286058) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3309923) (lf 111057654333488) (lf 1204363)) (node (lf 1384581) (lf 7084387479601361141788) (lf 1384581) (lf 1384581)) (node (lf 6241689613) (lf 990896932522786854) (lf 6241689613) (lf 6241689613)) (node (lf 111225898279995991998988336) (lf 801717706465624076) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13624369291) (lf 107212853116956) (lf 909828284765143096) (lf 13624369291)) (node (lf 1071961176664260774) (lf 954858784151732270) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820755) (lf 122607895412792) (lf 6241820755) (lf 6241820755)) (node (lf 16980599027) (lf 891794094777827348) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659219) (lf 6715371526736136437776) (lf 909834883848290372) (lf 10134659219)) (node (lf 35737953558581) (lf 7600923349557583544374) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139083) (lf 6789032397843495747592) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195139) (lf 765703199339659302) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025429) (lf 837765192095219736) (lf 33537051025429) (lf 33537051025429)) (node (lf 581699) (lf 1004423672310235144) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 9002839845076273135624) (lf 7315693637) (lf 7315693637)) (node (lf 3408183) (lf 990885382684377130) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 134148204101680) (lf 13221601413)) (node (lf 127005875364007) (lf 8855401011470265925660) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300559) (lf 945860936517435434) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 7305793435686459179020) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 138546787147828) (lf 909828287046959160) (lf 3154255887)) (node (lf 11216124835161333628944) (lf 8855301942174068244526) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 64327672045637) (lf 891820491177246788) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852675792889672658419804) (lf 9002812830075578630164) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 46732801155093) (lf 837748699420852240) (lf 1098986069003403332) (lf 46732801155093)) (node (lf 1531963) (lf 9298113878533520130106) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 6272640657369000624136) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260685) (lf 801732000116785190) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682645) (lf 1080963973643681816) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504384708614) (lf 1004403881369075724) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 909801898499457032) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 936842187961401386) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 3506559) (lf 7748515314347014651954) (lf 11208417415)) (node (lf 57728186064937) (lf 837761893560385576) (lf 57728186064937) (lf 57728186064937)) (node (lf 925777) (lf 115461539381296) (lf 925777) (lf 925777)) (node (lf 16980549875) (lf 9002920912068589207564) (lf 16980549875) (lf 16980549875))) (node (node (lf 26939175854093) (lf 981891934036115520) (lf 107759387836476) (lf 26939175854093)) (node (lf 64325255864371) (lf 927841584031383604) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364884) (lf 1004423676470984774) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974959) (lf 990873288056471572) (lf 974959) (lf 974959))) (node (node (lf 5838675991) (lf 9298023783451228373008) (lf 1098989367538286666) (lf 5838675991)) (node (lf 33539064504349) (lf 9298140903429819285568) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510666338460) (lf 765686710423339016) (lf 121510666338460) (lf 121510666338460)) (node (lf 3490077) (lf 9002893904764476096550) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 1080980466318344216) (lf 1319063) (lf 1319063)) (node (lf 13289160840) (lf 860280997248581652) (lf 13289160840) (lf 13289160840)) (node (lf 16846250155) (lf 666609714691473420) (lf 16846250155) (lf 16846250155)) (node (lf 3391821) (lf 1098976173398310960) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 945863679390810160) (lf 155655)) (node (lf 4362346521) (lf 819740897712701468) (lf 4362346521) (lf 4362346521)) (node (lf 7315480645) (lf 860285396503117862) (lf 7315480645) (lf 7315480645)) (node (lf 16040943791) (lf 76969840869388) (lf 16040943791) (lf 16040943791))) (node (node (lf 756683911430455428) (lf 107214597963800) (lf 936846586276347954) (lf 756683911430455428)) (node (lf 1392780) (lf 8855364989270316662824) (lf 1392780) (lf 1392780)) (node (lf 133605361361107) (lf 105015306682418) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896633) (lf 9002758786880050085908) (lf 16577896633) (lf 16577896633))) (node (node (lf 7674566190327676371080) (lf 1134986279256260624) (lf 120953259130940) (lf 7674566190327676371080)) (node (lf 101717107957927) (lf 1080977167783411764) (lf 101717107957927) (lf 101717107957927)) (node (lf 189121772027928) (lf 122610311299164) (lf 189121772027928) (lf 189121772027928)) (node (lf 8658067521) (lf 936830093601931284) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 1134992876326060056) (lf 6107389979) (lf 6107389979)) (node (lf 35738221944865) (lf 105012487651336) (lf 35738221944865) (lf 35738221944865)) (node (lf 1925351) (lf 8117369107938839773192) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 990885382684278826) (lf 3522863) (lf 3522863)))) (node (node (node (lf 872488965) (lf 3228009) (lf 990906273405468720) (lf 872488965)) (node (lf 30239724216359) (lf 9297996768450533867548) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249052440094292082700) (lf 105014501408806) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16175186128) (lf 7305739392490930634764) (lf 16175186128) (lf 16175186128))) (node (node (lf 15944059559947) (lf 1080971123422527516) (lf 101162049568824) (lf 15944059559947)) (node (lf 35737416622121) (lf 8855256906177794457646) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995625029) (lf 122608700391484) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 990873288056373268) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013723795) (lf 7895963147455695224848) (lf 8117504248913009967172) (lf 12013723795)) (node (lf 35737953558553) (lf 8855301946572114755638) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675210) (lf 8117197971152999383048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 828753594659766310) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569877) (lf 1080959575597105176) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 1098983321566609416) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 936823494652952584) (lf 1876165) (lf 1876165)) (node (lf 3277113) (lf 7674728333653995716650) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1105927) (lf 3309941) (lf 7674674294856513683506) (lf 1105927)) (node (lf 1035927981531660455) (lf 9298239962830412316700) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131405532717255) (lf 122606955888682) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 8117450174931155845132) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 963877534855512118) (lf 9002956965054864048184) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 9298086850338686091310) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330785989) (lf 936856487451033668) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852565098911132447113276) (lf 7453313349478921994260) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 83418980840614172431630340) (lf 1134986279256490000) (lf 936857581124190278) (lf 83418980840614172431630340)) (node (lf 67624059232299) (lf 9298239979323086733370) (lf 67624059232299) (lf 67624059232299)) (node (lf 1024093) (lf 7453232278088559411208) (lf 1024093) (lf 1024093)) (node (lf 3457297) (lf 828753598149492774) (lf 3457297) (lf 3457297))) (node (node (lf 8117288054694580748428) (lf 1135009369000722456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503909063) (lf 1004411577950584844) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960349040680) (lf 936823496263729160) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195205) (lf 945849387484594218) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 107212047810576) (lf 9002893911361545863218) (lf 1122313)) (node (lf 11342766217) (lf 963862685005807656) (lf 11342766217) (lf 11342766217)) (node (lf 16174948559) (lf 14966128688) (lf 16174948559) (lf 16174948559)) (node (lf 16980549845) (lf 936825695555420172) (lf 16980549845) (lf 16980549845))) (node (node (lf 44533509398541) (lf 1135020368882270286) (lf 990900775847247932) (lf 44533509398541)) (node (lf 33538930286613) (lf 1080963973643681844) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 1004417079669555274) (lf 1761367) (lf 1761367)) (node (lf 2105583) (lf 7453367392674450538516) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 8855391997673941401616) (lf 9002956978249003581520) (lf 14429642899)) (node (lf 68723839311925) (lf 9298239990318203011150) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 74770817613832) (lf 1827035) (lf 1827035)) (node (lf 3473695) (lf 8117504232420335550502) (lf 3473695) (lf 3473695))) (node (node (lf 1269911) (lf 1135024762163740696) (lf 1269911) (lf 1269911)) (node (lf 6107553867) (lf 860288693830090772) (lf 6107553867) (lf 6107553867)) (node (lf 7584194667) (lf 666609717644263436) (lf 7584194667) (lf 7584194667)) (node (lf 3440975) (lf 936849882931986480) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 1098986069003108400) (lf 77978150488493595035746308)) (node (lf 532513) (lf 954848888547082268) (lf 532513) (lf 532513)) (node (lf 7315480589) (lf 105014501015590) (lf 7315480589) (lf 7315480589)) (node (lf 8855513644349823500462) (lf 936825693676109836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033271307) (lf 107215269134360) (lf 9002956961756329164850) (lf 5033271307)) (node (lf 61026049810471) (lf 9298113868637915480104) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092909203) (lf 1098983324385181746) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753999134904) (lf 7674611227969055965204) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 936836693155217544) (lf 6862891436130552741904) (lf 134148204068924) (lf 936836693155217544)) (node (lf 135802102669479) (lf 1135023662652096564) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033349713947) (lf 12818677864) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105597) (lf 945837292856688660) (lf 2105597) (lf 2105597))) (node (node (lf 14698127515) (lf 837761893560287256) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288176160) (lf 1004403881100640264) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925315) (lf 7231952413996934955016) (lf 1925315) (lf 1925315)) (node (lf 3326257) (lf 7231925411090868355114) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 990907372917112880) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 9298023790048298139676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028197556295) (lf 105014769352746) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 828739304229896204) (lf 1990771) (lf 1990771))) (node (node (lf 9731940491) (lf 107214061076526) (lf 7674728341350577111096) (lf 9731940491)) (node (lf 62126769446959) (lf 7896044228741662457902) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734814781461) (lf 122609640030268) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 6789203541226405904404) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 6715398548333900709904) (lf 8117513256112264724548) (lf 14161436819)) (node (lf 31339638497305) (lf 8855401025763917086774) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956382669815962) (lf 666607514862911496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 936839987327270950) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 105557411659800) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940565910645915652) (lf 1004393985764278284) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 74774038937608) (lf 7047274567) (lf 7047274567)) (node (lf 3522875) (lf 7453376411968333201450) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 945853783786094642) (lf 4764803079)) (node (lf 1384489) (lf 7084333443002902364200) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 122607492284464) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 7453376395475658784780) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 1135014320964337722) (lf 101162318364728) (lf 13892722831)) (node (lf 133603213598867) (lf 9298113871936450363438) (lf 133603213598867) (lf 133603213598867)) (node (lf 117112149942421) (lf 107764958167108) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153060609606975708) (lf 828743702276407316) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 117108525670533) (lf 7084387473004291375120) (lf 8117504252211544850506) (lf 117108525670533)) (node (lf 855786745484361882) (lf 9298086860234290741312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820701) (lf 747672312182259720) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 990883183661121574) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489035404) (lf 981890277923356696) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486466157489704943750) (lf 1004423672578670604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621357445551783976) (lf 945830695786921992) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3342661) (lf 97860561813552) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9739988966106397196292) (lf 927848735286345744) (lf 8117459203021131530290) (lf 9739988966106397196292)) (node (lf 1400875) (lf 7084369471799921393704) (lf 1400875) (lf 1400875)) (node (lf 131955422773392) (lf 134153237332016) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023543) (lf 990868890815528972) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429028706310520840) (lf 702640708586242064) (lf 945866977925742652) (lf 82209907429028706310520840)) (node (lf 11363716799950966136882) (lf 963872580610506804) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 47834326425623) (lf 111063493083210) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056431) (lf 882786897804951572) (lf 2056431) (lf 2056431))) (node (node (lf 963870385950048390) (lf 8855419019271705673744) (lf 114356457898064) (lf 963870385950048390)) (node (lf 11658900734477227950108) (lf 9298239993616737894484) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 761889) (lf 936823494652854280) (lf 761889) (lf 761889)) (node (lf 3211559) (lf 945847188461338662) (lf 3211559) (lf 3211559))) (node (node (lf 1237135) (lf 756690502795198492) (lf 1237135) (lf 1237135)) (node (lf 129206509461643) (lf 1004411578487455764) (lf 129206509461643) (lf 129206509461643)) (node (lf 8389501029) (lf 6789149493632830849036) (lf 8389501029) (lf 8389501029)) (node (lf 3162451) (lf 1098979471933243440) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 108858899480624) (lf 1597573)) (node (lf 105563922071696) (lf 1134992876326256668) (lf 105563922071696) (lf 105563922071696)) (node (lf 7315628113) (lf 1004411579695415334) (lf 7315628113) (lf 7315628113)) (node (lf 62129722695761) (lf 76973062094860) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476770955) (lf 117660831105048) (lf 1098976173398753330) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 9298239969427482083368) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929188018558074372242) (lf 1004410481391730744) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 801722100888240148) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 8855139796094808195088) (lf 891820485607211076) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 1135026961187029044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388745191309338) (lf 134155384815724) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105537) (lf 9003001981259928535060) (lf 2105537) (lf 2105537))) (node (node (lf 14698111115) (lf 1080956277062172696) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 1004410478170505224) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315726437) (lf 7748461248061741924360) (lf 7315726437) (lf 7315726437)) (node (lf 3326259) (lf 9002812842170206535722) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1122437) (lf 3375473) (lf 120953527566384) (lf 1122437)) (node (lf 127005338443943) (lf 8043735265026314502172) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920481182758551566) (lf 122606955495466) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8255332403) (lf 936825693676208140) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246853) (lf 113262784528436) (lf 882806689282687032) (lf 10537246853)) (node (lf 62125695639569) (lf 7600923345159537033262) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241820693) (lf 12818677820) (lf 6241820693) (lf 6241820693)) (node (lf 68727329366109) (lf 7674647256766074994708) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29138736029715) (lf 7895990169053459496976) (lf 990899677141106756) (lf 29138736029715)) (node (lf 12953526455) (lf 8043645209526441345082) (lf 12953526455) (lf 12953526455)) (node (lf 8389369947) (lf 8117233999950018412552) (lf 8389369947) (lf 8389369947)) (node (lf 3293449) (lf 1098969576328527910) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 138546787024920) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 105012756086796) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 882780300735184904) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 909820590197129258) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 1098976173398392882) (lf 11208302727)) (node (lf 31338833174537) (lf 8043564134837543878696) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965263) (lf 107764957872176) (lf 7583965263) (lf 7583965263)) (node (lf 13724936101522781667380) (lf 7748542315054057996300) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 13892706439) (lf 954868679756505152) (lf 936856480001851452) (lf 13892706439)) (node (lf 133053390676114) (lf 9298140893534214635566) (lf 133053390676114) (lf 133053390676114)) (node (lf 134705007206549) (lf 1098986074036666436) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105000128732) (lf 891794094777925652) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 954848892909928580) (lf 7600923328666862616592) (lf 945866979670638666) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 8043744292016778559552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733455517) (lf 6789167505832317108232) (lf 121510733455517) (lf 121510733455517)) (node (lf 3424537) (lf 7674728331454972461094) (lf 3424537) (lf 3424537))) (node (node (lf 516123) (lf 963883575726948376) (lf 516123) (lf 516123)) (node (lf 14027366537) (lf 122604942622732) (lf 14027366537) (lf 14027366537)) (node (lf 7181262891) (lf 1098953083654569992) (lf 7181262891) (lf 7181262891)) (node (lf 3293511) (lf 945853783786012720) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740061028098951421956) (lf 1135014318145765392) (lf 7748542335944778924082) (lf 9740061028098951421956)) (node (lf 11745452171) (lf 7822257249148155150376) (lf 11745452171) (lf 11745452171)) (node (lf 63228026216531) (lf 105015306321970) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023655) (lf 1098955282677858316) (lf 2023655) (lf 2023655))) (node (node (lf 79724190736521) (lf 819734300642705424) (lf 945870276460675132) (lf 79724190736521)) (node (lf 65424767508531) (lf 954868679756480564) (lf 65424767508531) (lf 65424767508531)) (node (lf 999917328870719638) (lf 114362027933776) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023647) (lf 9002902902068126203924) (lf 2023647) (lf 2023647))) (node (node (lf 1677893641) (lf 783712100156669976) (lf 9003002015344788996178) (lf 1677893641)) (node (lf 516151) (lf 122606687084582) (lf 516151) (lf 516151)) (node (lf 876647) (lf 74774038839304) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 91266713714726) (lf 3162411) (lf 3162411))) (node (node (lf 1826959) (lf 8855193845887406506012) (lf 1826959) (lf 1826959)) (node (lf 1053955576127045770) (lf 122605479460884) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 747674510937079820) (lf 7584210991) (lf 7584210991)) (node (lf 3342675) (lf 114354578489392) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 134148203708464) (lf 155653)) (node (lf 4362346525) (lf 8043564128240474112028) (lf 4362346525) (lf 4362346525)) (node (lf 7315529803) (lf 1004396186532397094) (lf 7315529803) (lf 7315529803)) (node (lf 16175194319) (lf 765688909715030028) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731907717) (lf 3489947672) (lf 7748569357542543196210) (lf 9731907717)) (node (lf 102816082649227) (lf 8855301938875533361192) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953392339) (lf 1004411580500721714) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781975) (lf 7674593213570546450452) (lf 16577781975) (lf 16577781975))) (node (node (lf 114909770817677) (lf 963849490866044944) (lf 990907372917112892) (lf 114909770817677)) (node (lf 93694038668630720082395158) (lf 954876376337989684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167513) (lf 122609640243282) (lf 5839167513) (lf 5839167513)) (node (lf 2105473) (lf 7748569341049868779540) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 954848888546885656) (lf 1098999263142936668) (lf 1269787)) (node (lf 1564847) (lf 860278797419986952) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 7453286321284087955464) (lf 1925349) (lf 1925349)) (node (lf 3326251) (lf 882798990016774186) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3342691) (lf 111057922768944) (lf 1597579)) (node (lf 1876137) (lf 7822257242551085383708) (lf 1876137) (lf 1876137)) (node (lf 7315431437) (lf 1004423674323501094) (lf 7315431437) (lf 7315431437)) (node (lf 111225898279995991730552880) (lf 801717706734059532) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13624500363) (lf 878301993364799516) (lf 936849882932019256) (lf 13624500363)) (node (lf 1071961176664260750) (lf 1080959575597154350) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933445) (lf 1098983324787834936) (lf 5704933445) (lf 5704933445)) (node (lf 16980599019) (lf 909808493555744788) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094675) (lf 6862945479326081286160) (lf 909834884116725828) (lf 10403094675)) (node (lf 31339772813353) (lf 7822284278442500816950) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733373595) (lf 630578718649188360) (lf 121510733373595) (lf 121510733373595)) (node (lf 3219847) (lf 7453250308979743342630) (lf 3219847) (lf 3219847))) (node (node (lf 51129237069845) (lf 864786790262095896) (lf 51129237069845) (lf 51129237069845)) (node (lf 614467) (lf 122604674154504) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 882780298319200264) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 93465468174378) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1220741) (lf 3178869) (lf 828760191998033970) (lf 1220741)) (node (lf 127005338427527) (lf 9298122869240100470812) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405666967751) (lf 1004423674591936554) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662515) (lf 7453367388276404027404) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 138551552344116) (lf 8117504242315940200504) (lf 5301739535)) (node (lf 1466419) (lf 9298023799943902789678) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 1004411581708681284) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672658419772) (lf 828743699323617300) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 46732801187861) (lf 864770297587728400) (lf 1098986069003436100) (lf 46732801187861)) (node (lf 33539064487979) (lf 8855401027962940342330) (lf 33539064487979) (lf 33539064487979)) (node (lf 761941) (lf 747672308155727880) (lf 761941) (lf 761941)) (node (lf 3293453) (lf 9002812839971183280166) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682637) (lf 864793387331960856) (lf 121506840682637) (lf 121506840682637)) (node (lf 14430101703) (lf 122604942229516) (lf 14430101703) (lf 14430101703)) (node (lf 1108016365720617126) (lf 909801898767892488) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522881) (lf 936842188229836842) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 3539327) (lf 8117450195821876772914) (lf 13355901063)) (node (lf 57727649128457) (lf 864783491727261736) (lf 57727649128457) (lf 57727649128457)) (node (lf 663569) (lf 122609640030256) (lf 663569) (lf 663569)) (node (lf 16443662549) (lf 7748569336651822268428) (lf 16443662549) (lf 16443662549))) (node (node (lf 26939175854089) (lf 1080971125838446656) (lf 1098986069003108412) (lf 26939175854089)) (node (lf 33538661834773) (lf 954863182198259764) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098995421161226388) (lf 122608834904134) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093889000144529899582) (lf 81370840268820) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 3691175955) (lf 7822347307946563190800) (lf 1098989367538319434) (lf 3691175955)) (node (lf 68723570860085) (lf 9298239982621621616704) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135028616763703452) (lf 765686710691774472) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3522845) (lf 7674755353052736733222) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 1135023662652096536) (lf 1319055) (lf 1319055)) (node (lf 13960265864) (lf 105013292957716) (lf 13960265864) (lf 13960265864)) (node (lf 15772246187) (lf 7231790286609372577804) (lf 15772246187) (lf 15772246187)) (node (lf 3457357) (lf 101159096746032) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286727) (lf 3375457) (lf 990899676335603760) (lf 286727)) (node (lf 270361) (lf 837755296490618908) (lf 270361) (lf 270361)) (node (lf 5033730061) (lf 1004400584578973734) (lf 5033730061) (lf 5033730061)) (node (lf 16040911055) (lf 882782497342357516) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 107214866432024) (lf 9002947954557074407474) (lf 1138699)) (node (lf 1433647) (lf 7896161319033439420456) (lf 1433647) (lf 1433647)) (node (lf 120410819158163) (lf 122607492726834) (lf 120410819158163) (lf 120410819158163)) (node (lf 17248985273) (lf 6789167512429386874900) (lf 17248985273) (lf 17248985273))) (node (node (lf 936828446616682632) (lf 6198808649475800924176) (lf 120953527566396) (lf 936828446616682632)) (node (lf 101717107957911) (lf 963886874261880884) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 120953527566399) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 9002947938064399990804) (lf 1056881) (lf 1056881))) (node (node (lf 10537361555) (lf 783718697226534936) (lf 10537361555) (lf 10537361555)) (node (lf 70922862567473) (lf 122604673695752) (lf 70922862567473) (lf 70922862567473)) (node (lf 1990887) (lf 801715507442368520) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 93465468076074) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3260777) (lf 114356189265968) (lf 1409359877)) (node (lf 56628540203047) (lf 7822284264148849655836) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124504285802479628) (lf 122606687453222) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 140753663541456) (lf 7453313345080875483148) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1140957189) (lf 1135014318951071772) (lf 101162318004280) (lf 1140957189)) (node (lf 26941189333009) (lf 9297978763947629002798) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327672045651) (lf 122608834625596) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315707) (lf 81370840170516) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161207443) (lf 8855193839290336739344) (lf 936856481612562500) (lf 14161207443)) (node (lf 31339772715033) (lf 9298023804341949300790) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191345281055680184474) (lf 630578721601978376) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3350935) (lf 91263492030502) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569869) (lf 1135002771930857496) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 1099000913752653832) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 945830694041911304) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 8117450191423830261802) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 9002839868166017318962) (lf 1006706695)) (node (lf 1035923583082487942) (lf 783718697629237288) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092566125297862) (lf 1098983323848310826) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 882782499758440460) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 1135014320695902262) (lf 990893080071340088) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 7896161322331974303790) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206611) (lf 1004418178778546244) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792886373586534460) (lf 7674674278363839266836) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 83418980840616371454885892) (lf 7084369458605781860368) (lf 945864780378947654) (lf 83418980840616371454885892)) (node (lf 94905178124558541550665754) (lf 7822347334334842257472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761885) (lf 7748380183268449107976) (lf 761885) (lf 761885)) (node (lf 3490065) (lf 882796790993616934) (lf 3490065) (lf 3490065))) (node (node (lf 990879889489084564) (lf 927847081589604376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14430036103) (lf 909832137485139980) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960349040680) (lf 936823496532164616) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227973) (lf 990885383758381098) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541129293831) (lf 878301992559493136) (lf 7453376416366379712562) (lf 22541129293831)) (node (lf 101716168335497) (lf 981877083783725096) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448465) (lf 7248273456) (lf 14027448465) (lf 14027448465)) (node (lf 16443547861) (lf 9002947933666353479692) (lf 16443547861) (lf 16443547861))) (node (node (lf 26940249612297) (lf 963886881576763476) (lf 108858631045180) (lf 26940249612297)) (node (lf 64325524332597) (lf 1135007169977434164) (lf 64325524332597) (lf 64325524332597)) (node (lf 5839151175) (lf 1004423676739420234) (lf 5839151175) (lf 5839151175)) (node (lf 2105567) (lf 7674728321559367811092) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 9298113855443775946768) (lf 990906274210873424) (lf 12282159239)) (node (lf 68723839311901) (lf 8855401042256591503444) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 882780298319101960) (lf 1827031) (lf 1827031)) (node (lf 3490079) (lf 936839988938145830) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 1135026961187029016) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 105013293056020) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389501035) (lf 666609717912698892) (lf 8389501035) (lf 8389501035)) (node (lf 3457359) (lf 990893079265738800) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 909835981346619440) (lf 1106053)) (node (lf 10805813393) (lf 963856087936040988) (lf 10805813393) (lf 10805813393)) (node (lf 6241787973) (lf 122606687060006) (lf 6241787973) (lf 6241787973)) (node (lf 1974385) (lf 945832893065068556) (lf 1974385) (lf 1974385))) (node (node (lf 5033517067) (lf 113262784528408) (lf 990889781536456754) (lf 5033517067)) (node (lf 91277957943850287122169894) (lf 8855401018067335692328) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 133605361344659) (lf 1099000916571226162) (lf 133605361344659) (lf 133605361344659)) (node (lf 16510779576) (lf 765693307493105684) (lf 16510779576) (lf 16510779576))) (node (node (lf 1204243) (lf 7084252365015470014480) (lf 134148204101692) (lf 1204243)) (node (lf 135801968418983) (lf 1080981565829988404) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696388745191374922) (lf 14966161512) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17249050865) (lf 9002956945263654748180) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 864783491727163416) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268019740704) (lf 105012487749640) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990851) (lf 7305739390291907379208) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 7305712387385840779306) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 115455700910128) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 7822347314543632957468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 860285396771553322) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679251) (lf 828739304498331660) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 107214597963828) (lf 7748515317645549535288) (lf 10537246859)) (node (lf 62125695688721) (lf 8043618181331607306286) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135158293) (lf 122610311200828) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298289549712696230074) (lf 801722101559345172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7748434236364146507923) (lf 6862972500923845558288) (lf 945863680867319876) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 7600923351756606799930) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 6789068426640514777096) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 945847186716229670) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 116553870114840) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369674949) (lf 860280996711710732) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 1098953083654209544) (lf 7047274535) (lf 7047274535)) (node (lf 3178813) (lf 7674755355251759988778) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 990889780730888242) (lf 4765048839)) (node (lf 31339370061863) (lf 7600842277067709333544) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092016033906830) (lf 105015708942384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 891789699013197836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222795) (lf 927847081589604387) (lf 1098979471933669432) (lf 11745222795)) (node (lf 102266796662930) (lf 8855401021365870575662) (lf 102266796662930) (lf 102266796662930)) (node (lf 134704470319253) (lf 122608700686404) (lf 134704470319253) (lf 134704470319253)) (node (lf 140754468946164) (lf 828743702544842772) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 85771907383428) (lf 7822257235954015617040) (lf 936859780147445834) (lf 85771907383428)) (node (lf 1126004372998078634) (lf 7896161332227578953792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718556701) (lf 9002758780282980319240) (lf 68725718556701) (lf 68725718556701)) (node (lf 3277077) (lf 91266444918822) (lf 3277077) (lf 3277077))) (node (node (lf 270363) (lf 1080969471201902616) (lf 270363) (lf 270363)) (node (lf 14027382981) (lf 105012756545548) (lf 14027382981) (lf 14027382981)) (node (lf 1925227) (lf 990866691792273416) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 882803388063301680) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 963877532305375248) (lf 891810589734125618) (lf 9740061023700435124228)) (node (lf 10994736874783047434250) (lf 7822239234749645635624) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 134155384815664) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 990868891083964428) (lf 7986896951) (lf 7986896951))) (node (node (lf 82209907429036952849072140) (lf 756683904919994384) (lf 990902974870536252) (lf 82209907429036952849072140)) (node (lf 11363716799950764785684) (lf 1080966172666970164) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804116164807) (lf 122609103372362) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056415) (lf 882786898073387028) (lf 2056415) (lf 2056415))) (node (node (lf 1677910037) (lf 9298140877041540218896) (lf 1098992666073170000) (lf 1677910037)) (node (lf 1564735) (lf 9298239994716249522262) (lf 1564735) (lf 1564735)) (node (lf 1585337443753263136) (lf 945830694041813000) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3227943) (lf 9002956955159259398182) (lf 3227943) (lf 3227943))) (node (node (lf 1564823) (lf 7084306414808068325404) (lf 1564823) (lf 1564823)) (node (lf 129207314768011) (lf 1004413777510744084) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788193594314408036) (lf 7231871351402665394188) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195219) (lf 107756703416368) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1098987168514752560) (lf 1138823)) (node (lf 319523) (lf 7084369465202851627036) (lf 319523) (lf 319523)) (node (lf 6241787917) (lf 1004413778718703654) (lf 6241787917) (lf 6241787917)) (node (lf 62129722695729) (lf 1098955282677366796) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624254603) (lf 119859854393368) (lf 1098976173398786098) (lf 13624254603)) (node (lf 96218744414351) (lf 819750793317351470) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 1004411580903374904) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 828743699055116308) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570207763) (lf 9297861653864642740240) (lf 7674755369545411149892) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 1135039055815114804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388194831515674) (lf 5460866824533992112136) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17248952513) (lf 81371109064724) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698373275) (lf 1134999473395925016) (lf 14698373275) (lf 14698373275)) (node (lf 140750441922720) (lf 1004411577682149384) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852597349) (lf 8117396129536604045320) (lf 7852597349) (lf 7852597349)) (node (lf 3375413) (lf 7453313361573549899818) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 1098999263142838320) (lf 13221568645)) (node (lf 100616656707719) (lf 8855392004271011168284) (lf 100616656707719) (lf 100616656707719)) (node (lf 12322920481182758518798) (lf 882810541734133802) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7718199347) (lf 990868890009960460) (lf 7718199347) (lf 7718199347))) (node (node (lf 702640716170477700) (lf 116553870114851) (lf 7674755362948341383224) (lf 702640716170477700)) (node (lf 62126769446929) (lf 7822284274044454305838) (lf 62126769446929) (lf 62126769446929)) (node (lf 7852433477) (lf 14966161468) (lf 7852433477) (lf 7852433477)) (node (lf 68727329366077) (lf 7748434233061047418900) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944596496389) (lf 8855220860888101011472) (lf 990899677409542212) (lf 15944596496389)) (node (lf 12416639145) (lf 8855301948771138011194) (lf 12416639145) (lf 12416639145)) (node (lf 6241869853) (lf 666607518621007880) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 7231925408891845099558) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 864791188308672536) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504854511682) (lf 122604942131212) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 882780301003620360) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 909820590465564714) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 7305793456577180106802) (lf 13355786375)) (node (lf 57728185999399) (lf 8855220874082240544808) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965263) (lf 122608700391472) (lf 7583965263) (lf 7583965263)) (node (lf 13724904574675183108148) (lf 8117477196528920117260) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13892968591) (lf 954870336271843392) (lf 945863679390810172) (lf 13892968591)) (node (lf 1089973376620322962) (lf 9298239972726016966702) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134704470204565) (lf 1099000917779185732) (lf 134704470204565) (lf 134704470204565)) (node (lf 140754468896988) (lf 909808493555843092) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 116558702747780) (lf 7822284257551779889168) (lf 990902975675990090) (lf 116558702747780)) (node (lf 35738222026805) (lf 8855401031261475225664) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766813) (lf 765686707470549000) (lf 139103053766813) (lf 139103053766813)) (node (lf 3375389) (lf 7748515307749944885286) (lf 3375389) (lf 3375389))) (node (node (lf 188431) (lf 1080977167783411736) (lf 188431) (lf 188431)) (node (lf 13960265924) (lf 1099000914021089292) (lf 13960265924) (lf 13960265924)) (node (lf 16040943819) (lf 1098953083654602760) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 990889780730806320) (lf 3342663) (lf 3342663)))) (node (node (node (lf 92918464454791) (lf 85764256006168) (lf 8117477217419641045042) (lf 92918464454791)) (node (lf 15772016811) (lf 8855274917277769089064) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020456222141603906) (lf 122607492366386) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023639) (lf 747678905225494548) (lf 2023639) (lf 2023639))) (node (node (lf 114908697059469) (lf 837748699420622864) (lf 990906273405468732) (lf 114908697059469)) (node (lf 31339772698647) (lf 963875879145439284) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 122609505992784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023615) (lf 8117477200926966628372) (lf 2023615) (lf 2023615))) (node (node (lf 3825410069) (lf 85765396856856) (lf 115455969525842) (lf 3825410069)) (node (lf 516143) (lf 122608834625599) (lf 516143) (lf 516143)) (node (lf 942183) (lf 1098953083654111240) (lf 942183) (lf 942183)) (node (lf 3195179) (lf 1098969576328986662) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627507527822) (lf 9297915703657241051164) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173196812426) (lf 105013293449236) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960527) (lf 747674511205515276) (lf 7449960527) (lf 7449960527)) (node (lf 3178841) (lf 115454224334896) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 909834881834975280) (lf 286725)) (node (lf 270365) (lf 8855220867485170778140) (lf 270365) (lf 270365)) (node (lf 5436432397) (lf 105014500917286) (lf 5436432397) (lf 5436432397)) (node (lf 16175194287) (lf 801717702841729036) (lf 16175194287) (lf 16175194287))) (node (node (lf 11342520453) (lf 4496719896) (lf 8117504239017405317170) (lf 11342520453)) (node (lf 1053944579064422538) (lf 9298023796645367906344) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605092925651) (lf 1004418177570586674) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781943) (lf 747678908983590932) (lf 16577781943) (lf 16577781943))) (node (node (lf 114909770817673) (lf 981863889643962384) (lf 115455700910140) (lf 114909770817673)) (node (lf 93696104730989123407855638) (lf 963883575726948404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712729) (lf 1098993770618060882) (lf 712729) (lf 712729)) (node (lf 8658067569) (lf 8117504222524730900500) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 981870486713761816) (lf 1098999263142969436) (lf 3959660571)) (node (lf 1581121) (lf 1004393985495842824) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 7674647250169005228040) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 909820588183650346) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3178857) (lf 1098989367538040880) (lf 1597587)) (node (lf 15302197380) (lf 7896044218846057807900) (lf 15302197380) (lf 15302197380)) (node (lf 7315628045) (lf 105014501376038) (lf 7315628045) (lf 7315628045)) (node (lf 140753663541456) (lf 9002812825677532119052) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7453250302387237781643) (lf 878307490923020316) (lf 945857082320977976) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 1135002771930906670) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433491) (lf 1099000916973879352) (lf 7852433491) (lf 7852433491)) (node (lf 16980599003) (lf 936830091722620948) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013707411) (lf 7084306408210998558736) (lf 9002920942854914785348) (lf 12013707411)) (node (lf 31339772813337) (lf 7896071254737473241142) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407855819) (lf 7231754255613330292744) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 765703203097755686) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 954858784151683096) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 105012488142856) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 891787497708158984) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 93465736609834) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 3195253) (lf 7231952437086679138354) (lf 13221666949)) (node (lf 127005875298439) (lf 8855419025868775440412) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912858267791) (lf 105014769811498) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 7674728317161321299980) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 878304194132918326) (lf 936849884542795832) (lf 5301723147)) (node (lf 32439284441139) (lf 7822347324439237607470) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 909834889686761540) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658288700) (lf 7231952420594004721684) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83418980732527781374738436) (lf 954842291477315600) (lf 909835983359918150) (lf 83418980732527781374738436)) (node (lf 67624059232307) (lf 9298122885732774887482) (lf 67624059232307) (lf 67624059232307)) (node (lf 8389369941) (lf 747672308961034248) (lf 8389369941) (lf 8389369941)) (node (lf 3326221) (lf 7231952430489609371686) (lf 3326221) (lf 3326221))) (node (node (lf 121506572181645) (lf 954865381221548056) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503843527) (lf 882810539720867852) (lf 15503843527) (lf 15503843527)) (node (lf 62129454227497) (lf 7748569334452799012872) (lf 62129454227497) (lf 62129454227497)) (node (lf 3547567) (lf 9002947950159027896362) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 107212047581200) (lf 882803390479368242) (lf 13356032135)) (node (lf 57728185999369) (lf 927833887449972776) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965201) (lf 122610311200816) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 8117504218126684389388) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175837705) (lf 1135014321366990912) (lf 909835981346619452) (lf 26939175837705)) (node (lf 64325524299827) (lf 963870381587218484) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002017000365523092) (lf 122608834936902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105595) (lf 81371108704276) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 8855364976076177129488) (lf 945870277937086544) (lf 5838921751)) (node (lf 68723570860061) (lf 8855392031758801862734) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297944732) (lf 801715503818473480) (lf 138553297944732) (lf 138553297944732)) (node (lf 3359007) (lf 909818391173873702) (lf 3359007) (lf 3359007))) (node (node (lf 1564833) (lf 981902372551442456) (lf 1564833) (lf 1564833)) (node (lf 13960249480) (lf 860285395295158292) (lf 13960249480) (lf 13960249480)) (node (lf 1126030764498567338) (lf 7453151215494289850380) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3359055) (lf 882806686598234160) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 107759119401008) (lf 155659)) (node (lf 4362346513) (lf 864776894657495068) (lf 4362346513) (lf 4362346513)) (node (lf 7315628107) (lf 860288695038050342) (lf 7315628107) (lf 7315628107)) (node (lf 16040911023) (lf 891789696731316236) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812045835) (lf 105557411520536) (lf 8117513246216660074546) (lf 1812045835)) (node (lf 26941189349415) (lf 8043735271623384268840) (lf 26941189349415) (lf 26941189349415)) (node (lf 133604958691475) (lf 105015306715186) (lf 133604958691475) (lf 133604958691475)) (node (lf 17181884660) (lf 765693304540315668) (lf 17181884660) (lf 17181884660))) (node (node (lf 936836693155233932) (lf 6420169578360718196752) (lf 1098999263142838332) (lf 936836693155233932)) (node (lf 135802102669491) (lf 981901273039798324) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 122610311331932) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969217) (lf 8117513229723985657876) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 92362466721816) (lf 10537361547) (lf 10537361547)) (node (lf 96716463925156082222497824) (lf 860285394489851912) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892547) (lf 9002812823478508863496) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 93465736511530) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 114356457701424) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 7896071240443822080028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124504285802430476) (lf 1098983323579875366) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 140753663541456) (lf 7674674273965792755724) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1946296333) (lf 92362466721827) (lf 1098979471933276216) (lf 1946296333)) (node (lf 62125695688745) (lf 7084387489496965791790) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995624981) (lf 122609103093820) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 81371108605972) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013756563) (lf 9297915697060171284496) (lf 936856481880997956) (lf 12013756563)) (node (lf 35737953542185) (lf 7896161326730020814902) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956933029675162) (lf 630578721870413832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 882796790993518630) (lf 3482023) (lf 3482023))) (node (node (lf 85835946946058649289785356) (lf 100059182432280) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 1004384090159480844) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 990866690986704904) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 882798992432857130) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 882803388063383602) (lf 1543577607)) (node (lf 1035927981128999046) (lf 6715398561528040243240) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8191291231262545068174) (lf 1099000916034355242) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16309182643) (lf 882782500026875916) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 878307492936286266) (lf 990893080339775544) (lf 9731956871)) (node (lf 102816619585683) (lf 8043735274921919152174) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785941) (lf 1004423676336767044) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105067245789) (lf 7748461254658811691028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 83418980840616371656237060) (lf 7822239221555506102288) (lf 990900776652734534) (lf 83418980840616371656237060)) (node (lf 94905178124558541550600218) (lf 8043708263219759530048) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369885) (lf 8117315064743311228936) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 891803990382575654) (lf 3522833) (lf 3522833))) (node (node (lf 990879889489084556) (lf 954868679756480536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503777927) (lf 1004413776973873164) (lf 15503777927) (lf 15503777927)) (node (lf 1621353597059760168) (lf 9002947931467330224136) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3260741) (lf 93465736970282) (lf 3260741) (lf 3260741)))) (node (node (node (lf 22541666230281) (lf 878304191582781456) (lf 7674737345251296985138) (lf 22541666230281)) (node (lf 12416524425) (lf 1080956277062271016) (lf 12416524425) (lf 12416524425)) (node (lf 132505178595473) (lf 12818677808) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104664461525) (lf 945832894541742092) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44533509398537) (lf 981902379597906006) (lf 108858899480636) (lf 44533509398537)) (node (lf 64325255864341) (lf 864793387331960884) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839151127) (lf 111063493050442) (lf 5839151127) (lf 5839151127)) (node (lf 2105535) (lf 7748515297854340235284) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 8855401004873196158992) (lf 990906274479308880) (lf 14429642887)) (node (lf 68723570810909) (lf 9298122900026426048596) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827023) (lf 891787497708060680) (lf 1827023) (lf 1827023)) (node (lf 3522847) (lf 936839989206581286) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 1135039055815114776) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 122605479100436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194661) (lf 9002677717688710758412) (lf 7584194661) (lf 7584194661)) (node (lf 3490127) (lf 101162049536048) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 936857579513495600) (lf 1138821)) (node (lf 12953329821) (lf 981870486713958428) (lf 12953329821) (lf 12953329821)) (node (lf 7315529797) (lf 882810541465698342) (lf 7315529797) (lf 7315529797)) (node (lf 62129856946281) (lf 990868890009862156) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597722763) (lf 116553869975576) (lf 9003001997752602951730) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 9298122875837170237480) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206034056162730178) (lf 105015708975160) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17181884600) (lf 765693307761541140) (lf 17181884600) (lf 17181884600))) (node (node (lf 1543675923) (lf 7822122127965194256400) (lf 7453376426261984362564) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1135024762163740724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765561280206010400794) (lf 134153237332072) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249050817) (lf 990873288862040084) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111123) (lf 954855485616750616) (lf 14698111123) (lf 14698111123)) (node (lf 106115624272032) (lf 122604673794056) (lf 106115624272032) (lf 106115624272032)) (node (lf 1089999768121016514) (lf 7453313342881852227592) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227955) (lf 7453286339975785627690) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9463472261) (lf 3260781) (lf 115455969345584) (lf 9463472261)) (node (lf 100617059377319) (lf 8855364982673246896156) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322920481182758551622) (lf 860288695306485802) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7852679219) (lf 882782497342455820) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940485) (lf 107214866432052) (lf 8117450199120411656248) (lf 9731940485)) (node (lf 35737416572945) (lf 8855274920576303972398) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820741) (lf 12818645052) (lf 6241820741) (lf 6241820741)) (node (lf 2072701) (lf 7231925398996240449556) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 7084333429808762830864) (lf 945863681135755332) (lf 1220629)) (node (lf 11511025036863824265240) (lf 7822284280641524072506) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241869909) (lf 666607515668217864) (lf 6241869909) (lf 6241869909)) (node (lf 3227913) (lf 990883183661023270) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663780156267462668) (lf 117653515960344) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14295801989) (lf 1004396184787566604) (lf 14295801989) (lf 14295801989)) (node (lf 7986798631) (lf 7453367386077380771848) (lf 7986798631) (lf 7986798631)) (node (lf 3277117) (lf 7748542331546732412970) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 97863514685490) (lf 9597689991)) (node (lf 26940786663433) (lf 7822203205952626606120) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 12818284592) (lf 1712209) (lf 1712209)) (node (lf 13724936101522781798484) (lf 891789699281633292) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706443) (lf 927848738507571264) (lf 891820483057057852) (lf 13892706443)) (node (lf 133053390700723) (lf 9298122879135705120814) (lf 133053390700723) (lf 133053390700723)) (node (lf 134705007206597) (lf 107764958199876) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153060609606975708) (lf 9002839851673342902292) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 116558702747794) (lf 8855274904083629555728) (lf 936859780415881290) (lf 116558702747794)) (node (lf 1126004372998078618) (lf 8855392024062220468288) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369885) (lf 765686706665242632) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 91266713354278) (lf 3293461) (lf 3293461))) (node (node (lf 270351) (lf 1135012667535654936) (lf 270351) (lf 270351)) (node (lf 13356277897) (lf 122604942589964) (lf 13356277897) (lf 13356277897)) (node (lf 7315742795) (lf 990866692060708872) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 891810587452260400) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061028098481635332) (lf 981891930814890000) (lf 9002902918560800620594) (lf 9740061028098481635332)) (node (lf 10994736881380117200906) (lf 8855256902879259574312) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618231379) (lf 860288695843356722) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 76973062553612) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072136) (lf 783705503086870544) (lf 111057654333500) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 1135009369000722484) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1099000918181838922) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056383) (lf 9002893894868871446548) (lf 2056383) (lf 2056383))) (node (node (lf 31337759301641) (lf 9298239956233342550032) (lf 1098992666073202768) (lf 31337759301641)) (node (lf 532543) (lf 9298239996915272777818) (lf 532543) (lf 532543)) (node (lf 843877) (lf 990866690986606600) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 990883184466690086) (lf 3309863) (lf 3309863))) (node (node (lf 1826967) (lf 7822176177757792567324) (lf 1826967) (lf 1826967)) (node (lf 1053962173398212802) (lf 1004423673115541524) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 7305658327697637818380) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 108856349261872) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 936859778536783920) (lf 1204359)) (node (lf 352291) (lf 7822239228152575868956) (lf 352291) (lf 352291)) (node (lf 7315529741) (lf 1004417077253636134) (lf 7315529741) (lf 7315529741)) (node (lf 62129722499121) (lf 801717703512834060) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476787339) (lf 131954482479128) (lf 882806686598266936) (lf 11476787339)) (node (lf 131403384971431) (lf 837765192095268910) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 1004413779926663224) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 81367887380500) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570256915) (lf 6420223621556246741008) (lf 7748542345840383574084) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 7084387493895012302902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 6124949611188743929864) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 1098959680724336660) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 95661001654296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231119008) (lf 1004413776705437704) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 828737105206640648) (lf 7047258181) (lf 7047258181)) (node (lf 3424565) (lf 882798990016872490) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 7248609328) (lf 10000375941)) (node (lf 127005875314855) (lf 9298113862040845713436) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858300615) (lf 1004410480452206634) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 76972793757708) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 116553870237748) (lf 8117477220718175928376) (lf 1171471)) (node (lf 11216124835161333678120) (lf 7896071250339426730030) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5704818709) (lf 134153237332028) (lf 5704818709) (lf 5704818709)) (node (lf 68727329235005) (lf 8117369114535909539860) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 29139004497941) (lf 9297942718657935556624) (lf 9003002007648207601732) (lf 29139004497941)) (node (lf 12953526441) (lf 9298023806540972556346) (lf 12953526441) (lf 12953526441)) (node (lf 8389369947) (lf 666607518889443336) (lf 8389369947) (lf 8389369947)) (node (lf 3178765) (lf 7305712385186817523750) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 954863182198259736) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 1004400582834143244) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 891787499989942280) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 9002920928561263624234) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 7453367409167124955186) (lf 11208351879)) (node (lf 57727112241161) (lf 9297942731852075089960) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 122608834625584) (lf 5436465169) (lf 5436465169)) (node (lf 112434676543674628493180980) (lf 909804097522712588) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7600842263877932630150) (lf 963875879145439267) (lf 990899676335603772) (lf 7600842263877932630150)) (node (lf 33538930286643) (lf 837769590141796404) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269653364932) (lf 1004413780866187334) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056891) (lf 936830091722719252) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 7896071233846752313360) (lf 990902975944425546) (lf 1237015)) (node (lf 35738222026781) (lf 9298122889031309770816) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053717661) (lf 7453250292487068925960) (lf 139103053717661) (lf 139103053717661)) (node (lf 3391773) (lf 882796793409601574) (lf 3391773) (lf 3391773))) (node (node (lf 10551816850932691550222) (lf 963886874261880856) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 114362498449544) (lf 860278798225293332) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040943787) (lf 666609713886167052) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 97863514603568) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9731907719) (lf 85766403489816) (lf 909824988243640370) (lf 9731907719)) (node (lf 12550758539) (lf 9297996775047603634216) (lf 12550758539) (lf 12550758539)) (node (lf 102157552558725185994768402) (lf 882803388063408178) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023607) (lf 6789149498030877360148) (lf 2023607) (lf 2023607))) (node (node (lf 114908697059465) (lf 864770297587499024) (lf 114356189265980) (lf 114908697059465)) (node (lf 65424767508519) (lf 981890277923356724) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 122609506025552) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1958111) (lf 909808495569223700) (lf 1958111) (lf 1958111))) (node (node (lf 2214797321) (lf 819740897712504856) (lf 1098993765584797778) (lf 2214797321)) (node (lf 1581247) (lf 860264503768612872) (lf 1581247) (lf 1581247)) (node (lf 942115) (lf 801715504489578504) (lf 942115) (lf 942115)) (node (lf 3244331) (lf 1098969576329019430) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 783712100559470620) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 122605479493652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 7231889365801174908940) (lf 7449731119) (lf 7449731119)) (node (lf 3211609) (lf 120952453562416) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p34952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b560cd80cd03f94b4e103881903661d963e38764a5a31aa41aa52cf8c0618042cb52cd96ae2d7423b8b609a574b3469581ab035a3472695cd3b034e34aa966cd371a4a06a46d74e638816109473152cb9dee12a489c52c99e3644fc259917aa58f0e8401a814b24de0eca962c3af07521392961c18f016a0722960c7150da94afe2b691b925561a1427f4c03980634242598cdca57b0f8c1f3843f07a54aee1d685e50b2d0d5e1c08356a57300ec02d808aa56f1764048858104ea20943c2c7b90f094ad602483b8a56704a424e40218036008404552b1a54e4aaa957c01f01154ab637586d8a557016c12752a98ad615b424b52a78b8216f438152a584f20d52165c22105954a8e3548356a4231c54908439b8e2e0e6a24dc3af09351f7e2d980530b9e01dc3c3c82f0e77202c39d472d8fbe1e1a31cc0c305310c0e2db86390606160411a872d10490d661c08358a5430e043548358a53f06440e7529d842a02e408742a7870a0a9a94dc37f042e0e5a94cc59f0b9d4a5e15192958c1e182c2cb529389da142a948c21f012209da947c3e707c611141e95289830205ec6f04e5d9cba4a24725840b1ce94a2672e92890812393a946c59f07654a2e134831b04a14a262078e5d9cc239742108e44a50f4a1c6b480e91c114a1e07580ef1a454a1674e817b1ad14a0e0228154a5031bc43738696a4ff099412b8dfaa4fb354c6bd82591bb149ee38386c69e5f3cbc12f900ea4f31044206913ca4ef0e04320864506a949d610f809504ed1f4640587d0a4e716ac0248226a4e3202c3ab526f8fa61d663dc87588d6b162c2c686b4a373170c8dc526d828a06ca3bfd07d068a3ee23a5c7170db1059623482110e1a17ec1be80c3068620344098861107e1d9c3c3885f0e9620f414b829901ea03dc311862504e616d40288091005617642cd82770f061dfc405884d0e52207c3ba80130b0208d40b2867503be1b940c2869b06b10a5e2fd837d056a030c14b526b81a2043a934c7170739499e3858390a4cb1c342348574a4c708641ce46dd817202d436e805f0051498691e87130e05497e1d5856f0ada0f4a92ec17b0982052a3cac09504e9044e4288794821b044c0f2810ca4b701141135259855e0ae449b52578266127a183c37b060d495639a87caa4a700bc0158e46a42b0ddc90a52518756018406e83d2a49f087c1108f98a49b0c2c8dc524b8a06141c4f2524980524704168831aa48f02741fc524590c21e1a921c57503624906407923f90b21d7a91ec6a50d46165a91dc5dd0c2548e604e83faa46f40bc205901e873f0dfc38d833b073d48d691a912f245a447291ad235081a102c7355235a2ae109472c52338bc20fdc35585969b8336e46e6840b1b8148c61bf839ea45f1a9c2ae86d8a45b104c2058e46a45717ec1578624a45317ec115829888a315bc06e8450a44f02741fe52258d56122c2975223a44644bc2118e6aa44710842138e46a4433dbc2128df89ccf399c8b784252255487e068810ca43b084c90a921b8aea1f0c40ac8171029486610c8110a42f1c6c35186630da948561098394a4271a840c5834ca4231804381520f8cd61b5a906c64f02660b62905c0d12413086408441d38c7e19ec2cb41d183a207840e9520785d2132408d814ca40b16e402a83c28e6b214c39a52038c0e18b234cc03f02a91a5634c86e90d2948063e68835909a20d28ffc6bd0cbd1c9e39388490cbd47f63448171063547ee32686b305b547e625a811d029947de344817109f91d5641c8754a3eb07940f182a70df20c720aec607054d055e0ae801902ad47ce1d691f28c6347c40aa462b8c561bac31851f38bca02941fd51f1824a048c0fe51ef8f2a214442251e78b9e1dc68f3877088a3184422851ed870a0a928c9c56f0c22115236ec1bb038202d40fe812323251b6e36d86e70db9464e05e8029037607048c951eb904e173a41dc56f08a11de62d491428e5b1cb43bc47db90161f6a3efc86110751f5642887de8e431c843ea51dda3ba39a2003c007000216d411951e98faa479e42888268fcb20fc3f251d9875247623bdc8510ef54796207900ca3c717642eb8fa88fef1c9c3fb51e18b660f02414c5cf0e4b1c9441451df8b9e15f432b51dd87aa39523ebc7250fad476e70983d51c1d1dce4298772a3b3169c26e83b885430e1415051d78ee6214c3be51d590a21dc23d4c77110a21ea28e9c5ab22451e5e3cb91d1909a1dfa8e7c5b50b9d47362d58e4ca3970834232806f0aea472607c91c79026471641f874aa38705ac0b78028a38305b40b48028a37f15ac06980cf00521234297852d0bc20fea1cec37f073946f635381930a5d46ee06182b101ed46e6033824e90ab085c1ce47318f5a218442a439386ee0e4a397c5fb08c61c3406182110aea203440987310e5e200c3a5883d0a3603d48dbc4130c4546d609382d8810701f40418028a3671bbc375827b054946c6310861f21a546be2108dc8a35b049c8d5c64505b146a60f181eb039d469e8d390c3084a42c28d3c413081a42ea8d2c42521b1468e37786ed037a070c0fe51a183ca07b40e7519f8dde1b9c13f8358a33b1bbc373819106ad466e1599199857a24d28cbd1970c3e186c8005197a0061884888519580be464e03181fca323010c1dc518f807e056a8c6c4a5096e3c3a8c5c2130721) (ReplayFast.packedGroup 6 0x4e263588358a4f317c493c5387901a491414b8273051549e606185fb24f14e160c3835f03694e0e1b6870b07254e062a7937f8e1215d29bec2790dce1bac1ac81ed26994dee409883d238a203492282bb018617ec915863904be03da0b2c2b502c94de613c9377a69a1bcc1ac53758d3e0d3a9b9c70b26e30e4c364936f90721ef29b6c0d325394bde38692f724c94dae0ec9352a6d349143a453678d420fac28d536584fa179a9b1d1c106394d86065843ca6bf1acc299535d816e02cc014535ba3820c5a9acc469057a4ca2993c5f9264d4d5e15880c326a54d5601f80bca6a70e4c99980f4a6a31ab40ca82d306b54d3e068934d84f247b299ec5f10e0e155c0c4869d07d61b2499e851a90bb1b243b2c76510b94d2e044810ca693034494e534780b609329a2d2f70ae94d0e0c98530a68306242a1933f8d3a146a99ec7b910b54cae103932aa67706743598530a6730f1422986f909fd4cde1038574a66b1c3c1c953338e9a1f0a998c0d123d94cbe3888392a65b00ec113532ba4ca49040da53298e22486c1c95327818a10ea992c4171c194c8e0da92410ae9210e3e28842a64315d4420c81510814c7e0688279263b181c8f6531b8c2247b298ccd6d097a35f298bc69d0a314bde36492f19072203a96ad265238e03da965c7d10ed94af63c2876ea56f208440652a5842e48c294bc05700b207f2946c7290ed9472623491c924c94a2e0ef8822a4f303d4311874f1085499e00e808aa4bb16949785259878a13fa924c0c501ed490e238862a8f671ecc40c52338266193c16d522d8d8e168436441658702059236ec03f0db946fe06691bea4530eb495e5223843e4ada90ed28b049948461c19248a3bf16748ef472f8a721cba181c21d0605483e1c29296a40f081c92151f5a5be4b2a8f0c02d24b946ee157922886ef0ddc90e4e67a446399a8c5c38125ed21962b592d490c7104c93c4861805e4a3242fc6a5242118e61be863890b30e14952485785764962429c37724cd1e562ed879490a3079c8fa484f87464782426c405245921261d69232907f00d490348178cf61a3a405c713241d0e561bb839484ef087c13b4275843e09d21f7c3a507dd202610791ba877b0e8c1de43c387460f0a184c37b061108d610e8234846308741184233843a08ca117c21d045d0a661be8298860b0dec182429b86fa0a6a14ac37d05290b3611082cc8f8f0ddc8c5439186ee0e421c7c377071d12061d38480877f0e8c1df43c187460f0223ec3a708f911fe1d3847e8ed31f1c3b447c58f8e1f123d9c7c70f651e2e3e3878a8e9f1f1c3a741df902e077a3b1c8170ec51fbe40b87ee8f73205c404474d902e1d32009c7b900251e4e3dc87928e8f1ee43a3473d8f721cf23cdc7b90f351ca640587288e8b202c3a247f990161fe241ec83f10791fb641f87ec8f3f213c3cf483990b2215a402c85910091f8e42c87e28f5f21643d7482190c22082395c8610e55200e43088028fcf21843f347ad90c21eb23d0c8610f41209641c8848900320e440047b790721eda3d5c8390f551e4642687908e8321343a047ff90a61ffa3c7c8530f1d206e428881a8e3f214438f47f390a21fca372c8650dc9208e43186e49043217c37245819042160240fc81f0b01207640e85809037206c2c0476f904a16023b6c8230b01077e3b681de8ed71dac0ef47698ede077a3b3c76903bd1cae3b381de80271cac00947298e52004a391c72300251c7e38f80128ebf081c2ba880f10b21d7c0c381b310ae1a7c363880d10c21eb4174834ca62b011c26c83b8869b0de41a6434f86f20d3a241c3a70905463625f918ca5a30e0496852b984d64ae21cdc37f07354ab637992aca3230ea48c852b587524ad2951c38125454ace1d792b2a49b170c926526584224992989c711242949d62ed9274a4d708649355247875a491a92bc64f24ad489e1d69226a4270de49095239875a48e2902c3a3240948962b5922482bb0e140ae51bd8aba46f23bcc5ab0ef10a8e1c282a285530e1415444558ade1152988c3ad232114ae2b5852a87730ea41dc43ff875a0ffa1fcc3ad07f10fde1d683f6889f15bc227444d8ade1132229c56f08a50c661c18318863b0e0c18e431f87060c7a24bc3af092d0d6e1c0835a86ab0e041aa435387020d4a24fc3af093d12661d784988a0315b428044ff8ada13fa27ec56d09f90c5e1c1831686370e0c18d51b381aa46ca42ac38110a90f4e1d583d287f70eb41fd43fd875a0ff224ec3af093913e62b684f889f715b427d439986fe0e621cbc37f072d14ce2b585328a5f15ac297452d8ad614b2298c56b0a614b8e1d592e2a5530ebc954530f8b52496a986c21724d147de2b691f6a3fb0e0c8fe51d9808e4762985c039255e0552984c11100be0932983c8110eb7213c3ad42a58492093c2de82a4a60b46e41f153038252056a980c2a101b2034404552ff806a0eca97ec14d25f749bc1d9475790161d5c0a547a5909e1e928f7d1ef05954be63038628a5ef09e41a952f583220722979c249049600542c18226a5e31974977c3b325db1f4442552eb82364b1a974c21707394b9e938884aa5cb016c03383e2a5c7019c2e183d2a5c3036406a802887670e841d9519f8332467a96fc4a7098212f477752dd898212f474152db830e06ca96cc4b522654b5e26484b52269)) (q (ReplayFast.packedGroup 6 0x1f7aa48c17b00ed523e31b8c2ea91b170c0338250a917007405e547f887e47caa31c51f244d30be260865c9857169c26b9190984f0e041c18c178266193c16e4c13906a17d2605c1791329301e1958bdf82964b9c32e4b8587021c04377837f182e2f7c6158c131816301c5c28c270c5230bc30e8b0115ea02e41af8a18985f301c60b8bdf1826302c61587010dde0e141bf8c270c5251fa607c38902f226ca5d8cb0105622a925c2cb85181e301c61587010dde0e0c1bf8c270c5218745758b01065626e25c2cbb1180e30aca31870103f21bbc0f3826f170a0424613862901ce18744a44c0b87020e0c17882e5185e302ca44c64505ad308e1af8af6982f0e0c1c093fd1816305c61786f70e021bbc1c2837f180e30ac36a8c1305ce1af45818aa7056618a458e4c179856476460b842508422ec4611948789b652160e38156a907008c0ac52918bb24a42a40c1c7231d51fe30e8b01154a0ac44a44a0d941e28341b08a1aa8fb15ec2e5547b8b6651e602983c2a8ef1bbc37e8696a8eb18f40908480a8e71354a33c12902b1519637786fd0d25518ea338383070a0dfca34946515c22984a318a9ca8cf0e0c1bf834128cd51c631b865ca8df190c9595467a8ce0dfc607946da8da0ca419689b2a8db263c1958a64a8d70e0c1bf8340a8d31bbc37e868ea8cf1bbc37e868f28cb5174605838306fe4c3c5ef82e10682303aa31c2ab180d518601d945f8b52089aa2ec38107060b5c16a85870032089aa2dc383070a516602d8248a81317eca04545786d6214aa2ac36102ce19dc1638323060e214c3d087baa6a71c3c10782bd26a5514e3e286e4a8a31c6431446498c9a1922a27c69f0d914f8e01492e127c51cbe15a872ea86702bc10181b4a72b47b4153827d0476165a961c0cb27290f7e3fb858082bb05741ef8a2288df11cc1f343df8cd60f7a21cc6e90df218a21efcb3f06de2bba0aec4cd09ae14d4329855f0ab62cfc59d87090d3a11bc0ff81e303ca08544e2895308ca50fc406880f10261f9c4018839238a1b0c2f88b3d07be01ac21c80f101862abc95c815c8873254c23289c51676104c28d81d908722cd4426c46b0c550f7e1ef8b3a887310e41dd84fb27a511be2af8b3f0ab62cec34e870909b6135c29a8653138a0834237895308ca50fc406880f10261f9c4018839238a1b0c2f88b3d109a0f7e23292c3166a11ac1ef83c527a7141c59c52c387d6031421c83bb07c521364a9853500d64b0c05480f103b20314061851b166a2abc1f4846b08a111be34e8709017207240c281ed27a650fc406880f100620e428d86c307d621342f88b3508de2cf2961d2c3119e50cc0e4818503da146c1f483eb166a181422a805d289b00ec01453f98a761a74384820727020dbc9fc544b833a1acc29754498e2619ac3495447819a033c0145445a6660e52a21c1870d3e0d32a20c687063d50fe384853b0ae950f633b8167061150ee10c9439867e0e5a42ec55710b94bc697886cc90bb0d9c42e5437a38613fa1a7c18706ce1a7c1a754358a76262aa19c18d039150c672e8863224210948af412d826204b40fe542f891a159aa16c54b0a9a14e4524542b890a13e2a14c54b0a9a262a983d3070305509e2a5854d0a8a28faa12c20b06d61c2c1988390a8470e040c881fca84306441ac52eda5da195a9f8c16727e11ebe3d787bca83f0224088532f84264cba1a7c7ad069d50760c892a2a83702bc101846528354e8e10184690e1a15249d1541ba70250668e380f4a82f06449d854158f4e0c1a3b5c0d904820a9a3b3c76b01e905d610880f70e9205d439541af890a13f2071c18706f2080ca0a81af01c6039c3b3875b030550563b0875d0eb61cac0728182a827014411a53f38c224fcaa08c5ab2629503e09f82010365503610384632701502e34e86c8a8130ad431147638ec606caa03c5f12689501616d91fb0c9e14baa01c7ed102550061639212a7ff0b1c1a653fd824e0b529fdc17109fd4fe697886c6a68b1c249a253f7a5c20a9a9fac3af075a14b29f9c0dd054d4fc633b8306a7df007c0aa53ed8ed21fc29f5c19703f94fa619c923127cf1ba437593dea7cb1d940da47638ec61ec242ec1870d3e21740da475f8a9e1d7a9f1c27b23d94f86392881ca7bb08dc15182a10df24f729efc237054e4f760f9831ca7b712148fb53d984f24c6e06e931aa7af1c943e553d58dee1b629e9c45725394f46358828106b14e4e1c09392a79f00e494b8028a79b4a5c04553cb83da04429e4c3c9089d4ca61099328a78f049c0ac5237a46e40229dac27f276906c60a081b0a78b201440753c3a6664c4a9e0c06f01ed4efe1c981b5277b1d8c3e152038e2a480a1f0c06b07c14df69be8279073a07840f29376a7771bcc9a653b983ca0e729dbc241276b0b3c01453b3831a063c0415375842a02e49ba53b184f24a829bac089021146ee0c393748e5b17ec8dd872d0c454ebe0c6818f00514dd61b39374a75b086493453ab8326073a3b5d1c50ed54ea640287e8a74f06340a881cca74b1ba437886d8a7474dec93253a19c2e38342048e10a73f1c54314539d881a40429cdc7150db21bcc31453998d021c0a9cbc3eb272b17fc21d53938d5a0d5c324c6490e054e4610b938f8e3a0e729bcc19126f14e369c684230822401a9c6d00d081a40829c5c5e3050d) (q (ReplayFast.packedGroup 6 0x3452a9ad5211a2a109c1ed8d0b25522e92a99d53317ae107c68a55338ad615bc9238cf1080a3452954c62709b254ca24cc4992552007c2c6925eaa6705ec5fd553180ba497aa97c6f50dda15ac36a8560aa5b1344a8247278e4e1f3aa95c11d028d54a62b6856b0ade0fe41fb80232a4f164424f552585662b6aa8acb5916e60acc5694ce58dda1bec34b46d78ad615bc279c0a50bca0ffa278c64505b510d6025871e886713cc278843508664a2a313d5150dae34543138cfd2a4a546466a84cb1a0613b41ea8ce4aa4b5454a91c56b0ac2345437a86ed2a323354a908cf108262f5c61586d4aa4315ac2b783f907ee005c2c283b8aa3354642058cf08c4f1bfc37684570c4e11642b780c988c62772063c0c701921c7aa8ac56b1a1654544f68d0b19721b0468a49ed8a7227b2a8fc0e711e554762b6856b29fd545637a86ed0db150d629c8986a5cf052c4edd2e70cbd26a6a1a853d0a9e27b236bc56d0ad654544f389a91a1614ec4f5866b0dea1bb436b49a9935233542b7856d13b615ac4f383eb2a3233c24d4d51513521bb437d84d70d215456a8e95150a8a342aa8ac56b0ac615b40f481f10ad615bc4f389db2a2a0fac5eb8d1519e210941fb8cd50392161498a551d8ada277a420c8410ae9546e9378146aa3315ac2b7924717ae109468a55178e821cdaa89c70d08d24994420c8410c4926a62b686ff0dda26a431489e8935315b44d489990dda31ac15d82b9120a498c4e849a98dfe1bb43148c6b0ada1bfc0fd86ed03d227a4a8a8bd72a262e9413682a713520acc1ce89d0aa2b15bc2b689db0ad6279c92383eb19e1544e05481fb0ada07a4035810901ce2412a88c2130e221a7429d836b28ae543e9b786c6aa1b094c987550b8ada15ac319863517a204a424f5509904a20b2a80c56d0ad65402a83c1272505541632192a8aa0707242b1550182521262a7fc3af24ad53f617b82ca97fb17345fe8074a77f2f2c9718bb2a6d7155c23380af04061c1c1b682bd26d64efaa7dca3f0a7628ea9d0c6b3033a0d629b8c70b0d3a4dc29c6d38d274150d6a1a8986a9f31c6434b54f78b3e53d612e85cea9e70994a5454f18b3a30baa77c05504651d0e3aa8742a9db053424194eb8fe61d423fcc6f30a551e663fc8798a9d31c6434786f90c4d539e17881a723f15396353852aa9c7195c2f885c8a9c3162c126547d8bca0ff208fd47d0be9023e1d3811f011e1c7aa6fc561032615a2a6cc5610ad252be0c98532a94747dc16c545d8b66014c1e0528d85e247fc0d3884b24e247e268cc30b049d345e35486d49a0f16d4a094cdb8b66173a391c7730e4532fe03d80af028d32c618582d89953175c9464ca582f6370a639c3d300ba0f9a626c27f03320d4a3c8c23305821e443ba4c438e2215d25ecc40b17b130e610293be984f0be46504c07801e0b325fec2b504651e6e166879b0edd2fb604e8bab8a3e0fe2461c38107060dfc56f8ae106be282a116d4df184e2e1410e838107060e14a6c949d17fa0b5416b945d004618cc2c88287045a336c6008d07189a0e8425985d9197e31cc1478659194a09bc5d594a31a2d19661c2837f05d65382116d4d9293a2ff41c1838105ae16441c282d500460a1c6588bed0c660454a6f8c270dee1bbc36a822d187a310c68c8c38845b0bbc5c285d9045a1af46548659051e315a32cc4c9006a0bbc1c1838506fe2a746038aa0845b2e1410e8383070a2a9c57688c3045a206c422865897db2e1437b86ef070a2f8c36a8bed17ca0bb4a574cb187020e0c16a82d70b220e14011828717fa5274a6c8b850dee1c043778cb117c61b545f68be517f218a435e828f0c3a2b72658c38107060b5416b8591070a008c1438633022a51745fe949d29be309c5c286f70dde32c461e86d51952538c62d54af8d7a0a3c5534cb1970a1bdc37783850daa52bc6318cb11886538e14782f10d7a2a9aa57c4c907422e1410e86f70dde1b5468c8c97187209bc2ec8b95196e528e43085b525953466264803507020dfc17886bd23fe2bdc581884b06be528a5fed49d1a32536466b8bfd17b21324a728ca105de2e141c08383070a0dfc16b8591295e312465d94e318dd53961d08b8507020e0c16b945d0b22094c13794af174e344c6378c4900a221842da828f0f92475411954e3851e53861c48aa0a9bf537c2d285a119ad537e1c0838319b6168ca448d18a9bb006401180bca9b718cc16b51ff896a18d48ff4cdb858a336aa6cc38107064ff215fc28f057d52be1c08385295d535e03a94d58f0e1732a69c17d02955346a68802f00562f1aa68cb9900662dfaa67c5b30b99533615a82bd1349532e321849aa993190c2cb54c7a4aa0ecaa62c1c70179530e01783b324aa01d2a60c7db0ed952fe1c083831292255c1638950a97b00aca5a54bb82421c7aa5cc2bd056a2af2a36d46d14c14bae26492eaa96f014c03b54b581ce01d239fc0e70e3e1cfc05854b389da0f0aa58c015003e056266dc3810706336ca448c80a95f026c14354ad87020e14a55c5e5014a0a1aa54c61d0b99529e9f085cea94b176440d54a3a4e20532a50c26924b52e1637786fd170a51ac34b549fa5ce4782a4ec38107065222a47c59d05d2523aa4dc48129331fdc3ec4b85970a1bbc37e82690d2d1cbe0c586a10e5d525e1af9328a92b094c93954938b3a) (ReplayFast.packedGroup 6 0x2ba42b7856d25c601ac1348c11a4e60f8a5dfc14b05c20e2a573c6ed0df61a5c37686fb0d1e07a41c585b50b6654745fa811d02f630440a585ad0dfe1bd437681f119c216a45738041044e54fc144826918120e7431483590c3a27541ae89c895cf00b409b81e903e22b9c0e481a712f2051c134875318361cd45df4ce18b6a16cc648c56d0ade3382606c56d0ade3032642c1ab0d7e276a5f0c26924e52e76674950517e92df617b830b190a046c1654b7b8ada15bc5be92e316f50e3660d826d00b634620a5c5b50b66052c5bc8ce88297304467285b30b6a15dc2be85ad0ada15ac0a58bf5075e495c1c6950509a2190c5f09503093e00d408a801f07664b1c92f87c902f6306c5ce8c85022633c20a5cce50b6a32442d38cfd02954efe2838b0c99fb0e2c024822704d205ec1378b86829732442d38c1119ca16cc2da85ad19fa2ebc1c58049044e09a408e802d04a6306c0a58bbf259b1cd43a94cfd99ca16cc2da83d7183609b49394cf1a9fa2ad2670ccad25c6305264ec13707153246a818c11071615dc2be811d006a4b1c1d987c90fe6141c2404c118b6616d42508c9119d254146088bf5094a540a648c4c10715304625085b30b6a54145fa84a9094633546788c2b15cd303664292e318192fd62b6856f18424b8c6704bbfa4be012c03b4baf8ada15bc5ce92e3170d2de632991f895d315b42b78c9d25c63042573c56d0ade4efa55ac26d2555144e8ea87328a23087c147879488671cf43ee438d89aa54021c5c38d156a0e2c8fc8bff18562fc42b5856f248e102c5fa438d956a0e2c0e3856b0ac62ad41c584db038e1bd4376856b0daa159a1c5cab519aa2ebc8fc8ae917962b9c5ed950d17a22de431386ff03f61bb42b681e90ad615bc2d4930f09b652841378bc5073a2ef431482a702120a2c30e92cd19fa1b5c1c5838d05622f3c5648ad515b2144c288843295d32b9c5ed950d17a2189c37f81fb0dda15b40f4856b0ade4b8c5d98bbf15d22f74987826f073a2ef431482a7021218749668cfd05622b54568847715b12ba62b7856d25c62ecc2cd950d17a20e9ca8584a715d2211432b86bd17892efe2da859b2a1a2f441d384a109b62f74a858ae9104e2ede42294e295d316d410e859b15d12b9e0fb86ed0df62f0c648831d17662b9c3484ae99036312c2eb8bb70dae2f3a573d50d17a215b42b584db235a2f145df82df05f22ba4573847715c9472610891c8992315bc2b692e317962f6c31386ed0df63244135930f0d2132465de85b30b3654345e88b8100a653cc41387212965312e10f859b29492ad637a86ed0db22ad25fbc5b5051e0be41184ab597ee335431386ff0dea07ec37681f10ad654946729555051218a48f683592a9e55442d48c8d2942554c6878c2d18e232f46258c91051e0d1429d8ab4aaa707c437a835903f61bfc8f6955318ce322465a8c45184a18741a2828f156d554e0fd86ff23da15ac3608c59182a554c61d555597a62f6c3608bc4aaa70a3c30e853b15b1554668d8d110d823302aa7d54f0d761afc65e554f9a1e1af465a552599aa189c37f86f50dda07a40f886292a9e549429c8bd31a1e0a2430e839d196a0d645b28b4b06ba2c72a92c6ff03f61bb40f4856b16ee18745ed8289073a47b4a928b62aa9f15ac2b78bbd18e2319c207924718c1553667a850f1a092fde5fb8bff19aa2ebc2b5856f248e103c5fa554b899a5412aa4c253044d17a62f485c8aa8f4f5c94c55458d76195a66accd50dae550e054828aaa830a3c3c8553f8ada15bc2da85b32a3154f60118154aa77104c6385537824e0552a97c5ab256933f62b6856b2a5d335666a8cfd2a6e33d4022840d19b21364a9d5539881a3372a9bccfd2a72104c02295372a7716ac1dc553999aa33f426c84132a6f1094664553580724abc0ac55338b6a014412f8232aa5f25ac4b9847712dd548e2b6856f00a60144a8ccce725c630b2a86c4cf2a0133f65fa841317fd2fce26b8cfc97c315b42b785b50b662f849718bf2a7db4fb421d55038ada15bc2da85b3198b30649718cc499ab33548fcc6ed0df61a3a685c2532659340e97183e299d315b42b78c3125c633a2678c56d0ade16d42d98c2525c6338a66acd0323b233546858cf09a2b15b42b792e3184a0f640288ba29a17104466accd519d9340e5fb841117e933c62068cce99ab108c6644cb9868a49d2646c64518d7049c16d46278c4e47e25fdc26f26592f5e2b5856f248d2e9639087f3090211fc2be83eb0779189e5eb8cf10c4e13745fd817b174a135c6468d0a97af33c46358cd50b4e47641dc804317ae32e467895051a06189c2b681e903e22fec0e481a70952543267ecc2b03d207c42b591d92a0532361ed857119f931ae67895051a06129467886ff0dea07ec37681e92a3232340198035005e2f5c5fd8ba5261e055c135839d038e345465c86d918d618a41538d0b0d825452a8cc5a31a2954362838a38878301542dc83c0991b0ecc3e486ed0df61a5c31385070ada1fcc67895051a062c34a8c84810c7a3234a868bfb027e28e40f481f12a460732a86ccf10ada46b419e950d1519546667895051a06045408e8bfb255301140ac4cf199e247e666a95191a29276e31a89db23f133c62b5856f2a6633f4a9a8bd7248e33c468a840f1a1654bc95483db174954d6a9a8cf10826)))) (q (q (ReplayFast.packedGroup 6 0x1f1a5b6c50716d95656aab94ceab2704bc0fe51a79f86187c7bd828f1f9d38b68d38e351c52102c71650d18d821af486846b98d722082ac8c19d032a1272ac7c11d22f9563641391d529dd562e0b8831ca38f471c07854ef8b7253ba289c5132a655626102836d10a5561e40287bcab0b05ec4c741d59b6605ec77341b7836e07540dc55838a9e4e0492081b88ebf1c243af5581a5c649441504083832a020a8d8d1b1219218748634a8b88b22a2aabfc063049d55f6919831eaaf7266c2848a9096a311645a8557980ce0932ab3c0632acd558606a95608ee316d4a9987710b99259e22c8966aaef27542838b5caaeb18748975573aae6188430f8f1caae73c2c30e8f08aae31bac37c8696aadf016c02c831eaadb4b94127556ba3ae08caab4c7770fb64812ab3c311049d5596209843aaac703bca61556181360a82aafce791bd60ba4711555d8b6a1732aadc77b0f2955660f98108aaaf1e1c03a5555843248c2aa9c46d0221554637586f90d1d553e0698108a4fb099493e5547888247ca7becf7d04ae376aaa2c0d1054138e671c840b1c6d54fe2068e40aa4b07840f68108a2cb45148b2840d1cf55466147851123ae54caa86c02f00a254cc2898074aa1708540e45503888248e2a80c21502112ff602887c90fa61f2c8ea873d0e4a2ff2a7ec5870b060c2c68c801f05b946fe0f691be93b712d44ed5395a52a4e52908c595242153de2ce865c97ef09645fb438d895e0e32a79c5a12a8947fe17891fea51b168494654e78b3653ca9abc20f26ad1d7e1b2875ea563516c95854e3897a4fea60dc21118354bfe2cf92fe89330ba424c54d38b6a53daa37c03129cd4e5e0659396a6cf062c9b3535984224d62662c16d1989341e12f8d06a8870d9ca215383840a4e0a9c0c207270121861d088608f2b087c3ca47c78e221f1a8dec4d528dd30a62b591bc87db0fb46144fc39f860a3c7b654b383c207b408754a5812250d62ec8274a81b12fc1d953fb8b4a0eca9f5c51f07f94e168f8815aa5e31a249fd4d0b8ab6342a95ac2792741495e04d809723d947be2ba94030879342e2428cf099ff1c342f892f1281933f60118019020a071405e4cf1832614ba674c1eb03c6072a670c06103f9331611e831c9923085406781fc990b16d41194c5f8ade034c0fe489b9136165a616cc2d084230be20590f4985b437c20790d8984b30946168afb027e273a616c145028226ca612c983141e050c5164c2186ba0d7c50a4c1f8bca02942ae83fc983b18242cb4c1b856a030c234941924c90dde38883769833031423085f908791496051852507f93056389868e981315ac9f54c058a7249925fac21108be50fa5d9c20703692ebe1029384973b33dc36b8c4e859718dc1654b878a9a29062b6856b0a7229023a9c75307da1bb437d8be10d2d2dee2b88ceb081e33fa5bcc53913cd2b9e276947493bf551c1d949d98c86127a44bc2bb01ed1d4e06383bb07c62ba41f647358b5209a411345fd96ce117c4b543ed8e6a2ecc2fe8c190b3e031c1dd83e307ba052c2b7810308e618541c583ed006a0ecc3e587250b9117f637686fb0e6a2ecc2fe8c2518561a3a2fec5fd183a103c6164735985a17f42098c1c8bfb031c1d1814b0dae301410f8bd7176633541f685fd185a166c2ec87352a42135c2658c3118420474276863507bf0f7c2404735985a2f5c5d98425183117f65eb8bb319aa30942fe8c1917ae108c5d945fd826e30940f481f10ad62f5c5d981cb0352107460f83db170e05eca1a4499823618dc8f7948e87db0fb423dc47b097e130466e447b89520fb42509505097e33321f6c5ab09424ad2063c0c70b36317a1c6c2f11909031e8fc83ed018e12841c68baf071600b40a5856d0ade135c0bd849925c6338c23d87530e4a49cc12985ce89330e345d7838b018e0fb40bd84d7094200b4612847b0ea61cd49398c1b071a2ebc1c5817b07da00b4129807b07aa307c0778c2e87db317c2b7856d07da4b8c60a83a1018e12841c68baf10c21f2c392814b29e6302223dcb9d028e06ac64840c7aa5e031c1f6c38d07c5031e1c5838d175e052c24c8bf5074e2b9c1f68049018d0fb61c58b7919d216a4573849917ea0e9c1c68baf02960ee4063cc1510c21f243e98759074e2e745d7802d16f615b42b5856f02f6277c4ec89e1112e051c23d84ef018e206c1f38189040e0fb42fe845727d912662b6856b0931317e2b6856f2a3130be2b6856f18be4b8c6044c158ada15bc6624c0d824e056a5dfc5a723212e7608e811b177e2fd43278c0c95cf128426084a917390e361c68ae6977f15b42b58115023a127c5fa438d8ada15bc97183d9183e0e343108c08871b15bc2b692e307ae30641c584bf0b3e00d41d987cb0e4a0e342c1814b1a161732573cc1b071a160c135932c871b1bb437d953118362b9c606838d15d21a425bec11d0952534a573d5311836016c0fb86fb058a2b9c18d826b049d2b9ea988c1b156a0e2c5748ce905d2306c5748ce90b3a306c31b8b7d02262114617414b8b5a16d42d98ae7175e54c40a5838a871b54c41c6414b8b6a16cc5738baf0296306c5748ce905e232b2574c26b28c12b9e2d985ad15ce094c1328ae924be317a574c6ed0df6005411385a90d1d2b9e0a585b30b6a2b9c6068ae907160b9460a4ae98b6a16cc5738c0d177e) (ReplayFast.packedGroup 6 0x55e296fc5dd2a051e6e110879a8e5b0df4396527988ce49e2947d677251d48d62dd85969c8b48d496f8417083e101472256b3880a42c2b1ec51f2c7913de27b849ead1f5a3c25e84bf1d615ac6757903f1fc2126482156af8bba0fda96fd2df080e106489252df9c9e100473051f5a3ea4b7c25f84a51e295a4602d9690ad5b07ac29756ab814614a40cf56a995622af41af8a02ad4f45fc2598f1ea5df169401a84c925de1982545c46315155a96b528eb109863a82b52c4c7098a404ab51c2ab05722b42b50c0d1021116f62de824aa57b4af44f193218a0627a295ec50916d9176e2ed92bd0f29188e38693210c455a7e265952ead3b266c4ca82b31319210e4219680ad37141c54a46139a5a097468f44458b761114309567fa66a210e421967ead330a3ca86569794ae2a041598a9096d3141c5b456959b82100420b8dc4ad2710047b456918b7a0932a86c25f2a195a3e80984c11d414c0e01f84cf26055a360bd8eaaad1718d432f5689855e2692420c70d108148ee30492272c29112e225923aad0f00d4264925cac87193cb215685880a105c803568388c60dda787cf0f09623bc2b40c70f072959fe3878622acfb08040d8567b82f63b12b3cc8432669042e0f181f3021559de1d583a907c559d613c94208d931a7c0c386c88ecb1a740c485430a311b263b286c8a6eb03449ba5673875e006c1d4802702aa1382b38c1290ca159be3f1880e8f674e043d991baac27065cb0947918b721e42b36c56709d1122e2458568acbb152c2ba5641ac6e244c4b1563d8bba11041fb55f3a86257cc1b79640a863597415e963ca64715643694e5d84224c8a431ce5d2862218c213842322494c8e057854d264559ae71780e71b3159a64b1836f1289003600683c2accf015411a563986d658e2489c913122a0d9c4a956358be2513aaf3d5e7237558ceb1a9632accb0d8c1b28a32a147427c856840b2145598e3ac8830acc300dc05e565f83c60e720dcc13f0371596e14493a096e3155c2a0855316e1244e1b0836d122552e6a5c965b16ad5976b1e82b115b9596e1588ad0acb30804b13c13f2c4d594eb29895cacaf02641ac565588163bdab29c96b056624e2b28cac515420d94557564f88164552b26c19106ad58b6b168962ac730d9459e46c390721b0ab1ad639057a58d2b25c46312c1565e3889596a38f471c2ba5649a9ba1a62b23c2b3121d59161e292f09d1b0a3c746564382661272b1cd63916555906518963f856a2802b1ecb65056a2b12b1dc28f2b3d58ce4a6963312a158e615a8aa8ac6f58dc1b5836d122158de48e8369129558d61588aaaac670acc4995631ac6224c25d8cbb1057a0ad4550563192920acc4a2562f8de61bac36a562d927e0acc4bb495f8be22b1249dd62b12be24eab15d62b056a0ac45ae562b957e0af456a495f92be0acc4b754cdac56533447f82b311ed58ae4ea8909056226aaaf1c3c900d1569eaf195a6a9170054a455629835a247214dc0cb0535589e16395cc8f2301543c8562584fe029a041c19901050d3e1a787baac471c3c1c855b789e256dab10c61f23050c160b08304ac3f0ee41f3561d8b760f4ab0dd1010c3a43fab0cc40d1de9584eb098532ac2f585c310861d1b99585e6e5861f1bb15856069844e945328a45808b3d06c628c2b09c531091a15a2b08c0cf00d1583e2d994e6ac0728a4b014a478a9a14e4523560d8426081c1068982ac17177c1435609842a02e4084555983c65562b03c0cf02da01a2b02c2e52099580e5b28a3106ce2cf2b00d0af1d8a0ba482255d9abb226caaffc9b313060dbc4eb55d993720acc4cf5211998a4842a1bd5c9286d28ae1ae836906d628aa9dec1e32bb14a3e94785bb07c506e61b495dd277a06e2afec28b06ae0a1aafbc1272bed2d462318b50abf72c741b68a18abef57dca2355f98de61be42ca8651091e00a2afbc59505b157d64ff836d154d28a65148a1906be2bd2514c36906ba28a2af9d5f105660da41b58a08abe30da41b58a4aabdf17741fd55ed8132025c0fe55eb87a60f929e5c1e1279557a622c88d688073b742018ee2abaf078caeb55e78e62513aaa9c0d30112554aaf2c05902e5578e09f8143143d57860a08a68abbf15349034c7398e60f72aeec20506d20e42aedc58d0b22184aaecc1f30221575e0f9810e81c70d8c07155b983c20e722aac5552b7149b60c3836324d957561e284f8aba712140c2852eaba3022413855cfa46647daae6d44306ce061c3b14c1d8c1a3072a9fd0f92a7e438a789cf13094a3bd2ae5c237067a562aae4c3af075613e29f4c3af0c9e165a428c33927d208dc42855c787a60f8aae2c47509cd570e24384f8ab830054128521b84261c442a5921b065e515a06fc0df03f9565e10983692b2d566e27f959b09f14ea69b393a9272d56fe0a189f6ab7b050c0a089feab771a740c495b98d8e1d963b281b2a6134d1c98455b7a4661392adac5ab0b5245124adc45912b556ce388820b0a96486ca1253438aba4d0aad8c4db02ad560e09f9582ab5f082409f80af2b0556b60b8831eab070dbcac155abab5a56ac50c55ad827e050458855ab828628f2969d2d30ae956a619d8690ab4f282c0a08ae4ab4b014ca3d95a3886601d2ad0c0930e45567eab494eeab3b085462f559b82d61272acbc54d2b2d56663889597a436)) (q (ReplayFast.packedGroup 6 0x4e622a9c55324d910ee15e84612cfd075e1f586a103164d9c28d880703ae1fb421d54ed8a6a1b62a68c4e927d613925efc635023a2f7aa5ac4d7278b169c1dc5353a83a0d5c35686709f033e047e883451fc903e62bc94ec81e703cc0eb80f8a5e70dec0b08768819311640644c398e1606242a18c38a58303149a9451b8aea4f1428d51e58816479290bc33b25e533e667c89e3270e265c68889851cda240c1018899015e11942a689b5242e27942b487092702204c1b78fff221639748e2826503b203c290bc71b2db6485c9608669178d4e1e38d833f073133e668889851cda240c101846919f25344b7d80a9270e269c4da937d138e34444c283630e1a52d2a68ce6d120611a46888985040633e4b7d8c1b101e269c91f937d138e061c5d98363136933e66888cf89cbb119472e54b59a2226140c38e6d120611a472e4f138e0e58d2736c71b24c534562cf94c29a231c6c9744d0f8b0616343384d018e365c9267cc54d130933b615d822b018617ec31c936901ed338e54d8a8713fa0acc1af8a5f04f229fa66bc33b0cfe1a5a667cccf1cf6394420b8e6c99a7107420d8e4e999f333c20c842522ed333e8a2841f2261332e6658419084a45ca665d141083e44b2663c4171889330e2d1859f0b4a462265ad1f72371322697895032af1320638c833d0d2d319e1c181692b26316e33f831a987b4ebc0e44bc7a59e18a2391c72304652e665cc822d1902316c5e38c6719ae0e0438086ef07060e1466986290c3a2adc55582c715492e6662d8b85196a2f1c61e8cd718b6319ca5287830e7602a45c28c891732534402894b499132f1c61e8cd718b6319ca52877d0ee62e14a778cc30f1e334c30e8c8905812f1e66b8381070a52ac663828908262f1a65ac25919a5322607583d91995319e5c2828f187931161d88e670832105473a4bd3a3e200e40ac4ba39e2612fc25491368c5f2e8c3138c670c421bfc37684570c5e327437a81e903e22f4c1448cb506b20e740e68a2897a7343c5d1841f17a52e8e67c8ce31746333c1c580350c4e052c2cf83a107661f2464496bd1a225d146808ced0dae31146258d0e99132e8c667856b0ade322404683f919da34062058d0e99c70e2c5d18ccf094212f42598d011a2132265d18ccf071600d464483a1043a1c7c68a805519c55d3e10f80910e3d541619396329a035414680574da59a01daba5c0e72b292e8e1c583db1746189c1ea8ce30dfe1bb42b7974b0c5211caba5c02d01c2319caca8d0eae9315bc0818472ae8f13b4a3d4c89823a046c64457458c6e18d4644cc892a3a3402ba1c4632df55d0631a8482ae7f5cfc76184b11d795cfe26484b321255cf602180bcae77065c09a556baad609d2b9cc99b13f604fc53757378e3a18a294fd41d03224a7c0e69735807e4f1ab99c67d09f15cc633686650b2d5cbe1c2860f0e055c7610a80b9039d507e10c941e8337066cb8e5707806e5c1ab96c67d2e571c6c34b572988ae0f72b93c5910ce14f969f286c6ae4b0cec95257238d56165c1f88530ae430674359835683730cc40dc571f8cfa4962b8dc3c52e3525962338964ae3b065c014553d802e54f21fac4852b1650ac27d86f10d0a07ac8e1859707ea14cab8dc4fb09f207cc37c8452ae3307b4299535f833a4d7a355c6ab0d5e165ab8bc0d308a55c56a4c83beae271c5431657118086027405e570f8082089ab86c1eb09f95c2e00780b0a9ef0bbca7b5709900220b2959c4cf25655c1e04e8028ae0b026c01447fd8fe61ff2b81c097013a20eab80c02d00a25242b7fc71707315bf60158074adf71c342ba56f98d7a16842fa45db843e176aaccc2132b315bde331866918395bd61c1867f0e055bce33986f9061208a415346078c0e053aa3ec0a528f946568ca8250ade3192416b4763830e1d8c8dd56ef9e323bd42048f00addb155c29f8a16add740ec81084131c2d5ba632586470e055b9e8f494ce961303548f64b078c8218fc38147998b5219c2165c63702420b2c3cc8480960b489c35885e506b111de2b6856b0ade2c1c584847716095b9633d86790b2d51161079444adc71a24abe56e18cfa1a3aa22d44501ed566e15e9680aaab1c6caaa46a38d4e1a8c3788c150cd619a4acd83cb24795b7e1158e7cadbb19ac60a56db8de61c5c31446d38e261b4ab6cc66318295b5e26883b880f719f427f407980f6000403c491f923e297449682b11509594e81e84b7202552e6a5c9652adab16fc38156d384de49cab18cbb12c61247eb6982bd0566247ab69ca53056a249ab68c02925c2016c15349d989d2276427056cf86ca0dac59b56cda88a03d224bc643092d5a9eb539142ad4b5a94806903d09923aaa9a9c46126a5543e1b5870b2a1e5092b65c5e107ed5b2633596c78abe1b6ab62cd77081e35c2ae7d5cf23f955f60b892f123ee540cabe56c38dce1bc434756c1a32e3feab5fc6f30dce18a2b5ec7530c4d053e38c862e8293053c0028148ab2b014c30e859b04ca5652b5dc1d908755ae64f889fb056627d2b5bc11d0236418a7a3c26304b23d1aa6fd4df2a1615a291ac3ab24695ad64fa8a8706ce29e2b48c29f2d21572e386870916c95036016940ca3ff16848ff528d80624a32981c1c72605570e33f95caab171a04ae153618bfe4d82a71c02f29c54d0e3539342aaf31a24ac555038b86) (q (ReplayFast.packedGroup 6 0x20045d58055294a142c0098291027205d40584d8387be1094209905f084e41946418b991b0a107c830851f09ee360494b8d8307fa0fdc00b846d0115360e21283df1732361427b8d811906104c82f841f20c2109c832851f090604b41ec90670b16164424f92f12556356679e871f97563f5227bcd85084a107c1ef90611732320c21390650826417c035871f20c6147c241812d07c610fc1fc83f70146164427b81fc8e3f10941ef90671b060f7c2128d5920d60e9c23a802b20ce107c830841320be51fc21f8f93196a087c0488f3d04be01446c5871f2d6e36226c5c73300ee05ec6c4d30f1d6d35661d38475084a0f7c833859b083e4184209905f0c6a356482e947f087e3e4c65a8f3d0b6a097c62591ea996b32d49714d59884a0f7c6ac9066815712a40554d8587be10947ea841f20c20794209905f20ce2eac79e8d8508e211ac8f9931d1b12362c9718eb9a91a09a48fe4d89a5ca540c12683e30b1636241fd4d8587be10947ea906717563cf430e859b084e419420f906103fe104c82f8d8504a6362c1ec947f1b023e4c0738eb90ba53aee13490469d731764048802b104e20bc415877b0e761d1441a929100f202c42fa817b2b99362e13583e297570f7c212861d0b36107c830842720ca104c82f82590b6a1734413877b0e425b6c7c980a528fe2eac82e4d859faa078c9728d8507b2041c82e8d8b0a3e418c27d84ed12de2a5405782b71486085c5ae4d8b903a362600b808a9b0b419c7ea8d8107c64c14073826528fe10fc9719503125a47dcb1e9330975748141e084ed08622eac831478f899a5d5a160c77d0f1e0b026c1d05d1ab317547ea4cbf8f0e173a5dbc28f14b920761fe857f29c11756015974a8a47178429183fc8aff51f498d83f88907028422183f887bf120c1ef84270afe3b0475f859b0baa3af400896351d8517561ef84272d3e3afa2bfc483084e4764a089097212a1684008908f0787134ca97401189da16cc1d184a70c6a2edc008800b07861f6439087d7104a209c40e85e90cad120e1ef842709060f5475c941120e5120e20f842707be421ca088eba87bf107c24183df21120f5483a43df884e104c20f952f07be120c2bf811d074e023425080310b3617541ed83d51b0641dc836817b014a2f7c7ca82ef043e49cc824825304d23f5c79f85b500a20a3c39145d58b36109c209841f2a5e0f7c241857f094200c4054908720f241bc26b80a501420f5c8468f991b0e05ec5ef82ef24e6412c1348fd90c5604347a082a10ba915fe2bf84cb2eba421a2bfd07107aa4212241d52f094200c420f8483099615fc65f8d59210a0f6c83d8d889ab304745dbc6350b66168427684810fea1fcc3928bb6997f4244055908907b636322bfd52f0906132c26b84a1083e423484980ab07b6363a241d52f083e109c8438483212e13446c5857f211d120e213841f1b16109c1ef8017006216ac84a817b197d0f7ea978031083e109c241858507be356426584d1210e425c0bd83d52a9241ca6accd591b0a41f41ea9070a0fb35646c283df0062424483dd74b1fb536161ef952f084e41ec2bf40ab82f604741d38031015515fe0bd811d074e128401883d520ee02ae02984ed1b0a15fc2be83c30fba1d6439e8013028e02ac0395077a0e6135c83b507b87be54bc250928d0c6a0f548288d8582f60474018805309da1204baf87fa9ab30f7c03584830b221614a9784a100620ea420f8413084e02a48439079210a135c2f2908d1f3216840bd908917be0bbc939904b04d23f64907862b021a3d042eac0e70c3a0a3c49e43df89061754a9784a1083e104c2138d8b09ae132c6ac8d8720f2421484683d70bca0e9c08e85a10c6a4224837924f07bd3566a978427083e120c6c584cb09ae1754250841307b636246c28d8f074e04742f285a10c6a0f546ac8d83043e36341efc4ed0b660f7a6c5d08707b6362a241d52f083e104c21384832eb60f6c83d8d8b0996362283dc4270826107c241975b2ec654bc018907d09ae132c83d909302f60fec21f9071009232fc848507d884e104c20f84832eb65d8ca97907d211e0fec2689761087e41cc0bd80312a93012484a8cbfaa92524a241d52f0942107c2098427023a120c83e908707fa0fec1ed850d086210fc6c5907300a613b4b8a4483823a54bc250841f0826135c2418cbf07b60f546c78d851b1a360c31a83fb0b6613b42189759090132fe6c39079211a0f5c1fe83fb211241bc28684310b6613b4bac9740890754bc26b811d094200c420f8413090641e465f908c890754bc26b811d0942104c21397672eca18d408e84ed09061204a4c947aaecf0f54a9784a109ae0474018841320da41dc65fc3fd02f61434ba087fb24e61d6439e8253197d5d96029908307fa0fec276850d08625c56b8a847eaec70ed4a975759aeb21fd2bb0d08327d6425abafc7590e7a051c0578072aebb0f54839575ba10e41e49f5908489070f5484a907f20ea4fac1fd83fd00a64244218850d023a13b4b8a8482aeb31f5c1de57578c865d5628f849caea7443c26490dea6674ccc07941b5830e0d9c0da57278b0a5c9aba8c2bd128d5d16ba2892f057a2a1aba2c2b90576258ab92c4dd02ad5b6e14794a4ac6b135ca974a23834e28365068a2b2cca288aac9c28f2a654e6628f91bc900f0b1c82247ed8ada) (ReplayFast.packedGroup 6 0x62c8d38e950112511c4c6935d253a575ca59810f014e27c40ff821907d2294c387850714b20f1433e8a552dba06bc22e8a5f14b6153c0c4869d0a353a5601d808b0c5609bc8d88e9511ee5334b7f89ad08d217c48b94e9582fa55cc94180b50515332e1ec85c90756017401d802903160f5c3bc8bb1234e295c13789a7236205f40ac95729763029404d8e448ef34b8413d82a084ab332c12a8e768b9317241d5805d007600a41ec862b03160f5c3bc8bb11d2a095666582551cd13a5604d9561013a29746c18fc297630f5c1ec818b0756017401d80290b921de41378bb1013a360c741d64f2259360e20b8e82976f0a3c74a4bb19762360c85c4bb18c562edc79e83ab19f655c49f18bb09e7b18ac5db8225075600a467d8f3d2af255c49f18f41aa0a533279ed2811e7a1a5c8d9962b0a0e533279ec3ab0df216fcb7283d305060fcc2f34cfb8e360e625dbc90912920c9c198895112c219fcb9547798c5645cc5db826f21a61de47bd809b016a558434c91111f9e3c7414782eb15492ede7bd892d01d639dc04d9561176e3f3a2e4c3ab00ba0f641eb85c926ba1de66658e768b930eac01d808900ba00a41ec862b03160f5c9ae8e45014a4c0452e8fc304ab332c20b8e4c83170f5c7a083d904a64cb42cc85a9031609541318259170a1de47b78f711e9218747ba8e85006a0ecc3e587cd0e4a20d42e4857b2df23d423bcc25504b22e14131818b04a64cb42d4859907ae3d0431087791e963dfc7ba8e89006a0ecc3e787cb104a1c942e4857d0cba0bc47ab4779882e062a12ac18b07b209547bd84171ed909561ec877919f609548638253265a16a48ba91730316160c01d805d01161e8c78490ff1b031af417892ee8f470eac7ae477984aa062c3bc841704a64cb42c1803b07b201741d58d811a263d8a3bcc18b04a64cb42d485850b320f5c7a0805d0756105c78e9189006a0ecc3e487f30832100420a8e7722c2460c04e970727d60ff408a917d0a1a5d020c5c253265a16a42c283d71e820f643158b990ef2062c12a8259217244b48a0861f1eea3bcc3d1802321c20bc458894d11d07101489147a384a60f641eb8b990316096412a90b9228244b430f8f75265a1de42c3803b00ba0eac014808d0f460b6c1a1827f1f5e176413b877b10665be487047a39de64504896861f0c56419c1748ccb1c9a0a24ab08faf051e2a920c5c3d704a64cb43bc8b990b523d0401d83d90c5601741d58f5b1ebe3d847a38f75031600a4202841f1eb202746fa418b9d06098c30f818b09ca2c441788f4c8a3b107c6fa418b822a11d40998f3d291e126431b82e9108a2c440898489091a0b342028b15163250f40c586a10a3a20143d14f75a65a160c01d83d900ba0eac7b1c08b1ebb3d7409481250246049c62fcbab07a6317c10c83410cfe0c7a7aed283288e4a727a0c03b04a6128499685a91e821de47b192dd094e519c7ae4f638942096425384c1226a519c77947798b521de412c8f629e83128425e8f41094a12fc7ba94671d153d0625082591e8212940ac812922fd3d0625f8f1e9e7f0eac151931b05420a4437c961d09264b82760d6a3157a0abc5ab4ebf9d7e0ab4155895c9d7f2af415b89389d7b15a42b38ebb8a3e139275bd42f0ad1362e4d28507157d3626b09856685231644148485790ae362415682ab12c1362649e82b71585361606980cd07f5124e1d583cb02d613f424985969b07431c20c8e329b03434c12c8f4a939f33e44e74c07868a301c13b4d5980ba0eac9d7950b011505c61f9883a81e30f64078862b160103c6078932d0b521a540b889b281e326cc0788507078a2bf2302c6052c3931fe28489b297eb19f434b47f18e261b543a7c6f11829181e3158b0105760abc4a28607154103c63a780f113651d3e1dd806b15f20f6404489b3128a083422f874f0fe2141c57e47f1818a117c10692810cfa570ca7c869715c22c0438287130bf230648f78b030fe214d429d854725e62bfcae98afa8e9f25140628aa126c21fc43a780f72c621faea7c85f78df2053a21ec0d1054d03c6190820d077601ac57c833d15c20584283850915fa2bec33e96dd07b2022458189450e12117c062843d0fd61fc43f3875b0e9e20340c180f117ea15d49c0813701522bfc29a8a0f19d206ba21ec0c5183210f458085f7029d2eae33e84fc8fbb081c29e85748c0f181c580808913661f740b8c17106811f764d980890a121a5457d866d265905c6106870d0cfe141c2848afd15f605c427e92f127b65c7c23a83bb15fe2be4b6e845d0bf22c0ca1f853b0d3a20348f7880303b21462303c4710c0d1e16b9896e08e8f119ca04471fa5f60522292c6892b590f7e28f9642852309f4907417585220f7c21281751fa913de2da94f482eb10941ef81751062094c83383bd8b3618742e9429187be1094833842507be05d4129873d052236047ea80e7175601e479e81811d750a460ba842507be419c1358d5882eb0f7c212841f20c213dc6c083d920ba419c0ba906305223cf42cd801115d241aa148c42507be1c7c8334175884a0f7c833841f20c213dc6c083d920ba16cc1d18d8518fe2e64641842720ca104c82f851f28fa120c7c9812d043e02446c1818503d6028c29283f90b2210c4959849d093e3adc25084eb25e200c41de92bf0fba1f6479e87850e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x4fccaf78a58988b246c1588a0697ef04cc8fb4bb183ca1bac8f64b45881642f252cd1f30545147628e8a5906560c9c5804b3392120adc4ea4b2b91ea265415e899a964f122452dc16b175527a634b87130ce1270e28494cc82e3035c0b847638cc619a42cb460788ca25222dfc5bf0c4255d22dfd12d0c3e4502078c4690ebd028638d8cd680bb4cb42d48694800f028434a800701125182003c0a100760f6402e860704d6001c3b189c3236216fc07889e902fa55cc09181291756294c1c48507164d03c601d80a107b2270c8d887630c0e017413586950b5218ac1d594cd1e7e0a4413c96e514a61a5c1c4871301e21de64eb8365138916fe8d880230c560eacabc877926c6049c2df957307a605f49f994cc93871d8c303826b000e028401d83d900ba1a544e1816b175619f432184890d2e1c4c3cc4a5993720c8c4ea49e9864e0cac07849c38c561a542d483ab14464fcc79f82912ae20f4c13c96e50b1a1a5c9ef871305ae270c5ae89e9162a0cc452c49c38a0e26e448489d51392270c4f7821128a929665ae8b33162a2d14163835d2089288ea6687a38a0e24ea3b1c0a119f51a2637483988c0f00ec52d4499856e29ba248d1b9054d028602e803b04de0284045418b92d6062c548434f869e3b6425e8ee8869f12fc26090e483ff4fcc8f9418b856e2d5a087c2bb057a2a02050c18b14aa09bc3d191b906260284344933081431e8c137969107b2062c2e1956714b200ec1eb805d075609f413d93e301424b8c2488cb4814300ec0c5805d0f4609bcb4883ab27c649341ec85c32ace2964a59918b04e60344087821503fe46e451180a105ee0c4c52a83d7078a181c09483210c56305434784990e0a28a45d88763137227bc4e489d5069e57723b1c507162a2dd409f854f0ec5181e1398a550c5604d409b8157182a137c29a860714522cac5d8c9891487141c5214b2b8ec62dd428389ee8ec71d8c5a285071391181e15c8a530c0e59945068aeb86de2cfa52cc05d0b86497c068838500760eac08095ed03fa00a40988cb505124c6a511d26b24c60a243759330814309bc3d191b90626062c52a803b07b218ac1eb805d07564cb42c29349182a1a3c37593e326624d3c1448a5915d6294c51180a095d7338c506836d2d69294e8cb961a944709bc1ec862b2d351266ab9849914a6288c8cb90fe8933188430e91770932422a52cc023078a47dc248c49107fe39123d1c18b01a22954aa882a68d131bac347418b84de4cb4137803b00ba022c2c1826f2a06001c011818b14aa00ec1ec862b07ae01741d58e6d2d3a0d043448383238219fcb5c87a3063e04cc28484e5152229a409f95728d13062c1ec862b000e2964137932d0b0a160c52a80230032017434482872692022a344c3d90c56062c02e86890dd21bac151891f26da0d04abe83d28d1301741ec8aeb26da0d041e986890d1d2bae003801914b701740454a5980ba0eac00c93af04de4cb42c18a5925d2296c14480b906b2247c52ec6f30545296e1c0805d075600649d7828b1ab209e40948123024e317c48f4a5980321b9c8ce9421024e0a246ac4779804600649ad451d95d6270c1988b2a87bf3bdc25c8ef0814302244cd40078142147420b800684ab16fc33e83d2800f0954050861d031614742cf85d3000e128441391d50ef60eac02e803b00520f641eb84a5097e12dc1ef8779013629642e48e9329023f0252cce8529023daa3bcce45084a399c3c78e6487bf147412a80a10c3a062c2cf85d3000e12f441391d50ef60f641eb8f710b923f1c52c8cce800f20bc3e8882723aa02841d5805d007600a412a851d0b3e062c1ec84250766102c1ef92211cb2001c052828f1c010f7e1d5805d007600a4b83809b1eca3ed4147800681430eac02e803b0052095428e859f03160f640508f6f0b6a173c413882f0ef61f441ef859f1cd600cc20683b322ae311425084a5097a45a4bab917687bf5c1c04d91570a223f12050c3ab00ba147405084191bfa5c1cb4940a184aa18841d5805d007600a428e83d90c56062c1eb841901425c1c04d86210b3e16d42e6882f0fa2209c8ea8401082a3ef48af828f000e0ecc25284bf22b64c0c78040a18b3e16d42e6882f0fa2209c8ea8e45188a02940508e0505420a3c52e800704de0ecc71a84a1094a2fdc73883df1c4914761ec83d700ba0eac28e87791f62296401d8bb100511de61eb851d1ec20a3c12a83d9225e1884315818b00ba0eac01d802914b6393c075877914ba022449e4a5b875601741eb8f610b6a5c1c89285d12ab6209a52cc05d075600dcb8245c9851e1764642800904e9147612a818b0c3a166c28e85b50b9a209c3bd83d907ae01741d5803b0052023452c97070136478c665840514b61722665d11d0a223eaa52cc61d0b3616d42e688270ef6296472396db17623eaa52cc08d14b22ec60528e4494b318742cd85b50b9a209c3bd8a59083e37fc52dc28f04e929662ec841f1bfd14761ec83d700ba0eac7ad84051eb25c1c28e4a5584de51822e4c03700ba0eacb83802901363ea212ac3d907ae172452a8255013a2964741917294b3027452c8d832281296604e8017094212fc0ac8d831e39295602e83ab2899294e73b861f1cd1172602e83ab007600a43bc83d90756017401d802907ae2ec466583d90b920eac02e803b0052) (ReplayFast.packedGroup 6 0x3e4c28388c111a223c41b186c88ffb0eac1d790452142429c94984ed024218f43fe848091573e4c28dc5950b12164c2c788050a35228e38782b30c4913be1d483ab075e228c45584ef082622cc72448a387560ebc45688a3081a39c42768e56916713b472144ef87520eac1d683af09dd22ae212840b115522b61d483ab075e44dc276911a91570eac1d683af1ca613b472d46c9841a1c2429a83ad075e04fcadd88ef26be23440c3869f0ebe1b2420f93e4914f16542c485930b1e157c28d48a580de33b2451c3ab075a0ebc8ad84ed229122661d583af1db613b477048058a0622623f4c5950b12164c2c7851b91da142444d44efa23e13b488b40e381c610341d483ab075e437427690d6886f02bc60d40e387560eb41d790e709da43ca065c5950b12164c2c7889b07d61164065888301c61c442ba851b101a1b843f38803086e13b428b40cb87d60df49cb85ff01961fa49f6880509de145a44ccf7111311b1e34e870b0d8d2276283889c912f16542c485930b1e226c47788f10d3a543a449c3232a21222e33f83188f2f0484166c345059a1e5c93a488183220d4a43ac0c510ea22ec7cc88b290f3308c51548758186032c435815f117521ce0b2846926f521be012801b298921a633f8c808f631bc437386928ec316e4b33475d8d221cae37886d48cef14e49d4415f87560eb40af45018cd61b6a1f0c3a907560f720d8c8930a0e23820afc46d2c29038e0718e6d1172038c7368f9911ae0f840af845d263e23920afc0e302be06c473688a7075e0eb41f0935f11c60624473869d0e120dbc103855511ba150c96993f9026e11c632992c487c3038c0af81b11cda233c47388a71f3257a43af41b181c64eb40d841d7846e089a0d8cf9911ae11640af88a70a9a038c1f088cf030e081c1d483ad08e2480c72288e5015217e4386974303ae203c471923f115a156446e81b1112511c67cc88d708b2057c453854d01c60f84467820708e223942fc870d2e86203c91f81d711c622b42ac88dd24da22e21f0c0d10b2a009c2c4801b04f20a849688227046e0b620afc0e301a23e641d6815f11ae02e49a49379119e0f849a188e31eea14d49b38803101a11c44728893041a5d0a1f0c0e302be140447188e707c223943838f9911ae17e40689379119e4d2422b80b91eea14d40eb450181c6085406883850b1e0eb41d7856b295e064c0fe86f326ea0a9cab3928087c3038c238934882bf162400d87610b1e0344931960925361bac55a82a681c70f8482380e302be34443d8833f0a023f1c45588a30a6a499440887a5287207944408161064e5bccb9541b3841201bc44b415f81c6057c1f04167a38a204c2ba41638e360e720afc58902be006c3b0415f9a222292071c3e1208e140429a8f9907560ebc101867726fa059c071886f10d2232445a88c7018a0d9409f8379030e06cc3ae872b02be058c27d88ca90df162400d88cd0ec3214411340e382ce4df42808f9901c50dee2838f9311d1038e013859505ee0b740d0837b01c6234a1bdc161040614d41bd88b706de04fc1938761015e06da3b0c7610eb6060c035967686f705841bd82030a6a061c1b3962711760314395875d2865059e2808f9902ce031444a41678a02059c445886990a21ec62c4801b044d059e9be8167030e22320b3d37d06f6080c450888d02ce077c3d89443058e22220b3c5950b12164c2c783ab075e057c0b384fb11351a86460875f11a119de1f0871725f20684012801b017a3e641d483ad08e63912280c5010e3a21e2280cd1110d2081c7cc88730a6a17e4386845d0aea205438d83ab075e4df443783790d42208c3398cd7073a21b40f186770a0221d2350c3ad075e1a6c34f86a110f621dc38b95b90a65411e1f08d11208d412e10b94388737085c1cd50498816454a823c025003602f47ba4fd78dce0e72462c507110122b61d683af29c91c7638e92f881c7231416388ad004e006c450815502c204fc19380e31d350f861f08fc78e324be2438c2730f6515560a286550aa90f8647288711f32235c2fc8461018a0ea41d583ad08e608443868fc71fae239c2a58e4501520f827ebcf9911ae0ebc614941711c6233c29c81d69f8f1c34438821108c203141d483ab114e153405783e187c2471a470cf9311c13f161b3944e9f8702bc8e44f998c220eac1d680dd08a93e560f581e303993e4e33e95c89eff064c9fa4f7587520eb44314f718a0e3dc433e88ec9ee3141cae488ec9ecb03748c9439f867619fc18d81e3073d3d8e2c1858d178d3d7623185f10c45308e1b68a0c945728345158c228f5f46ec3d795889e932bd45808b1d06c25662293c7030a4e3d227acc3672bcd3d2e10c839e9e935ba424e4f4783325892689cf0d096645aa5eacd13084a2f5279fc5390a9a151451d4cf3884a10346794f3d8d1e295434b4e958a9e081c9a24e938a9615145494e839d062992742ca552ae129ce198832714e53a0e53782b3149939961d583cb29922eaa06fd5ed01bd3966532892105622932700c98d056a23d224cce0109312cae59582bb057223fa702c6430ce11266580849912913806700894505762992700c2b9057a24826ffc977056e2d926acc2b912b9338ead58989028a26e2599cb3313352d7e4eb850716bd333e33f9448999719fc642c7130d2d317e2288cb494b3)) (q (ReplayFast.packedGroup 6 0x2f6a847c54b06ed422629c9742a10f23bc6675085802e499a83ec037279941ee3858557015e06e283cc54b2b31301ea8192f0822718dc2d086bd0bb2197c422877b0226301a83bd47b04ce0eaa83ac2ef02f22f7a72bce5702d613ea839c7cf0f96209439291dea0e317ec6ac506f884e4042836c4652041150e0c48542a0c75b843738d0aa0bf084407a505d8e1a1892828c4d707cd411e2139408886f153421b5045856a17ec1088d58a043152c9944ce180ca33827ebc70d266d3e662a597429f2743dc207910a9eff0ff42f086d89eeb036c0144f7188c6565a2aac69f0aa93d8e05d80b511a53d7632195912545398e234821125a9395e27c92f10d020b62160c2c1294917fe35386d4853717fc14d41b18a7e17e40d84e538e0e17c4a054e518df21bac3484e4384d253f41134d598a963d723b0d5690ec1075e32285a909e20b5c00c81d68ba3188407780790e7a20c42bbc5d30aee174268bc02d292133fe2dd96d48ec70cbcacb401b80361d8a66bc01b1ec5333e00d93f68523006c148478580361e12663c01b2e61320600d97228d57006c35543f580360fd25e3c01b178d066e00d819a987b006c61e4c3980365b42616c01b275d1a8e00d86a29847006cb724c1d80364d8a5d7c01b2ded2cce00d93b48107006c0414b2b80364eca584c01b183928ae00d93e2923f006ca2348f180364e52477c01b252923b600d93b691d7006c9e748e980364d72473c01b259d239600d920e8dbb006c36e48e3803649820e9c01b03a5238600d923c91bb006c8e048d7803646fa469c01b238500a600d80288b2f006c2cb48d1a3e615fcb578b0891771c1c45d480589722012451c5fb114521e61c38878919f0db461c48cd88ae331a465c6a726452326107959a918f19e4b6c48c58e22572a0b8c60902e1230600d92e08e5b0abc39648bb856a49e245cc3b12d2922de91d97168373082c0dc48b58d064842459c2012b0522b623295ae91570d74b3248a981b6578a453d31b2b012286069883a913f1574b8e459588ca16522a1c543281d22761ae8323100d226ea0c85748aab061c2aa4899842e4eaa44bc6eb277122562a79328804b083c01248938a9e33fa446c463111315349944883841201bc0c1487b86a607847eb83548dbf1b7c25284a91d8d1b7e76784bf21691b3633f83408d971b3436f86ca90ef07fcaa248758c2257ba3a7c66b0e9d21be0e3809d26a921b602985b904ae55022f4c21d0b6a17a440d485b806a216a435c469128d21a633d85c490cf00d408e885baa360eca42bc4652435201625e84a72265128e25c84b7094644e23fec36716051fa6103854d08ca02bc8e3479790ae247a364c5330a5a1a9c2b446c78d8e0dac1b48a3e8d8f2c4c1b68a128317384480384252049043e0c5810f1ab224a2361cb2b16651a8600d86650cda4e5233bc33f2dfd16562a283768b271c64347458f90124da431c4589a3ae49d228dc67f063911c610a929e88bb40ec8f2902088774a6caaa80bc87c345947319127082639421d7cc2d21f2438c204910c875b116433b43aba3d2336a1d4c59f25fe16cc965437b842a02e4b5041b18fde1ee422d83eb2d764cfa0afc36725b5032e361880e80373e4c00d4027a31a3bc42549132804b17e421d402189463bba00dc01b07520eac1d7851b09be194c01085072ce619ac7bf88a11112227429d87091a2206c4109836b0d8e216c40a97290ae9008600d83af0752146c26f86532ce619ac7bf88f1118223bc29d88971a2206c200dc01b1f2611c40138507004a057c01080cb1cda06c2065cf9308e2141c44f845d0a6a084cb7d880f247e009c05483ad075e02e44628baf111a4d7c44e81890195009644f80a90a6a0f844338c1b08e63e64441402186f6225200dcf9308e2201401380a90a6a00941d4801b07560f8c1ee806b08ae040c437846b017a008496281c50abe156ca1c8653036221a42c48711041e15d48e38819018a21d43e288eb11920c8ca2b458990f621ac43b889310d913be7f38fe908163fc2238c4710362162438b84ef004e009400d9263017916262778027004a006c05e88f109de22a41d683af02be23a42b3845926be1a82277c027038a11c40d883a907561c6c918833f07c60f74081802088e3009c23881c709de1fa429a855b258a2304329889689df229c238c8a90b26163c2c485951136082c01380a90a6a1c440dc88c081c718f43cb4027804e13bc2c4801b044e3e4c45585950b260ea42c783ab1182226c454855f11e20f8c1ee826f08ae4a6cad981b0804f038c1d783ad0b2a009c16d935f05b2162400d822711560cf466781a11f2622ac01383a907564a0c962865308e2141c44e88a111125ca49fc44718b2a16242c9858f11821b2444d40e383423e4c455802701c64a0c96286530cd611c428388c10d9323c41b786c888e3009c0d092830b2a16242c9858f07560ebc44d8889115a2264170905309da4142071c0e31f2622ac459847111e2141c4504471915612847c988b50342009c1b787fd0a0e4a0c23886c8916b2304283888891671c4c3358d16915b0684013928311124b141b7866b11411ff62c4801b044e0ea41d587fd04de0f8a071c20703423e4c45585350b2a009c2c485930b1e4a0c96286530cd622b444d8889111a22841b181870e121a7c07193e4915b) (q (ReplayFast.packedGroup 6 0x4c318456b802647c223dc0130e0507f600981fc88ef140c4e843ed87da14242838a8c87db265c281899887170db4acc40118b3a0042009d1f90026295467241f782f607a62d28bf08297169496340138df6052c37680130d25031e28189b68027189c4f3862f2a96052c0098753071632740f481f709ae326c5c18b9b199a05f45be825d018e5d320fbc14b071607a44f3862f03ee2fcc64d41f782960e2c0f481f713ce18bcaa583ed2a5e33321f6c75304be0e2c0bc80c7005a01dc39c875500262df20fbc14b071607a44f3876f0c5d07a63a989e70c5e552c0f4859f04be07da0fdc73d1a2d07a601a801317262e84a69966316f9052e23d82530c4e0e2c0a581e9006a167c0fd84a113bd07ee4f3862f23f2552c23d8253071609a41f681e90ada189c0fd86ff054e004c2b5856f174212cc23b8b0f15460a3c5c486d707d62e7a2b7c59f006a42822b6c3b1212507a64f3862f03d22fcc8fc41e988f631740fd86ff04d20a9c1f6862700261bb40f48629179e2a941478289187d07a65cd8bc90c4e004c37f81fb0dda07a40848c5d0c522f3c073894888f7189c1c58c9d24e615bc2cf8b8308f615b41d9456f8c4e004c37686fb173605ec4c7868f04be5af22b6d3d724e615b42b7873f1a060fb239fc62702962dec94c47238c660b6a219c61d2a810bce2198b8683ef189c063814b071607c665f8d1680272f2c4f3862f002607c4aa5951d192907c600981f71796279c31781f1192a321c52a8b910c4e5af41798bf319051bd630e8a2885e7097c0a58c9d17962fa4016859f096621845fe8c5283e30bccaa1801303ee15bc0f8826f14aa49cc9968bdd0b0a346c91c891c83e31bd40f882f306b2004c4f3862f0e4647e4615828a8e47189c0a581f7193a1c8c6848bdd189e2eb466e8c03074e01044308e431a361f2461891d51896097ca09863305ee0b5a391c1f70c8a0c762d4831c85e70bcc00981f7193a1bb40f481f105120724313838b02961c8c3228a550b525af439f8253073a1db45de8b8117a200b46828bc90b3e12cc5fe88608edb07ec0fb81e914aa0a2408486d70eda2e7c4f3862f081a1dbe5f98b9a8edb5af411481fb0dfe0a9c36b876d2a7631823b6c38b034e1bfc37680e7121e2454159862912351cfe10e82290716189c36b86ff03f61bb40f49273044e2e0c00c82d90c520e7408482a705ee1e5c5c68c65177a31840638d07074e0474ad0472385121b5c13981f7173a2f743918bad04de49cc5d44723834e00c40498d09023a0e9c0fb80c70e4609a46188c75043a1cfa391d2732a710bce64e8cb317de0e9c08e876d05122f1436b8caf012607dc64e8bef0026330452a8b97005a2f2c66f82f30f3a1e8437f81fb0dda15b40f486272d7a052c063825f043a1c8c394828d0eee504c9f8862918b20e74084893a8edb004c66085a90c8a07dc37a81f106b20c7627882d700320cf4113401387160bc43b68bc5051230ec10f856b0ada327418e94ff07160bc43b68bc51966047431a83a70c4e16740a58c790ede2f0c5cb802d018e004c04a8bd7195d2f0e2b5856d03ee327418e94ff07160bc465984b50c6a0e9c313826f24e64cb46558583075254c4656476d8ad615b40fb8c9d063a53fc1c582f11966047431a83a70c4e16740a58031178630ec10f809118f21db439480c7172e09bc9398cab084a32f263cc5d919792f0e2b5856d03ee327418e94ff071600c41788cb3023a18d41d386270b3a052c36b8caf01262f0c655927317c209bc1f68cbd172e08740288ca897870e2c17886d7081a32ba18ecbcb18fa0bc45f441f799be07dc6538c9905e20e2a0fbccdf179631e432286fb03ee5af4114831d05ae1bd40f883590dae0a2464f8ca308262f0a5e5cbcb05ca0e2a5e5c2c519be279c31786f503e20e2c1748c9906ae3304aa58a5519662e5c01686272d7a052c12f8051179612a403b87330e7a47543e9941310c20b1c65584d7138d42860a58bfd2819424e3138b8d18ba01442cf940d24aa345a682c9e717e618ba67bd4cd028652e2160c28f0c3a0b0267ac01527dd33ae02284db278d339e47d832311fd337e1908ce497e30ba49754b8397e200d40178b8297e32fc40168b9a99b3095cab14cd589da2e1ca4c9474999300e40aa4c7180ee2ffe96681468e3f00d438f4bcf99b2187462e4b8789da481248ecb8719b9246648e853b12312f2e0bd8b969753337468d8b87881633da5bdc25904be2e32520cbdb0eed279e5208bcb0812103c3138bff170e2dec66c974907aa2ea4673952318e209944f38d1b0b3a2f3c66d4bdb8e76345a4f3cba90ada15aca96838b1a0a55340bd84ed13cd29062b5856f14820fda5e5cbdb179633d25edc62717b633d430e8c6097b72f6c5cf83db0ae233aa5edc62719922dec5ed83d519bd2f6e3138cf50b362f6a664c26518c12ffe37f86ed0c512f6e029862702962f6a063c05100a6031a5edc5cd179f20bc39d8d1707152f2e210840f19912e1e5c38bdb082233d25c3c427081e2f3a520c58b0ad615bca94924707f2424c00e952124be29045c3842717962f745e885a10022189a5c3c53517b6335409b84e29483424c29a81e903e213740e58b8717fe34145ed8ce709da06a45204b878a6a07c40f481cb084e2f2c5e884ed170d424e8498cd9084e2f22849c4210846) (ReplayFast.packedGroup 6 0x49be86490b30842431285fc40b217d49b685690a5082e427a169c2d306b149ae86790b7082e43128d9c12f03f92a3e8d98996951331bc2128bba875b29ec5478a89075a295a933c335065226fa931c6450f3149868558fe504ca364292fc0510b6a550292acd93084a3682575c4390d2d0b4e14082d306ad1ff63fe8aee915722ac575524f91a613f291ec28924ee1e620e7c55b039d457e38a8cd799ae18a4300915e9a5348f4694840b1a5d48f6212840d1b8921b67ff90eb1b5e3d4c4368fa29bcf4b246f392d909592766270812d13b148ee43c96b4a46f0a2caa38862a443152c2a68a32a4234e7470d40cb8e12032c2ba520f8cfa3212902c715194e10e466b8c950d26006a3c8c28f0f21480e08380ff03f91fb63f6847aa3f31c6466b51f18c8604d28f5c4051b6d47a61e38c80a3c71a9c23d4e3ba20238ec21290da9c6f105c20f8e36a3bf08a41258631970a18c2603cc070a491b1638586c526de50928e7c59d1805471eb7084d11755470e0e781d1007230b28e0c19b0a5927e629c854d13f146fe1ac81950c920d528ddc38311ba00a40fe812f063d1b36366868ea3672a041958a74952f2a5c283899c82e71b5c0b94a6d8a9a15144fb4a6794c6299c52683ad14d9445e0b591169a371a1468d51a7870207f28d2c01b0da929262cd825f0b6a456a29bc537149146762b5812d09c946562c583d2a327101472f4c0384be300a83ac02d20e9462e2a29328a2ef05ec4d44f4f879a00a271cc05300a23d3a70fd18b1c7107a68bb918b1c3e38dc0f48cc0a317104c8d25177a1c63b9c0f490588bff17fc2b4516b8a9a0dda8b2d0011ad6097c796438d8b3a0e328afc01b2aa1456ea6a8078a2a7167c2cd9010a293247ca805127ad1a35da670c17d030234ca66ecce119b9445e24484faa1e726542838a828917122c2b34cffab7a25ec0a2899e86b70d6c3568cfea1cf32fc78d50e5813a11523b7c76d0ede13925fbcbf723f94376611868ea1af04ac32450d38c0232ca863c50911e942f69728250a16b1dbc24d50a783ce07e40844b93ab56338c4f14b7b8e362dea3cecb930491067e787879d033d428610a81caa12718c43a9507d93ce218a839c0452bed3c3e08280fd03f93bbe1c282a323da017c1274c5d803a317275cc7130e7d29ae4c7850714d51b2e41c86ca9caf001c1ee424f8c62093a702d20d1cad131626284ac9bcf12b426492c89bcb2574481832b129d317600a8c5c8fdb1fb434285969283251447c832b1281347623b8b549a370f2c2e24b5596aa141c4e744778a1211da684c5452b31341610688fe99ff1ac42cb4ce5870a24749284ce1a51205f468e4cdf825a126a66ed2891a453336b0c8f00998337946f6840b1bcd32fe25f84c1097644fa341c6870d06165a65ec6ab033614c24b3c46312cd183e307860b1967331caa84caf8bc211ea4b3c46512cd32b6a5a869499571a2c346847a995304d44604c878302321a653c6ef0e0218a2041c08306b12e365c690ac994755c4a284c9f84de0f9a64ed5252a15326e8f98e449923324471d4c999a8e05ec7404c959ca25142648c0eb01ce36aa643c17d1a6d320eb3d8d90971b2e348884c7da91a0f8a63cc6c90ac531d61148b8503fa23743a94c678fa6060439e807898cb1c4c36a4c61849e30b446e81fc98bb007c61c4c598e2206e2629c1ed03ca0732627c1c5037e07f20fdc4bf02f6503442d87d3001607ea0b9c17303f930fe2da8f4e973f538c5cf87ca85a70b4c2cb4c3b88aa11ca618c4bd20e6538a601c0510b6a535a5fec63104a12fce093802897e31aec360900497df169c2688e0482832fbc0a088f9028a23ca0a0c141028624425f7c903128e04fc48b4be9a2da45bc30e902a97bb066c2974bd783de079c0e54bd3814e00a25e8c2810bcd2f3e0d586c11435065e0cb973b244a07cc4784bcb8b160a1a5e4c6c10d7e45da5e2c2ad056e2a825e1c8d309f5192632482d8977b1aac2984bad8d4e067a5d4d233267653fa5d0c4ed023a18d4a4d8b86833306640ca8028973f1c942bb4b9da46e5a14812840120212e6e19e93dc900f0c9c4034b9787e21abcb8c8454850b0a140cc93769727018c02f81fc8c9f04cc3278cb0892f133424b4b8d9dce36cc8778b8d0e661cf439087d3172644345cb90e32e8e5a7c8844b979b66167ca064b939b662e3439e87d3172639045cb90e3098a4bfa5cbcb8d00821ccc3908267005a05e42d5974729264424b6b9114972714d46d98b8d0e661c84133802d02f204dc05481a90846074487184bb2e8e524c4c2910909a244525c6c05304ce2e325c8c59d239d2e360bc802d00ed2e2613285b517f920fe264883f24de4fea5c1c4fd02d60562261c0390ad912b65c184ad1e2a130c77744ad895612b477b4b839e1e3c6a5c0ceb92a052dee33f95a8960f085c97a49e787f60fe42f0852e93bf07f4616856c8027004c67049d180264f324ccc01320f924760098cfe91d7004cb7840df8026037a293c0130a4d238e009972e90bf004c5e947a18026319a3cec0132bd91dbe00996e88edb004c58347538026465239fc0132de91c0e00993848dff004c64846498026192237dc013284504b6009812c8ddb004c47546dd80264e4a36bc013252d1a4e009885e8c63004c953462f80264ac2313c0130db915be00988e28adb)))) (q (q (ReplayFast.packedGroup 6 0x47d41f692bd055e33e42838acc89c302140518057000e3cf47a592f108ed0216a308084893f26441918994810b021434a449b893625e2042c0851cae028c083816283d34c8c741418d8bc6331a042c057000e0d04978867f07063cf41908e570146041c07f808500fe5b740c6932d14aa13842c384e909ca4acc24f92cb1d7a0f840c7886526460bc409f81e890cb29acb9c8f7121e513863078a2a831b0e0c011812d031a13823b7d1f310c5127e186923329fe067490140a38146017224dc98f13261d7c4ce43f7866629ca0c7ccc1199a104c2128eea8147063c05192af00ae3cf401d932d14aa022c2c3955118ba126c96d418fa10a015c003867d007650da051d461014505ce4dc85071629028e72b84e509d25544a3592af210a015c0038f3d01461c6cb70876f093e469c239852108aa079401d89d08147395c957908500ae001c79e879706824bc48d392ea80af518434a8057210a395c0518023002e0564664846d07b64cb42c2818b20de156c1fb40a3a8c22a3c1bf8057210a395c08383db019a008c630871b0d1e19e433e95e502e62194051818f093e139461e4c6180ae2a3c7a59084951f51845474c3d8ac64e32547c3410cfe395c02b9085020e00741ed8017182a30f4908867f182a13a475e818a80af318401c8e5700ae041c07f83db00fe0f649ae934f26c22a3c1bf935a951f1a549b18159024601ec547536389b641ba9b0ce5700ae03fc0838c6100fe4d749a7803918aa4d6a9aec0571cae01fc6308039020e03fc1c1935b8ad600a2630ce5707b651846305353a7d61644baa4c619cae015c08380ff010a01fc236869518c24d3e0b18340a42315a48374c61ad8655441c1867f1d72062c83783fb1d7a162c63091baa34f139427494d10a3e549a0c6c38311ba30240fe818d0acd468e8d58645137b04bc09591a705ad015e95789bd00ae34446644057a8c2015a100c5dd07f9015e72b83db2d1e468c4de83d908ae3cf4035805719f2062c01d92b90116296402c871b00f64ba41f692bd14720804908813f1d42377c2128eaea4232b944a38ced1545015e72b83d907b63cf401d932d0116161402b94d12aa230ea8d1c0a1137b26f401c808b00ae01649578cc91cae0f6c02e8a5506825544b61873f234641be9088e0d20de4032908d2110842108c70d5211a076109470b49bd80ba0d0433f8e5707b24bc419083db255e115c79e803b265a295404585850b0e5544b6180572ade11cc22a82db137a0ff40ce849b0a5e14d41bb8d1c937b5344272859107e2127a0c5d21103150c96199832f064a26f29a4ca9706d643ca25bc4b7097e3aaa9a1c4bf094a3aa2991d32305720abc55046918e261a428f1c4630a393806700899a8e2f1c5c8f152dba3ea4b6a72bd2731cae4a5275dcebb09d132be33895db0ed917762ee8caea5b70fb496d92bc996717743068cb2a6770bc48204849abde2122968d2d1006a00cc6ef5337a536159a993c46508c624b2992c21525e94c8e58082ab15492c2e22c8b0aa6430c8434a424f8e7e093a98fc66b0d294c7698e8a6f12420ad4526531da63a0ab415d8aa4a63b252415789308917122c27245e38bc6177c65552cfa59e3a82708c32f0666273a203d31d1c22101c70d4e11883e1014708531d9c26407c209902e880f101c8124b6988b22da2981cbc1084a328297fc6e126e54bee52c92faa4234bfc9084849909211ea97fc40b25fd4c06af783fb07f21abc65552cf8952402a965d2cf25960ae4b5c52ff88263832121c27d04852d56052828a951f4bfc547447788ee2d5297fcd1d07da0cd41948503138111de250847707da0ae4284932096ab4af45aa82b907d93b06760969689e713cca5552fba8fa5c84a5552cfa59e28c2933ceb7123d13ceb9084f2951f2a3c9338b25065a273a540ca7b15020d8454952eb9eca11ca25cc4b92ca530e684292af18721e5a970c27f005112e625e84b920194b765128a3f06c228b251cca390a0e2612527c2b5149d4b6696c82af057624fa96dc2af057624e296cc977055a2b7296acb0908a54b4e47782a6a5a338340188ea08ed71dac51552cfad720aac50352cbad720abc50042a5a8b6016ca2c80d10549090e1218596a5931a0c60e52af80324aba962d5030b86229a79ec4390e323cf286bc1e3039133660288cd8a0eb12d483a411385ce044a2e8c2650ba115561b2855490cf12cc43350d38c06434a7aec1f521ad20fe01a883e9ca713347ae453f8a7e394a148c58505212e5e3048b96850b035414252c388c24c9a95fc51f099616141fe80230b0e1272318c2290c6117a62cd85e89ccb399403d4bdf896a2f7a937c19126a5163e158858e99c7128467145db874a176a2e9c2670ba51dc612f8770968b49bc20b8b44a4df430c20090c8a1cf00a4169c19505a532fe25b90e687bf32fc1ef526ba4de49aa958d3a129fd439e25e90e69d7f3afc95852b389ca13a42ad849ea5632a0449482b114ad47c632291f0a54f061ca07529f865e0ccc4eb5297884240aa18dc8dd063544e62998531099615a2214c4292cde15d2262c4af098a44e294ad2951c364c947095295a52a4024212902ea52b107c20c9010853749143f3829b258609cc1f485e6a4df49bc20a841b21754a265ac836f145949e62b485670a4213925dec53309962ef2900d2010be9) (ReplayFast.packedGroup 6 0x2394247937591820a8214fc29f14554dbe799902d04be35ca6aac25904ca355253bd36f1d55293e5278a76a6e70ba482a536f9a76039c6f4536d93c6240c15e89cea6d32e2443044df89d2137c9b3c12925054d8eb1895f31ccd4526a9291492a154d86588975115f54d7605a80bb00511a6601f86992a6e04941a9535b8d324d3eb248123024a3c3a9a4d6a9056648ea558caa306ba2ac291dcafb166e0d8c5164913ac0648ecba282bb12254c8e02294a125994936134924ca60f01149e344ad8d8e1ff432584aca5fb157c0e852fbaa0e4a0c091831ea5db094419e824c99530a840f681f319514bae0f681e50391111e1f3844707c5270e4e194b8a1e75664879460f8c1e0a8a8a4c15102a6452296ed50307c54b6e7ff92d79ea636bc86f8fa32d32442a966c2a311ca0a8437c86f31182049cb3852b38c1e4ac646091ec941b49540ac88dd024e0c7a455d3a1189a0ff23bcc77906ba0dac4e5487986ca0d745af47fd8ffa283443c88aa8ffb21e43fe8a0ca513035c22a4f7588c6580a06bc0d71ee94a1e95892328dd71bac2e25285a31e13f20e1d3fb0b4a4bb2063c509018d06f60e181bd03f9495600b9482a497257448b835f12a92f4e1e48447087e2f4a899d3fd236a1934a104025947a28b448b80251469448646e831e9f5b007c68c4805a0ca3eb489980e32241128e2518804a3f747ec678521bad9e2d641ae8b42a2f715345094b4986ba2d2289fc9b113760d844d9464ba742590c3254805900a44fc252917a8c970d541a9864b2b214846ba98ee2a403064c29651bba376590a8e1d64508e546ee9d09232a36704c4b5551a7815e03ca1e0c3c11ea9463e37886f90dfa1fb24dec9bd05b1463650c8b1d06ce2bd2482c5030a122412303c4630c0d396e206842522c117862f09238975b07140df80de849712cc20584251cb5092612586310d5208a45c2824b04921e74318801d003e2eb288fca6313e60d7c53250f1ad4e4b5c78884b11de543963558532a1b3545c03c50d7882e101486c4c3d987a42a275ad4dd231d26564ca82ef05c63ad24cacee905c2416a36ec6dd132a184a648cc9101d603bc69250d59c163fec0748d6a8c271b7430950b5803242d2673cce7128143468f9828aa18752ac1454c3f8b6630fa85fd0d121aa1afc86750bbae421582858d00520061aec7ff509f8bba489a7c4d0db21e2102c8804f71812e43926b2cd53051e35927a5c0a525f53cf614787709d7b102c6cb4eb3838e4d52733d6372cd2245272bd2551a45392e2a580ca9c9300ac8e74cbf997e39242118425219d392671a84211c6137cea1093a12d95362e17382f11d6533066c58cc1084242fa6f3c1510376004c0144d8ba176433c20490c299c3084410388f293830c8c4e04cd383da01a2666c6670cde165a664c0bb016a3072660d0b7081e42c265fd0bb216e109c7144c6191160c924c6c98d11e9317e28d832498bb30e405e4c3da13e108485649958502165a4c6c9950562263261cc09d0506179a194c5a324020eca192c32506512d165a290bb2d6642ca609cd9902f63b32194c32928d93026670928496df10248124b47a50e59ac7f5465b8c3615da154c61101ba0aa2309d3890b2d096e32d861304ce096c6fd46838d060c6258ad24b13d52a3e01780728cc300bc01a8d348cb738cc691825f1be5127e33085790cb50fde966814886530fdc24f4325864a2a3c4d98329135d2a3e19a832d15c129ce8fb91b909f213ec2e0957e825f04bc1ac4a6b855e0b6a4e8c2d9241a296a2a3d44b241a5c8229bc5490a8e14da4c8c507168d106620c90e28d8f1b1c9448afa92cb1b0460940278952447c2098e488043463401384bb00410f7e65f83de919b259496e8b5906ce2cda3b0c4ed0ec10a9673388cd0549259696e836d06be2d0a4adc46512b50a96669913d083e392a0b1c45b12c90406283890280ff0834983974280bb492c5b7405983d6435a01cc19b0a6500de01c80590202058c02e83410cfe016401c80fb020201fc1528037016646ea262c61b2075022e30d8eae80b300e401b808b00b21c6c974948a80b3017401c9085006e02f40458059255e0a9452a82892d8650841a0867f098a0c7a40ecffb20623f647c48113205d0a9601c803700b6022c0808163007200dc02d808b020203ec474881d0f420a9240ec34100b600e401b808b11d2516c08080fb025a02cc0818311181220744c8927307b9264662f9502854b0a241524865a53602f2317c289054113860d591c8898f3a7c80282e91fa5131616d85872659130e01a92fc81475a7405189ab0556275223bc029055f04ac8d94107841e22ea042ce9f1fea401441f8fd280af15ac0ac40399cae00e438d80a100ae041c9a7955480af00e404292af25d2332201cc0850072015c0038f3d055e0564091807b08ed0abe72b84c5020e03fc042807f055e1a5426d94772386130a157c4c500fe395c08380ff1e7a015c0428039000e115c190946b0682277c33f92f106225b7426381e9055e4d248799079152d0abe15782ab0572486c56e42afaaee0abc6c544c78c1e10f2262cf3d00ae021401c95350f2e183c61c40859cae0f6c04244ad9bce12b426384c481470ae4b444085a8c213840428e570146041c07f80571e7a1a54b61955106820dfc38d868f0c5e19e433e843d19be)) (q (ReplayFast.packedGroup 6 0xe7681d86bd20790426a7e85ab0092452408695592a4a09a423683d509c6584487583d10432482c1ce81090dce1bac46b828b21ce50b4b7543d18b5601243fe828b23e60f42875cfff1d3e35ac0bd9428a13316ac134846d07aa43445de4531a876122c2d580490ede09a429843d185023adc9068ba916664fa41e892f08a630a2c8a495592a4a043423683d523e6584429894fd177a1ff4271827f285e3ada298c10d07aa4524a9280e129fa2ef4b618531285a3b8c88590eb1b5e4434a918e3c977b159c2658bbd22721bac37890989d6f5b0c1ab448b8ede13a4245876f05163adc0c5448b8ede09a4112822305163adc272914909164eb493392089d6f3aeca3e448b89ca4524a96848b1d6e421ca93552dac5e10f4a93d24307c2549caec5529834e393aa8ed51d02f600b43ef55279a4e05ec0c7552380625652a90c28f00aa55aaa8ec5a10b364102a8dc46d2b8d08d62da82348edf54bc14596c318ca043423694df0edd17fe2ff8562a883555c2e750bba83a42ea1f0c3e11c3e0bc40c74b6788b22d9a85bca532d81419652a946893d327a434a45258a4a51041e94bcbae422f2c8724d2980a22a3a693cd291a4d3dae92f8f6a900b42dc86f906505be2012317c2690c5d545e3548c64a79f3ab49e78d32aa173e348208fdf201e40fc75684c9022545f68bc8e6f084e45f2a61c0670051426629986f322091d0e3a181469e9b426472d8e229acf0ba48894d159ace35ea661ccc31a2a450c2d091409a2b166ca8b4433aa163d3421994c31a2a168c88844339a8e36c46ae8db30b6a10ca7a6cf4d21c5545e2ce91449b1b044c6c655119ad63cb4028950aaa1f37741788d3ea9af535c77a550b9fea35ac68a9000aa0b40fc6ec82571ef54f5637793d4a9af0bc48a24f4da1c236947a6925f1f3d531e2a594d6951f2a3c01794c69cb7396c2099122a9ff1ff470f54fd8e9e3192a7dd6dd0dab1ba437893a509b61b5270fce1f2a7d1c9e2d287268847108c7268e77084239ca211d4fb2282108c8c154fb884e109489d5189a2223c741789188a9eb07bc0f682af235553962ce8656a9c32a9c58e82b31605535e2a68a1a9617118c58554d586ee2c027c5c8e92ab1144e28980788d735b0c29846178c2e1ae2682c2131a093ca68098f851faa044c80840d783e604d406b4f239e523ce479d81131e45334e7ff903d20763f740898f8a94a329f452882b512492f162998cd300710aae5e282aaa9931c54b178628a98b097c8204e37ac5e5cda20ac4152021106671b8418a96710e42c951eba3d636f220cc4191c8152be7358f0b034e44026b3cd571ad635f40898d669dfb3ec40488e4e9a9f3bf487045fd8bfa099412c8d4e987330e4141828a9dfb450c8338faf022645026dbc42108163bf2693cdbd1b6e104c6934489804612249274e05a5e23812a4cd3bf13694ea62a5944e9a0b08446824649a7521922a48c9e70a59339667282a691c7119484746878d0e238aa41cd2104be37c258bc507162d520604a8274a8eb402425f8ea6a8b7516c85e546d807e0562a2dd5c1077151661938b2ca8af3964b24545580460b4c14346eb8dd21baa9b4c59f26d1513e29c8b629637152c29c8b1aa89b141c56b54478a9615344fe543d9b62095c7aa448b891615a29b9d27307cd443e7719373221d10a61088428a20b11ec2e286aaa0ab415488290eb19aa3d4aa19d657017939660a88626978b2f1472c42ab92422514155893092eb152c29c89748a8b15142a58b129d6b071c75a54318a1225e29fac4652c814f2661186969673298c538836114c928be5178363167137fe1678dfe963f1de41b2836b064e2c7a92fc25724bd4da601793688b9309642e44df3a3e637ca44fc193113d036e06d93c88d0b1a149fa471786fe1c5a992c0b9264921ce3868872833f04140cf4bbd8d562ef292fc61d24bd3dfe04e8f7e87530e8c1d451a58e264692362c36b0d8914de29b94faa18f431c4944d039a0609c25d8c39917620e5aa17c13300510b660a98151005104be16c812f05ad508e232964aa83305f40c08d3899c3083467048c1918223bc8f65417856a254a313c229170a189a8c7c6e9231d502e10889449f8715347e15285a49e234c94253f7a8164fda4cac9952c01503e16c82d305ad1c0e02287029fe73f947f982e71fa1502ea058eb105d64012a05c2ed05de3a7a9fbcfe51fe60bc474e42d5855e0b529fac3cb09f14fc6a6e8154a7df2ea4271444d878e183422653ed8a72153450b53e592962c7415e8b02a4af495c8f68c5301794f8e15e963ea79f097c73e53cd8a9a24429dcc17b1a4137fe8cf802898435d146ff8a9a95e72bcc6108afca5130f549448472853f08e414f53b7847228aa61dc3d518751d863b090289ffb3fdc7968ffd19aa3f4a9dad55110d1346600c8cb10b1a34629d9c47307b94ebe231846512ed4eae06b8452a7530e0416a539d84f64dd2942c6e92509217e75b84e48393217c0e45397961211ca9cac26f006d02260448036a7271a643fe538d937223e415a899ea5b34b6452f8a9b056a24ba9c2d4312c594d46472935126e93dde43d83590d5a0b622fecdd504ae3dda0b1c1630bf9379e0e08de6912f0a8444b82a2a1ab324486a5379a34246a403450e7a956029487341ff83fe52aa1fbc3f700ed4dde3708622891f) (q (ReplayFast.packedGroup 6 0x1b7636e8fe3213a187464a85ab0dba413467d905b1fc60e2484e8b0105d63b0c98a90970db61b045b241758dba33ec36e905b192a3f8c84e861d0dba41341c48b0105d605d476146dda72a363c84e909b0b361b74835927317c2094c7f18f450c3a16d4028877129ce0a3c4178f9b0e760a24a5e8e268dbb427436e8175992605d420b84211c4e42345b490968dbb416c9ca8d8f213a1b7484d859b0e3e41ac5f0875c8e3f1b7476193951b1e4274649871f2486011c05c8fe304ca1874b9c471fa13a168c36e93951b1e1c7c134875d9e8a3f8c30e877105120a3c7cd471f80825c3c14485851fc6099430e84210816425c841809d28c622ac91380bd2e7e156c61481c515024e3c54846dda13a05d471345f78a3e51f22bfc17b097e1c7a298d2430a39125e1378046885710ac1b7836d14c910ae4f9836b13e90e6e6aa8f7c86f31a7c1b38e9486e71e043db8372820330a41fe40d5a41e03541cd8c85274a14d42af8d1d042604042fb92bd0e1e46c490a87c3102a5d0a080c42b0172040490284728203321437486f906f24e942af8669085606fc33d86dd0de218fc75c940f1846035491784971ea2071c36f80b901520e6c84c84571a3a11ac17d92bd00d652642168101113910b615e9333119110ae06a8f51197e03547a8904886f31cac34843479b16581476b40d58e2603543ae42fb87c610fc1f340d58736332c33186690afe162c352940f283a1c4c36c8535064a0354b6492050a3a1c349178f5108560a2c60f8e4508ae387c0c58389085a0b7c2988aef15422b842ba8379068e17ec17d92b6885b3d3430e90811c4a1034834442b8a6a162ca07851d034202a405c80bb016a06fc0e281c71a0a2724ba18463101e1f8c85d83e9085a10ac2f78905216e3a9c7ec82eb023651d4261490593921474192848317ea31d4138806b239224146f250bb973a11cc58490998512179a2bfc66921310356331866911e203544778713245e15fc839909983a63212839c6a526c941267168fad983e0a2a3dac77b0f693d8e7b180589ea33d447d685a70cd63bc27d6cf5325fa54ba7d1c8ef2c153d4e8ec8f51ad8e54ba7a7c0892c113d06a1b8cf789123d3a5a0ccf72c611cae374872a913b2cbc44e8b409de302ec1dc4eeb8cc62f1a6dbc6a90db13626b778db71de2103c7754d1ba14e011a366d469008e1b32679c5870b063eb46584c8987d64b0a5ecc33f24090e5615c833507292f3619d8c889087210c3e1874d0fde559407a4bcba6962f1601b810c977b00dc0884b69838e4d6a4e0c5d904ed228e1599679114526de4e089b6949333cc5ec8bcc8b7316e4a904a45a25e4474207912a94871084824492ba486290c495871923f218a43008785218d290e92187190c52434c281892893933d04b1848eb825a1e3a454c47b061e23aa436c1ed01ad1e768dc879d03d601ea42fd50b2001137e93e9504821350f413282591a8d011e26f810d0172137c1f384df021a137c084815709b25b0c36983c3008e0554092852f285a54dca1d825306ae1ff485b910d1ffe442c2bb882704d20a243bd91d51ea617247d1481780ea1e1c66d44df89be0cf408480b92c120deca929559019a034c40b822505165c748f9804520e6519c85d8bcb050e15843528c6489bf04240ab84a126b633d4a9e943b2a4a09a41458045044a4a0ca8381291e96217c5e584df09b20f54a7d8eb7285a1ff482a44dfa506055cb6194fb1b12137a42fc0d1087a57e496948178dfe582406682d8898b18842624705a91a0f922ddc6f32271112e2dd844a8bff132c1dc4531841a084c4d9448b861626f2084d43b021110ce310962086b718746ea410986b64f2c245810904d2038405c8225051253f42ff87fd08663fec7968d6b200a400474f91970a6117fe9d08b0506a60d6437386f30c26159c68d93ee88670424112835b05124f2c21983590dce1bcc40b861288670d6c5298109008208941298269091602e4059828929fa10cc9de93cb0152038438284e30bfe48cc42f942d1b5e442c771817b0ba1217e921848502e615c4887470594a60c8407085350ace132c2ff960d24865b0c5d5853302e61f9442f83f11152437401487052e760e4416287bb0f5a21b40dc8a4290db490c4f789892886272242fd24316d203223f2d2432aed1dbe06780d3232a36122ffcdab22023d4476f85ff21fd10ce25080e10ede1ff421995108edf4e84b36443389420384219804b0052038442f84e725ae1234a1645ff82f629221adc7f10212041407e848b04d2094c05c8225051217fc1ea835b0ffa1dbc8018d6b20023a7ca8e8ff686b702e49d0856709c604b447496072c2248340f5955110d20d6a3b7c5ff0212010411283d501fa0a2405980b90fe2041422b848b015209a419080e10ede138c09688e92c22234c3f2886d221a187488547e5a98e152c5af94290a0e565c522476f8a6a159c26596c30ede0fa45de81eb17891dbeb0683b1248610ac3f28813118a15d22ffc109051202e43f8848b0bfe1ff49d080b92cd917fe0848289091609a4129810501fa1284070919d11d2012c219448ba876122a298c02d239d122e084848b0db654bc13480e101720a24256942725b5122e084848b017215a2245c10901721c4c2ff41098ede4524a92810d091614c4a7e909902110f4635f8bf12085) (ReplayFast.packedGroup 6 0x3cb46b5859b03a6541c25582f7226512ae80082e38b6a31020e9c1071fa640040b182691e5a16d480182891f06074c80286372c921284631803f038e02d46f38fff1fee53cc1d18c4b1089074ea4384dd0971041eb2484ab0daa02d417181d30aa21124144803f015203543138c8d0efe1bb454f8af51286041c57b46ed8dda3e023bfcb0315422c044a289b3041222ea376c36113760cac57688dd18b5189e36a82e305121dfa255c163044a0b8c36a80b5038206ec0e3855118c61bb406a803f28e647640e393c70c4e48f416f921b1fba3f542558fda8eff22043bf923c8dab0b8c8ec81c70aa2400c25ccfff08423fd2171c1d30aa2112405484b91fca400c80286d51fa60b8cb2481c70db63ffc5f8894b163a2c0c55384670e1e4d5a36ac163044a0a2401f97350daa049c0b1803f27fa0b6c45a80b52a7912e601f84b9278e12e43bf96c72a0d1dfe0938163007e1dfc9fe82db0ffa02d445a477f82c60894144803f0dab541c0dd80b5226639649c492c889730a2425c88810d3112e60b18c6309721b543fe81c70376070405a86ed9cb24e9c37682708dab1b54a2444b98aa2363c25c8af115f60d841af8b131426071c36d44b98aa2058c112877f0ffa071c77884b88eff3ad436d41d38512074c3bf964883a70a2498d828d0aa2058c1128253007e2c7c966829111ca0a8c9ba95610c86074c2c6801f024a248c1ff8a4f1f063fe479687950efa1dcca778ff7249e5872527cb1f0512058c112803f11ca16349a88a4f0ffa3bc4144803f02c60894966956105224c6c9ba812511ca1634321892307fe15442248c6788e62e7258fc1630512089401f826b02ae51b4a338ef102464c6c1f18bab25c5293e63188e10ade46944378a0d8c1641ca491c6ab0a6621bc297455182c60a2422487a327ba4c6c112803f0aa259240e381bb016a27d406a93e50efe519c778862713ce0ebc1c494590ef11dfe0e081c7007e39649d393748c4f02d40e081bb038e318c01f946700ae3bc46af455188921e8c2a896490512189c95c95710545189e0b1827102c60a248ec803f28e64c6c3138a5b1a05154635b8163051211243d193dd2636089401f92cd0472248c9c981c7037602d489989f51cb2319ca338b1f0712279c8e08af926c22bbc57f855107d61dfa491d3dd263659240e38c670a3a11cc85b4163a61e1124144970f0b0e058c8da9649038e27d436d8d1106820c946338c211fe63e0457b481d949e248a0b1c0a102c5128e987869482c7058ca2b81630cfe49cc01b8c63007e4bec05a8de707c5058e33f970f0b0649cc98784490512318c01f93c702ae51b4a3394b1141a071c091921d2636128c0b18473021e20726f2cfdf207e3e3408990409b1f3fcc16f82ed02e91126b2484491b17434ca284449838206ec21c96bf0c56318c01f946d00ae52c409187191f8e11ec22480de9aab0ac456b456fa74a4ab42b7491594624f8c48a47a3ac92355405a94cd0f461424a5c47a383e6318c01f8de700f61e8a6afccc124d6110c4f34d55816a07040dd8c63007e15ac0fe802902de288a461c2f91185332e1a28a9e98c751a438086ef0c52318c52a947698c70a245c282290dee07bc1bf803f18c6038405c9473290e47649ea852f272650b496d4c63970a4c3c1298289070646b410e803f192a31a46288c3318de16d42cd85d928e6318c1d3863d294d32565c2838107060e141bf96332c6232541478c49186a311c30e82c7167a0ac4a5f4c9587060dfc1c29633170a324c1638b8f191e322c2cd861d0ee1324e1c0838506fe2adc8cc8aae98cf42fc85790a90d7642b2620c25f23ce341a60fd121063e02dcaac42ab8556490c7414703870207840f681910e05302e2189238977b03445de4a818b5a4aaa532d32912b927d60c8913306a524160bd8bde913b54a477a4477a95a029423b485983324a823dbc7b72b7e27ca3dbc13f2bc1106620c8e3a8c9324845378c1b14990c3e374830f0c91098e9dd885884c3498413182611b61093e9409571049d1c7e2ff84cb21691b763db80e10dba3c94028871f24e63ea40178fbb0b6a097c2cf94408e3f1b740358fbb04e21b7479280e11f0e1c7c7d4802f0b3e300c30e8fbc8e3f094c62084970e3e0384a9783d509ba13447d98e911f6e00b427695a48e3f3e1c36e8f2501c23ed43108fbd0b36105c6018fa9005a227236ec9051d221b747d4871f1f76167c1348f9d04a600bc07089f50942319c1d949f582ae02e414549058e3e3e1c1348f9d02f23e84aaa875d87120bac4d9471f9f420a2c3ae80410dba3ea405c945f1f7e055c74884c90e3d1d7625086dd1f523ef42d180b90e3e3a4498795071f7e3e5c35e863705ce197c42587d129c51c7e7de80410eba1c7c7cb8cf32e1d1d767c38f9d2aaa09841c48c0a8e3f046c17286dd1f52168c39a8fbf0d7a18dc38f46dd97c21b7238fd49f0cbd1b767ce8f8704c20384a9781810eba01e474887390dba1c7c26b8fbe915706042e8489da3b23a423dbc0891abd1d7626c8fb90eba15c47da475d89ba3efc2698fb71f7616741ea8fb309da41da38fcfb90e3e06ac7d0471f9f720c840bc875d0e3e3e8406a8fbd0d8226ea3aec2eb1f411c7e0bc897c8dbb1eac3aa8179005a0bbc5be91e11f6e046c7cb9273241a094c17b833682eb426c36e817520d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6441285b922b2023487b91ff0d12458a046c041051202f47dd90f7204602342ec91ff04ea09dc8b1828f06c63d9c5be8735218116e689185a31dfe00d425f83b30f921dec0208289017a3eec87b808d0bb209dc1a1834516cd15fe35c83f5224622848aa842122ba207c77f80350b4633bc0d081bf038a43dc25f804105123eec2ec864b22c60bc435e81130afe276c83f8dc322b204cc4cc86d704d600a412983d91ece023481185b9228d192e14490f70d124564266864a8d1312fc08e86891b86295486082eb09851a260bd88668c9712fc87b86430c961a246e1817b0afe273c1ae89c68d1316a4677899914aa09ac860902311ca05f434446dd871226ca35cc3f5224622848aa842122ba207c77f84bf114245540818dc307ea448c210915d103e3bfc07085a3281a05ec3e487d31a522a3c3bd873d1ece0024025805300f2451c12985c3049a0a3414494350db90fd645091552a5e1ae477f84d922ba13748b186bb09a645641d88cef0892474c1ed83d51b86451c27683f50302430424b925a87eb010c2a683f51ea2262a35cc8a122aa54bc5b48a4322ba0f6c1ea8dc302f62dbc7a8810703261ae21fac10707ea27aa5b7c17b228e457409b84d1240245647ca84ed09f62de25b4d52f16d2290e61584cb1486458a5b4c8a122aa0f6c6e1817b005a0f548a3952f094245745b48b6f22c613448ac811d09da051c29c94eb08fd2dbe8ae865321ee1b6c1788bce93171b6c4c54b69a2ba06ac87b4b67a46641fa450cd8308ae189c20d915d11422da45b38efe96d313640e3856896cf115c31384051b06106c8ae8c2b22c65a7c521d15921ee047431a84c105e247fc422884b0fe649c424091e109da370c1eb91469143101420d915d1b06115c5b3924316d222845218eff011232940644a438172290a5b4cc2b2c5d2d9e2028d8308364574615962f08ae5c4c7a8804308ae02f4b818966948713640ab46278c4e107c8c946278c4e39a2411cbbd26110f461d383d0903f318c5b447478b3e533a1cac20b07291cbe20b8a4289130064244430f8df20c3a312c33d006d17ae0f094f48a2b30144069245052e14e460d8813107a1c343a3872f252247442f585fb08c60ad4312859b0c7208742da877d0ee6030c7318d0706fa205441186750826200c28a83a7103d065e246819690e708444394b1fa46e0a92527c381237d28de631935a93eb1a7429d851482970bbc0a546d380361b4a4f6cb2b2a4926460ec8e5c92cb1e1c68b492388c62d9a22cc46308b228da468c047068110ae2158a8714e20da44fe48bb81a24b4a40dc7c927f51e8e58488a08f2b0344478477f8cda1a522e6d2812ae2179a23cccf32659000e0018ef71e4211e42128dee88f317347908eb11e3e18743bf80031dee168c23c8c0100d6099434a8417081610847868f031e361e541d993690f963a2c3928269299e2a4477d82fb1d762344a814795894247d424ed4630a3e1644241849d19fa04b23bfc0031dee00bc2e64779a44a3202001c0030b9b17346a046d584ce06043ef40039d623c7c13286d51bde3c842cd861d000603bc78683d51df6533c413882b0e4220d414497471d323c542ec969f0bea3c6c3608ee880073c7c36a8def1e42187413284790efe24b40018efb07aa3c344558ed7051209a43bc400384ca11e430e859b2b2a533c001882710620a243bd87931d323ba44a482c306ba27023bfcf1f1e4218742cd82650efe3c341ea8efb0b66533c8ad88270e42141ca3d477f9e3e1b546f788ab1dae54bc600806b008e0ed4b8747799d32497c74546d59e3e3c842ea8efb083e0f5478644798b9a35047908eb108f237bc78f862b0baa3bec21286d488f311e47818f212caa3c8478f859b0b9a350475882650c5611e4781861507aa3beca6788270e425d1c78a840f2d3e3c6a23cc0411d623c842e68d412486185404e8f1f0c5609942cd8289017a3a6477485d908f216ac98883d508d63bec1fc94cf0ab620ac4b28f1a88f33c84921862b05123a642ec821f0082027405e8f1f0b3617346a08eb104ca10e430a8c011dee0e8401784211e3606fc0e287791df6533c37685b3104e20bc218881b0e421f441fc947b0766147c23c8f148ef3027421f801307f248e428f858b249e48a2376c59f04ca5b9ca2e45cd9d6200dc129826b1d163c8478f85b50b3618742e688270ef647542e48e99051237bc20f84251e1a0f6c77b46d587aa3bda344c9cf134e0ac4481462788264552031c779227d017e1148b852916017c0318c4e87a30884a5d439da1620f441ce455188422dba255cfed1fd210247f3444982c64e1c06c41d386724a6ca9e950706721a2418d41078a9627b206cc163044a318c083826f03a603640ab946d296206ec0e08ef1024615ac22380de81b3074c0b1810704d2089422482890c5e4c6c99188e503e60364321858d1756055c1e98ef12765074e0b1810704d20894224828903a61e8c991866511c9074e0b1810704de09a4112825303a612ac6bd903f1e7212842a8931509ba134c81d9043206e1afc2ce86351722542432b45518b6a454c8088861097320a43e544ab83a6058c083826f05120cf4b2484a118c600fc0e380b51bce44cc4fa96c907c613742698cd32d862f0c3608cf11636513c3bc835d1321074e0b1810704de09a414490032002) (ReplayFast.packedGroup 6 0x8ce2fd8298845f16ac7508585097a3abc117884b0fa2538c9fd840b1a664b4421084171d4a3aac753946307b23aa40088ea2845f08cc2d58ea1097a166475786531d3e1af424f865727ee15f431a822e846716ac75084bd0b323a6ca3882e71d3d08be754920d0c9e0bdc73e8c41272a34ca110c0371a6504ee1358036822f238436c40e58156441a046c071084e02340729635229d0396038841f011a109c1ea963522d90236038841f084e045c072808d02760f54a08916c8277109c20f811701ca0234a08914e81cb0394213813b07aa453cb4f914c8277107c213916d2d3e459a08bd17507aa4542072d28d083e03941ea90ec81cb4a3487f408d9e120f5477c407187624734024952f0942045c737813b1c4601c40469315296a37ac73c955f0b42088472a83d71a5a00b40bd80e50be208ca110c5a1024208841d38ae719aa13b43fd87f70fe637ec1658759108a0bdc8f083f51a5a17b41358a810b010236a97813b1c4601c408b8e6f094239cc20d8e6907aa0f6c72a8d2d15ce1fcc422808d29e639e209dc1171cde0ec48e6822f0be217cc1668e730276106c8ee42cdaa5e12840249315296a37ac73c811d0c6a49cc1198e5509da12043fa87d7170e37ec5f0826b1c6641d469642339c3237ac1ea83d71cd218ac0868d2d01de05ec484422f822e39bc02483b1239a08bc72a83d507ae39a4696841b1ce64c54a5a8deb1cf215fc71f422f822e39bca9784a100920ec48e6813b262a52d46f58e79023a168431a84ed09021fd43f987d7108a2e1cb458dfb05de2f84719413b822e54bc0078e73083639a41ed8d2d027602368ec8deb005a023209dce6f09da0f6c6968e732a5e128473c84e3024e49cc129813b0302541c71991fb17c251f46fd8e192c76380a09dc63509da014c09d8077000a12043fa87ff252504ee39987f30a7211f208bd52f0942134cb4f84d11bd639cc73c841b0d76168473483db1a5a00b40bd80e509a21a54939833d2419039673c8deb1c46557c07240eda57e132c1dc801700324d4a071c0191961023625084d709a239cc8be83db023a13b4696817b0a72153423f94eb028d01c631b863d1cf21344737400f801e0234207840b227610148b683d5229e0f6c6ea952f09423e4c0388f17005a05ec071917909a246142d086bd05e2039484a8e051751039608d863725cd038e029952f094204742dc4071881e10148b6840b22760f6c6ea83d5229e014ca9784a123b2134c8c291790b421af431a84ed00e2211432b40718e421fcc1df83eb08f9003e0468413080a102c0078e4d225a01c440f8ef280e3023420584131c9a101489690e102760a247d7807121720bac07285a901da1adc08b906701c644d408cc643099a19c208bc5a90082191411392810b9a55c467d8c2329f2403c09793df2c6103b685c82891f5e0104807838901da0d0c1a2906709e2008ca6e886501aa2c0a076d2750f6a0dc2072c08d0816104c7268405225a04ec34a8071a1c20a247d78041173201c46dd8a5504de450c84282cd2cc2419c0df81c508f21b5c8078f5f00520f64288813322321e0c89a87db170d01c619082891f5e025410f804119a20e94016817b061e1cd4a2f8f5f04a601448078511051e1e0c3be873b0e521dcc03881170232046c119822f01ca03b40ef85b728290c3e87082891f5e450c1669067201e15fc89a864f241a3d7c17b805104ae144414791d7045d0b36178811b0c6e0b3209dc40b08263934202912d00820e94070810301fa36ec807802d051202cc05c8faf043e025418784350e6a517c7af82a104a60144288828f0f061cec3948071027204ec4ff4435a01e438485c955502f21d72187d00f020636ec01680fd020a438402091430d7a0bc421a830f21725554607430f81fa04145cc812d21c2450c17881031b7613040bd8d4f23760c3cb6e89ba886b450c7d7821f026e43845cc90f1226a353c08e91ff055e211421a8028801f0234202800f0c4e30ac2d5969f22ea4c548b38f0909f2372c87f857f823a0bc4a4f91fe89f310142d593151e125a7c8b3811d2a5e1284615917507ae452c2768ba5108a47fc87f400f811a104c205857f1856003ca9784a109b2132c1ed83d51a7a37446ed8dbf023a13b45d2884523fe36c2007c08d0816104c2bf8043001e136463181c7269e056a007c08d0816104c2bf8c2b001e5a7c1ea8f111df213b434a8be11d5a3a1c12b8289176e567a04dd58b09f247dc5e184fb222e1ba437880990136078c4609092801f16ac007427794b6528a007c40b082615fc1ea80430bfe00b4615800f229a45440bd85a117be0bc4876400f80860ee425085ff185609dc8bf800f05e2441a007c053001e1e0c39d94951a2d003e61580430bfe0ee4250827722fe168402985d70c961ce4412875523c2003c08a811b21220a248838fc90d7a270432f83430e45192e0bd802d1a2e01cc14490351f920ab4a4045b9a4e6094c2768d17174a1cca2bfd1cd2a5e0f6cb4f931507aa12846968e6f1bd6395413bc02d023a13b40bd8ba50e665254a5b408d811a397c213915d1cb6504413b43f5894e5a2a13bc08d1cbe109c8ae8e5b1142455477f83db1b865a7c1ea91590156451a13ac6d10ad10236450915507ea448c210915d0d7215fc891881f1dfe00d42d184bf07661f243e987cf0ef6)) (q (ReplayFast.packedGroup 6 0x40dc81d84af062516260bd88f28a2737f47388e7500a2047425783a7805a05ec6384339874e13e419c43a79d5e37b407383a68673074412983391c82400c7ab91110eba445219cc5131cf6410c8c3833901ce11d4a2589188a270bc428989112076039c73a43399cf6410c0738e6712220ce41728175241a4602289c2f10e450e3604981d10a2216ac5fd8db31a7e375c695838d1ba62fbc6ee950f0e450e362d58bfb012634bc0188db31bb212bc289838d1bb9144e2d58bfb1af60ab46d9827924e60cfc34693630d8e19945e3451181260e0493985ab17f6125ca92952f2e3a1344a2585110cd6038a288d2732a5e0e0424b866b0b562fec93980932a5e12841c0849709ba1344a2595252e3a03840e38073285a3c62039c02b09f201ca1d2c02b00e705ec03942ad81260a2a0e3cded22ee39d2071d42d1bad02c602887271a2d024e1c085ab17f62f84939804905124d44049869901623c746ec9111207e3dec7e7802d00a208741569711038e458407183a5012a144419c887b0f064834ac78728855b2f847bd903f05123f3c14791110b562fec6ec92730092125ca5a9183035605ec4bd40b197c216ac5fd8093051249cc02480b1055a0ce405e94dd01323dda058cbe10b562fec0498289274201249a88381068649cc12980e1092e52d4a9784a109a20c4c2c480b10a2634fc74b8e892a323c02289c5db09e635946eb8dd3035628142878dc489e700b40bd80790a261ce4147875509e5176e6a98f691ef23dcc0bd850f0356261a2c4d247160a0784aa944f39f9a3e9c7e581ab2a550c4e6bd8eaf20063ce481d9037005a01440d5817b1a2e04745ff42ada6a20d0c1299711038e0ab46bd8eaf1f1e3ce4812805124ea2f6c3c142adae220d0c07180b0838f5afca1940e3a6c6522c42c40b19b663e9c7ab90f90b12564a049c0490b560a249a888810322508405c93890de21b9c379864d2d7e11242cb88550b8a0f1c1ea89671e163734817817b299901d68a090e300ea024c0e380e3055a5084373932501620104808945f10aa5afca6b8498816322047d88e4f1dfa2c1c01b83411b7a0bdc18580b11ec10ab603a82ad20d213cc8a29233226e18d4661864901c6024c7d891410626393c8088041016a390c7b085b504b20a3c52685db14b24492189d0e300ea071c32482ad20d248cc2799145226e18d477a914128de49c442594f0855b192407180931f6201d4871834514c64044156828b0172250a071c0e30c920c4a156c2ad056e0aec54f8aef0e3a2bd2324c1c71dea01d487182e529ae41a4279d45f003213c2189c3131b7a038c871807501263ec40e38ef5228213cc44e81ab034e0104808826514c6447c1b3834514e241a49d68e4328be5324b1782a30c9113ce4f982652021038e03a8037038e3bd4049807521c645046de84f3113a1afc4be897905ca535c12f906928be49dc0718f608d7f071c77a817b1b7913ce0e38ef51b7a438c03a914100824044a2f826529ae56121e8d70f0515071e0498fb100ea438c92d930f0b06161427981c72a0e41a41a283d12d860d521e8d0e314c65b0c8d287fd1cda26c4985894300de36f20e3c4f300ea496cada930f01263ec487183d120d222041a286bf038e0a2a35fd0e3227a1b6c35f8af687a301d404983d089e701d492d95b50126438c173906907a304cc14540b183420d0c0158d070eee1dd43ed874523a202c493a80e9224a37cc8978431087e517488d413382c602e4a83409380ea438c8a082891c9e0c4c6de809324b656d4808826501ce24ac09982e720d233cc3a18f608267248473681e904f20dec88f409380ea0a24871889d1dea393c1898dbd0056024c892914102f6404413280e70dae01cc17294d709762e8c834913d02661e3a189c075006d024e03a8093006e36f2049c07505124044727809321c64504035802b04ca039c1e8925b261e1664ada87431ec20fd4679911b20d2540c2bf82e7053a09e418989212412305459c43d19c9e00ac77a889d02f64364058407589e63ec43b9826f1b7a0f44016813704d23d84028825321c60a24727889d00ea1cdc3a080b1012644943c3c2fb23e513ce1378dbd07a245041348f6100a2404412984f28ee70f448a082691ec209bc6de80512022094c0738e4f05123ec4279ca412b250f461378dbd20223bd41e880e101ce112472743d19dea01143b99473226e09bc1348f6104a60f447278449017228dc64f43d19b7a45042da805101525bf4145873307a247548d682f728250f4683491411b7a0144b7e873323aa54cc146802b07a2024c89282fb09e51dce77a826f1b7a09a47b0901104a62e648a09145092e1124727875d81ce1d0e02896fd0e4f1e1c2f947238d7e286a36bc9f3193a2482039c6d700e60024005874301611b5e39c87370eaa1d04b8581468d73039c0778e6a8d13400c0d38e1a8cbf29cc962464ba486266a313c92b125917ce12f8b908bdb4c6c91c45d7887e48e221ac035099210d22dcd4b308e516de35e92ee8aff09a48dc44f989f206ac0d38e7489f339040d4910c88ff05ec6b5447d9e523fd223ccdb51b4a20fc6bf44358e4e4fea1fac053102d0efe35f8f18874f37b477380031e321b6c0e886bf2c510dc661583e6861f38b46938179031d0b362b3856305971d3c3358c6485334a0ca83812318b5) (q (ReplayFast.packedGroup 6 0x327ca2f42c1822203ec07e804726e50a4e0888041123e049c07d80fd019a079414982c1008e089c2c188231cda0d0433f8c1e85830a4c07e930f23b2327a149c0d10082247c09380cf01f6034c07e80cd03ca0e5c1498271044e318493985851b0a2d12149c29306361c12149c1110dd21bc42e08bfd23fa57aa116c111092e09c20fccbf7298507d615a80c320bd07be3db8cf912f205144c741e78b56464209ac4ed038d044611692730526044438086ef026a18b411680490b560ee411681f50dde0e141bf91c7144504d61168111052607d438086ef0dfa0e141bf83d50c5213fc5114111845a01242d583b9170a08a40fa81f90dde079c0f7837f0112429c0888c6307aa09c403486cd11d252742688134852751a41498c5520ca2e2c11683810dfa0dfc62b82c109ba2f940bd96dd00c50b06a97822c85270c84a3b422d970a0e041c182c105263154181822d17763144631828905f22f9461982e118ae0d1456f430385822e640548a8885270b041d28b99170a0a4c070906528d62e2c129833885270a4c1608a8917310a4e19082c1170a0e942da8b990b3e0e841c087010dde0dd41c2837f0152318c144822d17ca30cc628906502362e2c637862918ae014412f85d9068a0b941818aef0f362a7c4a18af50c760a4c107861928a65a02160c7010dde0b040548289045a0c4c8328629192a0b0438086ef074a0c4c3149065170a09645cc838106fe038405c8339174e1bd45ca431386260b040548c63045a0a2438086ef07060e141bf86292c6658c4208838d17c60bac61b4411970a325c17c8c7a86270b040548c63045a0a241d29243017210441c1837f192e32ec30e851c85830e141c082c1295629245cc42c189f2490c27983a507060dfc160851d0c3a5194a4e8b8507060e141bf8c4906260a3c5548a9d06622682160c4f901c213cc1d28b8504b230dc5e082c1194113e62798ca706fe2e641c1838513924c0a279cb9909e62ed42128c4889e7419438086ef074a18a45c2828f0b6a2e642cf83a107020e0c1c2837f214e58c46499633058e13cc5bf8ba7171e536c91144f38e021bbc1d2862917322e14a8680e7045a32521d2cb9917aa31a465b8b8507020e140548c63051208b45fc8c4719160a3c1d24411970a0e345f18c35186e0b94461438d970a0a3c1c08385071a2fac63b83a585ca332a1c6cb8507060e141bf83890cb22aa417c8be686730144017859f0b6a5102189cb85184e323a0eac837104a167431a8656838f526ca3c41ad8d9e1b44318414b82f2052a0cbce05250d038e05c89ed2141024e03986652a5d01ceb1a809324e6094c2d58bfb17c20ce41fb8bef0ce2128426e833d0d1a52245e3819700e6038c1448313192a06b2071c073032e16ac1fb868d178e49cc19f867109ba12845f783392c6a024c1298bfb17c2038c5eb81ada72e32aa071c7fd1b6607547208313035a547a039c1970b560fdc0499273067a522419f867109ba12845f783392c6a2fec5f080e1071a5494850852f0ffa038c03981c6871b02e41ea87fd21de3d5c8848cd520b1065e2d583f724e60cfc5f783392c6a024c5fd8197021a4f2c297838c832f16ac1fb96350d1a2f1c0499273067a522433884dd09422fbc19c825317f62f840cb81a1074a259c5848cab18de2f5c1448c94874b3c2c6e69169074a3dba1fbc66b2a5d0ce619c874f2a5d0e9608e8051074d065e939833f012616ac5fd8be100921ff4801910d03aa53344d48197210d01ce0398ee68673024c93985ab067e19c426e8bef0dee1bcc37386f12c6a194c1298bfb17c20ce41ea85c5220a0634472828b09425afc34d8313071a4e14b1894cd0d8a07541b296392ca2254c28a8b3a871b02e43fe942d22190ce62d58671012649cc19e9489067e13742508bef2d7e1a6cb1a865304a62fec5f0838d05120c4c47283a501c202e43fe83391eae44442798ee6874b4e14b1894cd0d8a508c785910105ca422a1c6d63524e616ac19f867109ba12845f796bf0126094c5fd8be1062607440d683390ffa1ae472083a51dcd0ce66d996171451024e0248339296a024a156d2351955024ea9782ad04fe01242d5828108221ab413c858d28aa00a4025838124e6125c1c683390126094c5fd84a10996136494283f72966288a1fbcd7b1d5e400c8218689005a05ec17883f6895f386c074902e88230ab413f85ab0502165c5fd8be101260ce41c09273092e12bc1f283c7262a54bc1fd84a107ca0f1c315841112ce52ba257c5ab0b2e0f5437590dc882318ac208844d12ce3734735902f01ce0e92208cf1d1a7e3abc7448ded000610440738e48882355cc757438da70e49ca19cd273270e0ce41c680930786512c20885ab17f61444a168dd7221a40ec73a80e71ccd104604982ad06720f0c13f85ab17f62f840248191234246a4208862b2d7e0d5c5f983d500d11046a2582ad0672144413c827f0502024c2d58bfb17c20124257819108224f1c9378eb6882346a48d082d900d20f241ea947d12ce39ac8ab841122dd12be0ab95072506137409296c32bf90e360248f530db61374606870325450ce61c083390d524ab465586da8673024c0d685110b562fec5f09273071a0ce45f7944b095d06b627c8ee71bda06b478c44af83a212bc7578ded1e32039c48c44af83a2094c289858901ce) (ReplayFast.packedGroup 6 0x2742fe86bd05e2358c2c28a59051e489c55385591545087e088821d04a649fc132825700823d547bd822728be0a242c2858707363c9c0898f43082e3db400784212472489c13f85fc843b0444129821d24e63cbc118821f04da386414480412e1e40fc8b2945f0b0a161c6f2800f0842105c91c922720724dbc13fc443274229ac67e82da84db087c81f821d04a649cc2128f2e843f087412992731e5e097c79c826d04a6087c9e7930f043a097c9398f2f04620a240998f2322c9087e10e825324e63cbc12f827f043e3ce46c0916484ff087412992731e5e097c2d4970f2906109479c4231846212fc9e7423184a64c3c25e821e843b35ec6bc8253043a35f4a2f804104fe520a10ec2531af249cc6b6865304624f3c10e8041290610946bd421d84a635146bc92731ada132410e82270b0a35ec1618d210512355c2ec8417081610846b98d711aee518c2eb8d751ade18d41d442c384a635ec13fd273084a35b2118c2531af249cc6b693191af608c4136c425290508c614481331a29087e6be94c51e75074e1348cf3044d05fe0f6844321c90566a4691f725c5049e80485bf21b64c3c02285a902fe42cc0ac83890c8a31ac8d6812719d6074c89581c71f5623049d091bd225218ac0888ac316c20a3c7ad850f062a08fc11e911d0b2e37fc2ee41c7966608f413f417f993e4c3a0acd06121660e2416f862b270e2c02075c72f22ae10248b7407d822200fc224829302b2055c0e0856a80b74b4c3cb40059dca3a7c02d8ed91dce18740028edf00fa34dc13280eb1bc617540bf40eb9dce166c02d8ed90b5601241ea83b905123b6c74783a3299e087c2ec882710560c1439088351dc65d1c2fa8ee10d761344001407d80b60f6c76c400580b63b642d581c7265a071c1378ec51d3e01f4740825908ae18ac773861d0b36016c76c85ab0092557441388310ef647543c985c9080a3a3c76e80a50bca4b2400282891bc603ac1618951064625220e3ce9f00fa3a04773861d0b3634dc0778f3d18063a3c01581c680fb3a7c773861d000a01f469b826501de189c134838c80fb016c76c826b24e5016e03e8d3704da016c773826b071e378c2058231036e3b721c7c4251dcd09b674f8ee71dca187474082590b4608c47478251aaba209c11bc77b23aa1722118cee7084a071e1448de280fb3b9c2d180051d3e3b94212861d1bc6108420582891dc63b74747807d1e7a3a0402f8269036d01f67738e9f084a378c2058edd013a010403580050876071c138807c838f04440028e9f1dce3b942128de308423b8c2058edd082e3b7c02092df013a10ec76280bd037e0714144861d00be06dc0e38231047e237463a8443175908c674f8ee71dca00142108ee3084a378c02f840b1dba1874a4682511db6162c60586ec838f08dca28851c836f5c3c2c185850bda093203eca5919461e5a002c0051db23b9c03e80031dca3a7c30e81b71a6e09945cf41b782223b947738e9f0c3a01f40028ed90b46490c01d803704a6089424b826b1d8a5554740851d0b6a0bdc2e588270ef647542e4823108163a3c1468edd04fe52aa03ed2431dce39b40db82231d3e3b9430e81c71a6e2954574807d1d8a147433f8c1d1116146c01180b3019a13c40f1828b08ee3d1a0e3ce9f1dce187412980051db2038419c8e810aee09a44178ec50e76060403c41b78b525c3c6f18ee7000a109476c4005800a3b920bfc3d51db500160708ee702fe3b742028413081e3b7c6f18ee302063a7c69b826507aa001476d417f9dce05fc6f1841f084e3b7c77183d501da3b6c7708ee7009252d4008800282ff3b9c2cd80e102fe0f540818e9f1db634dc30e82650b66533c8ad8827051206043bd91d51d1e3b142e48be11d0105fe08880b90152490c7738edf08363b8c61581c7011234dc0648459030205fc0db8ec5247e39b402387bd16a22a2c132838e838f3b9c76f841b038e034c7718c2b1dce3b7c30d80b90152490c74f826d1a6e486413283a5150a266c4fd81b7247e1ef40c087c6874b044469b8e9f008e0e364558ec484db30ac01b826d0d29071e0e38e811d3e0384773925f05123a3a0e3c0891a6d0016a9785b30942132c26b8ee1000618d42ce83f509da00140e34383ab1a1d1a182c5b3008630ac2ff80031dc2167431a94c12e8d06c61c3826303620cac1c083890642022414c8c0883630e1c0d8426393760db44be41b1a48657ec3fe838306da25f41c695f501a24ad413c8263050a47b41508a1726360b14379822914220d640d883970f4e0c141c0439781a209e415088ed046e02dc01b9524871b0db44be820b248657ec15990708707490cafd87fd07060ae4a70842b070b034413c91ed0de606521c1ca1b040a490cafd96810f862054a63974287030e041c18ae106da2bb21c1c36f06d22cb21c0ca1d14160dac510437f84f24d4213fc28104fe4b221bacb590be22d5a189c96d0be225aa181c27906a607b4131419584f20a141ac8195044600a4160c23926e901ce03982c10082517c149833f008216a407d80fd2c3e02e402080fb01fa4144069924311ae491c58580c916a211641b4813f080501ce16080410526247c0f981ed23e202e439a828901f6034c07e80cd24860384181952f00e630ac26888d713ce003c189902b1b923dac7e04313881e291c30e901e8607)))) (q (q (ReplayFast.packedGroup 6 0x1143cc8703067a071c9504657808a51ca324c59f076515f62d293fb24ba1f2c2be88288c4f463ca15460b8b3604cca5444719b42366420f8d2288bf003c8b94277a4362bec5788361162506e610796cc821f3b04087828d037103d649c89a701ea09dc52b8ebf006e01bc099871b25d2280c0ab8aa3027e384490b8d3484ef03d415c93872972457c56980f505724e1ca5c843929f24e1c55e832115460dac22f907881eb269c07a8277157a0cc4551427781ea4e1c52b8e11154503d615c893908ca09dc55e80f5140611c49868ad288e309dc55e82b91272269c10487090a9615d440888130eb647148258a5700de472c283924901ee02a45668ac703ba5c7c0c1813700b103d655182b9127202bc2a68277157a269c104813f115a2b4c23891a701ea01bc0ec8a57240e2f643868ad088e3269c15c8939115a2b4c2a68209238a204cba1915f15a1117e15c893908d2117c568884d158d09de15c893908e22b3413b8ad30e261a8c36c853508ca0dda13bc2b9127209dc83644718a0e269a13bc2b912724c4c3e1881515462ac41b4836b14062b4c0c88713283a1aa406a93d118ca48bc6db86452c864694289853504ee180c93292bc86b746441f142b9837211c214fc16b11d106e614f81b908da4c6c1448bc48373490c491829f006e189c32480d12c12490c0dc8a3d0ec62c420dcc6490c4e034414f80372c120d6c0ab81b9070e0ae432b85351e7e1a9c60483410e261cfc343860b0da50d6e4da8763130906e631380d1053e00dcb048649284e196492189e3147a2dcc588833504da1c2c0dc845706b51966a1386490c4e0ae432b89e5130a0db444646578c92189c15c83352d05192614f862714ae034401b96090c9227dc4cb820b24862a4438784630a9a5bec40c87c507220cc4534464993ee0da4534435b81522f12150c2a1137e0c8c4da43059bae0d6c6bb41c9842a2cac08181c8853f11c43138387053e0e1418288cd0c921a541c38385060a0e2c46646498716125a182c0d1042a0dec05c89ed03910a7e2388305053d0a86198832b15c90a7e044847101a208944788679054209a4a97829f0d2239442b4942726620a2488690df084a38f214fc47101a208944788591054209a4111952f02ae08e41c586410c8a190c2b4942717ba0a7c1449227100a30bc886429f81a2089447882232ab254948f8829f05150a8623880d1054219240ab80890cae08b4144838b29bd195e068808904e221dca97862f10c5192618284718cae189c1c3924308e2269c1058ad115460cc4b1187c3102a118cacb8f992112280c32495148caf11c4313838724862a8c558836906d6280ca8a821501724bd4983941c88e3195c9218ad108c6269c3138aa315620cc41b4836b06ee280c569853508e1195e31389a70416490c56893350f8620544468f992112280c5698649913e2b3a313ce6d0c4d18b6383885c8c4f2af4316845724862d5c38689cf041a2bec044837b145a055c612854d2df6203c91f8627015254943248b3727620dd42b48f188c930d8c95346279166577c5ac81850c4d18b69218b570e1a034457d89cf253a28b46128089243e4f2c05484631166577c5ac8627830e4ec459b45c5a8ba014cad144ff8cfa184492c83c51eca05ac27f9732822f4e942e28116869b484c1a681871475127609f80048223044424e461982222342156c1110559026e088809a8bff0444ace40578222015a2b7c1110add17f6088871e892f044424b424f8222093a023c111008d17b608888a88bc704443ce45dd822223aa0c6c11103190b5608882d48bb7044488241c9822207220dec11103791756088909e8b97044462745c9822229aa100c11104010abe08882ae8b8304442f145898222337a2c3c111109115b608885dc8ad7044498045598222276229bc1112405149e08887ec833f04440cf451582223c3a289c1111955144608889de80270444009450f8222247206fc11101bd13fe088852689f304443b644f382221d4a26fc1110dfd04b6088812c88f704443494477822215b2208c11108f507f608881fc881306bc24296ac88072dc429b43f58a9e081c9c0924103690ea61b18004874b083c15e85f9018a210c464439b91de4cc21c7c2e505ce000a00bc017004609fa161c01705850e36134822504460dfa1c5c6690cc61e5218ac11101122342182c0d11e9d0b6e35086948587008c9ce427fa76e333a136c54f0715096633e81ae84af0064167831a84630444657422f8c6209c210fc3030ff9058e0b18eac843b18ac4b341d5851652ac0c54163845e000a099c253006e08740998109084a137a084c133043a094c08481d5043e09640b18d1f09920104a2f839a843f07540998109094208741298d2d0082517c1cd807d099234f20eac1330212128410e825324fe099412b804128be0e6c03e84c91d0d04ce10e82530266099412b92731ebd04ce10e8253026609649398d488267094c9398dba82130874129821f021207540b18d2d1a7a4c3c26f839b051204cc6c68d6282c70874084825304b2347c69881630512137c92180b91cda187434c8a2883ab087c10e82530462096468f804105125c3c26f945f1a86161430e840b08420e6c2ec96f91a9617f435e81d5013a4fac6a64231843e08741298d511a5a010426f945f001e10841cd82892e1e) (ReplayFast.packedGroup 6 0x309415e8b928b1b01ac1f1457b8cfe55c49ef457782ae00122b7c05b16390bce38988ca80ab01541798d168abf13045d0455d883e01c2262c4c5207114ae2958cf12e2114de29c854b1531143e23283128a17016c0ab416982d23e2a27ac089008e49ca278c031005a3492257d2e309ea0562245cf75221a101487a43bf800a1af41df43f78d7643f21dec9b90be226ea1d6c99d0be2266a1d5c36d11290e0e30e800e8207159cb5f913880a73b5402983f71d9a040c763952f2d3e3b4c26b83d5075a000a081ced50706040c3308d351da60eac3e5872500a60fdc76684251bc2168c74e8b892c1e102c73f8ec905123b2c21f8bed0cbd0e0e08182530cc23b4c1d587cb0e4a0ef474e4103884a37841fb8ecd02064ae41c1405380a6378476884271da9014e76880531d8e108476a40539da2014c765840f1da9014e1fb8ecd1da60f5404e8ec900a60fe476a843107b634d4245945c80a70fdc76683d51d923b4c1ed8d3500a63b542578431109e122e390848a895f02742579711032648e44f38585232212ee2688694895f0fdc76683db1a6a0f547648ed308da3a7491c82651daa16142cd91910d2a4c7c5f7839f1d9d0fde2578ec708ae0fda257c4171da9122e413960f1d3911ae1618a5887073b541ed8ec707b23b242128de11cfe3b4c74e81330c3a0e0c1448e8c87ef3b54766841b083e3b446f08c2b0d290eae2d183ab07650eb676480111d9d0eae250952f1d8e10942058421082e37847658ed11d9a044436f439f87565d1a174c65500050a7e01b8c1084ab18dc174968683af094c9398037026609540eb8b7b2609075e939803726fa075c1cf930484ab49cc01b92dc83b745bc35e9170838f2be44e683271645070636786d1082106ee91283e707ca0ed48f441898b0616143c2415ba0224794803413589ba071a025c5b30269002617780b102f600b4004927304a6524c02583d51c562f846fb404ba4e6094c035804b0ba2386c30d8577105e1cec03c8b4717c237c2025cdf917c238ba004c0b100d60bc417482ef0b3a13041f383e308ae0eec0ad94e30f921f4c3e787cb0faa1cf440087250a1613ac0dd8c3103f62e7c68b807925321c24103854f27024cac004804b009a15ec2d685b10b5e47bc40681db031248a41f786171cc106ee03582651c12381c1f1924d1be1056e7148e21249a37d2058c25f016104265a98969057a2daa032c0450f32016c0ad4061aab205bc14f401399460194137801328a25544869806081bf2c6c9d485390a962d22032d451002618043019551198e00dc030c3e30b4e0d6a02bc4b709763a8201fd0031fea102c7fc4013a486018401f93f108d61c64030803f038206ec009806503e6362c02b4065a4864be406f40619b16018400f87190872514434786010c0a16a40b58e6480c301849ae87190c5211ac03082550b26196468783d329f21c641a883d925f20f5422b80a90de648f42788b8102120194321837080cb15a42958065067e1ff41d740658ad2126c5338d8902860eb2030c3d524861c64032806129164e442e58ca3079a52cca65868b06a2196491e802104ee0eba1b8c5a9178d0d462b685d6840310443558200863b1ae425740eb81d62912186d3e32c8d0ab613c9630810716a404186450d520c72041c713010503ee58580c916a21164068c13f019f0da400240838db2022404183710219020e067808303c2078c29b86450cd61704a9782ac819f020c0f081e30a2a0a2a041c645019e468c2e4830d0d5207f41a880832a4a0cf4b874083810600da067c3f7019e03f407d83e6819f033c1fb864505162fec06886a90502165c38985130a1e381494740d1851603341fb864501a23e8c9c594ab0bda1b4443140d19176034424542938cfe0cf44f4424d81120f9a10ec631049904069e28019299503fe68e83310542140c4db40d982660fb205dc4570439016e06a80bb1ea21fc407f930d01b2157c36886cf0b52295402d8269118e2f1c08081ad8a1e0f8a080c5970522270a02dc7f10b52036436780bb01fe4c3492d970f05164bac08086d10b1a06b45e3805a820317048d240d98fe203642d4826929425c3c0e840d98202036208bd1a10526314a080d2ad05460a9c14491a081b33d4405d8117255a4e7c3f880ff261a16a4080828b01b21c4c335856f245e2d042c583fd1b11040698680ff1ea24ab49cf80bb0f2e088c3f88101022f02d45aa886282033d44144886303a21794a398100817702ec06a87f1022e1a6405a855d255a1ab435385128d5b1c4c7bf44158d4240bc20a903a8d431a84804841b20191a8620b92968abb1574368868b04011a6605d8fad03a1045e3f880bb01fe01142249473051630a4a3e40bb9ea203fc05d8449031502ee34c80bb01aa1fc439a85a91ea203fc389868b19ae319c08b8baf0d9e104208bc713255a045c1e3856e8d3303547a887f103a20a2c2d48a550d9e198c2e082ad855a0f8a349cea11d4a102c757469197e60c6a344d2e319c912e62da84b88d0f11cc64d40ff817203fa0e4c46d247103fe34486910abe03fca8080d1019a03541458045278e50741438585044e170468d40ff8d22157c343803701fe0722348c08923425402344c08919391a1e05c8bca85270a4c22446598e3219a477545dd8a3e120c2ee41c7991a19148d685a9261e)) (q (ReplayFast.packedGroup 6 0x34c07a937d01e20ae410c8a9281e303c424e836715e1034e1c389cf02ae4e1c234870d01a64e0424e937b14d1034e0ab8387139e0ae45898a9300de384467680d300a503c6234870d0a9e4e04408880d101e20643ad87ad247e20e437b8625030e1a7c078815f0f660fd4a21922d24f622fc572813d027251c4979884501825d3a312caf1164204fc19381611106014c19f8a7a84433444312896d02ae050411080048def0cecae746258c4a1aa4688871b02ae05044a3867726fa24a407a86f51c221b5c19d894f23be5b7a312cd1112aa245c0ab81410752251a15cca3f027e2c4a110c91706de251a10cc6f50441034e19d833f129e29d415d8220819f0864067820b01a625ac37a89e31726055c110c06f0441033e067938716ad033e10c8a3d1622055c5c980ce8433278c6888b5716220ae410c45e38422226a15cc0d308ca25aa069ce6d01a6085405c862516ae278c5888923043356cc37b40d393c6034c10c870116ad034e0698b570433086415c828d257a50ec5e6820b0bc62cc437a822b1726055c73e40d393c62db451e80d31246565c58840d388da034a380c33116211bfe0ab8b9300a51bf619f972c8def016c5b946f583ae043a377c7fd000112761b7849c8daf055c0a0805286e717c41b989c08d7f20a43be46b182f6000a325d31b01e91896044954e8b071184924409f813e029422a44b78e364f2202bc4b700ae40322a8c5a92e1d03ae4b380ea8043055c010445d97f618942c18ab482b711742a8815a81d303a432581ee81d3082c32580370d7e509c92186b10ad23c1c8638d3b01d237a235fd4272486004c2b48a77218d192e9c8820baaf60b2c54d820b125a192c4fd899b115a29ba325cd11150a082c99382cb15361bbc4cd420b841639b4542420baaf61c44325820b0d7e2a5436b81890aea206416587c51536509453746efab6629ba376c67d19ed1b5e22b80d315151afe283864a8cf3081429e8c428ca31afc9c142418cf2194200ec015003a090460e430d922a0c3462246d3a3362adc158895683d34e5434a40a3a486028c965813f03d11b466438c828913490c4ea8a31027e2c02243d18f250a1224243908680e301c473b41d383a6005468c416782ce469a35ccd3d01ce37aa342c67d2ba918b61b786b8868f0d1c4ca4537840602bc316440199fe03d20e6cf8921ae43e420090e283131b1402d81888327085c0c988990d6a07320c4c6c51d2614dc2a58a97090a342c34286e703121aaa362d4470a6a27e453686a710151afeac393408d731c244c8941a8a7f5004398853e8c9b58e432646b581721122358c0130c551ab61788e9a871f0e3c26346998d32415c17881748d330b946b3464d96020d8457a403d86c600f22a1c6b117a1116e1b7854283eb11a40fa43a588b60e9219cc25f06710b0600a82c0868f16c41a343558d620d52080c4d102010bce33582f284af008c12b43958e1e0e5207ac2b901e90d4ea1081910c9a0d4a339d33124ad197e044951a8cab00b4482442988ca10a231bc77f2791108e73b8071084518c697f967e82d7152ca03410b8e125972069c08901a64ce40b5816f0215185e32987070c2e19cc347462d8be218b227bc59f09ed05960b292648c1b1ad40d64441924a29e415e8a7c82b311b40ac83e284031104100460595fe2c0c3b28a0e86ab0a041aa45798e3211ca262c635094e13b4240445382ae016cb934433aaa218243068cc6877310cc26243a7a3721daca8142f98cfe30720fcd57903f250da11ac5c10035035e023869480fb0044707403d830e4ffa000d6d307b600f400080890fd6259a000c3d72a5e1a5426e8005214a05f487f84d121f644042d384a121d24cb457485b325260004b84860a807b54bc1ed83d700fa54bc1eb803d076a5b4c11a82f904d607b40f986952502019c28d84d10cca503c06b42f989ba1a5211ac03d2a5e0ed4113407d889e32cc2294067aae221a2032c07d24e60006000952f00f9000603382351ae600047538065206201f42689029023a135c81584a104a63ccc02883a703563fea033c07d17c208d41f2806700fa0edc0008ea71ae605ec032903109ae40ac26892810cd62f74083423580fa094c1eb826b00ca40c403e84d12052405c27680011d4e0474250902d1e662e1c3ec87210fee209c240857919b501f61f380011d4e402401a947500ca40c4816859f0b522fec7f584f715d23cca032c65300023a9c032927300fa35cc2f68269205a02c4799407dada61a52032c0011d4e1304804803507ce00ec816864904aa1f2c7ec87250bda074c79981331721000600085ab008a0ee400085ab24b6094c03e8f33205e019481884a109a61364814902b0c6a53cc4238725172240b203ec0010b560194a508694800300041f3406580ca4764804406580020ec41f34001a05a4e547f58605261e094c1358f3300ca4024a69882723aa01f4000823505ee0be48d68fd880fb4e547f58605261e09ac799902d00ca4024a69882f0fa240bc21286491c26128403e40658c0a4c3c1358f3304a64e547f5813509ba0f5c7ec8065202e0be43b04605a72a4c847f540658252190c03245ed8ca61a522ebd419182513de27b93d70c9110d617884348ba3055c61280528b630bb41758002821723a408545af8b5e278c15989ce8b5f0ae49b645938282) (q (ReplayFast.packedGroup 6 0x4c62c285910ce212b414087fc8107026c0449243000a3ffc6d79211215205e42d740618b0a5c3c01080830ca6164407e8e6d0172041405980b70136022403083210d1a0cf42b689bd06aa1ff41f186ed075e14d473680b92c1a008408f406180c25742041c5910b0a03f403092d30106161407e80b9020a08640108e6d01360f442f282810ffa0014051803e81070184044822c80c3020c07e85850b225c3c4788089008e041403040838b22161405b810501fa5c3c39a88f100c3018411e870080c3026c0448c7c80430c6c3f88e6d0cd2198c121831b0fe21a2c389809b011200842b6801b00c21b6435386a90baa430a030c6cf035900863f8805b0cd6055c18d8021064239b422b80610a6a0c141bb8c2480c3008404d815a80431fc418d80831cda026c044924300b61c4c33586630d16055c12483e3004207ac0f181f32ab2018495183510b1231e409883ae80430c6c3f8809b011209241f19243004211142e0828b0492490c736831b0fe2026c04483e30042112c222805b0cd6055c041832108ae145495683550a6a0b342908131000a05a6acc8c24826328a49a483831745008618d8e6d02d20d043f8809b011209241118c7d00b619ac34586690e26490c28981c10d4a1a9c35484a9033e1754059851502624a141d7802126924af20b4c31b0fe2026c044824907c61a2c041833d2a0605a418f42498fe2198c334831b1cda090e1c5839b11de090c1a041a98cd6055c33187130cfe19f419282490b12014c2e886df07da0ddc51c81a904b50c6e3f8866b0636026c642867f0cfa19ec1f6956d02650c6e64287f10c7e05b42d4879482db0224138846d095e026c04483e282d305b40b4430581361a4a17acb590a12275a14dc5630e2e15a20f6c53502b5072e12f874281370224939809b01ad0186044806080bb01742848b148137026c8ec85a707aa11b4a9784d709a249cc5f0809304a602240e583210cd65ccc345868d067e07b48f9856b01660a2a0f6d24303da003c30e81730fca57c410a942d0ff2176a10ac4572b3107b6044800f0b3607b4b62817b005a1f7c80c840f202907b66998ea3073e3aa20e5c2152c1202e40f681ca823f115c92188c52b3215d45af87e5101e17c436540e388ae43ca04dc08907aa169ca97804909a249cc138809b0452135c8ec80e308ae11b492195550cd61994ab892812c1a1e54381811f02e61f94af892432b321c442ba83310a6220344ee89ab09c20a6c663411f81c6022413895550cd61c0cb06825308ae0384182843d030201e439c87370e7a1d543d5883510625bec408879f087a4a04ab8866b04a61284329832305ee138433f823d066e331c3778c3907f20c6c01485e70a860b1408a82890ffa0bd4278811f028d0c8e21e8233023e57fc1c0832304c5047e5c68fff2216224c2f7811e8e070224a16944b0ffa1b44a14409b89f6026caac443da19a3fb430e90ce8487090c21e47018f4223a237bc0070db6136428543f787ee0b2c28543f7a3b2000434a94e924e6125c03290b7089232444bb41db8dee001c38091d903b60fdc8814701a20247640ed46f7a822001a08fc61d023d076e5e481da8deb170c52d925125d91bbe3558bdc8c4b476434a460f8c3a082a2dfc61d0b36094220ecb1713750dcea4a8006812302441b94127808a2fca003c62b00ca16fc093912d000e44b42cd912e800f001c146841d2166019486d83890c1e33ec580400787ba0194003820b04ca36e220ec26f04d236e43b88f5a857f1ad49aa4127883a4e1c093424d857e08dc3c64127a1b61074032824d2c6244b4897859b0b7e183c859826f04d236e47ad81271dda00b431282891f5608dc2ec828f10662b0c1b585f48c4b36e4896912f0b3616fc72380e71805049e6dc80650b7e44b41268449024e391c929913101ce473a307c2ed05d644c40938eec883b0f740329503026616fc105437fa586500c932414f8b562fec0a7869482e31ff41bf9362829f54bc3128ae90b564cb426884d709ba2fec024957125021994335814f0dde183c1eb80890102019cb998bdd198e1bd496a93ab02e2314ca6e82f9285a1bdc20e83b90a391bde03289c921891bd64b38a2300c91bbe2d58bfb2ae20a240e886ef0502165c1eb88688da70a2409746258b564e1c996441d8c4a107c20e90ce8c4b38d420d8e308b0726741b5898e8aaf030c15a8e6289ff13e43cc44e1867a08fc03344a98d9e1aa443181ff051510663698aaf282e1b4c59e43a980a612a426090ca8287050c17442b9871257fa119c233141e25f41958a0a846708cc4c1832312fd08ce19883271439077e0ef8789046508864f788a313590866022847683df1e5c03241a7a70a155c186413d839a491c20c4139a35e3732078c4cd022103ae23980ea81a7370445c91ea80f7344403d8a391a220e1c4e7822100f6055c069813f277d034e1c389cf01a60cfc28382191519034e0298387139e02842838b2f064e2c3203dc221070e273c6888ce10e36033c069938713ee1bd403780f101ea13fc51a85830e921f9c60c83bb2cbe01ea078c4690e362fd419f833b13ee229450f40d38442033c069843701e9034e06982211a22055c1c389cf0cee4df407881ef14d20ea453d40f1806e033c37a806f043235ac0d384e081a734440ab8221070e273c67080cf270e) (ReplayFast.packedGroup 6 0x1364a42412d823e008487f81278aba444208fd0e1004243fc08cc4172221044e85b80ce81e34444210800f0b46004c010910b013a3acc00280a901ae444c0789107096616a402080bd03420a2401a8867076611cc3e48431087e0f44089872121da09a41e04113800a05f485540d79c7e4444800802105123e94224800509920104329800f0842027488580bd038a148ca1080d705de1a6485580e108d63d5414780f50ab60ff424185910b91035e010809d017a068400284c90b4a035c22185cb11ba20fc2619057023a305c88340d78342001401a92470a1a147c06b9106820b08449e1924881fb344c25884c91e0903e606185e281c309a40e940d78966047407c84c281a7030c372928b0f160bf431c40cd813a0afa051c27914ba59d2039c0210112020c05c80b30146373403293cb051201cc6d58d610bb203f46e380cd000e034c09c852306b21ff435b80d71b9e0384ad88d3881c3373401a84b32c2e0ca206bc0210c6a12c40898d872a0e10d469c40cd8112008405180831b5601cc032952f019a30ac26c84f51b9e36642eb82ed0db9033604480a30042020ca9780fd01c2019405c8dc90d8a0334271961701ad03f604480210146020c6d58dcd017203f4003952f2d3e134c2688dc90db634e427a8dcf179e0bb46cc40fd8042022445c81390a3e0b32070c02106e60ec40524073816602dc010921900e610ea051c0210112028c1f340a5811200841f340a3a4e6033405180a501af00840418c2b016e4f1426880cd01124ef405c924301ae0c84039941f0a022eac0708b1d160209b450c40e1a486038407e80d10fc903f651895b31495038692189892b2e275206bc021010602e404492430bae55544c489b913aa15341b490fc814b029493940cd80420ec404180b923b2076c24b86f72aaa0fdc1449392814749cc05180a5892e1a52051c021010630ac5f480830042019461580b7278a02e452980a32ae605ec0d5861d12fa024c17590c881470084784817b0a0250a2041c0890105026e26e85a72e4a114c92a926f050d020e010810c80c34ddc065402181060084030809b0b5219f433d8227002a197a010c08901ae089401080610136022431f868b0f2a0564138402180c21ba4736808900421a2c366402180c21be401080b701fa041409680a304fe05b2051c0610042041407e86e90cfe02e410c86f11cda026c04480e106820c9402980a523be028c7958fe71ad20ce47f740a5804203f403086f9051247b2010c021010702240308e6d0cfe186434a4021811239b401080610c8e1e64266811f0d16020c052867f0649029637886e9045e16a495d828a8107008403086470f3213340b440618042020c0d885a9023202240309559010606c4a9280a52c1203341bd85a9026213f42ff855b07f2049c736809b02b2061471641318042158468797270d5604c429941b18d2a049e09380891cda06c43664127811239b40d88047062a0294b0480cd00c25494aac84df0bfe0dec041802101361b9c1f195030a4a049c99292332dc613943b794d8836302240529609019a0184a92955909be17fc04185a90d1a02241bd80210136490c11882d90ab613341f1932509fa18341e9419f8ffa0012071d2432be206c2052c19f0136018404180210ad239b40528089099a159c242846d0a6a55641f192e3026608b40c2842b01c5067e030846d21a106161908d0318bd02962b3935f29fd020e030809b10c601841458083014a04c20b4c09b197d04c623683fa823f026c431408380c2026c43185e50515018607e80b9020a08640108e6d013601840988083030a159c913815b1b12047c660817d0571047e05c8021030a39b43fe80b728be02dc08f81990d1a02e4010856701fa041410c809b0112490c1c283e3079a11142ac84fe823f02e4010856701fa041410c80b3016e026c28a88d30ab248f2041c0610136020c0e4803e8107026c01080b900c203f40828219000a04c43298e6d2c1a02cc05b845702d20c84041846d1e8248e41d78535023d05a6030809b011209840b481c9075d05a607e80b9020a08640308131013600840cf80b3016e022422b8569099a1b4492781c926be126c2368d028263018407e80b9020a086405980211cda026c22b813102d200140cf82150486020ca6890a28487022413086d1000a041407e80212486090c1a382ef05120abc88a93a111d20eb466282d4848702e40108e6d08ae490c4c789b313760ef44be89b905660de44cf83851361085600280210112490c9fb8d6b20063f940bc83bc833f159c91383ae82d304c407e80b9020a08640108e6d0136115c92188c5030a159c91381691b11061605c8e6d0042596c3fe4169ac1a159ca1692270aea33040ad880d0b620e244018c252b8a1812098c0fd0172041410c80b3016e0084736809b0112011c30c88dd0a2a04c43fe819d0ace489c0ad8d8901460e5c1814131816e02cc73680890c32237428a832101fa02e408282190042026c22b8005010604c429a942d09ce06748d983ae826303f405c81050432001405b80b31cda022430c88dd0a2a0614190960d0152008404d84572486085424488c50aea203c91f8bb3146617c493c910c8107509c0b4406181fa02e40828219004239b404d8089248616142c880610ad2509c33881311ffe48440418047021d))))) (q (q (q (ReplayFast.packedGroup 6 0x844ba43f78042508a1f6c02127990f4e0108c3a879b00849444025804200921e0c02127090e6e010938c872f0084700438b80424b621c2c021275d0e0e0108606870300849b0437b8042492a1aac02112250d460109362868f008467043458042317219cc02113190ca601089668647008498e431f80424aba18dc021264d0c56010895a860b008475f4303804225020a0c02102810bf6010886e85f3008443542ef80421b0a176c02109310b86010971085ab00843cb42d1804258ca167c02129710b360109630857f0084a4542b9804224ea159c02129990a8601094dc817b008405e421b8042086a14cc02112050a3e0108908850f008449a427f8042251a130c0211285096e010894a84a300844a24249804223e2122c0211219090e0108926847b00844ab42378042254a11ac02112b108c60108924845f008447e422d8042243a110c021126508660108930842b008449f4205804224da0fcc021120107de010890a83a7008448b41c9804225b20ddc02112b906de010896e836300844b041ab804225220c2c02111e905b601088f682d300844884159804223ea0a7c021125d052e010894c828f008448d410d804223ca075c02112ed02e6010893c816f008447f40b3804225c2052c02112c502260108972810700844834073804203aa023c55b032500860108089021a02e4039808900420f941e38073014a0224059814b008e0084663868b0d1a19b433280b680e7490c03980c908b202cc0a5808301520cfc5a88b0b028e3162052c0b30112052c0238083177e02920a5c08900424dca0a3c0732486153422c40ef8c361572071c3e913e902de2b687a2816755540399243028e020c05b80b901660a2407784630dfe052c029848901c602dc03990ad0836053c854414b80e600849c9926d215a136420d90a881df01cc92191e302d2008404493cb277a0be462d814f02960564077416980e6490c58580c906622d42077c021011201cc45b94c3059e1ff407788ab008505660ac80730112008492193a1091648cca0289e70a5e0b440dd87990f6105660448021285a509c9d081bb246652420a5c2f9029e0a6433f802101124f2c039814b082a49cc2d5823d116a08fc0fc815907ca0f4c640942c82b302246bb8fff02f20bac13195fe829f02240108cad07cd052e757819f08364e842b38eaa828f022401083e7263e54ba09cc95f158504d638c8bc682630d147ea412d8db64fdc1ce8b12824f0f6c0a7411f87fa218a078cdb3024e36940778d25008603c4213952f1b5e0f5426b84cb023d049e0778d25084a36ca08fcdad1b4e00446da40ef81e20084009811f1ad60a246ae812704a604cc93980ef1b49049e6d980430c3a166c105826904a2351a08fc69501e2004c6d98041004211241448d6b19f6047c61595710da219cca66411f81e2004c0108da5081636a417d84728233008423940f1808603c46d993731ad6166c1348d4704a604646d5955d104e08dc09340f187ce1a543158d91023203c46bf91d9000a1b4417089b881e303c408ccdab1ad6187c6d940f1823e36ac3158db301e204d41e18db51b5a129c06784d90231047e6d58db3023e0f9c02494b50231047e1f380051b6a010c6d58db324e6094c08f82ef1b222f846b58d470b7e049e6ae841f0512349208fc0431b6a36ac6d9927304a6196c4168825000a13042cd865d083e1a54b6186331a4a0cf43694119883636ba078cda5082e36aa077cdb304e60a2c2108daf0816017c0db8da881cb5bfc71b80e5273e0a2c301823481cb5324072862b273e4b7c301843908f6016c921948b2d7e1c549cd8ccd0ac608941118bc70c8600e2072c289273e58bc2d483d081af0814467865106da104c9b840cd8542273c592832715f501a60b08675104218ec1834043a222010c08c8043222201a42139411221501a6888800f00d200140008db1008603bc1ea90ed01da0392034c043024e4442021c11f1c7e04b4066800501e204c4889804301da035c8834043823e38fc09680ef019a00140989113098203c40008db102f65c447a883d50086444488586bb13ca0ed42718107090a03347ca8c53013a115c2b981070a5212340c9801300522d7c2398069044209143bc4131823e38fc09680ef019a001407880011b6205ecb888f5107aa43b402194b5278a442c7ca84d109f6441c276854b13d503c60788e3e825b003c8884127884e442a08cc42521c103c687080f101df18ac08c90ff024e047c87f8119000236c407790ab089200140bc812d20010466888811921fd03be87f911101de046620b90e081df046471f804121fe047c00085ab24e62f843158db104a6400485b82891eaa03bc7d28051051e1e44aa0893d21da16b49ba829111ca229c34084928233444420f90fe81af04e40988db10002438408c814b01ad046609c81311b6243fc000811921c104e62d09110826312d408e813121c2056409c814682b304c4870814b884a44420a3c14b215504e687080d721fe07dc82b80e11eaa33648004131a222003c0988e3f01560232098c02d096a047408f9711034205ec80081470ea21fcc26290ed07aa43fc315812da16e03bc484411f804243fc08f80011b6204b40219111001e106c88580ed296a441c88985a10262001427a9075215504c608f812d004243fc888841b2216) (ReplayFast.packedGroup 6 0xf601e86cf0e26104433e802500b6140c57940e58cd6142a01ec6690d9e1c4c208867d004a016c01e835d06d2093c5138505043d00f63678713082219f4289873f004a19a4335805b049e28bc2e8823306c614144e240258cd219ac02d871301ca00f40898025048a06ec127923a848b091429a803d0e26009433580e50a261cfc02d80cd0ba2125cacc935908ae5c4c0674245807a1c4c36c41bb849e0912012c03d0e2653b433580e50cc619a447788e7059e033c07a8b09037600944918437087900960dd866b01ca198c33488ef11ce0b3c0678b0900b6074c5168a35004a083c387839325821f0c3f78413258506ee33586630cd2239c0678b090226039402d81bb03a628b451a83a50662261211fc8730ae906ee33580e50cc619a447788e7019e03d4584811300b60da446c923b11b606ec5a68461047d044e01e866b01ca198c334805b0e26284c57d811306be2bc412786d90a6a091a127c73f0822293c1408c22848f22fc45e827f161223bc4738b0b01ea033c11fc8731fad044e33580e515f6016c5098659019e0e04446403d8cd6039401e8afb00b6284c3548af106be1a9c587827f0a7a4d64b5f80ce807b1aa433580e500b600f4122923a807b19ac02d85770cd6039402d803d0f5a1eec354823f0f8e4cbc190920508e500f6335803d01cb039403d403d80b619ac354823f048a00f43799713022508fe0ab84ae807b115c02d866b02ae583433488e10d4e1aa434d86f10e261c44122803d06420e443e18815047e19e406889e0847f19ac02d86a3147100f60ab8005048e0d3401e823f2b4e26fa123c9c7027e289211fc2c5063208fc123824e848b0d741b48a24807b00f4a008a3a8403016c28482012316087e1ae83691301080602d850912fa26c42a49496813719b433285970bbe026a0efc3650a7d035e2a080d6804318ac010401f803e0b020ebc25f09710756100858682d7118c0b541c1809232b204dc2890cca331c14082d704fa19b495d81350cd6101c0ea809b02322fbc1db886d07a5040e194810282fb17c44ea414b938a260c1b189b2821f0df417f830103bd03fe239800480cf019c66340e9860612a419883270295039e11482a8818f19f4a1b408b81fe031c06640238c821ec200ed57301163ab200dc01b003a0b5438d839901d2039c00d801d05aa075c1cb8023064612741c585090cd601ea074d30f01cf006c00e82d503ae0e5c19d844b0646008c68880e7008a05540ab9537024a0b2cb61838b06ae153cb2c83fc81cf006c00e82d50646075c1cb8023027e1274002838b06c6545c1fe40238036007416a81d7041634444f882b50489007600d80e7021e016c224821f003a07040be81a124e65544074828b07a20a8c35a8cf308ba0014011847881d3006c00e80e7021e016c224821f03821384074845d0265087e0be810f2d8659d20bec01d0036039c087805b0892154452a85a902fa0704074828a83830bb4326836506d6110415d823682fb09e41e8410f81ce49cc00e801b021e05f408f85a907a209e452a8264823f1a2c463866911de0a2c28981c104f609f4353811e82fb043c14582790036039cb618c65006e0992087c0e7003a043c2a882892e1e5b0caa88c65054633cc10f410f8aa2039c00d817d24e60d3c087828900820a84959417da6ce00dc987927307c6039c00d9551053e090c65a871302fa0a8a14fd5512d8649cc1f180e700364fcc98d91b904f23ae413240e7a4e600dc1f183e7003a0cec8dc93f301cd090e34796c32aa219f4344417d84f20992073c01b0231008e0bd82ee803b49cc9408695053e19b400e871b01420aaa00ec695053e199433688ef006e006c17782ed05620ccc1928331041619fc00e824300465c3c66e80e702fa1ae430e8d3e8563006c1778695053e19b401b84a300a605ecb878e56853f006c14f810f0a120bba14fc29f0e3648c40f2957101421242155d5710d2e3bbc13e8c2284cb0d54074c26509c1006e38c86292aa24c3c15591f90e3218a4300801b198e3f1c158861501d20ce2155c7190c5218048fc8cc70036498c38c8aeb23f21c6431486010036331c158892b05563f1c30a80e906820c14603850515050ac67e381332a0647e49a38c10855718ac7e3845705621c64314843921a603d4a7c82ab06423422155c38705560da41b589f100b6297a270c20b24e60a2485b80430c3a438c7208033006e03c40738e1f28fe47cc87784310b89099607882650085137e035861502320f92266c64d0ade28a2264c37d01861da2261c3c70dd512d60cc83568047011451580230d21022e0458064828b0514002429d853a23c2257cc252476001224cc5070571040e08c806481334c6c23740978932026404b82e10206159c2dd845483df4c6c08c41038932026417081030231008601081ee89530084673449b80424fd220cc021083105c6010817089330084b9e41a78042069a24bc0210dad01ee010807a892700848e1448b80421a1a220c02108811226010857888df0084237447b804214aa239c0210b2511b6010850e8213008408442ad80420ab205dc02101750c4e010831288d700842dc445380422d0202fc02100bd112e010881c861b008418644498042308221ec02114c910d60108448885700844e44415804234121fec02114a10fee010940a87f3)) (q (ReplayFast.packedGroup 6 0x114406d8cbd08060ee40678b93002a3aaa025c04b0026118c067404b886a0f7a019c21b08ed002e0058d7b02763ce40058d7b024e040421a8e1b202200cc9ca8ff10096002c6bd81272022040425284bd206e195c821400b8016040421a8e1b207e04847f88be101263ce482181cb02220c72090c10123b24c82080c1010242002c6bd410182023abc0908d7b01262f8481f904301623ce2080c1211af6002c080901b07aa01940e085712075040681f8eaf024235ec7f88179005a1b5413394b72926454c39990430e4251ecba384eb020240da090c1271d5e404425f8eaf006a00dc9ca8ff104d63ce4025c4f7207d002e808800b086a4a540c5906f0096410ca7187c90e42048481b85f70515048681f80132e8e059a025c01302ba4e6467590371fc2048431e903f0096059e80d843f0231057625e84a520864e6481b400b80263abc0bd800b00ca05740a6c463051d002e0bf84571d5e05ec80884bf005e059c1d9814d0fa6406c39e903f001601dc129813304ce46e47f882f706165ac47f085510236386c057885a8017404425f817b18da002c026804f10b6068405782031c361d9c020805f034600fa0bfc4571d5e05ec80884bf005e01ac0b383b3151e34a43e9800b1e721cf442d8079207e094c1339305014245ac05b4167a2a640fa0aec46500c905361dd858c822301ac939827107aa044208ec4f900321e6208ac54d02cd030606080f681ab26ec12d806f14e1004e315801301a9044680d825304d254bc0498f3920861674058839f1d5e134c81b40d581aa5afc315871928a247e4aa8915f0c020dc46638643163e5364aa3828a81ab362ca97405f813a02f2006cda100be364c08a8d230b56464400684bb1b35003608a8d2301aa366402f8d930512356c2ec83d51b2a0e8c6cf859b0222014c0248475023a13b40068da31856367407886c1081e365c96f82e1013a3d445e18d69087619cc0598d5516bd04560548114801b18d42d984ed098a1fd43fb87d7001a160208ac05f1b26012406a8d9907aa36546cf817f2d3e52d46cd80111b45044602f8d930b5610d498a817e81ab017c6c98da108ae106c20284711b3a365c61580ed05c20bf46d18d9b0342014c1d4863501e20bc48ff811d108a212c3f992710902141c0a4405f9b4206b406a805f05fa3af206ac3b11cad017e1d88e5700a6102c21084171b2e36746cc805f094212cc0888d9a80bf06a42058d971ad2066c04e80410842367402f8029022a148c14480bd284203540d0843b01e2356c2ec866100a6168c1d987d30f9a1d6441a814d0bea5be490d836506d605746d141a9994606a20d6c4211b3906a66cf8d69026609c4307419b8c3a367a0bfcd23084e36720b2c6090bcd044e000869481cb0f14a15408782ca14d41288087141e080c072843102262c042fc8461018a1c348f787e90776137a0b2c087141e094405780e50862044c5808461018a0464386854d22de0dfc2f183e90c3a117a043c0e5086209440898b0108c2016c5818087023217c42a5916e810f31fc57d80e50862044c2ad8086826b0cf42bd40e582262c04128846715f2044c58083fb01ca2a8416685fb1ab204d2072c0e507f6044c58081350be2152c030865302ca047c9f9416587f6152c0728113160217c403086531366141c57e814b8d2a59141a0413580322c0a072c0e5141e037430883fb02262c0417693f3269a016c5778b030d3e17c47258653023f09a434a40e58032044c5808251160614dc07241139366362c2848afa81cb4f64577408784a22bfc5808af919121f9c4068c04804b35f41788d3280331fc4000c66b2a5e19a404382270cee196400080250e26039495686d925021cd400c811f05120a8a043c0450092000401280570446006a00cc057002b142415940018cc619a409a80011d0a1b3c3358713002a4694a9781ac802b198c3348001161219ac2ef828b232211ba000c66b2a5e005433586cf0e261cfc33484110cf619f461180010032516c11c9229141900663678513000209c400ac08700021b3c289801b0cd21c4c2088c230cfa19ec0898457002a19ac02d856307e2283400c8b970d9205fc1ea83c903c2066c918804103510066a6585fd0032052a000c6690d9e1c4c2088c230cfa044c00a866b00b60f6400080870ac62e5c18f94ca810f0464089400180021b3c04381190297158c1a283f11c3d044e00a80250cd6016c0ab8005216e338a06cc33106ed00f600d93c1041500560128509002a19a4331803d1612239c58588ef0a6a009402d897d04922214443839b1372267c93293a310e6263c10086770295005600a836306d2016c06c960d0cc619a401e88e711de2c2429a8b5102ca044c4ea41658a120092089c0b7134a223c44889c50e1a08fa00ac0d900b619ac3318669007a239c4778b090d9e14d40128713061a005422c81130a12260c43e887f021a25ec0b28200822714244c4401591de094c37c89e90266087400a873481b3198c334803d0df20094335805b13d20cfc06c94310cc619a401e80a111de1be433589e9067e16f409940d986c600f405086630cd223bc37c866b13d20cfc2de802501b227440dd8133022506ee729970d2545044e284899281b300f405086630cd223bc37c866b13d20cfc2de80d8807b1b3c28996ff0d9e1c4c01e8669049d) (q (ReplayFast.packedGroup 6 0xbac7f64053812e1a4c029809905be3a6a04bc2e505d63f4404c84ee80af002c205825304de0bec34981fb1ae1012e009800b004a001c144804100ca012c02f84170d42106c7fa855b037e0e141c18b050be20d94066404b80ca002cb4280258026015c02580650016049c21a809701a200943608384804b015c0258065012e049c21a80251856449a012c057086a049c0258065012e00940054097802611940a64025802603441c283830d7a1ac4012404b80ae002c093801d000e0a24020843508ae0f54025853509ae132c04b80b51786028c6048321270e5b0ca1080d106ee021c43c93d281a311fc00240a380260ef49fb832106ee4e1c02ec01302fa275a025c013003a08941ea800700ae01740938289008210d49c384331ee202f40638c5307a6012c26880a325023024a10847b00c6041c7ff40a38e6a1a2c346886903a9012e271839d032e012c20e405d8026040a02bc013024e007411280070512010402b84d100ba4c6c08c86651182239452d823b114e0f9202ec057000e134400e9387002630ac21a82cd07820acc24e830d1f2a004c1598bab0931015e009805d00ae00740038289086a138c9c382cd07820acc24e830d0a961a5419e96c3241a5084887809586ca106202ec01d270e015c00384cb024e01741ea80132e661264159405d80260f041668007008210d41f282b3093a0c3405a86ed0931015e144801d044a001c0208057023e123a02bc01d000e10d42718289003e049c112805707ca0174144931b000e010414882a32ac2121cb0e405d84d2070202bc01303dd00d60098118803b006c0098551000e0a2402084350016015c01a93f724e60384099820b003a01949ca805d012a0bc47508693084202647554095800a010c79680b101e1017621a93f7272a10d4939901327ee038479d9041200a5c3c2cc8007094200940eb8860806b49cc02b800b000e0a240208435006a3a843498421082e025475540358aa2015c00580070512017401a90130082102c20b9027012b026403240358082015c0058551006a1af406d80a30512001c06880b5013a017404a856681a302f40d080d081b703840998a7081a312847f3849f109649c40a48179006e35b204ac0131f0a401c04a800b0bb214349d08b9d023210c41f787e1104a47fc919900a8147015c2a880350b6e002a04cc09d0a46017ca10855b038a120c91382af0b96164446e82dc80bb10d42744035808649cc8028435000a001c2508ff5006a15f409980e10d29015e0058551000e1284144843524e65c3c23e858510be012c27284e902c6518c01a86490f921dec02b900504aa3f4a02bc5b71f2205d465c90268097131c1c786ad02e900e646e8316800f0a240208435000e16a40258039016a3bc4a2f801300b6498c44087990c86344402b88b500ba0264654405d80260f0420c82cf059a0b441b282c7000a413c259905280af004c3cc864324c61cd465483c10832114c1668365000900e60258007008202f401c801924c6313407f87fc8073010402f952f000e16a414481cd00720eba025c019000e0a24020805d0096034403280570aca4e8424d938728bd015e02b800701460172068c00700ba015c2d48289008200e4051c1bf0ac216a43cc8d0f0c864392025c00700ba30ac0258435000a12fc7fa405d809610d402e4057800e012c2d484352622015c2b0851f0145033600980a9169608f4232870900ca178c96f80bf018647b455b40a3a6864b3a025c041019a017c009800701a2498c0f380a3019e002c14480a91102012c2f88421168604c47c240d1819a010402d805e819b03340f3800b051202a402d81ed0095033606681e7000e16a4144804102b600e600985690ac609d4367811905420afc01c81652996190c5848526819b079c5ce40a3aa5e0a240208ff5001602a401f842100be016c025405daa5e015a025c013019e0c4c23680650232306c32540078026001c0058289086a02a4051805b0096033c189846d0be2019408c931b01ea306c29a805d1f2a5c7a051c013009601ec0258289000e028c066839d13ca28fc21a8b5901a22c4a066c289000e012c2b480a380821b6cb17872b03ce02a4150805f057e4ac442c803f01ea004c29a80cf0536306c1bd404baa5e10d4b47800780260a240208435000e006c0258019270e11cc07d819f003e0e340cc87b106b1012e00c80130b5e033c051804b01ea0ad40e981c9093a09fa051c01308e61b1c002404b912e09a45d840078026006c825805b086a001c167845307820ba416640078036412c02581bf044a036c14484352636007c5cd80a326ba001c244869504de090c1ad4007802614d400d904b2a5e016c0038561019a03f424a88e5013309ac04c40cd802609dc06691012b320dd2051c35301464e2411d859681b7036c07fd3870035036e00c80da81f7004c1668351028a0c3206dc01301b60a2421a80bb26360f0416681430565036e21a8013019e188430f918905f1007600584570c36465c99d801c8097004c36d84350152012ca9780db2d4a04b41ce80cf06422d640e4870f037202fc061862f01e9036e009952f0db60a24020843501b602d408b80fb08a619cc3178e5081f7004c36d8d8900060efc1e088750ce5036e00984ad01fd012e00986db044a010421a845700964c4477880fb089a) (ReplayFast.packedGroup 6 0xc8494d8b2d064e0364190929b010d0366059805b06620cac576818106420cd419880d900ca016c0b38147152d059e33f805b0d2e4f9c02b841d154e55e42fd82290b1d02ce02d80b30a12072206cc05b027902ce02d813d00b63444052806504b6036428380b30cfa00d407283f882cb000c83741638be2002a009c013099900f6009803c802b004c00a4139802604e20aec0130831054e0098170829b004c0d3407b802601ea067c013019d0526009820a828f004c24941458026122a09ec013070904c600983ac825b004c239412380260ab2090c0130619047e00984488233004c215411780265352088c01307ed042600983d2820f004c1e6410380260f02080c0130705032600980c881fb004c8c640fb80262c2a07cc01302e503be009831a81db004c28e40eb80260bba070c01305d9037e00988c481b7004c22240d180260b3a066c013059902f600982b88173004c15940b580260a3a058c013143102ae009823c8147004c561409d80262a9204cc0131355025e0098ac8812b004c56a408d802606da044c0130361021600981aa80fb004c0a34079802628c203ac013137101ce0098b6080e3004c075405f802602e202bc013163901560098a0680a7004c555405180262752027c01316b9013600989ee8097004c5b2404180262dda01fc01316e900ae0098b6a804b004c56e401f8026022200ec013163100460098ad8801f10d49878657008a4e54007972502ae33d4a9e815509b6048c092833f04361444223907c801f004c987800f02a6054426d84dd0d6a004400e80730792327c1e38c2d031a2f4a00ec0110b52003c35a868d0d1619942b6859716aa0f3c16c4011801e4e5426e83e2801f016c345868d29624e543cc800f09f24764947400f808a195c5c14009801e049c70e84c11c3204dc70692d1074219243e487cf0f96095441287251c0e002470a864f1c3204cc5c88df0801f3864690801f0022003c39e87d310c2007200fc4bf003b000c70640119c32000c69093b9177238342cf801d1c120384703811b00224b1a00ec02d0c921f2c39287d30e7a167c13385d31a2e01e40fd870d040e013402784690ece06942f1401185ca382a007c1332e0237c2004c635291e53dca728e071c12002c2f480e11be1000e0058013004a001c007859b0056000c70e801d00ca101c07780ed1c2a129c00880cf1c1e13641eb8ddf1a42002432a401d8056009400380031c3a003cb4f83d500fa3852001c41f00ca00ac34a80252d3e000c2d5812717c24c541ea801c80070094b4f841f00ca00ac34a8007001e166c00f80030b562f8498a83d51e6240740588ea2803f1a542d58be1262a04cc79a801f1d51000e0158025000e003c00880ab2822000a015d6350049003e012800f01da40d470c808d0b56049c98a8ead015635e2012c00700561a5401f91d9004900ae5f0802b23b20f0c025403f9c2e106c03283d51c1e108c2cd81271a4254bc34a804109a2099c1cf8e14805700940938007005601c46908ddf016237c2015c0252a5e049c099802b09a2001c6908ddf1c2e37c470a841b00aa476a015c007007d0096a9781270152107c21380651aee3aac1ea90392032166c01580ab1fda40cc5f084d1007e02c4012402b80561b52025c00b007e012c70b8e151c32106c00891da8097002c213841f206640e403283d500224062020ce09084e3fb201fce1d084e40f2012cdf1084e3cda00fc5b500a207c200ecd6f1a6635146be855f1ae9001e00c8025000e115c00e801f193e017a003c013086a012c01f8025003a094c00384a105124e1c00f82cd0782017c134826f008603c415980530be256cc02b8c98803f012c012801d044a001c14480412636007c03a82a111824ac4332955080eb004c0038041016a4d746168119012a04f202fc013086a001c00e93870096001401f80250512010416682b3027e017c18682d1085602d4851926d187a148c04c9421100e106202fc013003a4e1c01f828917360b3433f8435000a04fc1868cc904d61b4202bd369049a3e7a029c07526d23d5a025c01d270e004c02580b5007e007400382890082014c02b931b003e00a461683290232025406f80850c9a017c0438361057a0982042c0130212021404b838906ba3d2415e825a812f004c5b280a516c60fac1bf40958ab61234a48408580262cfc11a82bd1695017e009963906d6152c1b285f1166a08dc8b7837f0ab60fac59d405780260b3404a83c080a7012c012801d044a0a241a9942103224e242cb8053272a4a02029c01307ce0f8c1e381188097004c01f8041017a012c3fe828506a1012e9c3801c807f004c025800b004a001c2508289008210d40298ff5007e108404e805f1ffe068408c855b037e071404c931b088610fc91381fd0b16237404284f30bba3ff2029c04b0016009400e8225000e0a2402084350152015c02f869302b6159c04b93a100a60dbc09f83631395025e00985350232159c98d93a1231a17c412d8c1b154d015e009804b08ae002c012801d044a001c14480410152068405a811900a64c6c0099387118a015c20e867d1e81015e00985f10d8206ac07c8aa480a7004c21a811900a63a8417282eb05e23f547f390130c8a09bc21983e3067a1a3416b83c70bd6184a029c0130232002c02084350b46108402b80531d56)))) (q (q (ReplayFast.packedGroup 6 0x214404382bd06ee0c842bd406980d201d400c8aec810b19bc33388f080eb004c932806900ea02c4505904b010e0af404240b180264994034807526d64e1c043407590321f1440991c50422004c0808a61057626bc03781b3072a492405f808715c64df4688861115be47b44388a0a80d3004c0808069010e0af41bb832b00ea02160b1801280eb00644dd406980d201d400c807b802629c415d8d11143603547e1407580d23444009807500f627ca03ac06926fa004c146801d020201d4531807b8576058a03ad265101e20e491f880d0f5a0844386869f036a3f143d9944306ce48b493d94a505921e04412865c80d30074a1c807b067e032200ec069003a086400c825b00ea004c0808085010e084cb7d880f1072031c13c826106c23c4a00ec01900ea004c0808085010e084cb7d88190f8a01a49ac88c9003a2a9c1b08a9f133e0e541958a4d153a19fc190809184ae331407d80c6803b01d40098101010a021c10996fb10321f14464832126b20af400e8019012215ec063827900c60364195836115bd024603a80130202021404382132df620643e288c926b2007400c84a101222ce419a806281230c84b3a86e70de604743d8401d80ea004c0808085010e084cb7d88190f8a01a400e816913fe4d6446483210032098c11983950af627ca042c01d1a2214244be406980d201d6250806b80321512034c0130bf60a3400e84a1020201a404380cd04260ddc99496fb101a491401d816900d6021414a406b84520c84074800701a500eeb7d880d248a20642fd862310821c3460d855726f60a5c31c809106920d2c264803b02ee0cdc3d48d0680d3004c2fd801d003201a412d824901fe08346ac4069802617ec1be870d0202084493282b50aae4dec408880d2a26188c03587a5248a166c14b86390bb208a42da8069016627ca034d29b270e3404190898f01c601a4530401d80320074009843700ea1524103801302025bec407923f0342128412d82610282057a03ac0b10686152400e80130bf6081c08096fb102620f48e2880d248a1c3415a829703ea18e49bd940920ba4a442da859b0d7d0076103801302021524b7d88190f8a01d4060808726261f1c464801c80eb01d4060c549034212840098157003215a40608401154e17c478c40c1816206842508157040e004c08085492df6203c3f1923f0ad202bc06089bb26fa59f40c38af6818302bc2f8842f097e3c62058c509049101d604380b1003201d2058c01304324dac04ec019154d021613980c680eb021c103801302021524b7d88190f8a0684250807526b2142413140758342055c043832104b605040749383033e03b4070406d80da030202bc279018d0076079835f04c1004e0808013010e02149c38019029201d4037803701e20074061809d26fa344407e401d8026021c00c80570e1201d49c38085042200f48e288130a1215d4a1f9381019e03e429a801d014e02c207dc22325c103b609193dc802701d407c80130a12033a009c387164e004c179825927b6015c0f581e302de03b413680b126ba073a009c387003a14e4009811701da051c0324013870e006c06695c301da566400980f38246031a053c67d035e121420480a7235257542f040e38b9e22bc45893e081a7146c445930700b103260f282da801b00e400640a7890a09640f5852c81375c7cb8d83c503e611d4071844e8117058c12d40818006062a013c18f1746092c0134015802a0342033c19d276100ee2fd80c3056a0df408780d2807307a401c8a55007651840409281096a049c0f48a5500ce2ba4063800703fe38b201cc03903d229543229281025e07a452a92812ae200e48d5948915d2001c2d48127049e0b4c2618144807307a452a85a9024e00ec01c864528c22ba41498081000e0324145403983d229548fe80070b52049c01d813b062e1a0c01c81eb03e6162c2c882830116029a033c06703d22954a308cfb01022ba432280070b52049c01d81132ae24a04931828b01925224a078195049e1bac261811907b2026c03240c98a362ccc0958c6b2b6d026e07d80c906620c52033c1e90076019ca2f408b8b2e0fcc01a8c7280cf07a452a826b01e6019c44580ec80cf03cc033826b000e07a452a816700b655c444580e908d201941ec88690516026c3cc86432e66022a0b3c26b03d22954035888b01d23f0c11940f383d2295467d406784d607a42d48a55024e222c03383d9000e0a9429a8e4507d203cc0b384b70dfa162c1f88c7282cf046407680e927e60af41bf81c681e703cc08c829127e60b0c1ff40f382264cda033c12707ba09ac0f48a552ae24e1c08c829127e6019c244811c818f001c14540b3867e09c204fcccf020500be37091b68013128406c809f000e382470b80091bbe003c26c84cf1c3a383470a8635038600bc9ca8d2080134ee452a8008813f016c04f813d00c9027e06c80b300b6115c0b3815b0e22141c98981b9007e1f0c05f80c3018a1d34012802b01e64c6c30883c500d6027c063845482cf14d406c805b02ce00d40b886b500063e54274971f0d1a4ba45af41718a6a016c94d877f16be4ea41e2800309560fc431341678a6a05920adc457085a01ac29a81670006056a0b3c03500060bea063c0c7076e0bea06cc321253602cc02d80d9009611a40328167028e2d7a0b3c0d900b6) (ReplayFast.packedGroup 6 0x165400f400b8036002c2f88019001a006c01d803f027a008402083351359010609e800b06ee109c0ad403b801a00fc00d805f001617c410a805b045a118c01d403f8292006c00580190be2297a017c07d015601c43d7808880574de467a401f819e00bc0a4800d0e2200ac00e801b066a006490a80710f861ee4847845701761a1404d8485003d00ae0a4800d009600bc0068149056e0cd4037801908ca0ddc84781050a7200ac0318040805f0524006801b003200bc0258507066a238c01f404b8032013442b8008805f0074283808c801b0034047800d003201ac17a400d803200bc5af800d0106084406f801b00ca04449d480790216204c8e2806d009601bc28391cb01ee2d6c02788df015202b404380bf018617c42148abf07d201ea025c01b003200bc5af816300a100be00680830422006400d806502224ea403c802f13ae014402e80610ca6052a017c083042200649d480df022215d4409883d238a203440188110f4a006c032806f239603dc05480bf03b20774061868508ea00bc5b18073158259146ac807b16521b8ca3e832d01ce0c22017d3170a32145c017804a80f3044410893a901be15d440991c500da20343f3803506e601e403791cb249202b45a78b5311aa021a03cc9d300a232244e640638cfa0392006c01b00320444041821101be0194006810b0a9601e4028805d1ab24dec37089a525ee4ad40314079810600342a580650036006403c855b01be472c0548164801b0024041801900ca2d7c4eb929f27b601bc1a0800c80f3002408880df244201e431680af011501e610880df244215d403c8a330be24dec6ac8a010dc24bdc95a87fc81070064041408f819e1424028408ba396275a043d43f101a200c34e840d084a27d499f8e4b011e12c440d408582d60d940044083814a01ac044407b8c2211447b2810907b2349a033c211022901960328019150d019600d81630291015e2e68cc680771d8c004401d803a00640fb403186c6002200ec0b508c60074086806500621adc2f8803b0ace0de4686822f26fa01ec02b403b816a17c403280310106007408680b706da035c99e80b9007607e2032c0310106007429e810c80af00c4041801d068e02d4386810d0fba203407f871b1082188c30b93f9001100c605a8463016a00640fb8707006205b42fd801d021a4e044068813248a20f402b8065045e0674359835904e6021c0c2801b00ce48ac2e3829502b20b8c12e8084810f00640fb8031270e015a033c0b502da17ec0c2801b04560a52032c75f0011015e00e810d016e02e41d54031806207dc033822f003a043410380b50a9a5d0c179880f0532002491f85528077184406e80b50e0e0074086931b269a09cc7ac822e806302d4231801d021a00ec1d58031016d00ee018803b016d00c600e810d2702203c91f880d0f5a153c1a3828d26fa08bc1fa83790f66057ca2194a50f06015c3af803102361d5a02bc0b50e0e00740868555001100ee00e810d070e09b4075813501d1007605a800900ae016c0fb8d11016e10541b5803b256a0074117403b80b607dc688803a80af019405a85f1016a118c04180870ca6554434e853b0116021c329800916f6056438d80b50e1a077c1178191254a0cfcb61818506ae3d7402b408b801202dc20a836b2689021e29d869d0196344420a407b8bf605b203ac36b2041019602d81f680af085c05a937d0df605b405f872c807702d40b685fb017210546ac401386d6002600c80090026022c004806504b603fc0668087007605a402b807480cb0194190811280cb03fc03240758012096c0098169040e098434f836702d501960048101010e0334032825b04da00ec0b44065810e0024080805b01e605a4130835f07da566202bc00902020e1c1d5826d01c20334091832127ba03a201dc00900ae09840048d11010e084c00c825b00260d8400ec69f02d5002600c800900ca021c009801d26d610dc553401d803a00ec0098065010e23243e0883d0f861d3400480cd02020ddc386904703e900ee0048065019a021c080908f154d0076004821100260404190801d0dc217ec553854b0be217b4065401d803a00240328013007627fc50d897d046606042838557142a4f6cb76403b8076002403280cd010e08440098101266a1f0c3a68075208a20240c089ba80eb002403280cd042201d4009403b801201940668211002600ec03acd59154d00ee0048065019a084400981010076152c06c89ba803b002403280cd0422007400980f50bf600646ac8b1280cb01949c3807500f5019604e801324d2085c0638273052e01943c4409d80ea002404e40858676003203ac013270e01ae00d816280d300e41384065902a0194932400980d2002429a806500b6064c58d40658a6a531c9f686a70e95002603480130202021c15e806b00ca002401a80dd00b614d400e86db010a45ea004c08700260af403480750a96002c00e8b13143626ec213800880eb01a40d094c680d700640348b1b00d2531c043806b00260af403482110e1a040405088c90f7e1d6c0589445085a077405480750a6a060c09b8ce904b2152c20e40b18a960352050c0870a96062419a89ba80d701ac03440758a9626ea034c01300d2021c9ac926510321f1403a801900ae021c0098b39072a018a034c0a100d101d603480130202)) (q (ReplayFast.packedGroup 6 0x2600080050d2a19943bf800300224b94ab880450072517c1f185c3198e0024012805b05b20a0c00f4009802e00f43768030800b000421a80050002003c00180090072327c1f1800b008211ac1e280468017000c002804f193d0026001800500720192002c001001e55440228003001a00dc00d834102660f8c18892e5074e04a437a8033037a10d48374001800e00740098015000a00240058001003a16a43cc86430046004c00d8223007200440148d0f000655c41f3803f006a031c16982fb003100760038005000600e41f380130036002c332877f006a111c17d803d061e0102005c695000b000c004800b0026006c01c800704d2088c002868d0002498cb938799193e0f8c32184f9009a018402f805700a60066016802724350016009801b04d2002c004801b0446089400395510032008400240138072000c00380668017000c005803907cd002e001803907c6002c063818d078e00d2005c00b003609a4003833d00060024272920d018e3d2c1f0400b8006001c01c80128007002c312952f0006002c00795512d860c841e1804507620ed426c84350032007401c94a1018e00ac0a88cf12342027ca3e883b0176076a015c0c704e60114a83815502a6049486a90b706ae00ba00ec00b09b200640018435076a128400795512d860f0c02283db07aa5284063802b17ba51f400e8151020d00769da96c3008a541c0a9824120aa165c0318050801754bc001801b018e007434a85a70012044c008866509ae002c0208055093a017400381d0803b0074a974005825a054c0024021a5d600ec02580410286015200ec019018e2f8402485ab000e00e4004927304a6000c0108093031a135c2d681d102a60074002804301e20f543058e3912c900860048039000e000c00c8be1009216acaa88021003a4bac0e880590076132c5d58047008100760a9800521aa42dc00e813f00f90086aa88039000e000c0638be1009216ac939825307aa008497581d10ab651f408440218032054c00280f102f60082023c507008d00961f380250065019e00983e6802301a400840658026327a016c7871c3d00860788043000a38e40168c3f00ee1cf441894e70041004e0098080809f09a40278034802b0a3400a400b853a002a031c28d0299005e00b800a80c30e34005405f8586002a02ec28d0241016e14690bc80af32a40054055851a040a029ca5900150146148800a809f4fcc005404d851a036a025c28d01a1011e14680bc80830a3405c403f9456002a01ec8f1001500ee153800a8063494400540298472002a012c447006900867ab85f32229007e34a805709aa47dc914401385f600d2008c133001b006c0a48163003200340088d1113f9004600c8011002629fc01880190022004c53f8187029e05243868e5c80270064008814f029200349be8437001500460068011041a03bc01081490be20de4118937d0016006c838400d801203bc00880190312003419883772b66047a008c1490e1a004c008801f12f24df44c98187003a00c472e401f802600440a4801f26fa016c4c9899d0d3e0212009c01901d600342c1801d041e26740a481310312119c318401180164e1c0088149003a10dc02d897880234e1c00d8149003e002c2fd8d591339002e00986b70076002c01f80110cfe0cf40484011801600fc9c38013003e00444d28025158200440048205014611a4a1f880f247e116c500880d0fce1a7429d850901ea1adc01d8139019632243298abb0a0e5b0c55f964d078a562c4e840258022002428480f5040a1adc01d85470ab622b45004013802200f400c8ac48023004400982bd041e006401d8469004a23241bb87c30a6a205401485470022423c8448ada8053006401d800b007e19fc19e8cc50d2e095c005803f233e088c014402580260044234801900120af419880751359004e1098019042a004400e8009284a1f0c40a8f988023004400c802480230264008850901e9004600986b70076010402a819127a20264005803f0022014c19e867f198a00e431b86d1233e0b62008c04100aa026402f820f0656214c3e188150a0e0254232937f287e14d405380108083026402f907b001100ee01e803b00822b14023835d0011011e020803b007a040c56280471412009410a932f0f8620544d6944d0a1219f407a8c0515b650ac685906307961abc6634047804a0854234835f1111010601d869f007a010402f8205003e0d840b54041807a084402080a308ca042c40c87c5013250940044041842200ec34f803d008259440b5404186c20af4836403d80164e1c01f403b8076006455c403b80120a1c01e8aaf02ba00ea01ec9a3001600fc28386fd156500ee1b5906c804322b4004400b84a6002c00d803b003200f40128021135a1c347e18a0925360c8419d8507155a2b5c0b0850901ea011c56d853900fe472c73181370152031402c971f159500f601e8041013100f6129801b007601bc0b182090016006c384846500ce042c02a881110264a6c3ad91c5064200f4924850703ba025c04a81832e3e04dc7b1404184a601aa01dc01d003e094c0058019042a017c00d84630be235647cc854b00c21b8c37088110ca605ac3d28b7b04420584196830705ce0022010c21500de26b200fc211041a0072005c00d007e002c1978008801700ec005800d0036) (q (ReplayFast.packedGroup 1 0xe400083e3067e0cec006857f0265000e000833f24e500060018001008a001400881130d2a4a04972947300124aa46878a5b0072001c91494d910c5) (ReplayFast.packedGroup 0 0x633ec00040038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34952 : (runProg 6 (evenMask 217) (s34952,get4 s34952 0) p34952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h48 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h116 h118 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R (R (R Z7519 u88 88) u94 94) u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z5091,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1925 38),Z6166,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2834 127),Z6939,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4052 u76 76),(R Z7610 u118 118),(R u100 Z177 100)⟩,⟨(R u86 Z1058 86),Z5261,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2107,Z6410,Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R Z7057 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z390,(R Z4743 u76 76),(R (R Z7716 u94 94) u118 118),Z390⟩,⟨Z1351,(R Z5539 u90 90),Z1351,Z1351⟩,⟨Z2241,Z6660,Z2241,Z2241⟩,⟨(R u127 Z3261 127),(R Z7150 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4909 u76 76),(R Z7842 u118 118),(R u44 Z585 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5956,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),Z6808,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3522,(R Z7399 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3771,(R Z7542 u88 88),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5126,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1941 38),Z6272,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2878,Z6961,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z233 65),(R Z4120 u76 76),(R Z7634 u94 94),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R Z5420 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2136,(R Z6486 u118 118),Z2136,Z2136⟩,⟨(R u63 Z3140 63),(R Z7085 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4770 u90 90),Z7744,(R u1 Z426 1)⟩,⟨Z1394,Z5591,Z1394,Z1394⟩,⟨Z2328,(R Z6717 u88 88),Z2328,Z2328⟩,⟨Z3318,(R Z7172 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z671,(R Z4953 u76 76),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6008,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6827 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3572,(R Z7436 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3831,(R (R Z7565 u88 88) u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨Z960,Z5178,Z960,Z960⟩,⟨Z2006,Z6318,Z2006,Z2006⟩,⟨(R u113 Z2943 113),(R (R Z6990 u94 94) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4400 u90 90),(R Z7664 u116 116),(R u15 Z305 15)⟩,⟨(R Z1205 u22 22),Z5459,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2152 44),(R Z6532 u94 94),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3197,(R Z7104 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z472,(R Z4813 u90 90),(R (R Z7766 u116 116) u118 118),Z472⟩,⟨(R (R Z1441 u76 76) u90 90),Z5687,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u38 Z2357 38),Z6747,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3375,Z7325,Z3375,Z3375⟩⟩,⟨⟨Z708,(R Z4985 u76 76),Z708,Z708⟩,⟨(R Z1788 u36 36),Z6054,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),Z6856,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3617,Z7470,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,Z7590,(R u65 Z127 65)⟩,⟨Z987,(R Z5222 u90 90),Z987,Z987⟩,⟨Z2040,(R Z6372 u88 88),Z2040,Z2040⟩,⟨(R Z2991 u60 60),(R Z7014 u118 118),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z353,Z4532,(R (R Z7694 u94 94) u116 116),Z353⟩,⟨Z1291,(R Z5510 u90 90),Z1291,Z1291⟩,⟨(R Z2184 u108 108),Z6580,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3238 63),(R Z7122 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4856,(R (R Z7815 u116 116) u118 118),(R u15 Z518 15)⟩,⟨Z1504,Z5744,Z1504,Z1504⟩,⟨(R (R Z2395 u102 102) u112 112),Z6786,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3454,(R Z7360 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z742 79),(R Z5037 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6108,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u113 Z2743 113),Z6889,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3666,(R (R Z7499 u88 88) u118 118),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R Z7524 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),Z5101,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1929 38),(R Z6240 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2846 127),(R Z6947 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4068 u76 76) u90 90),(R Z7615 u116 116),(R u100 Z186 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5285,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2113,Z6436,Z2113,Z2113⟩,⟨(R u127 Z3063 127),(R Z7066 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4748 u76 76),(R (R Z7721 u94 94) u118 118),(R Z400 u88 88)⟩,⟨Z1366,(R Z5561 u90 90),Z1366,Z1366⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6672,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7155 u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4918 u76 76),(R (R Z7852 u116 116) u118 118),(R u15 Z622 15)⟩,⟨Z1617,Z5972,Z1617,Z1617⟩,⟨(R u113 Z2528 113),Z6812,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3542,(R Z7404 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3794,(R Z7546 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z917,Z5135,Z917,Z917⟩,⟨(R u38 Z1945 38),(R Z6284 u116 116),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6972,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z247,Z4168,(R Z7639 u94 94),Z247⟩,⟨Z1181,Z5432,Z1181,Z1181⟩,⟨(R u44 Z2140 44),(R Z6494 u94 94),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3154 127),(R Z7089 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4777,Z7748,(R u65 Z441 65)⟩,⟨Z1399,Z5603,Z1399,Z1399⟩,⟨Z2339,Z6723,Z2339,Z2339⟩,⟨Z3325,(R Z7307 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z689,(R Z4960 u76 76),Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6024 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6831 u94 94),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3581,Z7445,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3847,Z7569,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z964 u81 81),Z5186,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2013,(R Z6342 u118 118),Z2013,Z2013⟩,⟨(R u113 Z2953 113),Z6995,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4440,(R Z7671 u118 118),(R u15 Z318 15)⟩,⟨Z1248,Z5485,Z1248,Z1248⟩,⟨Z2156,Z6540,Z2156,Z2156⟩,⟨Z3201,Z7109,Z3201,Z3201⟩⟩,⟨⟨Z482,(R Z4823 u90 90),(R Z7774 u118 118),Z482⟩,⟨Z1455,Z5701,Z1455,Z1455⟩,⟨(R u48 Z2361 48),Z6769,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3392,Z7336,Z3392,Z3392⟩⟩,⟨⟨(R Z718 u94 94),(R Z4999 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1798 100),Z6064,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6865,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3632,(R Z7476 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,Z3980,(R Z7595 u118 118),Z139⟩,⟨(R u82 Z998 82),(R Z5228 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u48 Z2050 48),(R (R Z6390 u88 88) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u124 Z3002 124),(R Z7019 u116 116),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z366,Z4628,(R Z7698 u94 94),Z366⟩,⟨Z1298,(R Z5516 u90 90),Z1298,Z1298⟩,⟨(R Z2188 u108 108),Z6600,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3249 127),(R Z7127 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4882,(R Z7821 u118 118),(R u79 Z550 79)⟩,⟨Z1512,Z5825,Z1512,Z1512⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6794 u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3463,(R Z7375 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z746 79),(R Z5044 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,⟨Z2755,Z6897,Z2755,Z2755⟩,⟨Z3682,(R Z7504 u88 88),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R (R Z7529 u88 88) u118 118),(R u1 Z15 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5107 u90 90),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u38 Z1933 38),Z6248,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2852 127),(R Z6951 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4079 u76 76),(R Z7620 u116 116),(R u1 Z200 1)⟩,⟨Z1141,Z5295,Z1141,Z1141⟩,⟨Z2122,(R Z6444 u118 118),Z2122,Z2122⟩,⟨(R u124 (R Z3119 u116 116) 124),Z7074,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4754 u90 90),(R (R (R Z7730 u94 94) u116 116) u118 118),(R Z404 u88 88)⟩,⟨Z1375,(R Z5569 u90 90),Z1375,Z1375⟩,⟨Z2312,Z6700,Z2312,Z2312⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7160 u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4924 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,Z5980,Z1629,Z1629⟩,⟨(R u113 Z2534 113),(R Z6818 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3547,(R Z7410 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R Z7551 u88 88),(R u1 Z40 1)⟩,⟨Z939,Z5145,Z939,Z939⟩,⟨Z1977,Z6292,Z1977,Z1977⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6978,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4199 u90 90),Z7644,(R Z268 u22 22)⟩,⟨Z1190,Z5447,Z1190,Z1190⟩,⟨Z2144,(R Z6510 u94 94),Z2144,Z2144⟩,⟨(R u127 Z3165 127),(R Z7094 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4799 u90 90),Z7753,(R u65 Z450 65)⟩,⟨Z1406,Z5635,Z1406,Z1406⟩,⟨Z2345,Z6732,Z2345,Z2345⟩,⟨Z3341,(R Z7311 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z693,(R (R Z4967 u76 76) u90 90),Z693,Z693⟩,⟨Z1712,Z6038,Z1712,Z1712⟩,⟨(R u49 Z2596 49),(R (R Z6836 u94 94) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3595,(R Z7451 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R Z7579 u94 94),(R u1 Z91 1)⟩,⟨(R Z969 u81 81),Z5210,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2027,(R Z6350 u88 88),Z2027,Z2027⟩,⟨Z2961,Z7000,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z334 79),Z4492,Z7684,(R u79 Z334 79)⟩,⟨Z1277,Z5491,Z1277,Z1277⟩,⟨Z2170,(R Z6557 u116 116),Z2170,Z2170⟩,⟨Z3215,Z7114,Z3215,Z3215⟩⟩,⟨⟨Z492,Z4835,(R Z7795 u116 116),Z492⟩,⟨Z1490,Z5729,Z1490,Z1490⟩,⟨(R u38 Z2365 38),(R Z6776 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3412,(R Z7346 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R Z722 u94 94),(R Z5006 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1811,Z6080,Z1811,Z1811⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z6871 u116 116),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3639,(R Z7489 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z162,Z4008,Z7599,Z162⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5234 u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u100 Z2075 100),(R (R Z6396 u88 88) u118 118),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z3016 u90 90),(R Z7025 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z375,Z4692,(R Z7705 u94 94),Z375⟩,⟨Z1307,(R Z5525 u90 90),Z1307,Z1307⟩,⟨Z2203,(R Z6620 u116 116),Z2203,Z2203⟩,⟨(R u127 Z3253 127),Z7133,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4893,Z7829,(R u79 Z557 79)⟩,⟨(R Z1522 u22 22),Z5846,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u48 (R u44 Z2465 44) 48),(R Z6798 u88 88),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3498,Z7382,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z750 79),Z5058,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,Z6132,Z1911,Z1911⟩,⟨(R u38 Z2767 38),(R Z6918 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3688,(R (R Z7510 u88 88) u118 118),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R Z7535 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),(R Z5112 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1937 38),Z6256,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2870,(R (R Z6956 u88 88) u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z225 65),(R Z4096 u76 76),(R (R Z7630 u116 116) u118 118),(R u65 Z225 65)⟩,⟨Z1154,Z5306,Z1154,Z1154⟩,⟨Z2131,(R Z6452 u94 94),Z2131,Z2131⟩,⟨(R u124 (R (R Z3123 u108 108) u116 116) 124),Z7081,(R u124 (R (R Z3123 u108 108) u116 116) 124),(R u124 (R (R Z3123 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u1 Z411 1),Z4763,(R Z7738 u116 116),(R u1 Z411 1)⟩,⟨Z1389,(R Z5578 u90 90),Z1389,Z1389⟩,⟨(R Z2318 u47 47),(R Z6710 u118 118),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7168 u118 118),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4931 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5990,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2541,Z6822,Z2541,Z2541⟩,⟨Z3560,Z7416,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R (R Z7561 u88 88) u116 116),(R u65 Z63 65)⟩,⟨Z949,Z5172,Z949,Z949⟩,⟨(R Z1999 u47 47),(R Z6306 u94 94),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u49 Z2927 49),(R Z6984 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4380 u90 90),(R Z7649 u116 116),(R u86 Z287 86)⟩,⟨Z1200,Z5453,Z1200,Z1200⟩,⟨(R u44 Z2148 44),(R (R Z6524 u94 94) u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3182,Z7098,Z3182,Z3182⟩⟩,⟨⟨Z460,Z4806,Z7758,Z460⟩,⟨Z1425,Z5657,Z1425,Z1425⟩,⟨(R u48 (R u38 Z2350 38) 48),Z6741,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨Z3355,(R (R Z7318 u88 88) u118 118),Z3355,Z3355⟩⟩,⟨⟨Z697,(R (R Z4976 u76 76) u90 90),Z697,Z697⟩,⟨(R Z1763 u102 102),(R Z6045 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2610 49),Z6841,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,Z7464,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R (R Z7586 u94 94) u118 118),(R u65 Z116 65)⟩,⟨Z977,Z5216,Z977,Z977⟩,⟨(R u48 (R u38 Z2032 38) 48),(R (R Z6360 u88 88) u94 94),(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨(R Z2987 u60 60),Z7009,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u79 Z343 79),Z4525,(R Z7689 u94 94),(R u79 Z343 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5500,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2180,(R Z6564 u118 118),Z2180,Z2180⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7118 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4848,(R Z7805 u116 116),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1497 u94 94),Z5737,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2380,Z6780,Z2380,Z2380⟩,⟨Z3420,Z7354,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z732 15),(R Z5029 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1851 100),(R Z6094 u118 118),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2707 49),(R (R Z6881 u116 116) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3647,(R Z7494 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4040,Z7605,(R Z166 u36 36)⟩,⟨(R u86 Z1051 86),Z5247,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2086,Z6404,Z2086,Z2086⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7035 u116 116),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z379,(R (R Z4737 u76 76) u90 90),(R (R Z7710 u94 94) u118 118),Z379⟩,⟨Z1343,(R Z5534 u90 90),Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z6640,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3257 127),(R Z7142 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,(R Z4904 u76 76),(R Z7837 u116 116),Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5878,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),(R (R Z6803 u88 88) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3506,(R Z7393 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z754 79),Z5068,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1919 u102 102),(R Z6158 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),Z6925,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3704,(R (R Z7514 u88 88) u94 94),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R (R (R Z7520 u88 88) u94 94) u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),Z5095,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1926 38),Z6168,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2837 127),(R Z6943 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z179,(R Z4064 u76 76),Z7611,Z179⟩,⟨(R u86 Z1059 86),Z5262,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2108,Z6412,Z2108,Z2108⟩,⟨(R u127 Z3057 127),Z7058,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z392,(R Z4744 u76 76),(R Z7717 u94 94),Z392⟩,⟨Z1356,(R Z5541 u90 90),Z1356,Z1356⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z6664 u116 116),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R u127 Z3263 127),Z7151,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z586,(R Z4910 u76 76),(R (R Z7849 u116 116) u118 118),Z586⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5960,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),Z6809,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3524,(R (R Z7400 u88 88) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3773,(R (R Z7543 u88 88) u116 116),(R u65 Z28 65)⟩,⟨(R u86 (R u82 Z902 82) 86),Z5127,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u38 Z1942 38),Z6278,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2883,(R Z6968 u116 116),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z238 65),(R Z4136 u90 90),(R Z7635 u94 94),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),(R Z5424 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2137 44),(R Z6488 u118 118),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3151 127),(R Z7086 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4771,(R Z7745 u116 116),(R u65 Z434 65)⟩,⟨Z1395,Z5600,Z1395,Z1395⟩,⟨Z2329,Z6719,Z2329,Z2329⟩,⟨Z3319,(R Z7293 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z677,(R Z4954 u76 76),Z677,Z677⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6016,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6828,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3574,(R Z7440 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R (R Z7566 u88 88) u118 118),(R u65 Z68 65)⟩,⟨Z961,Z5180,Z961,Z961⟩,⟨Z2007,Z6326,Z2007,Z2007⟩,⟨(R u113 Z2946 113),Z6992,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4419 u90 90),(R Z7665 u118 118),(R u15 Z308 15)⟩,⟨(R Z1208 u22 22),Z5461,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2153,Z6534,Z2153,Z2153⟩,⟨Z3198,Z7106,Z3198,Z3198⟩⟩,⟨⟨Z475,(R Z4814 u90 90),(R Z7767 u116 116),Z475⟩,⟨Z1447,Z5692,Z1447,Z1447⟩,⟨Z2358,Z6764,Z2358,Z2358⟩,⟨Z3376,(R Z7329 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z710,(R Z4988 u76 76),Z710,Z710⟩,⟨(R Z1789 u36 36),Z6056,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6860 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,(R Z7471 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,Z7591,(R u65 Z128 65)⟩,⟨Z988,(R Z5223 u90 90),Z988,Z988⟩,⟨(R u48 (R u38 Z2044 38) 48),(R Z6378 u88 88),(R u48 (R u38 Z2044 38) 48),(R u48 (R u38 Z2044 38) 48)⟩,⟨(R u124 Z2992 124),Z7015,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z356,Z4536,(R (R Z7695 u94 94) u118 118),Z356⟩,⟨Z1292,(R Z5513 u90 90),Z1292,Z1292⟩,⟨(R Z2185 u108 108),Z6588,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3241 63),(R Z7124 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4858,(R Z7816 u116 116),(R u15 Z519 15)⟩,⟨Z1506,Z5746,Z1506,Z1506⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6790 u116 116),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3456,Z7361,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),(R Z5039 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6110,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2744 113),(R Z6890 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3672,(R Z7500 u88 88),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7525 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z764 15),(R Z5102 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1930 38),Z6242,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2847 127),(R (R Z6948 u88 88) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4072 u76 76),(R Z7616 u118 118),(R Z188 u76 76)⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),Z5289,(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,⟨Z2115,(R Z6438 u116 116),Z2115,Z2115⟩,⟨(R u124 Z3101 124),Z7067,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z401,(R Z4750 u76 76),(R (R Z7727 u94 94) u116 116),Z401⟩,⟨Z1369,(R Z5563 u90 90),Z1369,Z1369⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),(R Z6692 u116 116),(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u63 Z3268 63),(R Z7156 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4920 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1620,(R Z5974 u88 88),Z1620,Z1620⟩,⟨(R u113 Z2530 113),Z6814,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3543,(R Z7407 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3795,(R Z7548 u88 88),(R u1 Z36 1)⟩,⟨Z922,Z5137,Z922,Z922⟩,⟨(R u38 Z1946 38),(R Z6286 u118 118),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6973,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z249,Z4180,(R (R Z7640 u94 94) u116 116),Z249⟩,⟨Z1187,Z5440,Z1187,Z1187⟩,⟨Z2141,(R Z6496 u94 94),Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R Z7091 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4778,Z7750,(R u65 Z446 65)⟩,⟨Z1400,Z5605,Z1400,Z1400⟩,⟨Z2342,Z6727,Z2342,Z2342⟩,⟨Z3327,(R Z7308 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z690,(R Z4963 u76 76),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6026,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6832 u94 94),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3585,Z7446,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z88,Z3848,Z7571,Z88⟩,⟨(R Z965 u81 81),Z5191,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2015,(R Z6344 u118 118),Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z6997,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4448,Z7677,(R u15 Z320 15)⟩,⟨Z1259,Z5487,Z1259,Z1259⟩,⟨Z2167,Z6542,Z2167,Z2167⟩,⟨Z3202,Z7110,Z3202,Z3202⟩⟩,⟨⟨Z483,(R Z4825 u90 90),(R Z7779 u116 116),Z483⟩,⟨Z1456,Z5706,Z1456,Z1456⟩,⟨(R u48 (R u38 Z2362 38) 48),Z6771,(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨Z3395,(R Z7341 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z719,(R Z5001 u76 76),Z719,Z719⟩,⟨(R u100 Z1799 100),Z6068,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2669 u60 60),(R Z6866 u116 116),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3633,(R Z7477 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,(R Z3996 u90 90),Z7596,Z141⟩,⟨(R u82 Z999 82),(R Z5229 u90 90),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u100 Z2062 100),(R (R Z6392 u88 88) u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u124 Z3003 124),(R Z7020 u118 118),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z369,Z4648,(R Z7701 u94 94),Z369⟩,⟨Z1300,(R Z5518 u90 90),Z1300,Z1300⟩,⟨Z2189,Z6604,Z2189,Z2189⟩,⟨(R u127 Z3250 127),Z7129,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4886,Z7822,(R u79 Z551 79)⟩,⟨Z1513,Z5836,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6795 u88 88) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3464,Z7379,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z747 79),(R Z5046 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1873 38),Z6122,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2756 38),(R Z6898 u116 116),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3683,(R Z7505 u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R Z7530 u88 88),(R u1 Z18 1)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z5108 u90 90),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u38 Z1934 38),(R Z6250 u94 94),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2855,(R Z6952 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z201 1),(R Z4080 u76 76),Z7622,(R u1 Z201 1)⟩,⟨Z1142,Z5297,Z1142,Z1142⟩,⟨Z2125,Z6446,Z2125,Z2125⟩,⟨(R u124 (R Z3120 u108 108) 124),Z7075,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R Z405 u88 88),Z4756,(R (R Z7731 u94 94) u116 116),(R Z405 u88 88)⟩,⟨Z1376,(R Z5571 u90 90),Z1376,Z1376⟩,⟨Z2313,(R (R Z6702 u116 116) u118 118),Z2313,Z2313⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7161 u118 118),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4925 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1630,Z5984,Z1630,Z1630⟩,⟨(R u113 Z2535 113),Z6819,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3551,Z7413,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R Z7553 u88 88),(R u1 Z42 1)⟩,⟨Z940,Z5147,Z940,Z940⟩,⟨Z1989,(R Z6294 u88 88),Z1989,Z1989⟩,⟨Z2912,(R Z6979 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z276 86),(R Z4316 u90 90),Z7645,(R u86 Z276 86)⟩,⟨Z1191,Z5448,Z1191,Z1191⟩,⟨Z2145,(R Z6512 u94 94),Z2145,Z2145⟩,⟨(R u127 Z3166 127),Z7095,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4800,Z7755,(R u65 Z452 65)⟩,⟨Z1408,Z5640,Z1408,Z1408⟩,⟨Z2347,(R Z6734 u88 88),Z2347,Z2347⟩,⟨Z3351,(R Z7313 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z694,(R (R Z4968 u76 76) u90 90),Z694,Z694⟩,⟨(R Z1736 u36 36),Z6040,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2597 49),(R (R Z6837 u94 94) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3596,Z7453,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R Z7582 u94 94),(R u1 Z92 1)⟩,⟨Z970,Z5211,Z970,Z970⟩,⟨Z2028,(R Z6352 u88 88),Z2028,Z2028⟩,⟨Z2965,Z7001,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),Z4512,(R (R Z7685 u116 116) u118 118),(R u79 Z335 79)⟩,⟨Z1280,Z5493,Z1280,Z1280⟩,⟨Z2171,(R Z6558 u116 116),Z2171,Z2171⟩,⟨(R Z3224 u118 118),(R Z7115 u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z503,Z4838,Z7799,Z503⟩,⟨(R Z1494 u94 94),Z5731,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u38 Z2366 38),(R Z6777 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3413,(R Z7349 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R Z723 u94 94),(R Z5007 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1817,Z6088,Z1817,Z1817⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z6872 u118 118),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3641,(R (R Z7490 u88 88) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4020,Z7601,(R Z163 u36 36)⟩,⟨Z1023,Z5236,Z1023,Z1023⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6398 u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3018,(R Z7031 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z376,(R Z4733 u76 76),(R Z7706 u94 94),Z376⟩,⟨(R Z1310 u18 18),(R Z5526 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2204,(R Z6622 u118 118),Z2204,Z2204⟩,⟨(R u127 Z3254 127),(R Z7134 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4895,(R (R Z7830 u116 116) u118 118),(R Z562 u76 76)⟩,⟨(R Z1525 u22 22),Z5851,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u48 (R u44 Z2467 44) 48),(R Z6799 u88 88),(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,⟨Z3500,(R Z7386 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z751 79),(R Z5059 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1913,Z6136,Z1913,Z1913⟩,⟨(R u38 Z2770 38),Z6920,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3697,(R Z7511 u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R (R Z7537 u88 88) u118 118),(R u65 Z23 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5114 u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u38 Z1938 38),Z6260,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2871,(R (R Z6957 u88 88) u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z226 65),(R Z4100 u76 76),(R Z7631 u116 116),(R u65 Z226 65)⟩,⟨Z1155,Z5311,Z1155,Z1155⟩,⟨Z2133,Z6456,Z2133,Z2133⟩,⟨Z3124,(R Z7082 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),Z4765,(R Z7739 u118 118),(R u1 Z414 1)⟩,⟨Z1390,(R Z5580 u90 90),Z1390,Z1390⟩,⟨(R Z2319 u47 47),(R Z6712 u118 118),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7169,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4934 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1655 u94 94),Z5992,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2542 49),Z6823,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3561,Z7422,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3826,(R (R Z7562 u88 88) u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨Z950,Z5173,Z950,Z950⟩,⟨(R Z2001 u47 47),(R Z6308 u94 94),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u49 Z2930 49),(R Z6985 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4392 u90 90),(R Z7650 u118 118),(R u86 Z290 86)⟩,⟨Z1201,Z5456,Z1201,Z1201⟩,⟨(R u44 Z2149 44),(R (R Z6526 u94 94) u118 118),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3194,Z7100,Z3194,Z3194⟩⟩,⟨⟨Z462,Z4807,(R Z7763 u116 116),Z462⟩,⟨(R u124 Z1427 124),Z5658,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u48 Z2351 48),Z6744,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3357,(R Z7319 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z702,(R (R Z4978 u76 76) u90 90),Z702,Z702⟩,⟨Z1765,(R Z6046 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R Z6845 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,(R Z7465 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R Z7587 u94 94),(R u65 Z117 65)⟩,⟨Z978,Z5217,Z978,Z978⟩,⟨(R u38 Z2033 38),(R Z6362 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2988 u60 60),Z7010,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u79 Z344 79),Z4527,(R Z7690 u94 94),(R u79 Z344 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5502,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2181,Z6566,Z2181,Z2181⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7119 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z510 u90 90),Z4851,(R Z7806 u118 118),(R Z510 u90 90)⟩,⟨Z1499,Z5738,Z1499,Z1499⟩,⟨Z2381,Z6781,Z2381,Z2381⟩,⟨Z3434,Z7355,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z733 15),(R Z5030 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u100 Z1857 100),(R Z6096 u118 118),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2719 49),(R Z6882 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3649,(R Z7495 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4048,Z7606,(R Z167 u36 36)⟩,⟨(R u86 Z1052 86),Z5251,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2095,(R Z6406 u94 94),Z2095,Z2095⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7036 u118 118),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z380,(R Z4738 u76 76),(R Z7712 u94 94),Z380⟩,⟨Z1345,(R Z5535 u90 90),Z1345,Z1345⟩,⟨(R Z2237 u108 108),(R Z6642 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3258 127),Z7144,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4906 u76 76),Z7839,(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5890,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3517,(R (R Z7395 u116 116) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z755 79),Z5070,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1920 u102 102),(R Z6160 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6929 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3706,(R (R Z7515 u88 88) u94 94),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R (R Z7521 u88 88) u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),Z5097,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1927 38),Z6236,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2840 127),(R Z6944 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4065 u76 76) u90 90),Z7612,(R u100 Z180 100)⟩,⟨Z1063,Z5265,Z1063,Z1063⟩,⟨Z2110,Z6416,Z2110,Z2110⟩,⟨(R u127 Z3061 127),Z7061,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z394,(R Z4745 u76 76),(R Z7719 u94 94),Z394⟩,⟨Z1362,(R Z5559 u90 90),Z1362,Z1362⟩,⟨(R u44 Z2246 44),(R Z6668 u118 118),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3264,Z7152,Z3264,Z3264⟩⟩,⟨⟨Z618,(R Z4914 u76 76),(R Z7850 u116 116),Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5966,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),Z6810,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3525,(R Z7401 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R (R Z7544 u88 88) u118 118),(R u65 Z30 65)⟩,⟨(R u86 (R u82 Z903 82) 86),Z5131,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u38 Z1943 38),Z6280,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2884,(R Z6969 u118 118),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z239 65),Z4140,(R Z7636 u94 94),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R Z5428 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2138 44),Z6490,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3152 127),(R Z7087 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4772,(R Z7746 u118 118),(R u65 Z437 65)⟩,⟨Z1396,Z5601,Z1396,Z1396⟩,⟨Z2330,(R Z6720 u94 94),Z2330,Z2330⟩,⟨Z3320,Z7299,Z3320,Z3320⟩⟩,⟨⟨Z678,(R Z4955 u76 76),Z678,Z678⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6020 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6829 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,(R (R Z7441 u94 94) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3842,(R Z7567 u94 94),(R u82 (R u65 Z69 65) 82)⟩,⟨Z962,Z5182,Z962,Z962⟩,⟨Z2009,Z6336,Z2009,Z2009⟩,⟨(R u113 Z2947 113),Z6993,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4420 u90 90),Z7669,(R u15 Z309 15)⟩,⟨Z1235,Z5463,Z1235,Z1235⟩,⟨Z2154,Z6536,Z2154,Z2154⟩,⟨Z3199,(R Z7107 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z478,(R Z4815 u90 90),(R Z7768 u118 118),Z478⟩,⟨Z1452,Z5695,Z1452,Z1452⟩,⟨(R u48 (R u38 Z2359 38) 48),(R Z6765 u88 88),(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,⟨Z3378,Z7331,Z3378,Z3378⟩⟩,⟨⟨Z712,(R Z4991 u76 76),Z712,Z712⟩,⟨(R u100 Z1796 100),(R Z6060 u94 94),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2645 u116 116),(R Z6861 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3619,(R Z7472 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,Z7593,(R u65 Z129 65)⟩,⟨Z989,(R Z5224 u90 90),Z989,Z989⟩,⟨(R u48 (R u38 Z2045 38) 48),(R Z6380 u88 88),(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨(R u124 Z2994 124),Z7016,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z359,Z4544,(R Z7696 u94 94),Z359⟩,⟨Z1294,(R Z5514 u90 90),Z1294,Z1294⟩,⟨(R Z2186 u108 108),(R Z6592 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7125 u94 94) u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4876,(R Z7817 u118 118),(R u15 Z524 15)⟩,⟨Z1507,Z5751,Z1507,Z1507⟩,⟨(R Z2397 u112 112),(R Z6791 u118 118),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3458,Z7370,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),(R Z5041 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z6114 u88 88),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u113 Z2745 113),Z6891,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3675,(R (R Z7501 u88 88) u94 94),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3758,(R Z7527 u88 88),(R u1 Z10 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z5103 u90 90),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u38 Z1931 38),Z6244,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2849 127),(R Z6949 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z194,(R Z4076 u76 76),Z7617,Z194⟩,⟨Z1129,Z5292,Z1129,Z1129⟩,⟨Z2116,(R Z6440 u116 116),Z2116,Z2116⟩,⟨(R u124 Z3110 124),Z7070,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4751,(R (R Z7728 u94 94) u118 118),(R Z402 u88 88)⟩,⟨Z1370,(R Z5566 u90 90),Z1370,Z1370⟩,⟨Z2295,(R Z6693 u118 118),Z2295,Z2295⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7157,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4922 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1621,(R Z5976 u88 88),Z1621,Z1621⟩,⟨(R u113 Z2531 113),(R Z6815 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3545,(R (R Z7408 u88 88) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3797,(R (R Z7549 u88 88) u116 116),(R u1 Z37 1)⟩,⟨Z935,Z5141,Z935,Z935⟩,⟨(R u38 Z1948 38),(R Z6288 u118 118),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6974,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u38 Z260 38),Z4188,(R (R Z7641 u94 94) u118 118),(R u38 Z260 38)⟩,⟨Z1188,Z5442,Z1188,Z1188⟩,⟨Z2142,(R Z6500 u94 94),Z2142,Z2142⟩,⟨(R u127 Z3163 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4781,(R Z7751 u116 116),(R u65 Z447 65)⟩,⟨Z1402,Z5607,Z1402,Z1402⟩,⟨Z2343,(R Z6728 u116 116),Z2343,Z2343⟩,⟨Z3328,(R (R Z7309 u88 88) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z691,(R Z4965 u76 76),Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6028,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R Z6833 u94 94),Z2594,Z2594⟩,⟨Z3589,Z7449,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,Z7577,(R u1 Z89 1)⟩,⟨(R Z966 u81 81),(R Z5208 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2024,Z6346,Z2024,Z2024⟩,⟨(R u113 Z2956 113),(R Z6998 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4468,(R Z7682 u116 116),(R u79 Z328 79)⟩,⟨Z1260,Z5488,Z1260,Z1260⟩,⟨Z2168,Z6548,Z2168,Z2168⟩,⟨Z3203,Z7111,Z3203,Z3203⟩⟩,⟨⟨Z484,Z4827,(R Z7784 u116 116),Z484⟩,⟨Z1470,Z5725,Z1470,Z1470⟩,⟨(R u48 (R u38 Z2363 38) 48),Z6773,(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,⟨Z3397,(R Z7343 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R Z720 u94 94),(R Z5004 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1800 100),Z6070,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2670 u36 36),(R Z6867 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3635,(R Z7484 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z147,Z4000,Z7597,Z147⟩,⟨Z1004,(R Z5230 u90 90),Z1004,Z1004⟩,⟨(R u100 Z2063 100),(R (R Z6393 u88 88) u118 118),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u124 Z3005 124),Z7021,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z370,Z4652,(R (R Z7702 u94 94) u116 116),Z370⟩,⟨Z1301,(R Z5520 u90 90),Z1301,Z1301⟩,⟨(R u44 Z2191 44),Z6616,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3251 127),Z7130,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4888,(R Z7827 u116 116),(R u79 Z555 79)⟩,⟨Z1516,Z5840,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6796 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3465,(R Z7380 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),(R Z5050 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,(R Z6126 u94 94),Z1885,Z1885⟩,⟨(R u38 Z2761 38),(R Z6899 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3684,(R Z7508 u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7531 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z5109 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1935 38),(R Z6252 u94 94),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2859,(R Z6953 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z213 1),(R Z4092 u76 76),(R Z7627 u116 116),(R u1 Z213 1)⟩,⟨Z1151,Z5300,Z1151,Z1151⟩,⟨Z2128,Z6448,Z2128,Z2128⟩,⟨(R u124 (R (R Z3121 u108 108) u116 116) 124),(R Z7079 u116 116),(R u124 (R (R Z3121 u108 108) u116 116) 124),(R u124 (R (R Z3121 u108 108) u116 116) 124)⟩⟩,⟨⟨Z406,Z4757,(R (R Z7732 u94 94) u118 118),Z406⟩,⟨Z1382,(R Z5574 u90 90),Z1382,Z1382⟩,⟨(R Z2316 u47 47),(R (R Z6704 u116 116) u118 118),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3292 127),Z7162,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4926 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1631,(R Z5986 u94 94),Z1631,Z1631⟩,⟨(R u113 Z2537 113),Z6820,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3553,Z7414,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R (R Z7554 u88 88) u116 116),(R u1 Z44 1)⟩,⟨Z941,Z5165,Z941,Z941⟩,⟨Z1990,Z6298,Z1990,Z1990⟩,⟨(R u49 Z2920 49),(R Z6980 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4372 u90 90),Z7646,(R u86 Z281 86)⟩,⟨Z1192,Z5449,Z1192,Z1192⟩,⟨Z2146,(R Z6520 u94 94),Z2146,Z2146⟩,⟨Z3175,(R Z7096 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z455,Z4801,(R Z7756 u116 116),Z455⟩,⟨Z1411,Z5655,Z1411,Z1411⟩,⟨Z2348,Z6736,Z2348,Z2348⟩,⟨Z3352,(R Z7314 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z695,(R (R Z4972 u76 76) u90 90),Z695,Z695⟩,⟨(R u100 Z1752 100),Z6042,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2598 49),(R Z6838 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3598,Z7461,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R Z7584 u94 94),(R u1 Z104 1)⟩,⟨Z975,Z5214,Z975,Z975⟩,⟨Z2029,(R Z6354 u88 88),Z2029,Z2029⟩,⟨Z2984,(R Z7006 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z340 79),Z4521,(R Z7687 u118 118),(R u79 Z340 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5496,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2172,(R Z6560 u116 116),Z2172,Z2172⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7116 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4842,(R Z7800 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1495 u94 94),Z5732,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2367,Z6778,Z2367,Z2367⟩,⟨Z3417,(R (R Z7350 u94 94) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z726 15),(R Z5009 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1845 100),(R Z6090 u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2700,(R Z6878 u116 116),Z2700,Z2700⟩,⟨Z3642,(R Z7491 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4028,(R Z7602 u116 116),(R Z164 u36 36)⟩,⟨(R Z1046 u22 22),Z5240,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,(R Z6400 u88 88),Z2083,Z2083⟩,⟨(R u63 Z3031 63),(R Z7032 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z377,(R Z4734 u76 76),(R Z7708 u94 94),Z377⟩,⟨(R Z1313 u18 18),(R Z5529 u90 90),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2229,(R Z6624 u118 118),Z2229,Z2229⟩,⟨(R u127 Z3255 127),(R Z7135 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4897,(R Z7831 u116 116),(R u44 Z569 44)⟩,⟨Z1553,Z5861,Z1553,Z1553⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6800 u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3501,Z7387,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z752 79),Z5062,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1917,Z6140,Z1917,Z1917⟩,⟨(R Z2775 u22 22),Z6922,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3699,(R (R Z7512 u88 88) u94 94),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R Z7538 u88 88),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5116,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1939 38),Z6264,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2872,(R Z6958 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z227 65),(R Z4104 u76 76),(R Z7632 u118 118),(R u65 Z227 65)⟩,⟨Z1167,(R Z5418 u90 90),Z1167,Z1167⟩,⟨Z2134,Z6460,Z2134,Z2134⟩,⟨(R u63 Z3127 63),(R Z7083 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4767,Z7741,(R u1 Z415 1)⟩,⟨Z1392,(R Z5585 u90 90),Z1392,Z1392⟩,⟨(R Z2321 u47 47),Z6713,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u127 Z3299 127),(R (R Z7170 u116 116) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4936 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5996,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2543 49),Z6825,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3563,Z7426,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R Z7563 u88 88),(R u65 Z65 65)⟩,⟨Z951,Z5175,Z951,Z951⟩,⟨(R Z2002 u47 47),Z6310,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u49 Z2932 49),(R Z6988 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4393 u90 90),Z7660,(R Z295 u102 102)⟩,⟨Z1202,Z5457,Z1202,Z1202⟩,⟨(R u44 Z2150 44),(R (R Z6528 u94 94) u118 118),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3195,Z7101,Z3195,Z3195⟩⟩,⟨⟨Z470,Z4810,(R Z7764 u118 118),Z470⟩,⟨(R u124 Z1429 124),Z5660,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u48 Z2352 48),(R Z6745 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3359,Z7322,Z3359,Z3359⟩⟩,⟨⟨Z704,(R Z4980 u76 76),Z704,Z704⟩,⟨(R Z1786 u36 36),(R Z6048 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6846 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,(R Z7466 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,Z7588,(R u65 Z118 65)⟩,⟨Z979,Z5219,Z979,Z979⟩,⟨(R u48 Z2038 48),(R Z6364 u88 88),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2989 u60 60),Z7012,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u79 Z346 79),Z4528,(R Z7691 u94 94),(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),Z5507,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2182,Z6568,Z2182,Z2182⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7120 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4852,(R Z7812 u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨Z1501,Z5740,Z1501,Z1501⟩,⟨Z2384,(R Z6782 u94 94),Z2384,Z2384⟩,⟨Z3451,Z7356,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z735 15),(R Z5033 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z6100,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R u113 Z2738 113),(R Z6883 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3651,(R Z7497 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z173,(R Z4049 u76 76),Z7608,Z173⟩,⟨(R u86 Z1053 86),Z5255,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2104,(R Z6408 u94 94),Z2104,Z2104⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7054 u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z383,(R Z4739 u76 76),(R Z7714 u94 94),Z383⟩,⟨Z1349,(R Z5536 u90 90),Z1349,Z1349⟩,⟨(R Z2238 u108 108),(R Z6644 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3259 127),Z7148,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4907 u76 76) u90 90),(R (R Z7840 u116 116) u118 118),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5918,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6805 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3519,(R Z7396 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z757 79),Z5072,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1922 u102 102),(R Z6162 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2820 63),(R Z6930 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3725,(R (R Z7516 u88 88) u94 94),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R Z7523 u88 88),(R u1 Z6 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z5099,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u38 Z1928 38),(R Z6238 u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2841 127),(R Z6946 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4067 u76 76) u90 90),Z7614,(R u100 Z183 100)⟩,⟨(R Z1075 u81 81),Z5267,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2112,Z6428,Z2112,Z2112⟩,⟨(R u127 Z3062 127),(R Z7065 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z397,(R Z4746 u76 76),(R (R Z7720 u94 94) u116 116),Z397⟩,⟨Z1364,(R Z5560 u90 90),Z1364,Z1364⟩,⟨(R u48 (R u44 Z2249 44) 48),Z6670,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R u63 Z3266 63),Z7154,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4916 u76 76),(R Z7851 u118 118),(R u15 Z621 15)⟩,⟨Z1606,Z5968,Z1606,Z1606⟩,⟨(R u113 Z2527 113),Z6811,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3536,(R Z7403 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R Z7545 u88 88),(R u65 Z32 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5132,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u38 Z1944 38),(R Z6282 u116 116),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R Z2906 u116 116) u118 118),Z6970,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z244,Z4148,(R Z7637 u94 94),Z244⟩,⟨(R Z1180 u88 88),(R Z5430 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2139 44),Z6492,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3153 127),(R Z7088 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4773,Z7747,(R u65 Z440 65)⟩,⟨Z1397,Z5602,Z1397,Z1397⟩,⟨Z2338,Z6721,Z2338,Z2338⟩,⟨Z3324,(R Z7304 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z688,(R Z4959 u76 76),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6022 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6830 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3578,(R (R Z7442 u94 94) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3843,Z7568,(R u65 Z70 65)⟩,⟨Z963,Z5184,Z963,Z963⟩,⟨Z2010,(R Z6338 u116 116),Z2010,Z2010⟩,⟨(R u113 Z2952 113),Z6994,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4424,(R Z7670 u116 116),(R u15 Z315 15)⟩,⟨Z1236,Z5481,Z1236,Z1236⟩,⟨Z2155,Z6538,Z2155,Z2155⟩,⟨Z3200,Z7108,Z3200,Z3200⟩⟩,⟨⟨Z481,(R Z4819 u90 90),(R Z7773 u116 116),Z481⟩,⟨Z1454,Z5697,Z1454,Z1454⟩,⟨(R u48 Z2360 48),(R Z6768 u94 94),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3380,Z7333,Z3380,Z3380⟩⟩,⟨⟨Z715,(R Z4995 u76 76),Z715,Z715⟩,⟨(R u100 Z1797 100),Z6062,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2660,Z6863,Z2660,Z2660⟩,⟨Z3620,Z7473,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3976 u76 76),(R Z7594 u116 116),(R u65 Z130 65)⟩,⟨Z990,(R Z5227 u90 90),Z990,Z990⟩,⟨(R u38 Z2046 38),(R Z6388 u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2997,Z7018,Z2997,Z2997⟩⟩,⟨⟨Z365,Z4552,(R Z7697 u94 94),Z365⟩,⟨Z1295,(R Z5515 u90 90),Z1295,Z1295⟩,⟨Z2187,(R Z6596 u118 118),Z2187,Z2187⟩,⟨(R u127 Z3248 127),(R (R Z7126 u94 94) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4880,(R Z7820 u116 116),(R u15 Z531 15)⟩,⟨Z1510,Z5820,Z1510,Z1510⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6793 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3460,(R Z7374 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z745 79),(R Z5042 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6118,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R Z2750 u118 118),Z6893,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3680,(R Z7502 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R (R Z7528 u88 88) u116 116),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z5104 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1932 38),Z6246,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2850 127),(R Z6950 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4077 u76 76),Z7619,(R u1 Z199 1)⟩,⟨Z1130,Z5293,Z1130,Z1130⟩,⟨Z2119,(R Z6442 u118 118),Z2119,Z2119⟩,⟨(R u124 (R (R Z3118 u108 108) u116 116) 124),(R Z7071 u94 94),(R u124 (R (R Z3118 u108 108) u116 116) 124),(R u124 (R (R Z3118 u108 108) u116 116) 124)⟩⟩,⟨⟨(R Z403 u88 88),Z4753,(R Z7729 u94 94),(R Z403 u88 88)⟩,⟨Z1371,(R Z5567 u90 90),Z1371,Z1371⟩,⟨Z2300,(R Z6696 u118 118),Z2300,Z2300⟩,⟨(R u63 Z3273 63),Z7159,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4923 u76 76) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1627,Z5978,Z1627,Z1627⟩,⟨(R u113 Z2532 113),Z6817,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3546,(R (R Z7409 u88 88) u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R (R Z7550 u88 88) u118 118),(R u1 Z39 1)⟩,⟨Z938,Z5142,Z938,Z938⟩,⟨(R u38 Z1950 38),Z6290,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6975,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4197 u90 90),(R Z7642 u94 94),(R u38 Z262 38)⟩,⟨Z1189,Z5443,Z1189,Z1189⟩,⟨Z2143,(R Z6504 u94 94),Z2143,Z2143⟩,⟨(R u127 Z3164 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4783,(R Z7752 u118 118),(R u65 Z449 65)⟩,⟨Z1405,Z5632,Z1405,Z1405⟩,⟨Z2344,(R Z6729 u118 118),Z2344,Z2344⟩,⟨Z3335,(R Z7310 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z692,(R (R Z4966 u76 76) u90 90),Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6032,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6835 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3591,(R Z7450 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R Z7578 u94 94),(R u1 Z90 1)⟩,⟨(R Z967 u81 81),Z5209,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2025,Z6348,Z2025,Z2025⟩,⟨(R u113 Z2958 113),(R Z6999 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4472,(R Z7683 u118 118),(R u79 Z331 79)⟩,⟨Z1273,Z5489,Z1273,Z1273⟩,⟨Z2169,Z6556,Z2169,Z2169⟩,⟨Z3209,Z7112,Z3209,Z3209⟩⟩,⟨⟨Z485,Z4831,(R Z7791 u116 116),Z485⟩,⟨Z1471,Z5727,Z1471,Z1471⟩,⟨(R u48 Z2364 48),Z6775,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3399,(R Z7344 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R Z721 u94 94),(R Z5005 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1801 100),Z6072,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R (R Z2671 u36 36) u60 60),Z6868,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3637,(R (R Z7486 u116 116) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z158,Z4004,Z7598,Z158⟩,⟨(R u82 Z1010 82),(R Z5232 u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2066,(R (R Z6394 u88 88) u118 118),Z2066,Z2066⟩,⟨Z3008,(R Z7024 u116 116),Z3008,Z3008⟩⟩,⟨⟨Z372,Z4676,(R (R Z7703 u94 94) u118 118),Z372⟩,⟨Z1304,(R Z5521 u90 90),Z1304,Z1304⟩,⟨(R u44 Z2193 44),(R Z6618 u116 116),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3252 127),Z7131,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4891,(R Z7828 u118 118),(R u79 Z556 79)⟩,⟨Z1519,Z5842,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6797 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3467,(R Z7381 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),(R Z5055 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,(R Z6128 u94 94),Z1897,Z1897⟩,⟨(R u38 Z2765 38),Z6900,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3686,(R (R Z7509 u88 88) u116 116),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7532 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R Z5110 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1936 38),Z6254,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2860,(R Z6955 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z221 65),(R Z4093 u76 76),Z7629,(R u65 Z221 65)⟩,⟨Z1153,Z5302,Z1153,Z1153⟩,⟨Z2130,(R Z6450 u94 94),Z2130,Z2130⟩,⟨(R u124 (R (R Z3122 u108 108) u116 116) 124),(R Z7080 u118 118),(R u124 (R (R Z3122 u108 108) u116 116) 124),(R u124 (R (R Z3122 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4761,Z7733,(R u1 Z408 1)⟩,⟨Z1388,(R Z5576 u90 90),Z1388,Z1388⟩,⟨(R Z2317 u47 47),(R Z6706 u116 116),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3294 127),(R Z7167 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4930 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5988 u94 94),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6821,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3557,Z7415,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3814,(R (R Z7555 u88 88) u118 118),(R u65 Z62 65)⟩,⟨Z948,Z5169,Z948,Z948⟩,⟨(R Z1998 u47 47),Z6302,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u49 Z2921 49),(R Z6982 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4376 u90 90),Z7648,(R u86 Z285 86)⟩,⟨Z1199,Z5451,Z1199,Z1199⟩,⟨(R u44 Z2147 44),(R (R Z6522 u94 94) u116 116),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3177,Z7097,Z3177,Z3177⟩⟩,⟨⟨Z459,Z4802,(R Z7757 u118 118),Z459⟩,⟨(R Z1418 u60 60),Z5656,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u48 Z2349 48),(R Z6737 u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3353,(R Z7316 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z696,(R (R Z4973 u76 76) u90 90),Z696,Z696⟩,⟨(R u100 Z1753 100),Z6044,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2609 49),Z6840,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3602,Z7462,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R (R Z7585 u94 94) u116 116),(R u65 Z115 65)⟩,⟨Z976,Z5215,Z976,Z976⟩,⟨Z2030,(R (R Z6358 u88 88) u94 94),Z2030,Z2030⟩,⟨(R Z2986 u60 60),(R Z7007 u118 118),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z341 79),Z4524,(R Z7688 u94 94),(R u79 Z341 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5498,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2179,(R Z6562 u118 118),Z2179,Z2179⟩,⟨(R Z3226 u94 94),Z7117,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4846,(R Z7801 u118 118),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1496 u94 94),Z5735,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u38 Z2368 38),(R Z6779 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3418,(R (R Z7351 u94 94) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z728 15),(R Z5011 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1848 100),(R Z6092 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2706 49),(R Z6879 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,(R Z7492 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4032,Z7604,(R Z165 u36 36)⟩,⟨(R Z1048 u22 22),Z5244,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2084,Z6402,Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R (R Z7034 u116 116) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z378,(R Z4736 u76 76),(R (R Z7709 u94 94) u116 116),Z378⟩,⟨Z1341,(R Z5531 u90 90),Z1341,Z1341⟩,⟨Z2230,Z6628,Z2230,Z2230⟩,⟨(R u127 Z3256 127),Z7136,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z573,Z4902,(R Z7832 u118 118),Z573⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5867,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6802 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3505,(R Z7392 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z753 79),Z5066,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1918 u102 102),Z6156,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6923,Z2806,Z2806⟩,⟨Z3703,(R (R Z7513 u88 88) u94 94),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R Z7539 u88 88),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5120,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1940 38),Z6268,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2875,(R Z6960 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z232 65),(R Z4112 u76 76),(R Z7633 u94 94),(R u65 Z232 65)⟩,⟨Z1168,(R Z5419 u90 90),Z1168,Z1168⟩,⟨Z2135,Z6464,Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R (R Z7084 u88 88) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4769,Z7742,(R u1 Z424 1)⟩,⟨Z1393,Z5587,Z1393,Z1393⟩,⟨Z2326,Z6715,Z2326,Z2326⟩,⟨Z3317,(R Z7171 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z669,(R (R Z4952 u76 76) u90 90),Z669,Z669⟩,⟨(R Z1657 u88 88),Z6000,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2544 49),(R Z6826 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3566,(R Z7434 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R (R (R Z7564 u88 88) u116 116) u118 118),(R u65 Z66 65)⟩,⟨Z952,Z5177,Z952,Z952⟩,⟨Z2004,Z6312,Z2004,Z2004⟩,⟨(R u113 Z2940 113),(R (R Z6989 u94 94) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,(R Z4395 u90 90),Z7663,Z300⟩,⟨(R Z1204 u22 22),Z5458,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2151 44),(R Z6530 u94 94),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3196,Z7103,Z3196,Z3196⟩⟩,⟨⟨Z471,Z4812,Z7765,Z471⟩,⟨(R u124 Z1438 124),Z5662,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u38 Z2356 38),(R Z6746 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3372,Z7323,Z3372,Z3372⟩⟩,⟨⟨Z706,(R Z4984 u76 76),Z706,Z706⟩,⟨(R Z1787 u36 36),Z6052,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6853 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,Z7467,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,Z7589,(R u65 Z126 65)⟩,⟨Z980,Z5221,Z980,Z980⟩,⟨(R u48 Z2039 48),(R Z6368 u88 88),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2990,(R Z7013 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z349,Z4529,(R Z7693 u94 94),Z349⟩,⟨Z1289,(R Z5509 u90 90),Z1289,Z1289⟩,⟨(R Z2183 u108 108),Z6572,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3232 63),(R Z7121 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,Z4853,(R Z7813 u118 118),Z512⟩,⟨Z1503,Z5742,Z1503,Z1503⟩,⟨Z2393,Z6785,Z2393,Z2393⟩,⟨Z3452,(R Z7359 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5036 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6106,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2739 113),(R Z6887 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,(R (R Z7498 u88 88) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4051 u76 76),(R Z7609 u116 116),(R u100 Z174 100)⟩,⟨(R u86 Z1057 86),Z5257,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2105,Z6409,Z2105,Z2105⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7056,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z386,(R Z4740 u76 76),(R (R Z7715 u94 94) u116 116),Z386⟩,⟨Z1350,(R Z5537 u90 90),Z1350,Z1350⟩,⟨(R Z2240 u108 108),(R Z6648 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3260 127),(R Z7149 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4908 u76 76),(R Z7841 u116 116),(R u44 Z583 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5954,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2522 49),(R Z6807 u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3521,(R Z7397 u118 118),Z3521,Z3521⟩⟩,⟨⟨Z758,(R Z5088 u90 90),Z758,Z758⟩,⟨Z1923,(R Z6164 u118 118),Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6936,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3726,(R (R Z7518 u88 88) u94 94),Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34952 ok34952)
