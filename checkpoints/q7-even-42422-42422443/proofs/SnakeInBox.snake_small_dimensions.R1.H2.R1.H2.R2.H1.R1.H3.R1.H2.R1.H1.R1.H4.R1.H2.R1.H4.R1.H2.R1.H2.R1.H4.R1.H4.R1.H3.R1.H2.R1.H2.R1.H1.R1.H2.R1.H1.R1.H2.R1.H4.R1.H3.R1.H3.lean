import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s22020 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 927837185984806928) (lf 90117) (lf 90117)) (node (lf 101717107957927) (lf 1062924286098661384) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 8117513223126915891208) (lf 1990885) (lf 1990885)) (node (lf 3162443) (lf 8117477222917199183932) (lf 3162443) (lf 3162443))) (node (node (lf 14161240211) (lf 954865381221548056) (lf 14161240211) (lf 14161240211)) (node (lf 1581121) (lf 7785406500) (lf 1581121) (lf 1581121)) (node (lf 16980517101) (lf 909808496374530068) (lf 16980517101) (lf 16980517101)) (lf 107214061027344)) (node (node (lf 1237135) (lf 9297942731852075089960) (lf 1237135) (lf 1237135)) (node (lf 1941725) (lf 1004423676336767044) (lf 1941725) (lf 1941725)) (node (lf 8389615707) (lf 945870276460675108) (lf 8389615707) (lf 8389615707)) (lf 878301994170105896)) (node (node (lf 1548459) (lf 8855301946572114755638) (lf 1548459) (lf 1548459)) (node (lf 121510330671253) (lf 74770012209160) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 118760543928368) (lf 3227907) (lf 3227907)) (lf 1080969474624847936))) (node (node (node (lf 2617319431) (lf 963875879145439248) (lf 2617319431) (lf 2617319431)) (node (lf 3825541145) (lf 882786897200971796) (lf 3825541145) (lf 3825541145)) (node (lf 7852564549) (lf 747678905225494548) (lf 7852564549) (lf 7852564549)) (node (lf 3277149) (lf 945863681672626244) (lf 3277149) (lf 3277149))) (node (node (lf 3691192343) (lf 138546787385368) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 105015708942384) (lf 1663171) (lf 1663171)) (node (lf 16040911055) (lf 846767993437601828) (lf 16040911055) (lf 16040911055)) (lf 131952334995472)) (node (node (lf 1335331) (lf 864783493874843688) (lf 1335331) (lf 1335331)) (node (lf 1712209) (lf 1004418179181199434) (lf 1712209) (lf 1712209)) (node (lf 68727329235005) (lf 936839987327270950) (lf 68727329235005) (lf 68727329235005)) (lf 878301994572759086)) (node (node (lf 8781505959233624260750) (lf 8855392024062220468288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384981) (lf 972868788104249352) (lf 14564384981) (lf 14564384981)) (node (lf 3490073) (lf 972885283597484082) (lf 3490073) (lf 3490073)) (lf 116559172075604))) (node (node (node (lf 2751602697) (lf 1135026961187029008) (lf 2751602697) (lf 2751602697)) (node (lf 138001394393259) (lf 122605479559188) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781927) (lf 7231925398996240449556) (lf 16577781927) (lf 16577781927)) (node (lf 3244397) (lf 118760544305222) (lf 3244397) (lf 3244397))) (node (node (lf 1269787) (lf 95663954444316) (lf 1269787) (lf 1269787)) (node (lf 8486466157489704943750) (lf 118760075051058) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679251) (lf 846774590507466788) (lf 7852679251) (lf 7852679251)) (lf 117658683621400)) (node (node (lf 100617059360903) (lf 7084369475098456277038) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020455122562727954) (lf 118761349439570) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1007735) (lf 801734199945347114) (lf 1007735) (lf 1007735)) (lf 954870335600754742)) (node (node (lf 133603213598867) (lf 981901273442500692) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 972875385174114312) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162407) (lf 846777892800528440) (lf 3162407) (lf 3162407)) (lf 1135039060579942512))) (node (node (node (lf 26939175854089) (lf 864783491727163416) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389140541) (lf 108858027065380) (lf 8389140541) (lf 8389140541)) (node (lf 16040943787) (lf 7231970434992514236436) (lf 16040943787) (lf 16040943787)) (node (lf 3416479) (lf 118761349611602) (lf 3416479) (lf 3416479))) (node (node (lf 270359) (lf 116554675683356) (lf 270359) (lf 270359)) (node (lf 14027415749) (lf 101162855161912) (lf 14027415749) (lf 14027415749)) (node (lf 2023667) (lf 882808885621522468) (lf 2023667) (lf 2023667)) (lf 105564055535644)) (node (node (lf 31339370061833) (lf 927837187193028654) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132995624981) (lf 120959097798748) (lf 51132995624981) (lf 51132995624981)) (node (lf 1958079) (lf 936846584397054000) (lf 1958079) (lf 1958079)) (lf 981891933633462330)) (node (node (lf 4094107685) (lf 666607518017028104) (lf 4094107685) (lf 4094107685)) (node (lf 794719) (lf 7674728314962298044424) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 972892980581646392) (lf 3350935) (lf 3350935)) (lf 119852807454736)))) (node (node (node (node (lf 1204359) (lf 95663954444304) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925158) (lf 122604674252808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 81367081975828) (lf 1990887) (lf 1990887)) (node (lf 3408207) (lf 118759873216572) (lf 3408207) (lf 3408207))) (node (node (lf 1946361877) (lf 105559559241752) (lf 1946361877) (lf 1946361877)) (node (lf 96718788228421268019740704) (lf 122610043371558) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941733) (lf 936830094138802196) (lf 1941733) (lf 1941733)) (lf 107214866432016)) (node (node (lf 8191210140627507527822) (lf 7896026211044618059816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465358) (lf 107759924928580) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980599019) (lf 114356994572324) (lf 16980599019) (lf 16980599019)) (lf 878307491728326696)) (node (node (lf 15839232170) (lf 9298113876334496874550) (lf 15839232170) (lf 15839232170)) (node (lf 990909030104334484) (lf 882780298319003656) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3318163) (lf 120960775323696) (lf 3318163) (lf 3318163)) (lf 954876383787122766))) (node (node (node (lf 9597689991) (lf 1135012667535654928) (lf 9597689991) (lf 9597689991)) (node (lf 12416639145) (lf 1004413777510744084) (lf 12416639145) (lf 12416639145)) (node (lf 1876165) (lf 747678909788897300) (lf 1876165) (lf 1876165)) (node (lf 3440993) (lf 8707854102468317904964) (lf 3440993) (lf 3440993))) (node (node (lf 14429642899) (lf 864783491727163420) (lf 14429642899) (lf 14429642899)) (node (lf 15369674949) (lf 14496292912) (lf 15369674949) (lf 15369674949)) (node (lf 1974385) (lf 828755793682972708) (lf 1974385) (lf 1974385)) (lf 13086457880)) (node (node (lf 1368227) (lf 927833888658145320) (lf 1368227) (lf 1368227)) (node (lf 62128917192783) (lf 1062960569982378058) (lf 62128917192783) (lf 62128917192783)) (node (lf 114852675792889672121417788) (lf 801732000922091558) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 963877534318641198)) (node (node (lf 35737416622097) (lf 9298140903429819285568) (lf 35737416622097) (lf 35737416622097)) (node (lf 104576584825608357357895706) (lf 7674611221371986198536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473693) (lf 891810590539431986) (lf 3473693) (lf 3473693)) (lf 117658683703382))) (node (node (node (lf 11275411590) (lf 92361661317144) (lf 11275411590) (lf 11275411590)) (node (lf 9224227824150620029098) (lf 105014769303588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892521) (lf 8117369114535909539860) (lf 1892521) (lf 1892521)) (node (lf 3285391) (lf 936859780952752202) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 954863182198259740) (lf 12550627475) (lf 12550627475)) (node (lf 5436383241) (lf 122607492825138) (lf 5436383241) (lf 5436383241)) (node (lf 16577880243) (lf 990889780730806308) (lf 16577880243) (lf 16577880243)) (lf 13087014936)) (node (node (lf 8486322021408760414342) (lf 7084387489496965791790) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361361107) (lf 1062964968028889170) (lf 133605361361107) (lf 133605361361107)) (node (lf 2105591) (lf 7674728333653995716650) (lf 2105591) (lf 2105591)) (lf 107214598307894)) (node (node (lf 1089973376418857106) (lf 9298239993616737894484) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605853) (lf 7305739390291907379208) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162411) (lf 7748515317645549535288) (lf 3162411) (lf 3162411)) (lf 100059182202896))) (node (node (node (lf 10035389090458612408334) (lf 1134999473395925016) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 139101174472891) (lf 122609505796132) (lf 139101174472891) (lf 139101174472891)) (node (lf 1941613) (lf 7748479269057321205780) (lf 1941613) (lf 1941613)) (lf 3383707)) (node (node (lf 188431) (lf 119853210615836) (lf 188431) (lf 188431)) (node (lf 15906463941) (lf 1062952873400983612) (lf 15906463941) (lf 15906463941)) (node (lf 16577880279) (lf 103361878130724) (lf 16577880279) (lf 16577880279)) (lf 117660831105052)) (node (node (lf 11342766217) (lf 9298113871936450363438) (lf 11342766217) (lf 11342766217)) (node (lf 64327672045637) (lf 6124985639985762959368) (lf 64327672045637) (lf 64327672045637)) (node (lf 8658067553) (lf 882806686598234160) (lf 8658067553) (lf 8658067553)) (lf 1080971125435793466)) (node (node (lf 7852204069) (lf 105012487651336) (lf 7852204069) (lf 7852204069)) (node (lf 1827035) (lf 882780301540491272) (lf 1827035) (lf 1827035)) (node (lf 3473729) (lf 118759604781112) (lf 3473729) (lf 3473729)) (lf 783718697226534928)))) (node (node (node (node (lf 1597587) (lf 954863182198259728) (lf 1597587) (lf 1597587)) (node (lf 1515577) (lf 1004393986301149204) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 882786895388770324) (lf 1925315) (lf 1925315)) (node (lf 3162451) (lf 8707755023276515573828) (lf 3162451) (lf 3162451))) (node (node (lf 46731190509573) (lf 981901273039798296) (lf 46731190509573) (lf 46731190509573)) (node (lf 1153027620231119008) (lf 122606687518758) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584210991) (lf 990910675210174484) (lf 7584210991) (lf 7584210991)) (lf 113262784528400)) (node (node (lf 6509830173) (lf 7084387486198430908456) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717255) (lf 118760544133190) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315707) (lf 129756868476964) (lf 16846315707) (lf 16846315707)) (lf 981891932425502760)) (node (node (lf 61026049810471) (lf 864793389479493690) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804250415315) (lf 990866690986508296) (lf 135804250415315) (lf 135804250415315)) (node (lf 3440913) (lf 7674674294856513683506) (lf 3440913) (lf 3440913)) (lf 113260637192270))) (node (node (node (lf 11208351879) (lf 1135020364117164048) (lf 11208351879) (lf 11208351879)) (node (lf 33539064487979) (lf 118760074805268) (lf 33539064487979) (lf 33539064487979)) (node (lf 6912794663) (lf 828743699055116308) (lf 6912794663) (lf 6912794663)) (node (lf 3539297) (lf 972888583474593862) (lf 3539297) (lf 3539297))) (node (node (lf 31337759301653) (lf 1134999473395925020) (lf 31337759301653) (lf 31337759301653)) (node (lf 5302181895) (lf 860288695843356722) (lf 5302181895) (lf 5302181895)) (node (lf 111225898279995991998988336) (lf 101158828245028) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 107214061027352)) (node (node (lf 1368103) (lf 954855486422417448) (lf 1368103) (lf 1368103)) (node (lf 6510223377) (lf 1004418179583852624) (lf 6510223377) (lf 6510223377)) (node (lf 1153060609606910172) (lf 8117414160427787976742) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 1080959579020197934)) (node (node (lf 62126769446953) (lf 954876377143345230) (lf 62126769446953) (lf 62126769446953)) (node (lf 138003407855771) (lf 882780298319101960) (lf 138003407855771) (lf 138003407855771)) (node (lf 3408159) (lf 945853786067976242) (lf 3408159) (lf 3408159)) (lf 119859854442586))) (node (node (node (lf 1171471) (lf 116553869918232) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 122607492284452) (lf 1548349) (lf 1548349)) (node (lf 1974441) (lf 7305739396888977145876) (lf 1974441) (lf 1974441)) (node (lf 3539313) (lf 8707809073069113884752) (lf 3539313) (lf 3539313))) (node (node (lf 51131384569877) (lf 981890277923356700) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328519692063694914) (lf 1004413779926663224) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1126035163082014898) (lf 891813885987192868) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 138551552344088)) (node (node (lf 31338833174565) (lf 9297996778346138517550) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929206034056162730178) (lf 120960775348316) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2056439) (lf 7674755355251759988778) (lf 2056439) (lf 2056439)) (lf 1135014320695902262)) (node (node (lf 3825623061) (lf 1135024762163822678) (lf 3825623061) (lf 3825623061)) (node (lf 68725718556701) (lf 8707691939896383438856) (lf 68725718556701) (lf 68725718556701)) (node (lf 3440943) (lf 7674737348549831868472) (lf 3440943) (lf 3440943)) (lf 119852807421968))) (node (node (node (lf 5570207763) (lf 95663954444312) (lf 5570207763) (lf 5570207763)) (node (lf 532543) (lf 14496292900) (lf 532543) (lf 532543)) (node (lf 1639378441600868458) (lf 846758101591228436) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 10939531331)) (node (node (lf 1319063) (lf 138546787385372) (lf 1319063) (lf 1319063)) (node (lf 14832771269) (lf 909834883244310596) (lf 14832771269) (lf 14832771269)) (node (lf 16577650871) (lf 118760409694244) (lf 16577650871) (lf 16577650871)) (lf 13087014940)) (node (node (lf 32438747488267) (lf 8855419035764380090414) (lf 32438747488267) (lf 32438747488267)) (node (lf 121510599237843) (lf 6789068426640514777096) (lf 121510599237843) (lf 121510599237843)) (node (lf 8657838145) (lf 101162854842416) (lf 8657838145) (lf 8657838145)) (lf 927848738507571264)) (node (node (lf 7852236821) (lf 882810539452432392) (lf 7852236821) (lf 7852236821)) (node (lf 12986944728738600452128) (lf 891787500795248648) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178821) (lf 7305793462074738245692) (lf 3178821) (lf 3178821)) (lf 927833887449874448)))) (node (node (node (node (lf 4630585349) (lf 954865381221548048) (lf 4630585349) (lf 4630585349)) (node (lf 35737953558553) (lf 1004400583371014164) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876069) (lf 118757188206612) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 8707800059272789360708) (lf 3391835) (lf 3391835))) (node (node (lf 14228299922) (lf 1135024762163740696) (lf 14228299922) (lf 14228299922)) (node (lf 614467) (lf 122610043404330) (lf 614467) (lf 614467)) (node (lf 16175194319) (lf 1062930883705405460) (lf 16175194319) (lf 16175194319)) (lf 119857706909712)) (node (node (lf 4362346513) (lf 7600923341861002149928) (lf 4362346513) (lf 4362346513)) (node (lf 8191291231262545068174) (lf 108864469893190) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298289549712696230074) (lf 801731996492890150) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1080971124227833896)) (node (node (lf 855780147877691534) (lf 927847082797678656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 6936723444023752441864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3375385) (lf 7674692309255023198258) (lf 3375385) (lf 3375385)) (lf 1135020366734786638))) (node (node (node (lf 13356032135) (lf 117654187327504) (lf 13356032135) (lf 13356032135)) (node (lf 94905178124558541550665754) (lf 1062930883168428052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892519) (lf 118757188304916) (lf 1892519) (lf 1892519)) (node (lf 3309923) (lf 8707800060372300988486) (lf 3309923) (lf 3309923))) (node (node (lf 10330428900450345598996) (lf 927837185984806940) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1035945575865442498) (lf 1004410480989077554) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177937) (lf 114354578391076) (lf 16175177937) (lf 16175177937)) (lf 107215269134360)) (node (node (lf 88859811120682653817520134) (lf 8855419032465845207080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16107839694) (lf 1004423677142073424) (lf 16107839694) (lf 16107839694)) (node (lf 1153060608667254972) (lf 8707800042780114944038) (lf 1153060608667254972) (lf 1153060608667254972)) (lf 864791194952532022)) (node (node (lf 1466419) (lf 9298140911126400680014) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 74774575710216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178789) (lf 1062947376379822130) (lf 3178789) (lf 3178789)) (lf 131954482479200))) (node (node (node (lf 11745222791) (lf 138546786828312) (lf 11745222791) (lf 11745222791)) (node (lf 4094124061) (lf 107764957872164) (lf 4094124061) (lf 4094124061)) (node (lf 7315742763) (lf 972878684514353172) (lf 7315742763) (lf 7315742763)) (node (lf 3449251) (lf 8707854109065387671632) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020239958042) (lf 981897974504865820) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14698537163) (lf 118760075100216) (lf 14698537163) (lf 14698537163)) (node (lf 8389566549) (lf 118759604289572) (lf 8389566549) (lf 8389566549)) (lf 100066497314844)) (node (node (lf 31338833174537) (lf 864786792409727022) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206034056095482002) (lf 14496464991) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023663) (lf 936842188766707754) (lf 2023663) (lf 2023663)) (lf 927848738104918074)) (node (node (lf 7852236851) (lf 1135039055815114848) (lf 7852236851) (lf 7852236851)) (node (lf 16980353243) (lf 7674692286165279014920) (lf 16980353243) (lf 16980353243)) (node (lf 3359035) (lf 972888582535069752) (lf 3359035) (lf 3359035)) (lf 92361661317136))) (node (node (node (lf 14161191059) (lf 954863182198259736) (lf 14161191059) (lf 14161191059)) (node (lf 1581247) (lf 129755190755364) (lf 1581247) (lf 1581247)) (node (lf 16980484331) (lf 882786898610257940) (lf 16980484331) (lf 16980484331)) (lf 10938974224)) (node (node (lf 1269911) (lf 7084333443002902364200) (lf 1269911) (lf 1269911)) (node (lf 1810641) (lf 1004418178778546244) (lf 1810641) (lf 1810641)) (node (lf 2105529) (lf 118760543928356) (lf 2105529) (lf 2105529)) (lf 138551552344092)) (node (node (lf 12550791339) (lf 9298239972726016966702) (lf 12550791339) (lf 12550791339)) (node (lf 117112149942421) (lf 7674512142180183867400) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105585) (lf 936856480001851440) (lf 2105585) (lf 2105585)) (lf 981890282822516800)) (node (node (lf 30239992635415) (lf 1004418174752014344) (lf 30239992635415) (lf 30239992635415)) (node (lf 876645) (lf 8117504215927661133832) (lf 876645) (lf 876645)) (node (lf 3342661) (lf 7674737350748855124028) (lf 3342661) (lf 3342661)) (lf 1134999473395925008))))) (node (node (node (node (node (lf 286725) (lf 954858784151683088) (lf 286725) (lf 286725)) (node (lf 135802102669479) (lf 1062972116733624328) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876163) (lf 1062968268442927112) (lf 1876163) (lf 1876163)) (node (lf 3244363) (lf 8117504244514963456060) (lf 3244363) (lf 3244363))) (node (node (lf 14161436819) (lf 102261024309272) (lf 14161436819) (lf 14161436819)) (node (lf 96716463925156082222497824) (lf 14966226980) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1974509) (lf 972891878654083092) (lf 1974509) (lf 1974509)) (lf 100066497314832)) (node (node (lf 1564823) (lf 6863008542915004121128) (lf 1564823) (lf 1564823)) (node (lf 1062970472298791108) (lf 1062957277017636932) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 8389615675) (lf 118761215098916) (lf 8389615675) (lf 8389615675)) (lf 837761900606865448)) (node (node (lf 15906349227) (lf 7896161326730020814902) (lf 15906349227) (lf 15906349227)) (node (lf 990910679573217476) (lf 801715503818375176) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3252619) (lf 108859436351536) (lf 3252619) (lf 3252619)) (lf 1080971125838446656))) (node (node (node (lf 2617434119) (lf 981890277923356688) (lf 2617434119) (lf 2617434119)) (node (lf 35737953443865) (lf 1004410478975811604) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852564517) (lf 6567788569145960087572) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 990910678431400004) (lf 3318163) (lf 3318163))) (node (node (lf 5838675991) (lf 783718697226534940) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 122607894986800) (lf 1728707) (lf 1728707)) (node (lf 16040911023) (lf 936839987327189028) (lf 16040911023) (lf 16040911023)) (lf 131954482479120)) (node (node (lf 303139) (lf 8855301938875533361192) (lf 303139) (lf 303139)) (node (lf 6510223439) (lf 122610043666506) (lf 6510223439) (lf 6510223439)) (node (lf 68726792364093) (lf 118758396264486) (lf 68726792364093) (lf 68726792364093)) (lf 837765199141748782)) (node (node (lf 35737416622121) (lf 8855401031261475225664) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564376788) (lf 8117315064743311228936) (lf 14564376788) (lf 14564376788)) (node (lf 3375389) (lf 8117450195821876772914) (lf 3375389) (lf 3375389)) (lf 116561319559252))) (node (node (node (lf 2751668233) (lf 131948912312336) (lf 2751668233) (lf 2751668233)) (node (lf 138001260109995) (lf 105014500835364) (lf 138001260109995) (lf 138001260109995)) (node (lf 15503777959) (lf 7674647256766074994708) (lf 15503777959) (lf 15503777959)) (node (lf 3260781) (lf 8707854103567829532742) (lf 3260781) (lf 3260781))) (node (node (lf 3959660571) (lf 1080959575597105180) (lf 3959660571) (lf 3959660571)) (node (lf 5436399685) (lf 122610043469874) (lf 5436399685) (lf 5436399685)) (node (lf 7986896979) (lf 882803388063301668) (lf 7986896979) (lf 7986896979)) (lf 117660831105048)) (node (node (lf 6715398561535624495238) (lf 7822239238048180518958) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953392339) (lf 122610043732050) (lf 120410953392339) (lf 120410953392339)) (node (lf 1007727) (lf 7231952432688632627242) (lf 1007727) (lf 1007727)) (lf 963877534855512118)) (node (node (lf 837769598262853778) (lf 9298140914424935563348) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555816989) (lf 801715508247674888) (lf 53332555816989) (lf 53332555816989)) (node (lf 3211559) (lf 7305793459875714990136) (lf 3211559) (lf 3211559)) (lf 1879244816))) (node (node (node (lf 44533509398537) (lf 954855485616750616) (lf 44533509398537) (lf 44533509398537)) (node (lf 68723839311901) (lf 122608834625572) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250155) (lf 7305757411287486660628) (lf 16846250155) (lf 16846250155)) (node (lf 3506557) (lf 990907374527807570) (lf 3506557) (lf 3506557))) (node (node (lf 270351) (lf 1080980466318344220) (lf 270351) (lf 270351)) (node (lf 14832771275) (lf 122607895478328) (lf 14832771275) (lf 14832771275)) (node (lf 2023655) (lf 936852081955274788) (lf 2023655) (lf 2023655)) (lf 107215269134364)) (node (node (lf 10920724719606218145800) (lf 9298086850338686091310) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 64327135158341) (lf 129750157590623) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445859000902036996286) (lf 118759201587248) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 102265520914490)) (node (node (lf 4094107669) (lf 105012487553032) (lf 4094107669) (lf 4094107669)) (node (lf 778331) (lf 972885280778911752) (lf 778331) (lf 778331)) (node (lf 3375425) (lf 945857084602859576) (lf 3375425) (lf 3375425)) (lf 6442680336)))) (node (node (node (node (lf 1335431) (lf 1080959575597105168) (lf 1335431) (lf 1335431)) (node (lf 9076653869361651925142) (lf 105013292859412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 801722100888141844) (lf 1892547) (lf 1892547)) (node (lf 3440975) (lf 990895279899902012) (lf 3440975) (lf 3440975))) (node (node (lf 46731190542357) (lf 1080969471201902616) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115557171361) (lf 1004423674323501094) (lf 106115557171361) (lf 106115557171361)) (node (lf 2072813) (lf 972892978165727252) (lf 2072813) (lf 2072813)) (lf 105564055535632)) (node (node (lf 2214830105) (lf 819747497601056808) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929432590) (lf 122608700784708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980599003) (lf 118761349333028) (lf 16980599003) (lf 16980599003)) (lf 927848736896958504)) (node (node (lf 1433647) (lf 981884780768084022) (lf 1433647) (lf 1433647)) (node (lf 990910679573102740) (lf 891787497707962376) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3326211) (lf 14496464944) (lf 3326211) (lf 3326211)) (lf 963883583041880142))) (node (node (node (lf 10134560903) (lf 981897974504865808) (lf 10134560903) (lf 10134560903)) (node (lf 12953526441) (lf 936830092729516052) (lf 12953526441) (lf 12953526441)) (node (lf 15906676933) (lf 6936741465019331723284) (lf 15906676933) (lf 15906676933)) (node (lf 3473761) (lf 990899677946413124) (lf 3473761) (lf 3473761))) (node (node (lf 12282159239) (lf 954855485616750620) (lf 12282159239) (lf 12282159239)) (node (lf 125358554259650) (lf 122610311200816) (lf 125358554259650) (lf 125358554259650)) (node (lf 70926084186161) (lf 846770192460890148) (lf 70926084186161) (lf 70926084186161)) (lf 92369915805720)) (node (node (lf 1400995) (lf 8855364989270316662824) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 111058459811914) (lf 53331750412305) (lf 53331750412305)) (node (lf 114852675792886373586534460) (lf 6936804525309719674918) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 981880387217866798)) (node (node (lf 62126769446959) (lf 1080969471202164800) (lf 62126769446959) (lf 62126769446959)) (node (lf 138003542139083) (lf 801715503818473480) (lf 138003542139083) (lf 138003542139083)) (node (lf 3490077) (lf 909824989048946738) (lf 3490077) (lf 3490077)) (lf 117660831187030))) (node (node (node (lf 11275411590) (lf 95660598853656) (lf 11275411590) (lf 11275411590)) (node (lf 9224227824150620029082) (lf 122606955348004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1974501) (lf 801722105317441556) (lf 1974501) (lf 1974501)) (node (lf 3457393) (lf 118760812740682) (lf 3457393) (lf 3457393))) (node (node (lf 14698111123) (lf 1080966172666970140) (lf 14698111123) (lf 14698111123)) (node (lf 180325276237832) (lf 882810542673657912) (lf 180325276237832) (lf 180325276237832)) (node (lf 16846315731) (lf 97864319909924) (lf 16846315731) (lf 16846315731)) (lf 131952334995480)) (node (node (lf 8486322024707295297670) (lf 7822257252446690033710) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410819158163) (lf 1062972121699680338) (lf 120410819158163) (lf 120410819158163)) (node (lf 2105583) (lf 972885283060613162) (lf 2105583) (lf 2105583)) (lf 1080963977066709046)) (node (node (lf 8929061901273685835922) (lf 981902372954128470) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057749) (lf 7453313342881852227592) (lf 68725987057749) (lf 68725987057749)) (node (lf 3195179) (lf 972885284000137272) (lf 3195179) (lf 3195179)) (lf 102258473893904))) (node (node (node (lf 82209907429036952849072136) (lf 837765192095219736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091067) (lf 115461539381284) (lf 16980091067) (lf 16980091067)) (node (lf 68727060930661) (lf 972880883537641492) (lf 68727060930661) (lf 68727060930661)) (lf 3506559)) (node (node (lf 778263) (lf 1080983764853276700) (lf 778263) (lf 778263)) (node (lf 1663173) (lf 891820491177246788) (lf 1663173) (lf 1663173)) (node (lf 16577880247) (lf 891820483057057828) (lf 16577880247) (lf 16577880247)) (lf 119857706909724)) (node (node (lf 12416524425) (lf 8855401021365870575662) (lf 12416524425) (lf 12416524425)) (node (lf 51132995510293) (lf 6272559592575707807752) (lf 51132995510293) (lf 51132995510293)) (node (lf 8658067521) (lf 891813885987192880) (lf 8658067521) (lf 8658067521)) (lf 1135009371618508858)) (node (node (lf 7852204053) (lf 1004400582565707784) (lf 7852204053) (lf 7852204053)) (node (lf 1827031) (lf 7748524298456525225992) (lf 1827031) (lf 1827031)) (node (lf 3506497) (lf 8707854095871248138296) (lf 3506497) (lf 3506497)) (lf 819747494782369808)))) (node (node (node (node (lf 106663500726406) (lf 100062001020944) (lf 106663500726406) (lf 106663500726406)) (node (lf 4362543159) (lf 1004396185324437524) (lf 4362543159) (lf 4362543159)) (node (lf 1990851) (lf 891794094777729044) (lf 1990851) (lf 1990851)) (node (lf 3277139) (lf 891820486144081988) (lf 3277139) (lf 3277139))) (node (node (lf 5704491029) (lf 116554675683352) (lf 5704491029) (lf 5704491029)) (node (lf 1597507) (lf 1004400584847409194) (lf 1597507) (lf 1597507)) (node (lf 7449731119) (lf 1062968269248233492) (lf 7449731119) (lf 7449731119)) (lf 116559171977232)) (node (node (lf 2214797329) (lf 7822257249148155150376) (lf 2214797329) (lf 2214797329)) (node (lf 113813078204559) (lf 122610043633734) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250203) (lf 14496464932) (lf 16846250203) (lf 16846250203)) (lf 92369916264488)) (node (node (lf 91277957943850287122169870) (lf 8855301948771138011194) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415303) (lf 74774575611912) (lf 135804250415303) (lf 135804250415303)) (node (lf 3457297) (lf 972878686527619122) (lf 3457297) (lf 3457297)) (lf 113262784675918))) (node (node (node (lf 13355835527) (lf 116554675683344) (lf 13355835527) (lf 13355835527)) (node (lf 32439015923739) (lf 118757188689940) (lf 32439015923739) (lf 32439015923739)) (node (lf 1958119) (lf 846758097833033748) (lf 1958119) (lf 1958119)) (node (lf 3162467) (lf 7748569368537659473990) (lf 3162467) (lf 3162467))) (node (node (lf 31337759285257) (lf 819750793317302300) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217821735768159698950) (lf 1004403883919212594) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577380161132323012656) (lf 103358119936036) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 107214597963800)) (node (node (lf 30239724216359) (lf 8855392010868080934952) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965201) (lf 118761215221840) (lf 7583965201) (lf 7583965201)) (node (lf 1153060609606910140) (lf 972885282792177702) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 1080971124630487086)) (node (node (lf 62125695639569) (lf 963883576398102606) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029675210) (lf 891787497708060680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473695) (lf 1062968271261499442) (lf 3473695) (lf 3473695)) (lf 1135026963804553306))) (node (node (node (lf 3154255887) (lf 119852807454744) (lf 3154255887) (lf 3154255887)) (node (lf 4362575931) (lf 105015708942372) (lf 4362575931) (lf 4362575931)) (node (lf 131956832239784) (lf 7453313349478921994260) (lf 131956832239784) (lf 131956832239784)) (node (lf 3178869) (lf 990910679236706384) (lf 3178869) (lf 3178869))) (node (node (lf 10478020867438799962132) (lf 105559559241756) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12175328513094792527882) (lf 1004417078461595704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727329415253) (lf 909828284765110308) (lf 68727329415253) (lf 68727329415253)) (lf 92369915805724)) (node (node (lf 22542605918217) (lf 7822284274044454305838) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043744303020015894674) (lf 129756868477023) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056431) (lf 972891880130478122) (lf 2056431) (lf 2056431)) (lf 864793393975787578)) (node (node (lf 7852204083) (lf 1080983764853325914) (lf 7852204083) (lf 7852204083)) (node (lf 12839492374438441861204) (lf 828737106011947016) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3211569) (lf 972886383511781432) (lf 3211569) (lf 3211569)) (lf 6442647568))) (node (node (node (lf 10134659219) (lf 1080959575597105176) (lf 10134659219) (lf 10134659219)) (node (lf 516155) (lf 14967046180) (lf 516155) (lf 516155)) (node (lf 1639378441399517284) (lf 7748515297854340235284) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 138549404860483)) (node (node (lf 1319055) (lf 1135039055815114780) (lf 1319055) (lf 1319055)) (node (lf 15906513093) (lf 936856487451033668) (lf 15906513093) (lf 15906513093)) (node (lf 2023641) (lf 1062957271447273508) (lf 2023641) (lf 2023641)) (lf 131952334995484)) (node (node (lf 10994736881380318601250) (lf 9298140893534214635566) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311307530437) (lf 6936642379230459625480) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105597) (lf 118759872757808) (lf 2105597) (lf 2105597)) (lf 954870336271843392)) (node (node (lf 7852040213) (lf 891787499385962504) (lf 7852040213) (lf 7852040213)) (node (lf 12987084341976450695200) (lf 972888579313844232) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227973) (lf 7674728343549600366652) (lf 3227973) (lf 3227973)) (lf 954855485616750608)))) (node (node (node (node (lf 2483200005) (lf 1080966172666970128) (lf 2483200005) (lf 2483200005)) (node (lf 31339772715033) (lf 860288693830090772) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852630117) (lf 990873288056274964) (lf 7852630117) (lf 7852630117)) (node (lf 3490139) (lf 936856482417868868) (lf 3490139) (lf 3490139))) (node (node (lf 14228299922) (lf 119853210615832) (lf 14228299922) (lf 14228299922)) (node (lf 680003) (lf 1062942977796333610) (lf 680003) (lf 680003)) (node (lf 16175194287) (lf 91262686642212) (lf 16175194287) (lf 16175194287)) (lf 119859854393360)) (node (node (lf 6509830161) (lf 7822284270745919422504) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125297806) (lf 108859436556358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2072701) (lf 828753594659766310) (lf 2072701) (lf 2072701)) (lf 1134999476013858856)) (node (node (lf 1071961176664260774) (lf 8855365002464456196160) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 7231871349203642138632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3408153) (lf 972880885550907442) (lf 3408153) (lf 3408153)) (lf 1135020368882270286))) (node (node (node (lf 1122313) (lf 1080981565829988368) (lf 1122313) (lf 1122313)) (node (lf 94905178124558541550600218) (lf 1062972117538930708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911047) (lf 81371645476884) (lf 16040911047) (lf 16040911047)) (node (lf 3342691) (lf 936857581929496646) (lf 3342691) (lf 3342691))) (node (node (lf 10330428896601853558792) (lf 954858784151683100) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 963883583311200390) (lf 1004411580500721714) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 17248952529) (lf 14495907876) (lf 17248952529) (lf 17248952529)) (lf 113262784528408)) (node (node (lf 100617059377319) (lf 1080956277062631464) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 1062963868517261392) (lf 1728595) (lf 1728595)) (node (lf 1056891) (lf 846770192460939306) (lf 1056891) (lf 1056891)) (lf 878307492667850806)) (node (node (lf 3959873587) (lf 1080977167783559246) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 6789203534629336137736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227941) (lf 7231970454783723536440) (lf 3227941) (lf 3227941)) (lf 138549404860512))) (node (node (node (lf 13892706439) (lf 783718697226534936) (lf 13892706439) (lf 13892706439)) (node (lf 8389107771) (lf 107758515421220) (lf 8389107771) (lf 8389107771)) (node (lf 7181262891) (lf 8117396136133673811988) (lf 7181262891) (lf 7181262891)) (node (lf 3187075) (lf 990906275016179792) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020038606868) (lf 113256140750876) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15772278987) (lf 990893079467360312) (lf 15772278987) (lf 15772278987)) (node (lf 13724936101522781798484) (lf 990893079265738788) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 107214597963804)) (node (node (lf 31339370061861) (lf 8855301942174068244526) (lf 31339370061861) (lf 31339370061861)) (node (lf 1744981) (lf 14967046260) (lf 1744981) (lf 1744981)) (node (lf 2023647) (lf 828760191729549360) (lf 2023647) (lf 2023647)) (lf 954865386523361338)) (node (node (lf 3422855189) (lf 107764958093380) (lf 3422855189) (lf 3422855189)) (node (lf 16980353237) (lf 972880882732335112) (lf 16980353237) (lf 16980353237)) (node (lf 3391803) (lf 909828287583830072) (lf 3391803) (lf 3391803)) (lf 95660598853648))) (node (node (node (lf 12013723795) (lf 100062001020952) (lf 12013723795) (lf 12013723795)) (node (lf 1564859) (lf 129749620613156) (lf 1564859) (lf 1564859)) (node (lf 16980484331) (lf 972886381095862292) (lf 16980484331) (lf 16980484331)) (lf 13086457872)) (node (node (lf 1269903) (lf 7822203205952626606120) (lf 1269903) (lf 1269903)) (node (lf 1941713) (lf 118760409915460) (lf 1941713) (lf 1941713)) (node (lf 1777849) (lf 108859436351524) (lf 1777849) (lf 1777849)) (lf 783718705078321192)) (node (node (lf 15772016811) (lf 7822257256844736544822) (lf 15772016811) (lf 15772016811)) (node (lf 121510599237829) (lf 972858892499451912) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105537) (lf 118760409694256) (lf 2105537) (lf 2105537)) (lf 981891934036115520)) (node (node (lf 65424633258023) (lf 118756383383560) (lf 65424633258023) (lf 65424633258023)) (node (lf 106994141370981130044981282) (lf 8707800026287440527368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 972886383780216892) (lf 3162439) (lf 3162439)) (lf 819750793317302288))))) (node (node (node (node (node (lf 155659) (lf 963865983540641808) (lf 155659) (lf 155659)) (node (lf 135801968418983) (lf 105012488208392) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 118756383555592) (lf 1876131) (lf 1876131)) (node (lf 3342667) (lf 8707800054874742849596) (lf 3342667) (lf 3342667))) (node (node (lf 1220629) (lf 954868679756480536) (lf 1220629) (lf 1220629)) (node (lf 96718788228421268288241696) (lf 860285396503117862) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980484325) (lf 8117504222524730900500) (lf 16980484325) (lf 16980484325)) (lf 107214597963792)) (node (node (lf 1564815) (lf 7084369471799921393704) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 1062957271447494724) (lf 1695823) (lf 1695823)) (node (lf 8255135803) (lf 990906273405468708) (lf 8255135803) (lf 8255135803)) (lf 878304193193394216)) (node (node (lf 1941675) (lf 954863183003811894) (lf 1941675) (lf 1941675)) (node (lf 990910679573217428) (lf 828737101985251336) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3285391) (lf 118761215098928) (lf 3285391) (lf 3285391)) (lf 1135012670153392192))) (node (node (node (lf 4764917767) (lf 105559559241744) (lf 4764917767) (lf 4764917767)) (node (lf 106115288719529) (lf 891794096455729172) (lf 106115288719529) (lf 106115288719529)) (node (lf 6778560549) (lf 6789149498030877360148) (lf 6778560549) (lf 6778560549)) (node (lf 3375457) (lf 1062968272469459012) (lf 3375457) (lf 3375457))) (node (node (lf 5838921751) (lf 819747494782369820) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 103360468844592) (lf 1613893) (lf 1613893)) (node (lf 16040714415) (lf 118758396182564) (lf 16040714415) (lf 16040714415)) (lf 138549404860432)) (node (node (lf 319523) (lf 9298023796645367906344) (lf 319523) (lf 319523)) (node (lf 7583965263) (lf 990902975072010314) (lf 7583965263) (lf 7583965263)) (node (lf 114852675792889672658419772) (lf 91267250126886) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 864786796906020910)) (node (node (lf 26941189333009) (lf 981890278326222912) (lf 26941189333009) (lf 26941189333009)) (node (lf 51133398278219) (lf 6789167505832317108232) (lf 51133398278219) (lf 51133398278219)) (node (lf 3391773) (lf 882803391284674610) (lf 3391773) (lf 3391773)) (lf 1080980471888609364))) (node (node (node (lf 11275411590) (lf 138546787385360) (lf 11275411590) (lf 11275411590)) (node (lf 138001260109979) (lf 91265840758820) (lf 138001260109979) (lf 138001260109979)) (node (lf 1974503) (lf 7748434233061047418900) (lf 1974503) (lf 1974503)) (node (lf 3309933) (lf 972891882277961802) (lf 3309933) (lf 3309933))) (node (node (lf 6107144219) (lf 1135002771930857500) (lf 6107144219) (lf 6107144219)) (node (lf 4765294601) (lf 1062972119552196658) (lf 4765294601) (lf 4765294601)) (node (lf 7718199347) (lf 936846584397053988) (lf 7718199347) (lf 7718199347)) (lf 119859854393368)) (node (node (lf 8486322024707362447522) (lf 819750796135940142) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092925651) (lf 990907379560972370) (lf 133605092925651) (lf 133605092925651)) (node (lf 115457138689183988937637950) (lf 972878685990748202) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 981884785264377910)) (node (node (lf 1089973376620322978) (lf 1080980466318442580) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605909) (lf 6936804508817045258248) (lf 68725718605909) (lf 68725718605909)) (node (lf 3424553) (lf 7453367412465659838520) (lf 3424553) (lf 3424553)) (lf 92361661284368))) (node (node (node (lf 10035389081661512728584) (lf 92365419511832) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 8389107741) (lf 122609103093796) (lf 8389107741) (lf 8389107741)) (node (lf 15772246187) (lf 7453331363877431509012) (lf 15772246187) (lf 15772246187)) (node (lf 3539325) (lf 120960775520348) (lf 3539325) (lf 3539325))) (node (node (lf 221207) (lf 1135023662652096540) (lf 221207) (lf 221207)) (node (lf 15906513099) (lf 882810542942093372) (lf 15906513099) (lf 15906513099)) (node (lf 2023639) (lf 118759872757796) (lf 2023639) (lf 2023639)) (lf 113260637044764)) (node (node (lf 101716168335497) (lf 954858784957300782) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734814781461) (lf 129757338304620) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105473) (lf 97864319909936) (lf 2105473) (lf 2105473)) (lf 107214866743354)) (node (node (lf 7852236857) (lf 74773166325768) (lf 7852236857) (lf 7852236857)) (node (lf 778327) (lf 8117450172732132589576) (lf 778327) (lf 778327)) (node (lf 3408193) (lf 990910677626093624) (lf 3408193) (lf 3408193)) (lf 131948911755280)))) (node (node (node (node (lf 1597575) (lf 1135002771930857488) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651826838) (lf 122605478903828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 828743699055018004) (lf 1892515) (lf 1892515)) (node (lf 3457359) (lf 972886384317087812) (lf 3457359) (lf 3457359))) (node (node (lf 5704458261) (lf 954876376337989656) (lf 5704458261) (lf 5704458261)) (node (lf 1153027620231151800) (lf 1062940778773078054) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1957999) (lf 8117513229723985657876) (lf 1957999) (lf 1957999)) (lf 107215269134352)) (node (node (lf 2214830097) (lf 8855256902879259574312) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300615) (lf 945864779774967878) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980598971) (lf 115456506216484) (lf 16980598971) (lf 16980598971)) (lf 963877533915988008)) (node (node (lf 26941189349415) (lf 1080963973644025910) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248573974) (lf 936823494652755976) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3375377) (lf 6936804531906789441586) (lf 3375377) (lf 3375377)) (lf 981897979403911246))) (node (node (node (lf 11208302727) (lf 113256140750864) (lf 11208302727) (lf 11208302727)) (node (lf 105565532897448) (lf 945860935041040404) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892455) (lf 765693308298412052) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 1062957271984472132) (lf 3490145) (lf 3490145))) (node (node (lf 14429642887) (lf 92365419511836) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 12818743344) (lf 1630279) (lf 1630279)) (node (lf 62129722499121) (lf 936842186350477348) (lf 62129722499121) (lf 62129722499121)) (lf 107213658325016)) (node (node (lf 1466531) (lf 7896161319033439420456) (lf 1466531) (lf 1466531)) (node (lf 62127843434513) (lf 122609103437898) (lf 62127843434513) (lf 62127843434513)) (node (lf 139105067049149) (lf 7231952430489609371686) (lf 139105067049149) (lf 139105067049149)) (lf 95668451147822)) (node (node (lf 62125695688721) (lf 1135012667535917120) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003407855819) (lf 828737101985349640) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522845) (lf 972891880667349042) (lf 3522845) (lf 3522845)) (lf 1080981571400237142))) (node (node (node (lf 1376393) (lf 100059182235672) (lf 1376393) (lf 1376393)) (node (lf 9224227824150619963546) (lf 12818186276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16175112361) (lf 6936804515414115024916) (lf 16175112361) (lf 16175112361)) (node (lf 3482023) (lf 972892982192259152) (lf 3482023) (lf 3482023))) (node (node (lf 14698373275) (lf 927847081589604380) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 1004410481391730744) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 846777889042399268) (lf 16846315699) (lf 16846315699)) (lf 131954482479128)) (node (node (lf 1384489) (lf 837765194645454894) (lf 1384489) (lf 1384489)) (node (lf 133605361377491) (lf 115461539659858) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105567) (lf 882798993238163498) (lf 2105567) (lf 2105567)) (lf 1080971125167358006)) (node (node (lf 4094107699) (lf 9298140915524447191126) (lf 4094107699) (lf 4094107699)) (node (lf 53332555767837) (lf 7674674271766769500168) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326251) (lf 8707746009480191049784) (lf 3326251) (lf 3326251)) (lf 105557411430416))) (node (node (node (lf 10035389090458612408328) (lf 864786790262095896) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 16980123837) (lf 122609640030244) (lf 16980123837) (lf 16980123837)) (node (lf 13429788193594314408036) (lf 8117414150532183326740) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 107215269134371)) (node (node (lf 86441664369572614215221262) (lf 1135026961187029020) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1810635) (lf 1004411581708681284) (lf 1810635) (lf 1810635)) (node (lf 16577781975) (lf 936856480001851428) (lf 16577781975) (lf 16577781975)) (lf 119859854393372)) (node (node (lf 101166412513416) (lf 9298122879135705120814) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045589) (lf 666607514862911496) (lf 64327672045589) (lf 64327672045589)) (node (lf 8657969249) (lf 936849882931986480) (lf 8657969249) (lf 8657969249)) (lf 1135014320964337722)) (node (node (lf 4093943829) (lf 860288693024784392) (lf 4093943829) (lf 4093943829)) (node (lf 1827023) (lf 972886380290555912) (lf 1827023) (lf 1827023)) (node (lf 3522881) (lf 990893080876646456) (lf 3522881) (lf 3522881)) (lf 837761893560287248)))) (node (node (node (node (lf 1409359877) (lf 1080963973643681808) (lf 1409359877) (lf 1409359877)) (node (lf 3825655849) (lf 105013292957716) (lf 3825655849) (lf 3825655849)) (node (lf 1597603) (lf 936830091722522644) (lf 1597603) (lf 1597603)) (node (lf 3424599) (lf 972891881875308612) (lf 3424599) (lf 3424599))) (node (node (lf 1220754) (lf 1080980466318344216) (lf 1220754) (lf 1220754)) (node (lf 565315) (lf 882810541734133802) (lf 565315) (lf 565315)) (node (lf 16175194347) (lf 118757188861972) (lf 16175194347) (lf 16175194347)) (lf 116561319460880)) (node (node (lf 4362346521) (lf 837761896110571560) (lf 4362346521) (lf 4362346521)) (node (lf 131405532684431) (lf 1004423676470984774) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250171) (lf 120954064437284) (lf 16846250171) (lf 16846250171)) (lf 107213658783784)) (node (node (lf 91277957943850287122137102) (lf 8855392020763685584954) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804116164807) (lf 747672308155727880) (lf 135804116164807) (lf 135804116164807)) (node (lf 3490065) (lf 8117396152626348228658) (lf 3490065) (lf 3490065)) (lf 1080977171206242382))) (node (node (node (lf 11208417415) (lf 1080980466318344208) (lf 11208417415) (lf 11208417415)) (node (lf 67623924949035) (lf 122610043224084) (lf 67623924949035) (lf 67623924949035)) (node (lf 2023655) (lf 882786895388868628) (lf 2023655) (lf 2023655)) (node (lf 3228003) (lf 972891882009526342) (lf 3228003) (lf 3228003))) (node (node (lf 84626873552489231146975240) (lf 837765192095219740) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 127008023109831) (lf 882810542271004722) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194349) (lf 107756703318052) (lf 16175194349) (lf 16175194349)) (lf 107214866432024)) (node (node (lf 88858040197222780681601030) (lf 9298113868637915480104) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62128917192721) (lf 122610043715664) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445872513899808129212) (lf 882796794214907942) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 1135002774548742190)) (node (node (lf 62126769446929) (lf 9298122896727891165262) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191345281055680184474) (lf 936823494652854280) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490079) (lf 118759202127922) (lf 3490079) (lf 3490079)) (lf 1135026965952036954))) (node (node (node (lf 5301739535) (lf 6442680344) (lf 5301739535) (lf 5301739535)) (node (lf 35738222026781) (lf 122607894986788) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925227) (lf 7674674278363839266836) (lf 1925227) (lf 1925227)) (node (lf 3277173) (lf 1062968273274765392) (lf 3277173) (lf 3277173))) (node (node (lf 10478164982626875818004) (lf 1080969471201902620) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12175328519691862294538) (lf 945857083193573432) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8389566579) (lf 936849882931986468) (lf 8389566579) (lf 8389566579)) (lf 107213658325020)) (node (node (lf 31339370061863) (lf 7896071250339426730030) (lf 31339370061863) (lf 31339370061863)) (node (lf 8929188018558074372242) (lf 129757339123820) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056415) (lf 8117504234619358806058) (lf 2056415) (lf 2056415)) (lf 878307492936286266)) (node (node (lf 4094058533) (lf 1135026961187078234) (lf 4094058533) (lf 4094058533)) (node (lf 14832853205) (lf 7231970428395444469768) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 8707755016679445807160) (lf 3359031) (lf 3359031)) (lf 131948911722512))) (node (node (node (lf 10403094675) (lf 1135002771930857496) (lf 10403094675) (lf 10403094675)) (node (lf 516151) (lf 120952655151140) (lf 516151) (lf 516151)) (node (lf 1639378441600868452) (lf 972885281584218132) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 10938941456)) (node (node (lf 1564833) (lf 6715398561528040243240) (lf 1564833) (lf 1564833)) (node (lf 1712325) (lf 936856481008582724) (lf 1712325) (lf 1712325)) (node (lf 2023609) (lf 107759924707364) (lf 2023609) (lf 2023609)) (lf 131954482479132)) (node (node (lf 10994736874783047434250) (lf 1080959575597514798) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311307530389) (lf 7231790284410349322248) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249050865) (lf 103361878130736) (lf 17249050865) (lf 17249050865)) (lf 963875884313002048)) (node (node (lf 1499191) (lf 1004413776705437704) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095471648) (lf 7748569334452799012872) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3260741) (lf 972885284268572732) (lf 3260741) (lf 3260741)) (lf 92365419511824)))) (node (node (node (node (lf 4630683653) (lf 927847081589604368) (lf 4630683653) (lf 4630683653)) (node (lf 4362543145) (lf 1004403881905946644) (lf 4362543145) (lf 4362543145)) (node (lf 7315693637) (lf 1062930883167944724) (lf 7315693637) (lf 7315693637)) (node (lf 3178845) (lf 972892981386952772) (lf 3178845) (lf 3178845))) (node (node (lf 1736853) (lf 1135026961187029016) (lf 1736853) (lf 1736853)) (node (lf 1614019) (lf 122606955954218) (lf 1614019) (lf 1614019)) (node (lf 16040943823) (lf 801731996492808228) (lf 16040943823) (lf 16040943823)) (lf 10939531280)) (node (node (lf 6510092321) (lf 7896071247040891846696) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125265038) (lf 122608835002438) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329366109) (lf 846767993437683750) (lf 68727329366109) (lf 68727329366109)) (lf 1135014319756378152)) (node (node (lf 1071961176664260750) (lf 9298086860234290741312) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 7305658325498614562824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3424537) (lf 8117414167024857743410) (lf 3424537) (lf 3424537)) (lf 963886881576763476))) (node (node (node (lf 22541666230281) (lf 119853210615824) (lf 22541666230281) (lf 22541666230281)) (node (lf 103916399648939) (lf 105013293514772) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911015) (lf 6789203541226405904404) (lf 16040911015) (lf 16040911015)) (node (lf 3178861) (lf 972892981521170502) (lf 3178861) (lf 3178861))) (node (node (lf 10330428900450345598984) (lf 963865983540641820) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1035941177349128326) (lf 1004413779524010034) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1153054011731837136) (lf 7785021476) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 116559171977240)) (node (node (lf 127005338443943) (lf 1134999473396383784) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033618231379) (lf 114356994695248) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056887) (lf 936842186350526506) (lf 1056887) (lf 1056887)) (lf 927841589735833654)) (node (node (lf 3959840787) (lf 1135020364117311566) (lf 3959840787) (lf 3959840787)) (node (lf 1810525) (lf 7231925392399170682888) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 7674692312553558081592) (lf 3309861) (lf 3309861)) (lf 138551552344160))) (node (node (node (lf 13892968591) (lf 819747494782369816) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860061) (lf 122608700391460) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040960235) (lf 8707691946493453205524) (lf 16040960235) (lf 16040960235)) (node (lf 3219847) (lf 1062963869054238800) (lf 3219847) (lf 3219847))) (node (node (lf 10478164998020239958036) (lf 963886874261880860) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 15772377291) (lf 1062972119954849848) (lf 15772377291) (lf 15772377291)) (node (lf 2023543) (lf 1062950674377408548) (lf 2023543) (lf 2023543)) (lf 102265520603164)) (node (node (lf 26940786647049) (lf 9298023799943902789678) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995625029) (lf 1062970465587028060) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023615) (lf 846774590507466800) (lf 2023615) (lf 2023615)) (lf 954870335869190202)) (node (node (lf 7852154917) (lf 14497079391) (lf 7852154917) (lf 7852154917)) (node (lf 138553297944788) (lf 8117414143935113560072) (lf 138553297944788) (lf 138553297944788)) (node (lf 3440955) (lf 972891881070002232) (lf 3440955) (lf 3440955)) (lf 105557411463184))) (node (node (node (lf 14161207443) (lf 1080963973643681816) (lf 14161207443) (lf 14161207443)) (node (lf 1564855) (lf 129757338239012) (lf 1564855) (lf 1564855)) (node (lf 1941739) (lf 8117459186528457113620) (lf 1941739) (lf 1941739)) (lf 92369915805712)) (node (node (lf 1564827) (lf 783718700582027304) (lf 1564827) (lf 1564827)) (node (lf 1810629) (lf 990899682979577924) (lf 1810629) (lf 1810629)) (node (lf 140753998905528) (lf 936859778536783908) (lf 140753998905528) (lf 140753998905528)) (lf 878297596123529256)) (node (node (lf 15772115115) (lf 7822284278442500816950) (lf 15772115115) (lf 15772115115)) (node (lf 121510599237781) (lf 666607519426314248) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248952513) (lf 107759924707376) (lf 17248952513) (lf 17248952513)) (lf 105564055797824)) (node (node (lf 65424633258007) (lf 990866691188293640) (lf 65424633258007) (lf 65424633258007)) (node (lf 1892581) (lf 936823497069035528) (lf 1892581) (lf 1892581)) (node (lf 3424585) (lf 8117459208518689669180) (lf 3424585) (lf 3424585)) (lf 837765192095219728))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 981880382318559248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7010591510958326464662) (lf 74774576095240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 990866692597579784) (lf 1925351) (lf 1925351)) (node (lf 3359055) (lf 936852084371357756) (lf 3359055) (lf 3359055))) (node (node (lf 1946329107) (lf 981890277923356696) (lf 1946329107) (lf 1946329107)) (node (lf 96718788228421268288176160) (lf 1004400584578973734) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16980484325) (lf 8707800032884510294036) (lf 16980484325) (lf 16980484325)) (lf 102265520603152)) (node (node (lf 1826959) (lf 7822239234749645635624) (lf 1826959) (lf 1826959)) (node (lf 44535523139655) (lf 107764958265412) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980599027) (lf 1062963868517138468) (lf 16980599027) (lf 16980599027)) (lf 864783498371137576)) (node (node (lf 1941693) (lf 8855392018564662329398) (lf 1941693) (lf 1941693)) (node (lf 972894631594852500) (lf 846751500763168776) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293443) (lf 114356994572336) (lf 3293443) (lf 3293443)) (lf 1135014321366990912))) (node (node (node (lf 4765048839) (lf 1080969471201902608) (lf 4765048839) (lf 4765048839)) (node (lf 12953526455) (lf 1004411578487455764) (lf 12953526455) (lf 12953526455)) (node (lf 1941733) (lf 6936723450620822208532) (lf 1941733) (lf 1941733)) (node (lf 3408225) (lf 118760410087492) (lf 3408225) (lf 3408225))) (node (node (lf 12282159251) (lf 837761893560287260) (lf 12282159251) (lf 12282159251)) (node (lf 11953940565910645915652) (lf 107764957872176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8855513644349823500462) (lf 990883183660941348) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 138551552344080)) (node (node (lf 352291) (lf 7822347321140702724136) (lf 352291) (lf 352291)) (node (lf 5436465169) (lf 1004423676739420234) (lf 5436465169) (lf 5436465169)) (node (lf 114852675792889672658288700) (lf 6936777503711955402790) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 878307492130979886)) (node (node (lf 62125695688745) (lf 8855419045659984740416) (lf 62125695688745) (lf 62125695688745)) (node (lf 104576584825608357357961242) (lf 7231889363602151653384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440925) (lf 972886383109128242) (lf 3440925) (lf 3440925)) (lf 1135023667417153620))) (node (node (node (lf 1122438) (lf 1135039055815114768) (lf 1122438) (lf 1122438)) (node (lf 7010609527555859234970) (lf 122606686879780) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175128745) (lf 972875385979420692) (lf 16175128745) (lf 16175128745)) (node (lf 3342701) (lf 8707800062571324244042) (lf 3342701) (lf 3342701))) (node (node (lf 6107389979) (lf 864791188308672540) (lf 6107389979) (lf 6107389979)) (node (lf 5436399625) (lf 105015306780722) (lf 5436399625) (lf 5436399625)) (node (lf 16577880275) (lf 118759201587236) (lf 16577880275) (lf 16577880275)) (lf 10939531288)) (node (node (lf 8486285992611741450374) (lf 8855256906177794457646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211795902611) (lf 990907373118521426) (lf 118211795902611) (lf 118211795902611)) (node (lf 2105595) (lf 7453367404769078444074) (lf 2105595) (lf 2105595)) (lf 100066497658934)) (node (node (lf 1089971177395601554) (lf 1135023662652194900) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398294557) (lf 7231952413996934955016) (lf 51133398294557) (lf 51133398294557)) (node (lf 3457321) (lf 7674728341350577111096) (lf 3457321) (lf 3457321)) (lf 95660598820880))) (node (node (node (lf 10035389090457605750792) (lf 1080956277062172696) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953559227) (lf 114355585286180) (lf 12953559227) (lf 12953559227)) (node (lf 9224444023324234301610) (lf 7674692292762348781588) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359103) (lf 129756868542572) (lf 3359103) (lf 3359103))) (node (node (lf 221199) (lf 117654187327516) (lf 221199) (lf 221199)) (node (lf 1712331) (lf 122610043551804) (lf 1712331) (lf 1712331)) (node (lf 2023607) (lf 990895278289027108) (lf 2023607) (lf 2023607)) (lf 113262784528412)) (node (node (lf 12416524455) (lf 8855392014166615818286) (lf 12416524455) (lf 12416524455)) (node (lf 64327135158293) (lf 666607514057605128) (lf 64327135158293) (lf 64327135158293)) (node (lf 8658067569) (lf 846777889042399280) (lf 8658067569) (lf 8658067569)) (lf 1080966176089964602)) (node (node (lf 3825508373) (lf 1004396184519131144) (lf 3825508373) (lf 3825508373)) (node (lf 778319) (lf 8707745983091911983112) (lf 778319) (lf 778319)) (node (lf 3440961) (lf 1062968271664152632) (lf 3440961) (lf 3440961)) (lf 138546786828304)))) (node (node (node (node (lf 1335443) (lf 864791188308672528) (lf 1335443) (lf 1335443)) (node (lf 9076653868811560468630) (lf 860278798225293332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 846758097832935444) (lf 1990891) (lf 1990891)) (node (lf 3490127) (lf 8117459212916736180292) (lf 3490127) (lf 3490127))) (node (node (lf 1946329093) (lf 1135020364117164056) (lf 1946329093) (lf 1946329093)) (node (lf 1153027620231151776) (lf 105014501474342) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584211023) (lf 945837293393559572) (lf 7584211023) (lf 7584211023)) (lf 113260637044752)) (node (node (lf 4362346525) (lf 9297978760649094119464) (lf 4362346525) (lf 4362346525)) (node (lf 131405666967751) (lf 1004418178912763974) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315739) (lf 120960775323684) (lf 16846315739) (lf 16846315739)) (lf 981877088682983464)) (node (node (lf 26941189316623) (lf 8043645209526441345082) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748167) (lf 118756382900232) (lf 119311441748167) (lf 119311441748167)) (node (lf 3408145) (lf 7305739413381651562546) (lf 3408145) (lf 3408145)) (lf 981897981551394894))) (node (node (node (lf 13355786375) (lf 1080977167783411728) (lf 13355786375) (lf 13355786375)) (node (lf 1531963) (lf 1004418175557320724) (lf 1531963) (lf 1531963)) (node (lf 7986798663) (lf 801722100888240148) (lf 7986798663) (lf 7986798663)) (node (lf 3514795) (lf 7674755370644922777670) (lf 3514795) (lf 3514795))) (node (node (lf 14429905047) (lf 1080956277062172700) (lf 14429905047) (lf 14429905047)) (node (lf 5839118407) (lf 7785406512) (lf 5839118407) (lf 5839118407)) (node (lf 13577380161132323242064) (lf 97859890708516) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 95668450738200)) (node (node (lf 10773348921001831055364) (lf 8043735271623384268840) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7584096337) (lf 945870277333106768) (lf 7584096337) (lf 7584096337)) (node (lf 141304224522429) (lf 972878685722312742) (lf 141304224522429) (lf 141304224522429)) (lf 107214061436974)) (node (node (lf 35737416572945) (lf 9298239982621621616704) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410684874907) (lf 846751500763267080) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359007) (lf 936846586813218866) (lf 3359007) (lf 3359007)) (lf 119857706958938))) (node (node (node (lf 5033517067) (lf 105557411463192) (lf 5033517067) (lf 5033517067)) (node (lf 9224227823600260169882) (lf 105015306240036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876137) (lf 7231952420594004721684) (lf 1876137) (lf 1876137)) (node (lf 3506545) (lf 8117513262709334491216) (lf 3506545) (lf 3506545))) (node (node (lf 119859250946194) (lf 954868679756480540) (lf 119859250946194) (lf 119859250946194)) (node (lf 50033081278475) (lf 1004411580903374904) (lf 50033081278475) (lf 50033081278475)) (node (lf 16309182643) (lf 882806686598234148) (lf 16309182643) (lf 16309182643)) (lf 138549404860440)) (node (node (lf 26940786663461) (lf 8855274920576303972398) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605092909203) (lf 122609640308818) (lf 133605092909203) (lf 133605092909203)) (node (lf 2105535) (lf 7674737340853250474026) (lf 2105535) (lf 2105535)) (lf 1135007172595253302)) (node (node (lf 3825623077) (lf 1080981565830070358) (lf 3825623077) (lf 3825623077)) (node (lf 68725987057693) (lf 972878683709046792) (lf 68725987057693) (lf 68725987057693)) (node (lf 3359023) (lf 882806689819557944) (lf 3359023) (lf 3359023)) (lf 116553869885456))) (node (node (node (lf 1543675923) (lf 954858784151683096) (lf 1543675923) (lf 1543675923)) (node (lf 138551351550138) (lf 14497079332) (lf 138551351550138) (lf 138551351550138)) (node (lf 1639371844329750628) (lf 8707709960891962720276) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 105564055560256)) (node (node (lf 1319067) (lf 131948912312348) (lf 1319067) (lf 1319067)) (node (lf 1941707) (lf 909834889686761540) (lf 1941707) (lf 1941707)) (node (lf 16577781943) (lf 945863679390810148) (lf 16577781943) (lf 16577781943)) (lf 10939531292)) (node (node (lf 1400875) (lf 981880382721572910) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 6567707497755597504520) (lf 64327135043605) (lf 64327135043605)) (node (lf 8657969217) (lf 118759604289584) (lf 8657969217) (lf 8657969217)) (lf 927847087293972544)) (node (node (lf 7852236837) (lf 1004403881100640264) (lf 7852236837) (lf 7852236837)) (node (lf 12987084341976450695248) (lf 8117459179931387346952) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3547567) (lf 1062950674914705464) (lf 3547567) (lf 3547567)) (lf 864783491727163408)))) (node (node (node (node (lf 2483101701) (lf 864793387331960848) (lf 2483101701) (lf 2483101701)) (node (lf 3825655833) (lf 860285395295158292) (lf 3825655833) (lf 3825655833)) (node (lf 8929278100447367282850) (lf 945837291111481364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359067) (lf 8117504248913009967172) (lf 3359067) (lf 3359067))) (node (node (lf 14228299922) (lf 1135023662652096536) (lf 14228299922) (lf 14228299922)) (node (lf 581699) (lf 936842187357421610) (lf 581699) (lf 581699)) (node (lf 16175194343) (lf 990873289667346452) (lf 16175194343) (lf 16175194343)) (lf 117660831105040)) (node (node (lf 6509830169) (lf 8855274917277769089064) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092566125297862) (lf 1062958370959122502) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846119099) (lf 129750157590564) (lf 16846119099) (lf 16846119099)) (lf 1080956280485314600)) (node (node (lf 131403384971431) (lf 9298113878533520130106) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571270) (lf 6789149491433807593480) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522833) (lf 828760195756130354) (lf 3522833) (lf 3522833)) (lf 1080977173353726030))) (node (node (node (lf 13355901063) (lf 1135023662652096528) (lf 13355901063) (lf 13355901063)) (node (lf 94902964506261946789871642) (lf 990873288258060308) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892551) (lf 891794094777827348) (lf 1892551) (lf 1892551)) (node (lf 3260771) (lf 8117504250012521594950) (lf 3260771) (lf 3260771))) (node (node (lf 10330320810210796666888) (lf 864786790262095900) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 118211393151111) (lf 882803389875388466) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194321) (lf 108856349163556) (lf 16175194321) (lf 16175194321)) (lf 105564055535640)) (node (node (lf 88859811084653856798556166) (lf 981877084186689576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174948559) (lf 990906273606893648) (lf 16174948559) (lf 16174948559)) (node (lf 1139548160517701820) (lf 972891879862042662) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 878304194132918326)) (node (node (lf 11216124835161333678120) (lf 981897974907617358) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9224371956933029675162) (lf 118756382998536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522847) (lf 990889782341763122) (lf 3522847) (lf 3522847)) (lf 131952334995552))) (node (node (node (lf 5301985295) (lf 131948911755288) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311931) (lf 105015977410596) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742795) (lf 7748461254658811691028) (lf 7315742795) (lf 7315742795)) (node (lf 3252619) (lf 118761215393872) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280084) (lf 1135012667535654940) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233317385788735498) (lf 1004418177973239864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389566565) (lf 945857082320945188) (lf 8389566565) (lf 8389566565)) (lf 95668450738204)) (node (node (lf 26940786663433) (lf 8043645202929371578414) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206032956583854226) (lf 14497079412) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2056383) (lf 8707800044979138199594) (lf 2056383) (lf 2056383)) (lf 927843788759089210)) (node (node (lf 4094058517) (lf 9298239996915272777818) (lf 4094058517) (lf 4094058517)) (node (lf 139103053766869) (lf 7305757404690416893960) (lf 139103053766869) (lf 139103053766869)) (node (lf 3424567) (lf 891813889074315320) (lf 3424567) (lf 3424567)) (lf 138546786795536))) (node (node (node (lf 12013707411) (lf 864791188308672536) (lf 12013707411) (lf 12013707411)) (node (lf 516143) (lf 122610311200804) (lf 516143) (lf 516143)) (node (lf 16175177963) (lf 8117450179329202356244) (lf 16175177963) (lf 16175177963)) (lf 13086425104)) (node (node (lf 1826977) (lf 6862972514117985091624) (lf 1826977) (lf 1826977)) (node (lf 15906611409) (lf 945863680263340100) (lf 15906611409) (lf 15906611409)) (node (lf 2105561) (lf 936857579513495588) (lf 2105561) (lf 2105561)) (lf 138549404860444)) (node (node (lf 10994736881380117200906) (lf 1135002771931267118) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510330785941) (lf 7305577260705321746440) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249050817) (lf 891820483057057840) (lf 17249050817) (lf 17249050817)) (lf 963877535526600768)) (node (node (lf 31339772796967) (lf 945830694914506760) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450596896) (lf 972891877848776712) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293509) (lf 882808888842813500) (lf 3293509) (lf 3293509)) (lf 1080956277062172688)))) (node (node (node (node (lf 4630814725) (lf 954868679756480528) (lf 4630814725) (lf 4630814725)) (node (lf 4362543129) (lf 882810540257738772) (lf 4362543129) (lf 4362543129)) (node (lf 7315693605) (lf 81371645378580) (lf 7315693605) (lf 7315693605)) (node (lf 3244381) (lf 8117513256112264724548) (lf 3244381) (lf 3244381))) (node (node (lf 1237015) (lf 131948912312344) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 105015306240048) (lf 1630403) (lf 1630403)) (node (lf 16040943791) (lf 828753594659684388) (lf 16040943791) (lf 16040943791)) (lf 13087014928)) (node (node (lf 1573025) (lf 8043645199630836695080) (lf 1573025) (lf 1573025)) (node (lf 8781650092016033906830) (lf 936859779543466058) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329366077) (lf 882796790993518630) (lf 68727329366077) (lf 68727329366077)) (lf 819750800632234030)) (node (node (lf 1071961176664227982) (lf 954868680561950784) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 7674593206973476683784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3473689) (lf 846774594265645106) (lf 3473689) (lf 3473689)) (lf 981901280086278228))) (node (node (node (lf 1677860873) (lf 1080983764853276688) (lf 1677860873) (lf 1677860873)) (node (lf 138001394393267) (lf 81371645861908) (lf 138001394393267) (lf 138001394393267)) (node (lf 16577781959) (lf 6936777493816350752788) (lf 16577781959) (lf 16577781959)) (node (lf 3195245) (lf 1062968272603676742) (lf 3195245) (lf 3195245))) (node (node (lf 10330428900450345582600) (lf 981880382318559260) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1035945575395639430) (lf 1004417078058942514) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990771) (lf 828760191729549348) (lf 1990771) (lf 1990771)) (lf 116561319460888)) (node (node (lf 100616656707719) (lf 9298239969427482083368) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020456222141603906) (lf 122609506091088) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1056863) (lf 6936777505910978658346) (lf 1056863) (lf 1056863)) (lf 927848737836482614)) (node (node (lf 102816619585683) (lf 963886874932985940) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555817045) (lf 7674647250169005228040) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326245) (lf 972880885953560632) (lf 3326245) (lf 3326245)) (lf 1135039058432458864))) (node (node (node (lf 113261375774854) (lf 837761893560287256) (lf 113261375774854) (lf 113261375774854)) (node (lf 4362575901) (lf 108864469516324) (lf 4362575901) (lf 4362575901)) (node (lf 16846266603) (lf 828743703081713684) (lf 16846266603) (lf 16846266603)) (node (lf 3391869) (lf 990910679370924114) (lf 3391869) (lf 3391869))) (node (node (lf 270363) (lf 981901273039798300) (lf 270363) (lf 270363)) (node (lf 1053962173398212802) (lf 105015709433912) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986667575) (lf 101162854842404) (lf 7986667575) (lf 7986667575)) (lf 107214866432028)) (node (node (lf 31338833158153) (lf 7822347324439237607470) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045651) (lf 1062972122370768988) (lf 64327672045651) (lf 64327672045651)) (node (lf 1958111) (lf 882803388063301680) (lf 1958111) (lf 1958111)) (lf 981886984287633466)) (node (node (lf 7852154901) (lf 120959097626716) (lf 7852154901) (lf 7852154901)) (node (lf 1826911) (lf 846751504521461768) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 936849885348102200) (lf 3506491) (lf 3506491)) (lf 116553869918224))) (node (node (node (lf 12013756563) (lf 864793387331960856) (lf 12013756563) (lf 12013756563)) (node (lf 1564847) (lf 12818743332) (lf 1564847) (lf 1564847)) (node (lf 16980517101) (lf 891794097865015316) (lf 16980517101) (lf 16980517101)) (lf 107213658325008)) (node (node (lf 1826971) (lf 8855220874082240544808) (lf 1826971) (lf 1826971)) (node (lf 1941701) (lf 990899676537126980) (lf 1941701) (lf 1941701)) (node (lf 2056315) (lf 118760812396580) (lf 2056315) (lf 2056315)) (lf 819747502097350696)) (node (node (lf 1053944579064422562) (lf 864791190456238134) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 119311307415701) (lf 747672307484622856) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 936857579513495600) (lf 3187075) (lf 3187075)) (lf 107215269396544)) (node (node (lf 93696104730989123407855638) (lf 1004423672310235144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 972892977360420872) (lf 1925349) (lf 1925349)) (node (lf 3457353) (lf 7674755365147364638780) (lf 3457353) (lf 3457353)) (lf 864786790262095888))))))
set_option maxRecDepth 524288 in
private def p22020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa9a159c29705650a6e14d833e87530f8c1d4430987ce0c222d7c5ef0b5d17b62f785ec8b2f17bc2cb40ed8c5e03b22d5c62f0b55183e317860e8bc318bc30d45958c5e16522d0c62f0b41001e2f080068b7f17842df45878c46161a324c64d0c951836326860c8bff19342ff45c78c9a171a30ac6590c2917f632c85fc8c77198432f46198cc218622edc6610bb518de33486368b1719a42c546178cd2185a303c6690c0d176633485d88bab19a42ea46398c921952310c6490c41187e32b861e8c07195c30145d38cba174a319c65b0c65184632d86108a8b19ac2a246378cce15121fdc63707f518d631a83fa8c6718cc1fd45b78c760fea2dac63907f503b62da80ec8b6716cc07645af8b6e03b22c5c5af01d9001e2c580068b0f161c00345818b02001a2d2c11107c20fd431386610b4a030c06b865f0a06149c31286690bb2077c11c423784e608da11cc273047108ee139823a874f0f8c1d3438d87ca0e32185c3e706150b5614c82d485a30a64168434185360d021f9c3e107e50fbe1f083ee87e30f841f84efd823a3bf277ac27b1de93bb60958eec9d8f046c7634dbf8ae236fa76cc45b1db13afe2678ebe9d2b0a5474a4d9384e6364a756c3e91d5911d613f84749dd710a473e419b84fe066a0d0c27f03410c7e1f6831e87670fa41d942df85420b7a18cc3ed06310c5e1f68316863b0fb418e420984fa0822106c27d0419083e13e820e86a30a8c1a8424f84f6093a124c27b0491091e13d8246829304a40a44145825205120a5c1290295070e09681c2838f04b40e3435985460d621a9c2a306a5050e0948142857f0a7c15f439f87d60e7a1cec3eb07390e6e1f5839a840f09f4103420b84fa082a0e5c12d0395071609681c4839304b40e4417f825605fa160c29f05810af614f82bc85730a7c15c42bb853e0aea1abc2a306ad0e5e1f5839687330fac1cc428d84f20a321ddc3e907750ede1f483b6876b0fa41da43b987d20ee2773c2a31dcd105620a8eea9d270fac74945c9825a172274bc27d1d2d3c2605c8f078c52167632c859c9e0b333c1b78cde9e0701e404d45b18b6203b22e2c6590b89175e32c85d69e0301640094eff881600340a34efd87c215c41f94efb9df60d9c1b18c749df7322c1b78e1c86ab0a8c1aa4e1f86ce387a77cc1111def18c406b85ad8bde16b2063c0c70a0a0cf41d34ef58a1a09221fbc3e107ed125e24b8495082d3bce1f08111079a0fca731cc971c560d947314ef18a9215442984355899e0d52777c575090214ca1aac08306a93bb61508465082d3bae205800d0291092e13d824a8b9b17842e64ee9801a0112773c3e907d60d42220c441087a158a772c2a300f20d52320c5750c813b8e15183549dc315cc75b8ec5082e11742994edf853e10dc15e4edd825210e40a24edb80a60652126c27b0499067e13f819e8947066c24fc4a3093e105a76cc127009e05da76bc41d054d17de31185f698033004603836317c936362218d8c9dab024c06b4ed38aee14d2768c3350ada1244767c62b1d9b193432584b29d97124413b81ad00a6064a764c56b05093b1e1f0856d066a0fd2762ceb70ae6158a761c4f509f2158a760c04f02e938b60d381b10ffd33ce6798423083e38b2679ccf3083633d275fc08306b107fe13a81fe9b7f09c46df45cf8cd2173a75ec3e107ea035475dc6271d7319842d24eb78a12141c20b4eb5997234840a98bb4828f04a40a34d8d82523632148c2790af6089c1484eb384f20a42758c0c507513abe24881a709650c6e1f6805d06353ab62878349076d3aae2f5862d8c5e18b2751c57b0a0e3a7e13685329b7f04741444d938a0a031c11c4641892a158a2e4c4cf0106071a2c4c3fb1d4611ca2c1c49b097915fe20084050832109c66c8de71bd2048c2c48eab03de36fc74f81dd1d5a364c2f885f3039215fc2c1822f047a17243208d4508b205cc23781a71add16262de85890bee3ab62148dcb052a336400f8de9083207cc0ee8c591b2601dc04d835b054d3aae2148dcb19b2007c20c812e9d5314342b14ea79d3216ea752c51d08e53a8e31e865b0c653a8622b846e9d3f07cc0ee8c5900ee364a74ec45908dd3a6e2f98e998cae190274bc4f1015e082a300c6010cb617c274ac421003a0dbc1534e9389e202bc1cd4e91822203b41f985af0cd21892747c3371d1b126425e4e8b81e603c40cf8559041911d624d819e88e313cc27b856287f311d41fc84709d133a1404a4e8788ae11ca742c07500e6042218dc4a50635067613f819c8a730fb4252831e8a6f14dc2a385389d070fb418d45cb8b961722740c65b0c0117ee2bf85fa9a8f196c2e440038006000422c81748c27116422b8d468b0b16143094e7f8c02172e32d863c833309fc0cc45c38b8619742e54e7d86fe0aaa2e0c65b0b810aae14e82aa9cf701e41ba809a9cf301b473bc62b0b2719342c94e73815202b40094e6d8156029c009428f84f20a3a6c6c03902910a1e1388286825f048c09741cd839a36347368ce9039e367a0e6ce7303ca07340f08cca9cdf39bc0f281e1197939b60e981e919811cce736873303521a8a73accb303ba35726c6cd8d1ce739cc0ec81ef197d39ce66f81d51b2d39c60d581b50ff939be65881ef1ae136366668d8d03ba3702736c1ab036a1a02735c031006a0422734c11d0509) (ReplayFast.packedGroup 6 0x3b645054a1b940a283c13e827f1dba059c8098ad91436076c5584ad983ce4062502c27d141e09fc76e816702d2281458c8ad903d227b256cca051632108c13e8a0f04fe3b740a68017025e2c6400b8ad9140a108c507827d04fe10e40a580090b7a17dc575901d054d2bae2dd8e990846283c8088aeb058e2bcc17d82e705f22c0c5778afd0a3a3a1a56ccb1904fa283c13f8edd02ce281477581e915b12c66507827d04fe3b740b4901114be405c52c8eeb14dd28165028eeb16ad28165838a0f04fa09fc76e8169140a40441628b18a03b0d6c04c501b881e05fa80cc1cf2026285a80bc2c513c53b660e89013149d16de22d85b71db140560da81ad12a5404e13d827d04fe07140e184090012052a169c45b05a5404613e827f201f110c01c814aa01b0e3c805c02f057d4026027845b05a9401e1c783a2951f17dc1534a8584f609f4521c083099e072a507ca43141e2a140ee8a8e9dcb0e3c7725005871e400e21b82be941f09ec13e8fb1141e07cc547500188520aaa7ffc2730a0618da7fec257014a137c0dd821303fe09c42ea85e29e7b15bc08c81b51e793fee20482bd1fed3fe6095812903353fde1a7839e899313342644ff58a0614a27f9cc551bbe07cc66a413d833a067c0bd813d082d3fc607c83ba9edf015c7b74fef84fe04227d5c3c10a0215a40888f6504ca3eaa1dbc0cd0a2e0eda7f6c57309f93fae08b803f06623dca78ecf1d05113fa60618fe78a0608e27f2c4ef041d3f8e2b88fe09eff046c1958f7e9fc3046c19883f69fb708ac7ed4fdf879e03627eec3cf12693f6e2bd8eb29fb30f241e389c69faf0cbc4eb4f19822203141e18f1907e53f56057839e90b30f0442c4e918a023a427e9c117017901f6040807d02113f461a183969eab045c7aa4fcf822a09842b5821f05093df601f8f7c9f9b129402e831c9f973ec40e645db8bb6179278dc11d1e353f2606283c71da93f1e02a810d06563d947e2ce7700d112c62b6811b09613f0e02c8141033d16ce2d980689e6f046c79b4f75821a022401f8f75017d169e1a1839a80c3030c139810d01a6169c2d1859d0b16018405a4fb59f6a032c0e14fa5894a3e927e0c1990202083a7dfc03f01793ed62e48fb503893ef6044810b01ad3eee28085289f733e5406b4fb783ba2ee27dac4cd076d1836306862a9f6706ec11c4fad8796045c7d64fb180ee070a7d7c0af07393eb61f98fab9d16149a7d4c35907113a462b48e909f4f0a8c15083b49ec33d841fb4fa580ba067a7d1c0bd01d201aa7c4c0a106623e227d0c0471f3f002404a4f9d80b2011a1c6c38d0c153c36786806a9f3703ec7414f99844a3acc2a4854b1f1d3e5e2d680d89e4b0f547924f958b56177a2d2c3cf0b493e4e13985d90b1608e404f81b904153e4607d83b89f1f04ec0cf810104193e362218039057d3d761338f5c9db7017476d4f8b8262058a7c4c2171ead37d61648dba98d73824635836f1be934c65ee8d3102a6339a796c50b1e593c5608e8f149f0f01dc04c4f858116035230cc6190c4d3e0e14380d91f0316ac2f54f7f80aa01a2258c48f00aa12c27b1c5750902160a7aecf6302f20a3c07780f31eb906fe0a081bf00253df605080bc8b67164c2d94f7b826208327bcc6190c113dde0208ec89eeb3d4c0354f7387ee3c1c05f4f718a92154429a4f6f89260c22264c4c90ac53db62be828e8327124c0c94f6b805e011a7b4c46302fd3d9e2fe82ca9ecb0f3c2b483f49ec705e42a3854b049a03ec3324f618c5619247574f5f82f20622768c1ad1da13d76332855304993d6e14385290c7617922ffc5ff0c55185609d820d020211d21c6c61507193d6601f806a9eaf046c01f8f5587ee3c1c05e4f538b3a164279ac03f1e6a01b27a8c5cf0b193d3e7a48f1a9e9b0a142d080bc9e9739b41064f498bd618b41fb4f4780ae0c2a7a2c33507ed3d0e28b83ba9e830cd40da8f149e7f06a40298f3d850e3cee78e80688ccb05e40ce45b19d7216c22d6c5ad0cc93ce601681469e6f01ac79ac5930c560fda748ce9107e93cce21c81469e6310dc18b4f0f9e1e02da797c48f06113cb616c83b89e573a9c2394f2985b20c6a793c64f09653c9616c8f23819a145c1dc4f21821e3c7e2b782869e3b16542f54f1b8ae20a1a78ccebb01b13c5e23f8e8e9e2b15c41438f139d560fd2788c48f055e0c2a328c5ed0ca13c3e75c859a8b4316842f543a7855e0b2a19ec0c50a020cf41d34f0d8c0e1632785c49b03393b6e252819c9daf124c0ca4ec980d63b062cb84b29d7b16142fa4eb18a020e9a752c3f31d2314a4745c63b0c4d39e67638e699cee01aa2dbc5cd0b6d16d61be809c8b0f161c2da4e2d866a39e4763466b81da1512258c0690962165e2cb86508cd3015403546678ad20f3c1f946618906160a32fc49b033508ee0b7823a8cbb020c26781c88cb7149c20d85288cb30f8474844a384fe128a32bc1111d79195620d8ea4818f0f8c06346418a121902326c2771db5192e0d98e2c84e309c4764462f852a3b5a311c45b1d81186e2be84bc8bdf0f8c75840f581ea3a2a144c2710511064e13b819282e7049c0b94177824e05da0bac12702e90b5e14c82d687eb0f841fa4139824a04e209bc125026d04d60928134832b09dc0ca42d385320b4a19fc2711cd10a161388284850709c414142a7852a)) (q (ReplayFast.packedGroup 6 0xfda847c01f054d12be08b832f095d42362b58f4ca11715c47aa45c3831a2bcc2e18622856710c41595089831a188a843c5c115e54216057820ca1070ef41f850818012011a70cce1917f538e600b801f174d000e22c846f0c7a191c6a385bf000604ba70cce19058a38e273bce7700c92bce2188af29a9f371c5e682c51ba135266a48d4f058a2ea283fc10f20fb098c138507b80fa0d5a269c4d30c6541e612f8284895f15b425783f68c8703147cb8fba81c3300c71282c51c7d037e04480b481bb190c5be81db1785036e06d80df01b902fe00d812e817702fc07080baa0ef039406b5075879e3d9475d80dca0e715a42d25071857a01640cc501fa0ca00e480f4cbf997e077c606506f9a1207ac60a4b7f82c205545bf4f4d822a3d32836c65d041d41ae1ec8530a0d32e3c68182c919e1419e066824ea0cb00e40a35063971e055c65250618c862e4a67bcb8d19ee33b282fc11707ed417668481d3198941566679055170932760ef8c9c9ecf3a6c317460b9ece182a67dccfb1725416e5c78cf1058a33e267bc2c519ed4166187905780723b7a82ac2c519a117fe2ff83f6a0a70224828cf0907ed413e13481c8a0970474825504d9dfa3aac19f504b8ae23d2419f504980fa0d6267dc2c519f5411e0178ede895f18ac32484aea06f00bc15e501f894a40da53cc201203e29e2822c0930cad40be199902e8b6f0a642db413d893e04f27b9c1171ee506fe09681be9e6b044c79a40c7877e031a26dc41b09b53a461e08e9089630cb42584fdf82223f7a7d6c5691f593df60898f7c9e7f046479f4f5786623d5a2d2c25b0b4940ee219903a9f8b046c7e25029878640a2038c36100e12bf613d8afc9d0f10747434fd987863f62788c3251e213d0608d8f40867b0f1c19e4ff78afa3aca09fc0ab027d3fa62748ff69dcb09747f4437586ea3b927b2c1111ec93cb61ec8f2c8c47049c311433f8ae20cfa821d043208a1dac12a86f6a08b095c13186dca0871d4c3c2825d0dc105d622c81749d0b3a1404d4faf89e23eba820c433086a158a81fc3f50c1a0c2a415c82b06620c9c4db482b907a0c8c415503d83ce07ac5c94ffb8086086c7e94bed8ab2154c2688496937726ec16482c71c1926ee5f682c317c520be00480a91ff520b6417882d064e0ccc4dd482d905e20b41928842a07711742138416905f0cc41978323105d40e60b5804ca06f10ec15e50358066042209fc13f041940ce1938998a06340c40ed81f31b5d40c664481dd188527a65028153029e27a2361c4c903911b0636086c3082d233e467809301122212467c84f011a233a817c48f1d7d127624e84169f8b06b402983351f8a3b1a816c055065a123c185502b8a96154c2985029818a4092063c0c70c320fc2813c11101ad409608880d8953b2cb416f8a9c95d707cc0ef8a5080e301c45755023836601aa583cb0711c1408611e819c925724ec191892aa03f00240e34e2d823638b280ec21f13af02e42d0828491e723cc4eb83c313b1406603b80949dcf0dcc77350178656015479b4b6f87d60fa45b7501383ba2b0a808c02f0095403603b81c89faf3f5c4ea46018c0218ba7eac457074a0b42773cee708020aaa7c1c37906a5271e1f488e513860f0c4e342df87d20fb423282de951f0fac1f48b1891430fac1f483ed0572101c16f489d803e2a3a429c8531142226c1e7889c91430f0c1e488a08327015c0c94f5b9d9e0fd276ccebf05113b362b683351d9e3b1a75fcecd0bd13aa6016804a826f063409b4b6f80f20d621a9c3eb07d201e41a94b1985463afa295c5690a552c1e47288df8782237a542c56b0a023d6a42cc457083a2a12429c85310b2215257ec5751d512bce013813695df114c24c8ec28c87190c0ee81df16cd190e5b781f31705136e28e84da8c73190c31c84da95b312a42294ac78a160eca53fc4e5074529e6100814894d714342994a5f8402071a52bc4f11fa9293e0a7812e9493007c21282a6942f15c41fa455d8206287c2ae4a0b821e3e0a2aec55d142e07cc563455d83ba076c51e44c5943e075455a447388b211ca081ca1f0206293c52b81d914fd0a5631c86428207287c52c8a4f15b2294c524810315fa282a081c18715de09ec13c826f0a3629e420e8a4f14d613142ab854f0aba134429885b514fe0a54081827d0aba09e41cd822d012a0044007800909b61124227863914be105a524c55704f6153c13c8a49141601e4137809b030e0ddc2984a4995de2bcc5244afd83be29fa524c64504f609e40c3818114f2292420e845904de146c2394af3803a17dc0c3862f14f12bbe5778a6b06b629fc1b78f0314152bbe1b18a7e95d70e941a04ad9949e074c53f4a2d886e403250fca1f145a2b6252fca05024a115420383fb057e10c452f4ad984f609f413f82791f620714207817f14922b641378a7f14b2282c28d818714f21164575864508e52b6653f8a0b03e2295a516ca1f145a108452c4a2d94fe287e50f842508462c1a50fca1f15b228b40f98aef09f62d5a577c1e715bd2a161538e9b08dd28b65428a2d147a0d8c50a801f140a053c5474aeb8bee3a52547ca8f025d2b6613d827d1f612a3e54785bc943f09ec13e8fb1160e07cc50f465588b21952558cea708dd286e0168046941f06b40da886c940b283c13e827f1dba059c5028a1b14a6) (q (ReplayFast.packedGroup 6 0x3dda47fd14311fe1fdc0d48922a02b4054867443f857226a421f85629baf442c6eb5143a28606d40d587e8a28723e40d687eea2833e340cf84a5135144fe09481a0a27b002c024513b82320a1a817c1190ade40bc1434d7f9afe35ea89cc409057944de0248029005e0c7289ac2b9057e00cc7415133891614da898c3db0a6d41b60578faf1d26407c8364dbf823a36fa88fc44b088a3ada88ac43708a53d6e2b681111eb526be2b68569135d439e4e989d9079223ba86cc46921cd42de0899114a10b139c85b4f4789263d1a417c4e9105d41962789084a03f110c8324fe981523fa2577c3ed15dd3dde1998f769e433c84848443d887a407a783c4b5223d171608b8f0682c7058c2e285e69a1b436474944a78866129a05ec0bd0b431684141461f805a051a2f9c61f0be50ebe1d780ce982f305c6868c1e982f0d8c1b78c16a25f191c1fc512d887a0512895c369054d24ae4959129864a0cbc49442d3809e0b4a2c3c0270b0d449e6278c5f06c6315a892c15f1729051e21e81469b9337241b783651bc537266e783671b9134361b28d0c9aff362c1b78c3886ef0ddc7814cef99de30441b38cf49af30d8c42c4d779afe35e46bb8bb09aff35fc6bb82c3176535fe6bf8bb49aef0b1c1648d76a2472edc6918153197544866c08d7b058a2eda889d1131b09447e219911d884e114a889cbb7059235ea886cc1901663362876c4cf2219439e20e8cf29aff0b146bf4d6b9ad235ac1628bac8b5b16b48734f218ada3b3a75fc56f1d7e3c82873d0ed21cd10ee2ac843b015a26a2646cc8d06c631da7e4c0c50786409a7a4c56f051136fe7a48dbe9e9f04742b88f4e9d573aac78d46518ca23c7a2d6d0ed022a043c42a45298a06030c2d685289f2b09646c98f951f91440688981b522010f5e1eb8530a2370e7c3bb511984ca20a283ac11720e9250632e8a568273009c09c47fb92821fea4b8c1a912e1445e0f68c88a22306b44b25015a02a44444d05115822a042c3ee5113a20206a44bc51118352259a87bc08921ed433e40f88350356200a468c3c111a13b4e08e83f690432084414494784da3b4a243c487082d25064a081b5128d428624585349da7122c7694e77822e0fc486790a08b4b39dc1fa44ab89560cbc2d2510f83561f6a886c08306ad442e5e982c51b9d442667b81e91c77386c71d82c517f9441e1378188a20b33540f78dde928325044c05103835a22da880c9af035a2572159c02705651fee40787fb102925060d68940a07f15a481f496b84c2097c3f349558d4206ac34549478352251a3fdc1ab0ff5210e2a9854b1d3d208640681ab108d20164218821100920ee4aa883a9087210c0d681a91345255688181b52209210e4aa81b512d520ee8808842904320840d5883aa20726ac0d48974941f440c50787cd03561f1a882c1ad12b1440e44587d5035221ca418c323106140ce8198824a20320240d58824a1ff2e3c1638cf8a1e3062414780ef21e143f603c8382a1f73acc078820ca1d32fdc8748ddca1f30c9c3c850b18aa6156485850f783763bca87acddd1b960b0c6e945ff8bfe0b2a879cdaf03aa34226cccce31b32077470348cb9196264c12c88d4a1e3154c0c0824b08c143be1a3839aa1db04740888117109d43ae0ee8da088c311840bf49bb93762fdc70a82c51c6943a60598c82935310ec15c48d791ae0f0c4d450b39f3242ca873c8890216234a872c095071141e6087825f20f23e0406948cb84be094c46550e384be098446250e18ac2154c2af854b21c11fc63fa83230fe10af601982bca1c311040a54db383ba36ca86fc09310a943761c190db80f2025286cc0af044a083a86bc0fb049d419e095812d0ef2419c3a950d587aa0eca05cc08b07a215a405c50d38786031432c50d187aa0eda867c62701ca3ae406a4fc1825604a40968fc0a19b2e7c0ae8ca2a19710cc22950ab879a022c089803f06620fc485d862701ca42aa1c6c05706460e3283cc10f20f14326094816ca18f046c19583f6a18b05745d050c3843e412a860c6310bda3f3a250c571043e128285fc20b041202ac0a350bd8ad202241e780b88943097c25050a784b2018283bc0ef051d3ee61e890a69dab030c12c8ed49e130d2416c83b29def04a409682088173042c1f986290c4e167475c907701713bce772825d01863ee2250c11701123c241e68ef301ca3bda24ec4a1093942ee1e6808b07e23c1e78380b698f731d463d82c516f5275e10f811513ad42e609d822902d90d161d08344a0a7028408b821720a542de09d82292109275e044825f13ad0d161a280ad87360e5c05682bc9f330a8c14f8396844b04b415184cf082d03d61128f99027603d285ac1df198d3c2608b808b1e123bca859ce730739425e84b83f0a1630eec07c839ea15f02344554ffb81423fea856c11701424282855ceb9204d0e36052838ca153140406290a78a4e16b62d680d6a14b0284482438d855e137c1c650a38bae07fa7aac5691ea941d6044907480bf002402f50a19e120fc284fc0af041d427604482651eca0f3c31486270b3a3ae405b80e5204d41d61329074a137022404688e29df33be41fa5099822e044c3fa5031a062342460a81df1989425e75d9024a0c30374830452b8c7614aa84ac02f06310e361c6830aa12703e41074f138ae23c4c19f50918ada) (ReplayFast.packedGroup 6 0x143c20b82d7056e0b7486a42b787c20f9c15b89b085af086c075829b06760d0c15589f305922bea15ac2d704360c4c1a180eb05360ad4155834995f60b0c58842b584360b6418982d704360d0c14d82ab06420c6c18982b505ae0e5410d82a301d60a6c1ef89dd15f60b244fd83471d0603cc1a4857908a2158c89e850e86930f842298aa91fb620ea1a3c54b0932432c0b584fc8627086c07582d906920d1c21b900b06250d1e10d82d906920a6c1908437068d0d261f283e1064220e21a3c2bf00660aac1a48e8285af086c16c82d686272bec16489fa85af0f941f082d704360a6c51f832113be0c4c1dd80fb1d060d2426c89be86270c8410d83e507c20b5c3d487ab0536154c798850e85af086c075832105ae0c4c2ac855306223fc41cd43138642086c1898101068d0c4e19080eb05ae086c1cd855106260d1e16c8e82862703ec18983ba85af0e641cb81010ab20c7210dc3e307c2086c07583e5139613941cd87af0f6239ca15bcb4106c60aac57d421b81d60a6c51f83e707c60f941f089cb136e086c15b82b5072a0e44082883d0666274c1f083e30f5e0f944e582a307be004c1a7834700f2105c4e082d70c820f745a8439187ce0f8c1f089b706420e4474183e51396086c15a82b70f5e0a8c14d82db082e0d3c009439187c60f8444d421b87c20f8c1f389b705460c845a483e107c61ebc1f389b707ca272c075829b064204048a7839d0ab213a418b82db082d03ae1f383e307ca0f8419080eb0722272c4db821b071e2c6c18b421b864203ac1f383e307c20e444db87af07ca272c3d887a1053628fc1ef851307260ad449b8e83020a20f419989d30a7e3adc10d493787c20e441f1889b87ce2c6c4db453f87c60f84474835b13aa0f741e889368a270c5c18c855902020e7a1c8c39101d60a6c1f283e1139e144c151853f113627443dd898a91370e44075832111360f644ed489b8a261e841ad90068a7f0f941f083211d060c5c07d838f1e5a2742289c9cf072203ac14d83e10642277c289829f11363a0c29f80fb0f76142c1dd489b81d60c841c889cf11360f844ec833307b221124ecc0eb072212644e7832111360f841ec89d893bf0c8444d83e507c20f644e849cf8f42136451f4839862e126441c8333139d276e18b83190aa63e4244dc3b3076a154c7cd439187ce0f8451f87a107222ada1dcc0cd1e850e4607583d90a160ecc1dc80fd07ca0f841f389b3069a0e4428587930f220f7c27b85312076158a3d0c3e307c2226c3d083a113811e8644d83e707c21e841d089b08f430c8414d80eb11360f844ed8e83062e03ec14f838f0a7e0ed41ea87a093b703ac44d855313b60d0c86a49db89320f844e283331065262e1a6849c91370f941f089bf07ca0f8419080eb07ce26cc14d83491d060c5c02d900286930f941f087a907ce26cc1f189cb0f56154c24e834921a914fe18b8e83071e0ad407d850f0775144e85883168a1f143c289841681d70f9c1f283e101d60b644d980eb05b20b74176829b147e0f9c1ef83e10f220e8427b89b11136277c29f8937968e0d8c1b38aff1dd628da29fc2a10a7d226e1f383e101d60b641d089b109ee1e4416e82a1053628fc1ef836906be0aac4ed8af70a7f0eb41a68a70843715d42b140eb85da2d4c1508a3f07ce0f8c1ef83e10742226c3d789b713820b6c27d84f701d6269413c8b0d093211447358937098e132474b898b04362b541af8ada81d70f8c1f0883d07c20bb41f187af11360a8451f80eb0a7e0ccc01f89d313fa3af44ea85211e9a088c22889369d7b15e423f911f0a6127f64fe8b5988a201325a9c3e307ca0f844e54b0d87c60f845864b49863a2c6e24c8b0d93a60ccc41e4ab789b226f2538d041082d10d621a84e9082d296e2ba84bc94670de4155445b86d22d4216bc36d1465013e1f383e3009e116c16b4a258316403a14dc429053527de570915b06e927ce15c903713f60e3c4fb441986260af214dc29b147d0dd61f183e116350dc673d8af685370a6c52d83710536296c04a807703ba2ada1b8c1f314410a6e16482c308320dc44fd8b1114e2007c14d8b41005e101420181f322b228ca1b8c40107fa0f8c1f08a2513ca27cc00f829b13ee0dd41c789e1057e0dbc74a80090bea3b8c3108371163627f214dc3e307ca0a6a512c3e307ca3dac530801f144a2c3414dc36309820a6c3174a2583e639ec5124b1b8a3a0f4a20cc42708320ff41f183e5162e29ec5008b532016007c1c78b4906c61304153829b9d7a0a6a570c3e707c6115c1684a3f96b22c6c51f8a8109f6079c570515b9d0218728acc07900252c6e8ac8b1b22b6281a58dc2c31ed62c6a8adc2c922b32c247758b58a2af15dc14642d588ae0b52527c425149d45561e782631e81454e2b683f49e270474789515184fa139c2b14e6b8896111420b4cc39cd6052a620ccc303e60774620514f89da0e72661cc1103be330a8a6c4c90389080e0a482030ac5452e15789b8898f132c2638562a29310e40a44f098a1e3c228a3c5790b053b5e02b8ed6a28b138c2708416890f0a2407485e70b3a3efa23dc47b090d3c7608c8f1ca28737846f483631b953b2608c80550ade123c1968ec89e3b3c740354fbf82263efa610c13318413d162b68f449fdf0fb402e8feea21715cc2984f4582363d12867c49100a6)))) (q (q (ReplayFast.packedGroup 6 0x336a622c2a105462b1a101c57d09363d7413f8413001a10442058f6d113603bc07980f71f4e11d428c820298831d840608fa696bf03cc7854b5787ce1c260dd86f900221b4404a80a10112085c8538c2e8ddb1bb41e483cf0f611bb637883c10dd918fe38486f1078218fc376470987920f3c3d8863f9f4e03bc7ed45ef9e5e3de42f745d389ca3e620dbcb5709521a345a9877100aa062c3bf811b0656310424186e3036e1e1c2b483cf0e1106de15082a30a3606dc1e18b5e836f0cac08d805507e218ac2c98f7f00ca010462281b707f2174c31f47098e121692622c29d053e390c1628e2898832d5c3468c410e130104228870898832d5c3bf868d02362d4c3b8832b210618a42fe859d08a21dfc5a987710d1a0cac3848b530ee20a7c15183a70eee295c39d8ffb0d712f7604984d91f712d5e3c1868d16a61dc4196877f02361b8c5ee8c410f0e3d943138eb9079e0a841518b5698831e0c2b68b530ee20cb414e82a109160c0c1de83d907b61dec3b980c520892f765a9833896bf2b1c3bd4b578bb61d541dc877b04ca40a25a9c4a5053e0a8402e831e8dfb1bf40d781a30d011bf633f81a90df92d4614f82a109320c7a5a4ce5f1c460d8c7324b4189320c5a59cc337062d1e767bf8f5103251d0614f82a30142028c3a0453980ba14e23a0c74114ae1e72593c1ef198d2c6e6328c6d074a31a258ac22705192c4611384e7041603c41484b0d89ce082421c90be960736347d24b0183de373a57bccf51b9e079c63c41d783ae07bc32141d783ae307c0ec8c0a83af075c0f88cca86af131c1ab445f88be24ea305c60b1e8d2b9670a8e5706de320a56dc11107863be256ac2571fe92b2e231824102fd0eb61d6838887bf31041ef4905843e085c482452b879e41f4131852b0bc9117e3fa81ad11f9117622e845f0ac52b06383867d03521bea55bc85b035a1f12278c4f11a192a2e54581b303621f3255acc95183207746234aab891211f420b4aa98362207a553d09b0126215a54aca9510cd29ae3f281a91185172e74e85cb0c4521f643e821714d52a563ea81af11152a2e3e28861036a219a53bc0a913f529c627290ee94df0cd48394a6b8426222a52cc2db1d0528fe41a8933035e2682518c1b3036a246a4c0c57714d521f643e821f1301282e649836f1ccd27fe095802f053e004a1ccc399141d27f61ed838a93f713941cd49b3936606940d1881e9367254c0d78802881f103c4d9464b8c9627ec0d281a3104d27ee40581af12b5221635e888493e712040c449f18cba3a5a4efc1b31d99183602a8f110c1a3d124eec11107860fd24ecc32f212218a42fe89d893b715b41978f6093b30cbc16549cf89e2427a4e5cd6503b630ea1efc3df19e926ce0bd84a293630c3482b498b889645124a0c1491dba00c40ce493783ba07bc0f98c3e8c87190c0ed81ed1b3d190e63881d51895176e061825d01b116561e48642876b250474b4003883e053c0c684ad00050d2e5ab8a6f04f609f40f981dd14623ec4560434380aa0cb479d42378b2a01a2071c5db046d032e1a190d080db032c1a583b480cf019c071806c912f09d405085ae911b28144f18157149922062b580c50792282a35fc119036a0154786902c87530fd430c83a88d7b26c44318893131622542bd87cf10a209e435e86bf09063a3c446832b11023db444d893701ee13d42258445207201044d98265112e3a8c77049b3888a112c27a8bd917ba12dc7618ec50a1e0f724d8c98b08a222524c5c98b112515062a0823893171f3c19a898b110321441368267112e41cc440498b8f9e0cd4428810d126e454c7e2862710de3ae47ae88810186096481249378af621441e78897077a0f0c448850b2141226e2be828c907309b48ab47a183be32f2320c05d098e41ea2c3c053092219347a8806a8a7f05440a98bac8a27449468d44ed835a12442b68f45066a3b3a262cdc9224d11ee203840f039242fa237c449089e105a1efcc411b4a076c63c434d869a38320b9c12b227d04d6273820a80432a9c50284c513e2055c0108a1f156a11bc581847b152a11641ef8a59083e005c09785b91a8e17040b981bb026913162628aa708f60f7c13d827f0a2605ac27688f68a27296450f8ab5039e2b2a276c47b143e2ad455383df04fa09fc0dd88f489d30c3482344c5954e28140a78a5888f729640c084c515c911be23784c514b111be0c38ae487bf28140c68a94873b11ec2994399842e1fea1c8c39114ed0e56092858687230e541c88b0107da0bd44168b38872f0fac1f682b4872b0e4458082ff07222c0417a855f0a9a12f21c8c391072a27fa1c8c425003e0fb41c882e7067212e459384a915562d7c22b846f0c8e16fc0978a4f029a3aa4545439587d60fb416282b516290e461f68b3905860b2458a904713fd0d3672083631c790d06260834086930d24625836318890d261b783651b610c4e4338089115d0b5e80f805d20ad0ade01f80b6856b10dc15c429b9f2e149a10dc437201503ae10d80eb05360f9c1f283e1056a26cc3c88793056e0d2418982ab07aa0d0c276850f05ae105c16e83b2862703ac1f083e7056a0adc1a483e51366086c14d8fd105550b5e1a68312856f0f841f382b507ca26cc075843705ae0adc189c4e901590ade1f083e7056a1e4c3c883e51366086c075829b147e) (q (ReplayFast.packedGroup 6 0xa4e14e829f20b62f3c0f48c0484070a7c14e841303ea00440e3905b04062f040ee8c0484070a7c162841303ea00440e38da703ba39020dbc019003e2e3a09cc29d053e448206ad063029e4312063c425025d02462a8854709f9022e218813880df3bec7138c9506ca3982003c77f01161e1c0378c450ef602e400387830e4e1a347e283c30dc501be00387830d1a02e439383bd1f8a1dfa003c68d01161e1c19e82030ee611fc25482f901ee1dc404587870efe06dc1ec877b07c61b8c062810d077a031c05c872700a609dc3368293053a0a7c84186250c4e18ac303858b1d72164c185830901aa019415882cf00de024401d8007225e386219ec2030ee6022c3c3847f018e02e4393868d00a609dc14e829f05420a8c62283030ef61dfc190833707c6046c1df87710dc60fc406290970c4a0944303858b1ee20c2c04f82af2235080e045878708fe15d4346829d05420f6c62283030ef61dfc190811b0dc603141e1909704a214d428682590ea906de190833506561e0c07b87708117022c37140f7853e0a845a040c781721c9c14f82a1091a1244249878316721dc2045c0f70efe15a404580c70ef60e9c3bb80b90e4e09dc86980a30d7103de05c872700a61a32063c08b0efe0a7c15082a307720f541d98fa70aa603ec18f87710eaa09741e7851b053e0a8413790731bfa0c1c700408b8efe04442b482a105461dcc04583b90eaa025e061825d0a062f72045c7730efe0f3c088851b00220a7414f82a30ef60f74063877714ae1cec35c80970142022c63e8c7705860b1485d40c7879e04442b4833d0c320fca05cc1b701ee02e410180c6877724dc321420384060eec37a86f10ada1bc47c486a8877707d41dd84510da90eee0a684130022071c10186a91dd2025401e906084e7044c01e9022818f02e40db841300223d740e48b110db502e60db80f704060ef45a9841300220a7c151810d018e3d7420a80b90392137c23a873f0e6e0f9c02a825b011209cc06180d70b46162c04f80a307761d0a26fcb110ea102e620a8f5d04062d4c008841303ea072c05c879b16ae1db205cc10d077a137c3ac83e700aa099410b8505018a1d841ea876501721d72282c0a104ea16c47de44df821a0ef487b441584062d4c20a80550d7510567ae8203082a1acc23ac41300220724588441596a611d47ae841501861ad223ac3e70d7510567ae8275021a1b4435a841501da177c37444158826100c208840b053e0a8c04f80a50d820eee272839e818f06dc2bb826d10720a3c07980c708ea059c1138414818f06dc2bb826d051e03c441c82111eba03dc101810d077a2d4c20984030822102c14f82a307b20f6c2d483e10b220eec02a863f0d8a1b3435e86b5018e14142b6848f1d8e09cc26f463f8c7e1e7c3d2875d0e8203142b682730cb118fe0458e768b5304343c987650d921e8c1f3805504e6030c2a285b11f09151614f82a30142028c3a48a570f55137e3608625073e137431b43bb853e0a8c3ac87930f1e1aec3c480c701161e2c8568a570e7d080e34f800d081619ec10186a307761a9c41c826d1eda03cc23a81670f610eee2be83bb1eba41cc34443bb86421982101c67b02222d4c34883bd091e15b419483f50c4e18b475c857b16a61a441f3829f05463d74344867704e6030c101854509ba0eec58a828f0d0a03c426f839f0d2d0eee1288fbc84831a1452b869684070a8415184ff0a061414353869b0aee09b483b83ba81ef06dc10185a90afa126c13f8413082203dc31f822b082a11d432f80fb01e6041c7d3828f1d86090413685188c7f16a407b800d08163fdc079847508a2052207bc57d093609fc20980110822089c2738291162a03bc07880f301ee3e9c09a8f0b0ac6413c11e85188b532d4c2d486950d461a44192869f067218fc1e6867a8c7f0a741518e171c9e0d8c72d45a98d462d4c3488325053e0a8415183a70d2e0abc33d83391c6e38bc719869f074a0f3c34d8ac70d4d0e9e1d085d2840706dc5a9841308223d741d3863f0dbe1be43b487b50a321e5c37683910b52126c2be820322a2060420a865e8f2f1ed43cb87a70e3a0a741518ee90da200f460047b5801a102c2bb8947107209b4147855301e6067c3d8c22702911e5e3da87bc8ed3004414e82a321c91c4638883c30e291c16201840b08a51be66498181198d16a608685a90bb61c143b287590ed206cc7e345a9821a16a475c85930c4e3d9438a87930f7201540d980688c7f03d40868f5d16a61b7c31f86f90eb21cdc02a87970dce1db23cbc3e11eca189c3188eb90f2e094464986b50ec2031444b47979fbe40a462046f996a61b7c7ae8011082603d40e590730df11c26228874c8df30f8437387090ea11b9e11588388c7f03d40868f5d0eca1d2437387bd0c7e176c2d185d90dd306ec77246e780220a841518c4504da02543d886c90112096458d46df853a0a841908303090616443dc832d0f25164619583350f2d0e9e1d38f5d0022104c07a81cb0db61b7c11588390d521be410b81bb0c7e36521d3cb530dce015414e829f05420a8c36a8d0d06060c84378811b00821aa403285910b3a17f47fd83a70db6295c3744d0d88d2120c37a86f1036612c2663c2a105463e9c1d980fb0aa60672649c2a105463e9c1d980ef0a8e0a3a3dac3c30f69311e68a8cc903a6) (ReplayFast.packedGroup 6 0x89c115871f0df606ec0448c0b1846053c6174403825a04a4104871f042e06ec0448c3c86cb1b5c1b283d981121aba1dcc12d0c8633a21b2c12d0256099c77a873507721b5c132824106ca1caa1dcc6d704ca04b400786af012a02241cfc937181d0d962a3872c84830334120434d8016011a184c38f1f190a8e00385110a2a39aa150c48309790a7e1e383d1079a275214ec111021e04344124241825a04ac28b824e836f043c086868a81ef192c47f40e1947e28c455487f2809702cc5db40118ade3b62006ca8b1529001e184800701c2012c00683330d3d0036006801081c3001c184804b001a0cbc008c011008e144a008c011053a13ec34a82c51b8d02e62b685dc800f001c36485450642012c25480110d3e0ce41ec803f02263efc5a9859f0e5e164c0d6806a800f0c8402584a90672001c201840b15b2012a003c04b09522d4c07080070ada0044006829d053e0a84151822b08ea3f6c07880f3063e011c2ac8d6b073e02e40d6836507721c840528f568173012c2b686770d0a414c33d404b81ee02e40258011001a06dc3a680a1008e1a8c01f8f7d0a26167419086290f723f8c7aa80070dce1f020dbc451017103de12080b881c31ccc20940b9809606dc07b834d001a102c0a480110d0a0124070861501721a0427d8133172d185600680490a260c8400886770142422c34f434d81ee06dc006804b0092038430a834d09f600445d6434d834a06bc1a64615801a012430a81b7001a012428980e101ee012c20581490022100c14e829f054227b45cb8bc713de2f2c0998453096e12e46eb8d6b08e22f4421081af0b9602e40038ba51596226a289c0e100220a7414f84fb178e144c5e440f7836e012c38c87010cfe193c190832701ee1c2a327c0110d5a02847df81130b3a18a438a80111eaa0fc438e83bd188a1c4436a438d89260e32209c0110ba506de20986890d59012e0db8229001a012c30ac4fb01c1104e02184128ba715c46df41b78c9e1c1432785d3053e0a8c52b8615041a3bfc5a981b68d13010433b461582022d4414f82a314ae06de7748011053e1a6c30a86ad0cfe06dc344461580220a7c0d786970cee1854348469b9dd2004414e829f1ad5185602186148d2b004414e829f1b860b246e84689807e2f22327c4510d461144366829f0546295c3d680a30ba600443dc85711ead18561578bc88ba7001c23ac57b051a099c23a451385862f32208c4830311004630a8451001a011c208829d053e35dc00886cd0ba6144c2b78411064212cc327862d1da61b2230ac0110a26087435645df863e0ce22c8c3cd1da9144e00385130172104400882110d621b3433b8491066620e436886a90d920f3c7ad4513802219dc05c800708a23bfc006804900221ac435680410af6104400882111d662e540788133041a1aca208c011082202e433b86b10772069436684510d5910462088513002206bc35645138022114420883b90d99104600886768483114436642238a7e144a008c011082209040038223082700fc33f4241801a011c07084f70022090477f82110825104600884030816114c00882411dfe08442bc8411000e104e75980f1041a1a22208c01104823bfc006804704220a7c151821904461bf43808bb314ae08340db810116a1090610f80b880231a5410884130022104405c821904821a9c2ef424181722d4c14f82a30d72090430a859114ae015434d461581722d4c3a1878b09ce18543d683651d911ae605c8b530d721cfc3428327055e1afc38446b988260044353c13b0d4d1ad67558fe28823104434a841300220724588821f000d1a9e0e4820888231a5410b800d0816052c208817f008e1cdc2ef86850e421a9c2c78eb90db6030c08982590112034a353c0530226004414e829f0db602540448b6b16d22dd45bb818d058601aa34dcb530e7e1c2434281150ade06d41968749218e18ac2c985df00d51a5610f8211000e15ec34a828c841b139c106469584ce001a346c56907e51a2610b82210e0119b62f88e948cc3392428f8dfe8cb32b547458efc8c7f030c5ee461981123f222efc03f0d09177608b90508ba7124424786b116a61aea2d8c32f1d5d16a60d98f7687b3015402983d88b230a7c151873f14ae1e2a120c29f054609022a3c3c3022215a48544535a146177226fc2af1e8d10562b781ab09650f663c98b530e5d0ee60da81ad01721ac21b2c1b5035a0d921d3c2631f7a3e047e7436581721ca21a6c0b90e410cf627384fc81ff03fc2b1430b8616056c0aa8ca4861732ec0a88d228413139c104430981c2003402342b1884a227209cc01702710a4e22b8139883e2ac409740e1853a03846788139082600441498dcb0452389c0e390ea85270a740708cf10022025414e80e103ce31d209cc29d01c22f8c09c829302ba33c2149c29d053e03847068403081626ec22983370ba606da101c57b051906de38682af0e150386101829f053a04e482d81b701c2035414982c51742022c2e085b9149d0a4e14e829f20b60ac414e829f20b62c4c4dd84130022100c20584f91c8207740f78da71bf6071c0e48229047e114c25b915081c306dc14e829f1376100c20582a105460a4c0b38453095212e40708309058a38c41a6885886130a841518bff17e635e46024293853a0a7c82d8293058a0ac66e981e91c81))) (q (ReplayFast.packedGroup 6 0x14741fc45a58f4232ba2c8c5410db90a5632a829509b515f6096812903e6327205ec115017903fe07e80fe8a8b15ac32c453f836a40ba295c1110b211056248841483af09440eb4529829e14fa292c11713b50f5e28583d68a0b007c527424f89c2093a063c01f018d13761d08a70896315c476944138af62c52208c9e91119102e2be8582880b15c44d743d987aa3c22075c0eb14550e9e0758af4873f03ac59b434d81d62a5a1a2c0eb14cd0d0e0758b3a867f03ac58f432b81d62cba194c0eb16790a6e0758b32851f001c0c581731e01097612e852884eb044477c42718236169212ac1112139093e20483448493099485e4127824e16da123c3311e6908ce1118c9b196205645c04231883a11b20fec17303fa06a40d6878083fb25540b941fb801e02520fcc283042208220c8c75301861b82060c4130181063e12782550dd504ce1e48fbc81db13fc280850320cd030607680c10322003c09986f704be0254367808903f104ce1088261031e07ec095818902e604b409481331cea0774655818d194104ce83f85e50c76043c2b584690a5604cc29241f982e604a40958c3318560634613418f84c207ec2b582110256062423482290db2063c0dd82710dba1794120863b0dd609547dd418f8232045433a4133825a04ac27f850304921d8a060c0ed03f204b40958785026607f43a98241048e08c43bc80c10e720f8c11981f90dc205cc00781290d6e025408580890a0a30cc0c78c2684670f2437041fd83f204b409481fd0e7208a410441fd837607ee0b9812d025204ac69f8d5d031a349a0c8c129069a05b2099c1f90f0a099437040ed83f204cc07687850ea6096c0fc870702e606440d2868a832307e40fd870681db03b40998173034607e482181fa81db04cc0fc817304ee062c096812902561c6c38182750ad62b0433e8d1d154a34ec6ae8053023215140c882330bd6178c0768fff013e07f426e820f0dfd09d638d82570e0504ce13a871b04621d3c37b8173026607e43c281a30252097c68e427583f209d414782610dc10a3e132827583f205cc14d828f026609d214dc231048205cc39c87450dfe1b640d18880851f04a411881f904ea08541168d2a84eb0904383870f0da615ac08783a684ab0f04377424f879e0f243d74231825a04a40958249048e154484941f983f20866115820283f305cc10c81f904621a9427687be8463093c89e81f904621a84365803d025a003c04a90608463093c10c825504ea1a641e085010ad204b400786750462045c33c8095018a02241cf829a84eb086489e824f04aa09d414782410d0e140c2b486750462045c1ea86790c7e1a4a147c129046234c213ac3cf0cf109560b981a7092215a4029811b066a3b04034424f83f2086433e87170e360cd40b98ed11eca1b4a11ac405081a114a118c2650cf108663dd821904ca1bba10cc69d001604a41188219008a2e6210cc69d0462002c10c8045170d08c6389803d0d8d08663898173001604cc0a881530e8e01141138bc483f7002c0948cb31a3a01140a98bae83f304ac2084173867e0f640b98643067105ce19f81fb02e60ca413a832b0c861a820b9c1fb0c2a0cfc0b9812d025204ac7fc81990cfa15642a980fb01e63f041278fdb0d161a0c12a8213209505ce0b981fb0c2a0cfc096812902563fe40cc854b0aa603ec079824f03f21c0c383828f04da1b4c839871a83f30cfc0b98ff90ab23f040958129033203cc0fc8fdb0e7107e619f81fb02e604ac094865f03f21e042b68f890d6d07e60958129033203cc7ed417383f6046c1f0833f07b204a40958173043206d41188f1b046a3fe40cc8559091a01447e081f90e7908c619f81fb02e608640da812d025635841188d3c843304ac321821904a2095c20587be84333fe42ac8fc10e96412c10c86ca82e70cfc0fd8173025a04a40958ff90cbe06642a990d70ecd09d61ec81290256197c3ca417382360f640da81731e2a3c6c11a875704821e341e186e4846b06d41a1417387b204ac12881730eae062423484b083f70cfc1ec87910c2a1c4c32187b7091e0f9c096812902563fe40cc869d065215642a9805101f603cc7e0824f0e8e1d8c0fc8fdb0ef907e613a812d025204ac0da856f0232358469e8d21046608d40fc81fb0cd5190e094812b0cbd185619f81290256197c202840d029a114a194c33f07b21854194869c8c2b0cfc1ec8335065a1e4212ac68b0d0e095433c432986521a3a2cac3cf1e2905ce096812b048e092407d855302e5151612b913a87b301742528172877313ec0b6433f82560ee419f8410874f04ac0c484690b290d96044803d01750cfe1d387350dae150439180c304a20d94392810f067e17ac2d583d901a50cfe2a2825106ca1c9419f872c874f146c39a86d706ca09bc1d382410e550ee61dc86d68a8f382c67381dd1b390ee61ec83650e4a1cc42b785450772150439180c320f11506096812b04d63bd21dcc3650e4a1cd436b82630a8217ac2f185ab0bb20e9c39582410e4609bc7728547010a077c1dc43a786ca1c9406283c9074e1aba2a3c3650e4a098c08780c301a515161b28725043e1aba2a0c3650e4a3f3c357451384da04ac4f9447584da104e095840b8916062205ac113007a02d21b2c3650dad100e2a081fe86cb003c357809506ca1c8c09681290806) (q (ReplayFast.packedGroup 6 0xefc1e283c711e211fc47742cf859e0f1c1f483ed11b20f344db4325850e08dc1f483ed06a60f1c1e68325136d0d4e1438237064a0b3e1f483ed11b60efc46c423787520b3c1a9839506da08da1caca41167e0dac1ca43a986be0d7459f839585e62c2a167cb4f16620da41798af8850f090424589c684830fa412088df11c109061f483cf0792270211bca3514820d7c1b48a2f1dce288a0fec4fb03fa29ca11ac9bd064e21120fed01316b507ee5738a7303de2d6a0fccb23074a2d0a0dec0a30bb906de0c98a41141a077450c419395d62b240ed8a8283230e2c5b78382831f0f6c7784173894a0fb413f864082e30eac1d6413389b20f4429341278ad23d5a076c479090a19da008c1a9035e23f2007c0110af2003c24c80ed097a120c00840ed80220cdc00740d983e630f2043c50b20d5011627284fc804b0314099401181b21a840b9812d025219d400882090d06085c09380ed03f9004606c86a102e6002c008867d008a069c0c7802502a613ec65d40118422036433a81730d42124411581fd0d1604540438010804b04b4094802481b303640fe800b008e05cc094818f02e200fc36586ab0d6e12440b6811904220ccc0084171807a05c20c7c12d00ad05c60b986cb0d6e124408c821d00220cd436340d981b208d2093c12d024335c465881dd1ab503b60d3867d01b3002c11580472191023e2b684b2810f021c35083310f6d021e199832f0d39015e5c08fb71755009668c8c9b03ba3492007c025001e0cc400790f9004b003c34783230d39003e02b800e804711cc73f9008801f008c06086a5001e09b4345400f804a05cc00780c104a2021a011c02500ae008a043c1ab1e9d008e33c802320e61a1a02bc025001e05cc0d6849100a615b4793811b046d0096377869d0182021c1368173001e06b402b812d001604a420680250ea61dbc0fd808f185e06ec39c89cf05821dd41578c36811f022435b4087801e015c3c887bb02e606b43b18671037901a661d8c2f03ba302202bc00f0182094402b806904ce15043c2853f0f3101a6060826b0d49015e0078567048208bc0b9849109520304128827704ce07f40db80690d1e1a6434583e700ae031428083c9150a0a1c2f7846b0bd6178c2f0860f0b9e18dc7588f47032610bc043406984820304128806907921de429f878c80d305cc0298241045e030412880250ede1de407683e7018a17bc034902d011e3ef435b408f8ace05cc24880c104a209dc2d185ab0b9e185c31b86631d963ac4217865b010f130c0934069818a030412886091d720362012c17300a603041288f3c801f03040b98475001e01a401287630dde099c2a0810d0efa1eec0d485db0d3500960b980c1010e023c012851304ce1d5c3b584510e0606947e3402582360f840b980530182094413b866f0ede1d4c24982410a821de43c280c507863d942b480ed004a3a42047c0c104a205cc0d48f15079e0f0c1e6808f0ed61d7c3ad857509020f5a047c2410a821eca043c0c104a205cc36e85910482099c37b86e1031e06a478a4025a07e3eac31283a915b6115c31b84d7004901a600786790d3a008c343402589aa15f4167808f010e10bc1ca402384821a641e180c50182094413385410d161a942b88f131f5607ac56d400f88ea0304128800f004619e434e86a30d3d008e0078475018209440b982770242014c0fc83e10236008c28980690b1a163c2c985cf0c0e3ae4315819101863d94814858b01a61e64339808f010e3dbc7a38193004a05c42c041918a26046c37b856907ed008e0fc811b07c205cc029800f045e030412882770242137c0c886e10cde1dbc03485b30f3a16342c781710b9e181c75c8ed71ede034c8148023011e021c2c044df82e6030412885711e7d07e600784750182094409681290f221bbc08685170efa176c3a381f9025204b40b9810d0bb61d1c4e784de8bb705cc02980c104a2084c79d82828a2f19c428981bd0f75003e23a81730d4e069428b800f0bb5145e22886d2801f05cc35381a508ea003c289907308a21c6a007c6a70a2e05cc0d4800f001604a435b8095008e022401f816d09f62dea353c47502e619e434e86a30d16068c228867c8d47144c83986a48d3f3d3c345469b818209440b9812d02521df43c887470ad6273c89d84df8f5217ac30784de8bb7114438944758de61edc06082510d36176c3df84751e9e1e022edc0c104a20f3c78a878104ce176a34dc0c103fa09b413387bf0bb741cc3b341bd818604341f3817300a603041288277024201a42d9858d0b1e173c2ec86071d72064c76b8ee51ede176c0698171004606f41e4808f0b03160430190088a2f05cc0c581a5158100de01b9034819b033428b83b706aa092a34bcce903be330234ac05b00251a4e80f831b20ad0ea6062811107511a4619a811b1cf11a2603c837901311a162318416800f001c5554681800e262a207c007081d19fe003915888df001c237439d800e0e72287c0070a1d10d600384348cf7001c88f4677800e4512335c0071e9519660038e6a893b001c24e4655800e2fb209ec0070279127e003849e837f001c0df4497800e125a251c0070945193e0038ec48c97001c75b4643800e39b231fc0071ce5004e0038012882f001c20b45d789ce0e8483644038bce178c2eb85d90805185625688588b6f) (ReplayFast.packedGroup 6 0x32222a0c4ad0b6d146e026816b2002146c1bf8d8b1ade07a465d451b9812146c61845279812146e0f48c3a8a2f13940564107892a041a289cd6f19b2053c697450b89f6073226fcd031cae07746d644db8caa12f226bc1f318cd0ec61d481c681ff0ec407f44d58a460fe2144c18f0721058e0b18288846b08d419888308047106c28e802287f709ec151832480e3130403840058836115c14c83a5098218d41fd86030b0a0012264c1ed03de30ea263cab503e6076c6da40498852130c89b82e1063e016c02444c38932432a193c7f1064e0cc449444b1865e12c225fc3310ba50eee1dd8697181d124e21a90b2890b109c88a447f847a197201ac0350062042223cc083099e297a23bcfe5014e0d6223ac47508ee323c1b48c7288ef0d741af8c7888eb323464b4471821e087c06f446b80aa123c2d4445d84f22c441e383a90d0911068868b8e8167336c17e8cce806f02cc01b443f81664532217c0b308b90d5e0598356881b02cc36143ed8166131a1f5c0b3087d0fa60598cc2878f02cc8a843ad81663a121d5c0b315f90ea605984c880fb02cc03e4397816611021cac0b31d850e46059864e86a702cc238434181663a22192c0b30ac50426059810885bf02cc2639048859f19dc27e4295895a04e2016c02d02d23cca11bc2631e2507f67538ea083f3102420084528327031456d410788ee12f2059c0b30326041c56190191469041e5ad81f314e502ce27d810714aa07e40c98ab315c607cc50e8077016607f41c841f9820e07e456e8a55154602cc1c88ae303e628741f483dd06b60e0456682f905da007c569861515a107f61ed809a836f283c0469014832706e40db80b30722064c0ee85b516b507e605983010721064e05983910b6a29ca0c8c7c904261f32083c191032601dc08380b307220df404d419383fa0c94564419183222a0c0f58a0c8323079c1d5410794e607a45ad40b383260bfc0fc8191046e064c1bf8107072a02cc1cb8a0281670d4c0838191046e064c1bf81f9072a0d04167840d052a02cc1758a28852b0d4c260823703f20d6c4fa82df052a279a059c10701660bac568434195c60d0452042cf872a07e40c8823703260dfc08382cf072e147457180b314810e5e51d80b315b90e562a68555077a14c41f4885286a7064411b819306fe041c0fc8373072e0ef42aa854d07d60fb45878a2f15ae27e40598353075214c444782af11310d4e0c8823703260dfc1b98a2f020e2b5c0fc89f901660fa428d885283f3064411b819306e607e453681f906a60e5420683ac83f308dc0c8819306fe0e5c08383c7085e064c50d83a903f110be08381f303ce2b8a206c191046e064c2a68555077a11a4298837f072e041c1f583e907da0e944dc89cd055e0f1e5678b1d03d6289a1d6c19305d629921cac3a907290eae0f48a4087530bfc0c94395832208dc0c9837f020e2d9451d81eb15b90d4e0c98353072a147417f8a7c872b2a0c1a9c191046e064c1bf82ff06a614740f98a3a86a7064c17582f507d20fb459f8b2d074a20aa0c9c1931616041c56681e914b9064e1ca819306a62a0c0e9901914a10e5611b835b084a423c2fc85bf018e0d4c0a6815102be07a45048ea915210d4e0c9810715c629540ee90191565064e11b83bd07122a3c0c98107151e287452081d314310d060598a08864b07a452841fd83a6073c54141fb842e25fa0c8c1070a9a156c27e413982ba04e2083c3250322059c27d855f020e07f41008fb11dba40840fd4325846e0ef427d839507090b3e504851d14050a5e21c8452850f08047d8419183220a5c11b83bd07da0ce441684fb20722cfc5348383151e0b3a0c8c297050e0ab40c884b909f640e44dd42cf83ba2ae455f82c913d50a5e17f8190850f0e5c27d8b1283230fac1f68191050e0ad458e428783220d4c11b8287052e0e5c513837f1625001616a800506810a5e1f583ed056a2bb2143c287046e0a940c883bd03ba0a5c27d8382852f0fac1f68a8f056a2aea0c8c28706a607e41d484fb052e08dc1de838303220cec54784bf059e10c40ee8a86859f108c11b835b059e423c0ee8ab8859f108c09185f10c660774167845708b20c9416f8a9287530d4c14381f9052e048c11b835b077a2a445b28b0b0862436484785f109f6064425f863308ae116454e41f9846e07e451d837f16a907e611b8297024615342aa83bd0a620fac1f483ed083e07e41bf837314822844517851d086213041d4914b13990ea651783a514520b7c1d58a1283f315342aa83bd0a622d6c14b83e907da14745448a3508623e0c5a184c10752452c0fc82df15320eae22c858887530fac1f483ed139a27444da81f906460b8459a428786a608dc1ad8a83148e29f4506841b050e04941d483ad14ca0eac14c86330ca6136a1d6ca8314fa1474143841b075a228453143ad8752049414b84310b110eae1f583ed085a10c415c8a628753115c22c8a6505be292a1a9c08506a60e5654781b686a7021411b83bd09f60e12192c3eb07d22af458c8b20859f0fac1f48ac516322d2a143c4bf09822dbc53642418fce1f841e087e2846f15342aa83bd048208dc2984241850e09044e3428787d20a7c14383bf078a23c2143c3e9053e23b41e588e8846f0fa41438237064a0b3c1a98395053e0f3423f89d2872b0fa419188e886a7))))) (q (q (q (ReplayFast.packedGroup 6 0x75e0eb83ba81a3034471646c58dea302203fc07b00fd11d6362847506da1b2a37dc6fb10c11c0638088648e07217410988608e03212442f907310d103fe110890480fb03fc03e46ff89f61ac237ecc391b1608760f98cba842b088410e821510ed1bee82588648d63149c35846f9956e219a37bc0890175156e0e190308a4f156c29346f583e232f2379c1d903de3312358ccb10d6235c230bc3c70c2d1bc680880488d6f15ec27386b6860f0874110888480d30c1c03446ef96063f320e5d01b03951bb620383ff08a51bae2ac855309a21272374c35d1cc11aae825890b127a1aac43246e5835a23d20d3c6e5034e06cc40646e5908e06944bc46e3893a0c7235bc22721f50fee2bc83fa826709940994473883e11ca207c3ff081d04f6007813c8947003c2514667899a1ada26ec1110ccd012602480b2815302a426e46e184ca2f7236fc11520390d1e2ac83468b9710742e546dd8366433a0bec1ed03de317a064c0c902f91b6e7118e2706da31d236cc6d91c49119e00784668db333c46998e150006352a36ac9b30da91b5e6be8cb503e630d236ac6d5123515362a68ff28dab1fcc0d488fa8da7030c7de466b84c219aa368c1ef03b23322367c6cf1112088449046cf843e087443246cd82ba2fda34bc20b1dee190a103c6970252081a365c3610c2a3882364c15b176d1ae65e6815d19a919ae13288d2849b3bdc33541fb83f6087c109887a82fb03040be824c80ff01fc084438d925a249c483838d11f5092e35c8d68838324f413288ac82fb05f40e0824a8c7f18fc1cd4467892e119a363c0c10cf63bba362ce630c1e387c23a407d80fa0d5a361d057086e419415c46c1858e370a35fc67b07290c1e04283068d77088c6588b8502ae327a294c49b2259088e111852902ba056c5cb46b9999e053c69646b7847e0712357c6af1add1ace21e8d768d1f1a3c5d1814f1721144e06a912289af135c671430b8616144a358c1f318611abe5e7815d19b11aae050908c82a32814355815902a2278a356c2c719d51aae50289ed02a6294a1cbc131028a28141cb46a99fba22aa353c5691d491a961e683cb1161187e24d861e8d4732d46be81dd1abd0efe1df88ec8d4343fc681469f97ce0b1c70844eb84fa105c27583a9217d1a765c08cb7058a32d234dccb31aea07cc61945719b0a35ec1618d808a9b41bc2b8854c8d33044c3f1469789d6082a233c467082d0fa61f4816c8d1f05740ab8ca68d172454281893c8d0f36cc73346858842109486c8d1681b73aec06d43e988720fa2341c1811db519f647983cf078223aa33cc5590a9613f228ac5110a2a11ba33ace3f058e300a339ccf1058633e2338c3cf11a119be3f582170f89198e74b8f8c8cb70fb47714655a1362a9c44a465393e23a4a327c037057d14be0b08155174114b6296852e8c8300c40a44637997e337a31ac1f31bd918ce2b983c68c2f0e5c0a4461586d611d2307c47506de398a0fdc1fb1111182641488231d222092263cab5098e42d468946079fea3eec4c7438987da0e22301c573010d14be297832489df0dbc1b68e2289d713bc27584168b8b171482f45f9941638922f7cf9d033d0af615e819e8b47168c2f78bd705862f522f7c2c7059237c22f0cdbd1bea2f122eec5730a65176e1d08f8c8b6f40cc191881c8b673e9419c45a99b8207cc62645a580ee0ec22c8c27f032e10e42c841c18382105a26bc4d71c0d168e6fc8bd9058a37ca2c8c6770721163e19b82b88b1b07ac674458b80ee004a183c3070b4900a601490948b13162404680930f8516263e780890fbd16162b985818c9614c22adc1e703d632f2059c04d0ab602ca1d9c50f076515f60f381eb1a250b562a48559097902ce17a80b30ae20b52011cd0519fa34046568d09074a008a015c20d0056011a2b8c1e703d63422059d03901650e0629185211cb90dee6c58cbb03ba358a1bcc80903462092183c1f3139502ce0598293829a0132059c2eb052602cc50d82d52002411c183837903e6334a1bcc37903e6327a1bcc2ff086204940f9835b19ba336c66c800506e6335a149c0b305aa40041bd8292860f07cc668429383e63362059c2eb01660bd46ef40b385fa35c46ed82d5208e400415282ff06f20c1c0598de906e6337c6f78de3095a107c2b840b381660a4c6f5437999a23754149c01b095a0a4a16ad001009a05ac16a837918be0dfc6f4437985aa01340b5900106f20e0428dc2eb18a50e061bf82eb1bb10de616a804d02d640041bc8c0d06fe33621bcc2d5009a05ac80083790a360dfc1c08de48a370bf462d437985aa01340b590010a36155462c83791bc11556775837318ad146e026812305aa05a40b5900106b6411c28d8eeb184a314421882ff000a317228dc04d05aa05a40b5900106b6411c17f81231ba634bc2be8de685ab146c02690010aaa0dfc1c083790b02161417f858903d239940a68e61074a399c256841f1d4218f43238e810b7e0b54000812e8b1340042aa858906fe0bd472b458983d216022c2c58103d240042aa837f05d6392a2c0d0010aaa0dfc2c082eb19fd1606800855506f20e041bf804d02d20d6c8238d131a1e33e417f8d0b1a223294092857d886200122aac2f5009a156c2aa45719d4239fc7ea45639d4e16da2afc41f084632622adc4511059155660a854d83d2) (ReplayFast.packedGroup 6 0x2f1a39dcbfd171a07745df4739995a328c0c68cb88d73063c7f646658786269a086c10b02190d6648b88f7035a1fb216fc66504dd017e16f805f06b119c633888d6876304ec7d2427b84f60ec2352cf0b0c82066a119c23302b7056c35c43d18d4a0f4449e467389060922064c0c902fd0196089806483c30784580460f82fa40340e6427d84fa33da2d8cfcb02f9151e30783bd0a8d162e2b685b084d309a44c0412d825a162a2c8c1290b2111762bd845c800b0d7c002439d81820e7230ac6731a05183e152860e8a8f0a9430a43bf960e0efc2a3471383d236ea2d4c17d203207322c6c1170e25127e24f819c83e33f0c0a08559049907960d6881682fb05f40f1c73903c6163460741e383ca078c60f417d8b5205f466f81f118191ce60f381e103d231c203fc07f03851c0e381865c863706d488140319b1a14e4018405b8636407c02d47378d2a1274741470d9b060b1c5dc4707992239941b38e5e8e030bfc124d039049107160e280688df71a5418e46f398c207cc6fb427b84f6070a0e2c2670389087610e8c388dd32f046d082c51b4d199e251900e8493061c12445179db60ce2207c167052d069e0d38901127e06b43fc424984220bec3338167091613ec27c84f5045208ac88989bb001e11a4207883b141e1fec20281d91f120d2c217846f07521234257884704921f92207c449001e3e9420780590a2e11bc417824f0b9202640eb46e587061ab41ac46d1a2022082251cedb094501668a0805900ba0aea251c4a320ae0ff483846bb97d207745de415782ae053c5c646ada1fa0e2a355cc0506c62ffa352c6a50b490a3e14781988d531b94486447788122c6423b466f84a6229a02dc319062e016c0a344a39db6415c25191390331199e27d8485137500c680f8143225a00c418f464f86620cbc3fb45e180620c722c7c58f1b31177e0f681ef18f1091608482450e19083e321820e8a4f2d242ef83690a4d177e3748e268b4b1aa4498454791e20f1447442e585ca177a1d7c50d087d07560ea8546810302041d7458f8de643ca0eac6d11a2a07546db41d98b1e16940ec8b268b4b36d40ea8d128b1f38246cd81dd19c9149e1af8e1c89af135c3838d0903e230521e8c3d11159146641483cf0fb9138e00490028903192c29944679ece0fe213ec27d0d5a2e2213ec2c305922e2a121c077081908c61b4851d046105660ac836317ea0b0c5f541598e662ff20a8c92104c224f207fc03f023639a482f40f984861462053c4e308cd018e228844500c609f4104820d09ce419407c80f1014e193c07f8499096e05440ac83272211054635d83271a9d03fe2bc800f07f61032031c45100c609e4010821515be05440f78a5280c7120c2288063042a163c12880ff093212dc35d83270df62f3401f872c81ff114407f84f300c608542c78251089611142bc800f097a0d4c1c883210cce1aec39686fb007e2f4c3558bbb124224940ef85691ee5018e2c784510af216942f084b50a4e088c3378267087e1204297803f00c61c02293c5e10972169422291131aee149c04e8f9f07420afa2f0c4510b4a15e42c7844b088a003c07f84f3044619bc2f08321096e0fec1c88701042e242c48188a520e6243a2f0c4bd1d1a210c19382670e0200fc5fe81e9171916962c781870af2163c225844508a2003c07f84f30e6e0c8425b83fb07221aec38085e1007e169239bc57908a212f4746884304ce1aec1938bcd0e0200fc2f0c7f90fea09243ec458f8906114444d82150af2003c07f84f30b1e12dc1fd843f0399163e22885791d1a17841118327220905460a8827f04f22a844f682c90b1e1cb20accd7702b205840aa8b9f05862e7239ac03f10c11cce1618bf087130e841c48fa88e632e6c0c68ba68e5f2dec1b78c04846308c4317472d8fde412c3fa472b8c260a52391c96b22321f7238ecded18b607cc66d410d821a1f4a389c11b02221f0a118ce9b04611b2610482148b1f00fc364457d97a607cc5b8452f8a5e07a40e98b828a5f2f0c0e78b9281ff111438e858f0af214bc048867909fa0f1c25e84e501fe0c8441c889b04ce1c04337857d0e2505660ac815502c22e6a0accbb102b2347a2c7c4450b1e1c7639184b70e391c8e2bc82d509f91c762bc800f012213f41e386810e3a05122c7c579179e163c17a8d6f179e34bc0ab8ddd1d1a0c9a2c7c4451b96163c6e582c91bb9163e2bc82c51ba613f4272858e8d9321840d4885a8a5f14bc364415b82b605845c6471d82f61c922b1c41f0ac604ba019c2bf056a00cc52c4215842a03fa38dc0090e45146623185188e1f1c746c844678aa21384233470b9cde1c2c3878d748d9335bc5db81591a45012e6b7804b18711abe35786c90d5e058438d4729863a1c9e02d8f32846732e45da815f1ad9088e11986bb04462dfa392c43912811c8e06780348e4310a414b471fa17e3b72381cf2321d903fe07f87028e3b377c0ee8cd48e372edc0af8cba8b4b2e145e981dd03e62eec2d28b7088f73ccc004847a8e330f2441e4717865e3d6a364c6c9171d1c5621491148e27085c01f890f12162424198856901461712388c1d3195d16a62d48ccc8e1f07a4659470d80fe0722385ce6f1acd1c260e385c914ed0efe14f83cb077d1c1e0f791168e0b19740eb46f5982e33ba365c0a113050eee71581dd1b45)) (q (ReplayFast.packedGroup 6 0x309c6198c4d02aa303c28285b90b820b4c1508b73009a113c1508b73208e0c1421b8c33181e14142dd8e990b7a17dc2dc8e81003e0a845b9805b18de06244ff80c908aa119463281fd1d0e18bc16884ad078a0c22064c0c1082e05fc28880c885a7309c0c58fa515e6411c63142a1981e0b2463382a105f231b2150cc3302ba0ac413cc369004d016e17f805b054209e463342a198c20b245ac8b7284f312e402dc2ef05f6319c416830518c230cc632818518560b4c30285cd0b7e188c0c68c2700b605340638c0e820b1af4049884880430e6450281310ac204140108279081205b47b580b304ff0b8418f427980420d2c502813107720e642b081051ed60c74059402184f209fc01085610a9e03dc15082f50731102627d834a87fb05ac37843ad84b2205a010c021142a2ab40f98a4c873300842ae439388721c7a1aecc6d18d20d7415843198d2a0c621c4c4350c7d0d9605186ca86c31c1c1b683611cc10c3636d84ef06d63992184cc6d026f0be46334015826e305400a8b8c81fb01345b6407d81fa01f2122c41d1d41065e2ab824482bf0f2c0af4111832e1182086c1110219050e0a4840902520ff424f814285c70e241c5427788f63b72019c437006501f6077807c825704ac22e424984420d92122c4cd0489072e21b9134832b0304240409f8c4a173c31882770b5e065404f8f7a82bf045c3464153875a1bd202cc39300b1023e0358597011d04de00b801b16f1009e64a802703963222013cc1f02a6320425d8c79004e2df400c813719320b1463f843705f2325c124815f09f6317a124c457083a04bc15885b90b763a0474c8e8708ea0f141c782d1060a0ae20a9c02716fa12ec63c82c518fe10dc4d8830d18520ae40a982e3071e151a09bc4bb18f20e640138b7d088e12ec1248137183e31e464a82c518fe12140b6830905ee151e2a382b0826f307c61d815d026d072e25d81cb18f112ee17a8c950852322425d8c7f088e10dc22984fb004e05b425d8c7f1f1a0e8480044bb804e0b1c5be4447983e009c5be8c3b02ba120c2af8017025e16ec74c8c990952111c7508c80888f111c1758c78888f009c5be8c3b02ba120c2af8017025e16ec74c8c9909520b247508c8905ce32021cccc8903970b2409bcb7d004f307c026813718f230ec0b48c290a0a16e46a3802719320614616818d0c460bbc640402782d204dc63c8c3b185214142de85f7003e009c64484ad0c5e0b0c0fe8c9518fe320451682ed0a8d04de0138c890de205a40b58c1f187630a417f8c99000630b40c0817c804f009c17a8c78804f111c026814d02d205ac60f8c3b1852317c28285b90b8242047b58c7f004e10c4579808b026e062c0fa81f7185a01240e5823d04060e62226c2e30a71111e50d84bb096e30ec25c8c990e4231e438c8c7f185201342188027095228f40a6816b088e113460f8c5f018e07f42dc8c810b82022c09b81f7185a01241d48eec8e430cdc05947198972326461d84a9009a13a460f8169190207f461441cf839e0122353c50107821a9a320c1010416190233ec67d21cd1aa61e787188bc344444e244118d521faa081c8d506361f72010c34b0b6a1d7450f810300421d0c55640218bc22d843ae841100421d241ad83630e4117863ae80210822040c50285050b7a17dc3a485e106b60da47818b4c8823053402684108ebb3bac1a5474383ba2a7a390cf0316891bee03a80948d8b2f4c0ee8bba8d3743744fe4683811242ba291c57b044e0cf20a5cfcd0295142e1638bb686ff059c3904349815e199a1a3c37f1f0d01261a38bc30a4636bc3a1869b00910d1e0248523069236942148eeb01660d1c7b5800f21021bea1a4c5231b5e0b0c7b58da88093148c6d7804906b6142c5e190011b4a0d246da8a2d058636a2285c5231b5e1d0c024835b200101266b2850b1a52332c0a7804905623692024c0491ed6332c2918daf17860bac6d582ff1b72115c14a40499996148c6d78da90586369462582c7178601240b581e71b2d148e2918d6483fb107c0fe85048a47148c17d8db88a470b9c665850b1a520bd46d285050b763a642dc8e81029e0ac46d58e8705f236dc29183c51b3e40240c08d408a171b14285875d1b521a0c0b3901f05ae10f40c0819c8d071d746d4803908720afc82b850b1d2e1a0c807475d858a0b1c6d282f51b5d1b1650d8bc28a17142c6da469ba0020dfc6da44c98d3613243624035806a4522379c0c10ae6112422784808bbf177c379475b809a018a3acc00f0cf51d5e29885090a0e11ba2f9c5f3054d1d5620083fd14f10ede2e483b71f69055e0ab8eb48ea705a47d2456989ce3e3a093c569024e03a479b4415807a10523a8c67b078d1d3e0518fbe8e9b01345db4487890e3c72328c09d1871174e10f85d281730cbc05c417788b205da05ec21f017910561108fd2835706ac32884148e97060c2d8474980420ac408147479b960ac466c45a586d20ac21e8c3d10b4917861ae8a488297403c2f0814a8e8b0d6c1584533858a38da1d7c5730a660ebc2ee46f38de6338207cc3a901f20c92299c54b0aa614ca03fc23d00fd055e0ab90cc8e8314342ee46c184fa1d0436081e90a5e073c3a1c2c91b491b066eb86c103ba0b0c6c74741a2121c3a342c68519e51cfe094803900250e361c689308e7b0f3413a46c18d82) (q (ReplayFast.packedGroup 6 0x29e22884830af2003c22584450b02029c1fd84fd01f20624352822704dd03e60078483088a112c2bc82af0a1e16040c0817b01f219642658383053e0752053c44b001e1a040bd80a68257120c2bc82f9001e112c2228581096e114417a84fb06a613cc151850f16b2018c13b812b02921c941f681810406047a095c4450af2003c3218135025603e48834277828a09dc27540ad856a13ec05682b5866e415c17a8f6b00c502b619b82f905ea15e40078445089612dc76f82b5068213d4056850f00120d5c7cf82e2868b30641b78d12868717241c2433f89260e24017867e80bf003c1c884170a1e118c32f805e84f309e4158431b9c36384c1638be884830904354884107862112148c1e705210b7616e83b280671084895400b801610a438a85790cf2024402282cf06d60cdc01941b18636443a093c25106560ca446581b30362049a195cf5f01ed0ca619488a904b22442194c25f0cdd0c3674d8472813f0c3c15c401d803a027a030c01d00c10ace00e8f92854f04b434b429b8ae61d5a105c06904021ac20d2cded19b607746ca40eb8db60c3413c8c90809f198c333401d803a0bd4075401d84160a6c00e835b009e2bfc1b6809d1441013e00e835b0536082c04e81a4803b0a6c159801d003203ac1a682e7009e2d741948b24809f082c21082a70bea18842f88e81069a0f8c1f0832b07a62ca4290804f15d2060454d42b3853603ac1a6820b160a0cfc57f401d853603ac1a6820b003a2c1457f82b3067f27dc1738af08567007414d8aff04160db41af8afb06e2288200ec29b041600741b48363034a116c73d8b46803b0a6c075834d003a2d7453a801f06520cfa00ec34d04160d0c00e832b14020d34105801d0656286c5468f6b162e0acc2fd866c86870d0c1a6820b14f627941ba8047143618740178a450bf60acc5304343869a082c00f832b14723e84500433f85ce2c92195c4210be60dd2194c60115c10a6e17c80eb84160a6c194833f06560d0c1d3836f06ee03aa1a1c2fd05350cfe1b1833e86530a6c194833f85fa0e9a194c29b04160d341a1841b068a007c15385f11d022b84176833e8537082c1a68343073e0a6c1d583a706ea18842fa832887570e7c14d834d0686082c17589f7067d0a6e105836906da0e9c14d8eeb01d50ace1f383e505650d36105818505f60bbc18082ff069a0cfc1d3839f009e0da474085f1065329241a241a586d20dbc51b4011802224840d289588417082c5b182fb0651082e5408329041616e47408ae10755082e1058017083e2abc1d6c15d025d082e503832904160bd4584420b8652082c1d5c2e71655082e1f383e308ae0b4430285bf0526031a0cbc551032e082a11bc03f046e3d4c05b422199f633d2093c3ad0fb9044e089880303fe088422381270755111e08981ff117608844b48265013a21bc044805b04ce252c40188fb009a00f418389e116e2018411380a11285088608981ff100620e4136822b0d8e23ec0d9896683ff1b542289014822721bc08981ff043e254a0ffc1ff022621bc11086e711f507fe08981ff07560c1c47d43ab917625a44b2886f079e3d9431382191d72099c20e894a83ff200c093c33112c9044e401896506622594401886f007e11547a2896708a201345db8965100621bc01f812712d2111c4a984551e8a259c228804d20be14f40898a7f08ba250c0508f7d0b32167c2ea859303fe19a44af8499075606ec4a5445d844e2eb222ac03f022618a4315859d0b263e8a223c803097e259221fc8930112238221ac21f042621e2217c5eb0c5a12c220ec2590da5103620f8f2b025d102631b80d9004e0d860ed804881b3077406c4239818608e20a9c3610e0e009c1af8c8a804300840a94035804200d21d7c021075d01fe010807e81f3008407c43e980420fa202fc02100bd090e010824285c7008417143fd8042196a1f6c0210e350fae0108616877f008435f43b9804214b2144c021051100de01080368753008421f4399804210ba1abc02106ad0d4e0108352872b0084206439180420fb21b5c02107d50d760108aee869700841d4434180420e52192c02107210b560108340855f0084192410980420422127c1b5066a3d3a0acc5791d1a0a84228804d0696451c228815911f2010422888f917ee13ec11941598696003c2258579097a125c746914708a20b541ae891910c200fc5fb860b09f60ab4157891d049e246c0ac82ab17c1056622882a502b21d6c267839286bb06940208bb4869711443f7804d0f9a010c5fb84fb04422f32184c4f104590a8615085b685a7013411142a1866240ca14fc3bf1fb20a7c4e183cf138109e61b58278852307a4013425584b2016a11bc1131eb107de32787f5066624ea0fac2d90a71078e1e782368257126c148812b16bd05fe1d084e50b4d036e04483cf04ca036c26e4155807e095209bc2d9063d032624c8fcd0e51022e7c680a90e7d016e02d8c6f0116318460782f518ce032409b8c6508ae286c5b98295186504de04582eb18c103266138c330116318417a8c6700b631bc607841f029e12b40648b73002e04bc2dd8e9905d63a8463240c9811631841fe81e31899022e04582a114362dca045c2a116e640e461380c918c630cc6268155181e14142dc85c1011607dc61f81f5026e17241ae4137858604da064c2a116e6) (ReplayFast.packedGroup 6 0x9344338933115e09a449184a1127509a649f826d127e22bc126886706aa096448b848b04d10936457824d127e24ec0fb907510cd093649d8393124615cc1ca825104d622bc48b80c3091607dc1eb893907860c4c75d824c872b0f6c8994393891609b48984313915e043c18980d6849b043c1e18a1683631384268414182820932081c103036229aa0d4ce71129e06a440d43918c9615dc74f40c988a2407c06442b98572186a1c6c38d06620ccc44f438d8faa0cbc3e9416185d6058208bc11707e63aec20e437781d239a20d2c70f034a4172024c409009207a41bb41058d06041219dc33b1c0d0e26416858e84771aac5f141a180a2039c11d81a087073c1c0ac429584b20a52012c2650049032622880c881f7107c74e407d81f601f21bcc017075909ee1ed869a84ef0844364420584f6081413b437783a607ac6054049804e01240e8840884830904199867c80db003c190882d05b201b41548489060501b616c806d07b21cda1bac51d1b110dc6211841f1cb90dbe69c8d572112391a1b6c1eb03d230721b5c813065e20521a7c33113550c967d281fd867207f2104c6630411048609081cf0e2232f218cc7ed122206d448b431187420272185c0a100c10c1624586b885ef0e84022424389ce113c192423f8af6104c58883c7047e090a0d2c1cf0e1d00be01781a485b70cc422a8fe085a30f6c14d42b98a9643c214ac0c31f6507f641680e483130c5c18c80770dd503960728d84824710dc1c790050572002477184010996130c1a940e59b0e32e40f484fb1ad902ce172831c81630274467800480f703940589026805f08440e78c468017085c4be400780162f3c2bf807b000e0bcc0fe82f71b961d1c0178de480f7001c0058bcf052a05a466c80b31b9615fc0058bcf03fa031c2dd8e990b723a043a38de70246374c27490471bb20c1422b8e8705a20f1403d41239a5e33640598dcb0afe002c5e781fd0e8e007c6f3841f024610c41738dd9031237a214ac00b009a2f3a0fec14d06162d6414b40b385ea001a03dc2f91bc900be1b48de8800f002c5e7800f000e372c80080b305d619e416640079ade002c5e7807b1bce3774026814d054a003c1618dd3086e086c01780070e8e450c1a7801280f7002c5e7857f00f6053e016816902920a5a03dcddd095a0a940058bcf001e15fc6978cd921ea000c0fe821b208e35146ec82db06220cfc03d8de88017336414a8dcb029e379c1648ddd00761abc06385bb1d3216e4740874705ce0be400582c51bb237940b68dd308ae3a1c82b83c5060a0b420a7c14f05f637720a7c14f052b35bc17a8ddd05d60bfc6ec8de708ae0a5466c400b979e002c6e582c906d6017c6ee400b979e0bd46ee82c70396374c0058ede86d715fc16291151ba50d9e0f9800486930d247c641f583ea0ce21abc6c517090c6e18d8e3a86ab426c04e805a869b15cc1eb4277855e08fc1ca42079f0e163a04fcc5d013e37ba0f6c1ed03de009a0e7c1e9039d072e80082eb05ea10a426182071d06072c00782768677381428e8e02859b0c5c74181cb04ef02a434a42638a2a0d4a11ecf8d02d9081e261831682c30bd4014c0b30052011a0a7c2c91b950526241805f228d04961f68148811f046c04740d984c6165204fc1f319b9001604f800505f2315204fc0d918b630c46068c4f013e2dc450d8c25029e09e206cc00505ea3152002c0d9189e146c06c8c4f08520aac06c8c4f000a155462c4005804e058462d83a506760d6c16680d9189e10a426082ff18ba115c20d851d000a003c1d98125095218e4236412588a60a6c7eb400581b2313c2168439000a0494612416181b20bf462740d981b20b245b840d9854a0a4c06c400585fa0bac62d800518a5056e112820681b3313c1618c5918a228b460684c50561027e627815d0562316416482c518aa314421b835b098a0e3c04f834c80f703640be823d08fe194c1d481c30a9201ec1cd414789b2009a06ac35b08ea0d3407540ad8d9a340a018c0d50af600c475980f3028e056c0a6804d015a0c7480f8222815b056c0a38031029a03540268223203e0b9c05640d582b63b6c2bd803103020a32018c15b029a089c06a8fa50dde0b9c018414782b6129424c8559029a01342bd81f901aa0a341118267028e0e4c00481c881ab0534026822709f63b7406a415b8af60d5c146815b06aa099c225800f088a0534026822320ae3b7479984e71f3e09dc25b823306be05740b082c719a10d7e1af82910af90d7e5c2903d16cd0d560ad835500be102a1abc15b06aa15ec0a6822706ae14a402f84bc86af13ec0a6804d0a25056e0ad814d09f6013419c882d02ae415c1bf89ba82b70534026833902b50d562418355029a0134380815b905a056a1aac4b906710c6e18d82c90e650d36802838f001213dc1fe43379cb2147c72d42e3841a085215aceeb09f90a8e7268e5706ce320a14fc64d02621ada14cc67b06a5004600883790fe907561aa90650b91062622b8299025e103426985b88257113419c40f98522306c0f58d14815b0c7c29c8726814f0e0c1c886e480bf04ac25b845105ce0cdc17c82f5015a01342288483014e017c27384f51dba018a02fc579001e112c222858108a20abc1fd84fd2166143c7b4818904de148c1458edd0752017c1c18527013a0a7c1c6868f00d1)))) (q (q (ReplayFast.packedGroup 6 0x3ac07040219de23bdc832829b004102c682580b0842709ac3a0420b813a0014016c02d087d079601f837683b70e0419b41d983ae065a0d2d0190349075e775901909bd02b60cb80e5029a1bc411984fb015907260b681a98ea6411a0cbc1970352371a0dec7350fdd06a627d8e14832f33b40f48e1a832b0984434417b80a606b4348415586b602720a3c1a9129207940d489928053051c17482f30051051e1ca835f085639f2046c08d028d04a60608202822f01bc1c3801c818340e4113822b09f60e5409480c1022e17241d7806f070e0e7c00e84a904d200c45db406d80da0902094d019022f0734084c4fb03b1030617e80c10212226c1ca84fb044e052417a900106860ae2084c2fd0182080c27d822703ae17240a98385003903062bd82190852030410183950d120bd480c81cb09b60e2207ec6b101a7406409040d181ca43a450740cd819a213c109884c819b087c10b88c6811f0c3c21d40818922014c19a808e805b023486f40218872114c0108427007a13ec01640218102109c76d844b06720082040c181010100f621380210102060402f85170079020621380810a6d00f620084390ae6113c7998edd161a00240e4850d04d60e72016c0cd005a04a421c8021007a03440b3901f1e661d5482d86e91f3e076c63d40d1819a15cc22784fd09ce3b72066c43902521614040c2f9004100f621482f10b09008621c8129004210a417e8584804300f40408021094602d60bd844f0b21008604090571f1a00f40b3883908720044094900f1d2e1bcc13586530cba090c18883a1062a047c105901500420a442624081807a059c0b4831b137609f4094829b03d207cc2da8004807b01342b9803d1f1a363416b8039087a1a4c1f5850d016a09b4057811f0212065c04084fb13f502d61768536807b00440fc89bb09f600f4135831b04fa1b040f481f3201a001201ec31b04fa07bc2d1401188a202d401e843909063d8c79c8edd203e003c2ba844b0cf61614319819507220ef4128838305fa033418d827d002207a482640cd88a2187c35940b5801e02d414c8451096a40ac17e875b09f602d6007867b088a112c241803d0aea11440268a5b09321254167910b0bba0bf44dd89a904da0c2201ec4b9096e003c2ba84510cf61d440a483bf009a14c476e82f100c5007608b8281110a04341d5801d01a200f446e80a31e8a18a42ce841511563d1431285cf0ada0a0444280b51f12232201ec281110a043408b801d01a20274044803c816b03d435b8113026212440d6864c807b0eac19a856d0502221401e8211045606f407e892c807b02d400283350ada0a044428f450c52189c315859d1d72164c01e8273042e241c83a893504da104a01ec0e701d202dc01e80d30cae094412c83bd0786244c066892e816b0a0444281550226086407a8f450c52189c2ce8eb904a2034c0618f5d0169055619a8281110a06b4029815506ca08da0aac3a30a45034604e8281110a0eac470808901a2001418382171262261407a81130bc2124414f88e10502221404485d10b3a26fc05182b6803b027408b8281110a04341d5801d11c202240688005060e085c498898520ca03d409881130bc200fc199858681a3022411580fd1261007608b8281110a0eac2b6801d01a2086445582c5078903460688113022e13b41d540d182aa007408b809d050222143738f5d01a2041412a891281a301341d582c5007a03f40688bae82ab007404e8117050222141d5821902aa0ecc07e8934803b045c1408885021a099c1d583350ada02741408885003a00fc7f08f890c5223242fe8227076a0ab4165401d84a20eac2728281110a15ec0aa8275044e0ed474b86c303723d1431285d9072e030c11c84ff0a860abc2528113035a014c00e427587560a04442815504ea0e5e136899684eb09441d583350ada0a0444280c3011209d40c983bd072e09b44c44397850222140448251042e02840dd800500c208ac07e8c2f076e24ba0aac33502a902d64bd8089042e028405a80050456244a08bc281110a0eac41987df0ada0e5c41b83cf013a16241d6805b04ce045c40c439787c214342bd809d0b121b9c7ae87f302260b1418383a5044e20441cb8c2087c320643ef809d0b120964136805a878b0c1c16d43b3811223921d6c2650fbd03f616280fc87570eac0af8835058a225432a809d01fb00f407e43ab875626841e288e30dce08644e489c504ce41cc4ca43ab875a0f844e483b3112a238c114809d0caa261c12f83ab00b609ac4ca43e191c641fc2f3859d112a20d401f83b30452261c050847087a70e8c00343c5938a0cc441a437782360cc482f83770b890ece04e865500090eb610f88948757030c10f810f04be02840dd8403050a14ec29e853505290e9e29d854309650b1601880e0821b04342c68698844308441af8291044207ac60982c518210e9604e858900090cb61968668873f0e7c02180410f9d0e7e3f9803f10c50d761ae839585fe19ca172c49d05ca1b8a1aec47d09120b06007857b059d08f610d823c806f00dc18a82c086ab0bac17a8316863f0c74173831e84d304140af800f09f6017c1e88c9107ba112c222850f06ba0c9c641415f84d224ec0af8265115d057e4338269049a24cc0af86310bda3f3c4918313122e099c1aa431389b2140c12d8fac84d3) (q (ReplayFast.packedGroup 6 0x8c4358407d85fe444a01ec42709060e540048297009a0bec072822303ed003e007835d006f064410f8217101d003e1ca800f006e19e42b4400f884e120c1ca8009090a0a5c0fc81fd041a0404007403789ce109c1ca8449027e00f401b8208807b0e5429184e7027e120c01e807d03fa20b419c8a0f04c643a203ec3950cf20bec1778316807b0e541534037a0063a4c23e8224806b120c19c882d072a1532018cfa104c50056252805d016500260ac800901ee15ec018815f0df20054044810b006a20e414681a704ce117c2b38359079e12ac12e403582b2002407b80310df2089c20880a104220054044815f0172117a00ac159001203dc018815f114606b43ec4009806a00241ca8159024e00d40ac8037015a00540048395007a31ac070838706561c1201ec03d03020be403e80e1070e131c23c8083051d01f61ca82390bf20504572403d871608da01bd0db006e12947d2805d013a022c18f4037801200d40568015009a08b404a809d1f3e3a4c35682bb05f226ea01ac0ad002a00240ac84f501820a2c01a8433094a00f408b86fb05aa076c01b812e807b436c00482271eba290c01a84a50062056401e892b206100f601a84a5025900d600480c1051613d4113857b1eba02b400a81590682043c0a18fa50a7210e401e8035024a045c0b8807c82870024113810f025f02b400a804d025a26ea087cd8d086e3e9415e40ad89f6002200ac159001210a4207800902b2062c1ca82a5021e13ec0b081431f9a20b435080ad03b200541b8812f0b7238d48438d3682870dfc2d94141895a057a096c1590671043e0ac871480c30b8429c8338801305640048fa500c200c449580e3867206942a6406180c2043c33c406182b20034004819b033e05bc0bc8101041a0b8c169815f06520c640cc80e300c206d4852410f89ee13cc02680091f4a05640879019013a3e7c11182b504ee093419c8edf1a9d043e0ac800d009a0024111835f037a087c087400982820604004403d847e3e7c8a44009801200c40ac8edb007a24ac19c854c8013068c004803d9f3e10e40a19149025a0672004c00902b200f414b400982b20504024826f037e452400481f9038d068e0c0814182b210e488e81290656183c0be81cd0b6213840a0812c833b139c32041998fb206d4454415980be15e424180190b063a340cc803102b2068c0d78801064620220ccc4830af23a341938018821f057c0da87d904be07dc39640e38fb21fbc3f580c30ade043c14281bb01c5050e0cc819d028615641534263a0721532102c34f104d018e27d8451009a3bac03184f70b064064102400f801e0b92122c00f05a1062600781888467003c1314231801e0cfa107c00f05b9081e007829a8403003c10741e9801e1602076c00f01d9004e007801283b7003c31f41d7801e0b3a0d9c00f0511055e007846e828b003c28740cf801e19da054c34d0152033a09cc56d036606d445481238452231c7c4884e80471f8c3ee87e5065e412a00fc01f0a3a0da401140fb97be2e1c0f48bc509f62f6a02ac8d3133201547ba40b3890602ca005c43500162212038c35b149100ce03b873e80470c34317401996b2006401184510466055c0a48439028a08042c74019806603ec0eb8071032e006401181230c8e16fc0638d0506fa081a091c023090612a412283f903b60bb433040fb89061144038804d03ae065c00c8e591a0e39741be82b11c320d8c0918e5080e3120c72a81d7032e01c417684a91c8a091432385bf018e41a422890110c2901c6729801980320764019c02309ad006601983bd0046120c22884a9009a076c03882b11a0e2e3400c846680e30ef424180230a6e1144019835b07a100ce1de8023090611442548033003e076c02680e502ba2fec5fe836908cd00ce25484831a0e008c67184d50c8a17dc5ac8b8d003200cc684402381f6008c0728275090611440388e59027201345fd41398906057415883691cb901c601180fb003e03940c0827509522d640388139175205742b18d588273007c2548459027208c45fe407197f201c46aa40fb8046060413a848308a2341c6828cad08b201342418d0709522e3400c82311a11008e011848308a2065c37880e5030212a472a8d0317ee354c038c4590271008e0568197030209d4241900105d60dcc14c80710046341a038c48309520dc405f85b90b76184474c80fb1c8e397472c80711ca10a662418451032e1bc40ec8015015a09d42548c85182a321c2b1802684eb0a7c072818105322d64212827506f216e42dd8d471d320bb421282a50906114425480fb1c321a4c1b7427596b209d45bc8bf706fa3e1c39d429f85fa065a14cc275182a07642418d0716b206041768cad054a1144254829919f909d65ac848308a212a40c080e505fa0bb40cb82751a0e33f465682998b96062c39c901f04f909d60f98bfd032e109424184a906f216ec74c80fb1cb9076e0ed833a81f73a8407d8d50840b2c3476e41218e161ac40908077040900a601d802882b73e3422183490cce056c1cd427386d60cc4199898c849b44a41264271801202a415f4269801e0c84166882c84c3071c38484e284ab0fd43138eb9007e095212cc1d90a99095613880e720490186044825900c108e61498239048605746bf42438e5e2f8a120cf05000908e61a28cf0846f) (ReplayFast.packedGroup 6 0xf6c04c80110a6240ac283850902ae08b413d82a906fe1c540d98faf08ee00d4100402389f60086008802d071a01ec02a802d017209440118059074629fc01083bd077212340458091113e06d475f4091805a016405c82511e2a3d0450780d310f9022e05c82510162082a010c00f013a02e41288207001200840608215000901ee2d68055005a02e4128800f00b209141ed8009011640ac135801109fe0e347a7889f10ca1b3c4418f1f0ade06ac02081630bc63c7443881310bb2068202ac57309fa13842738011001e02442988045005a0c1404e808706a20e341e9800b05460bc4037402d80aa0044059807b007e003c05a8339017600b41ed902b0172003c13583db023e15cc04383410a0e14240ab822d05ea029c2eb80af01523fba016c02d0ca102d60fe80b5017715cc0488679060a0f1c0fd820a816b003c81c80b520560f6c016809d16f502d61a085070a12055c0e5911280ab02cc03d803f216e02e4128802300aa087c2d086f681670024228807b107602e413580b3007e02d44168339011202dc05d90191f421cea05dcb792102156a05ac0091f4a02d476d40b380f602ca05bc00921720ec47d0833904c502ce4698011036a23ba03dc0b904a20cc403d90c3016d01ee0078331007e42dc05c82511e9e02ec05e90ab011207942b6874d00f6115400883f101660eaa05ec0b904a20cc47a780bb007e1d3405c825106623d3c05d8573017a114446a40bd86623d142b6845502460cf406640b78ae6002405b802308a223542b681391f1213f427388c6816f02e41288009001e0cc401f90b70ae6022403d86f71fd6166c2ce856d1d7218a430c83f1077a14c43018759134d01ee00780b904a2081c1de83f10c52189c2ce8eb900f602da05dc05500b200fc01185ad001e004405e405580b200fc01185730176033c06a89210d9e09247ba80550b3e014c2e389591f163e9206ac0590ae602ec067811f0046022401f80d504223dd4028805312b2052419282d502ca2db206ac0590ae6008c04485ad001e02e410385b5000a009c0e9808707b609ac4d2899f1f2a2642067c023011202e4128800904d6264406780d308a220ea069c00f0012421412283a2819f25fc0fd830a80b3016444440bb85420ccc78b89aa80b3008c2d6800f01720cc406780bb00b209ac19880b904a20134430888510fe01041a680c3110e0f0c1f886250c4e176475c8d9301ae0f6c0ef8c06819f0024011800f08a2222c0678603110d033e2b680b904a23c6202cc33108a2016205dc0230b5a003c1e683f10c4e3ae476a80ba817b02e412890ab011207942b683ab07420d344d189a701463c3c30c40599116003c103800f00b202ee109887e80b30ef47a286271d72008c2d680b904a2030c0674023801e15cc05d80230fba0cc402c801111aa3d142b6862b0b26019c4548123040e0ef405e803f109d02f646a87dd0b5a05ec19688b7119a0c94252812080cf18ac2c9804100cd016600484510012008c3ee80bb001e02e446a81030272081c05e83390256129402c83b8817b1f7419885b50a99008e05d80b904a2008c35a80b904a202f40044023817209443e1821f004502f6198824f2096087c2288856817716b405c825111a61f8c42a803f017600240da845111dd02ee42a821f017a0a0c05188e70bce0e842ce802d0175033e06b83db018300b47a788ce817302e400786f28173003c8988009013a1322011c011004502ce1a68664815b08a42b440a5835a0202031c48300c500f61ff803c813303b40c7408b801e442a041c10b01bd01f62978356807b101c107403986660cbc4124035a0320e12014c29115ee07ac608400f801e00f200ac0090e15003e007839501a60e54358400f872a00a4007401383860122007c035001e0e8c01a800f09e613dc1cc81570916120c1ca84690b5a004c41d86d1141e201403e840501460944353801500920d2c24684a7095e0f6401c401584a202141be86fb0dbe3ab44d3882309da255a009c01309060e5400a882d01c501f61ca85a88073269c4b8883e806b004c00784f309ee0e640ab83a11fd200e400a8099006900e600783a10916120c3688a0f03fe05540464013802600e42a9800f09e613dc1cc8157072a08f41d0838f0362061425182ff060207fc7c3847480730e54014c1870405004e00784f309ee0e640ab8449084e122c241839506a60d2c0a280130406060c027816d043600a47d083a1003a0f7406a4013872a003c27984f70732055c1a582090466004c01c8395001e13cc27b839902ae0d2c1048449084e0d4c0a28233055a0724245800f090611a441d86d1028e1fec202807d07de1514313863b04b6181a03ec483107611a43688405079640542d68a0f074217fc402803f04b63ff430440398892109c0078353028a08cc245848308d220b401c8fa510761b440a3832f0662081441f83c10a8900e61ca800f09e613dc1cc81570696082411980138e96013a007c2fb001e0e5421382ff137611f4067807d1f1a00e40ad818302fa004c03c8a7680fb003c01e839502d9003e03e84270906053c1ae8083001e022c41683311f4a20ea045c427072a120c23e81d70aca0d740a7803b00fa19e41318085046200ac2f788050ff620ec50780a50b89020e1ca800680fb00f4213839508fa0bfc03e8571047a))) (q (ReplayFast.packedGroup 6 0x197477983bd079225bc756803d02ad010e83983350085016e045808700af01f4198907280a3015c028895080af00e400586e700421ff2028c8b5129a036c4354047807208640054043865e022a01cc14d007201040054039809a002401ac0732032015a005c00b11f900be003801f0009002e3f480f70ada0024123885a8003010c01782a50002002c1788259000e018c10f8038801700bc0008679006a012402180470016083483281010156400c02a827f0639002e2e4838502a6002c0034001806a00bc26382fd005e00d40b0900105ea0e1400085c904520022021c047006a010c11586b70252002406781c4808700bc023842902c205b4021404f80c6085c07640478852011c02785db0555013e06f803502fa01240238f8d009e3a4c4fd8349020203c403f404f806a037c0248047099e0984214803501be011c7c680450af6058406a813b0d6202ec2208291000d011e17a802f01be19e401a8161085203540238523015a03441aa80b4808f037c33c8439008e052c05a404781be01b2021c0cd058100d6214803514660a9417a82eb03b2062405a4035886e042a00fc4fb006a013c0378edb003e017a020c0410086003200cc039003202e42d6825100b6003c02380a70fba42441358627102e3ae4295881f069a208c30c800c808f008400c4033874e04ca00cc0330072016c05e80190ce2002402385ad00ce0fca019c01910461f7402d80bd0b5a19c41f986271d721c8c81440198032020402d80bd0012024480b811b00ba00e41fb862b0b2601ac0288099119a276425280328103016c048805d0012026404088b68123016c05e8047014e02443ff85250019024602d80090072029c2d685ff1e420ab4048405d80b602f40048047053a017405388290a3213743158649007217fc2c58717055a1ffc048c48f01c23ca440e405d8072016c05e8009202e0a741fb862b0b2601ac029805d133a257416c8539055a17fa02ec05b079e002405e829d07ee18ac2c9806b00a60144023901700ba17fc019c2ad0065017624689df015212940584033801204dc019405b809a209401089ad11a619ac023829d0122159c23589990dba2564252805d00820b7c07d40398072038a00cc04700820062023c05b013e011c492409f81ee159c49087ef10c200240f280891151016e48f892101ee1fbc7a286271d7222a443080250c32045c492405580de02d42a6401180aa027a006c7d30f8600343e6825f01b2018c7898f15006e004405d400d80b61f4c00687d10f9e04543eb85010166159c3e180c50b1a1b8206cc00d0fa21f0c1e187d280b71f4c02d800d0fa202cc2b68f5d0f8e099c3e1806313ba18ac324858b04321f1202dc7d30f961f0c1c987d700c641ca006c0630fa61f0c02387d704ca003406c90730f96099c02d87cf079e0f5479182e71c0503663e187cd0176036202dc35b008e1f5c3e18589013a0994839805b04ce1f2a006c00d0fae011e0078602801b1f4c03187c3001a036408f87cc801b1f0c08f87cd001a011c0f1411f8f863d7483987ca808f084401b81f1008e42e208bc2510171045613680b88127024c39e410790e2085c4a2406d854a0962017c4fb05ea3bac2a682eb05fa0bfc8008107205613ec036802e821f045424340b789f60122000c0e50002444c05b84370dfa042e8008271012902de2858d808003000437f4011802202da030c01100c1041e008826882070044192406d802201b207ec011022d034600880d081f300442d9401d8022007207bc01102bd03b6008827281c7004410240e1802207d206fc01106fd035e00886d081ab004414b40d3802207da067c01103f1033600886ec819300440db40c1802221f2006c011001902f600884048177004450740b5802220b2059c0110fa902c6008895a815f004443940a98022266a053c011104d026600888d4812300444d5408b8022202a043c01112e901f600888c280f700444bc407380e61ac427d821c80eb08cc1d440738d6213ec6c5406f80220ce2031c011071900ce00881fc805f00bc1a380f90e39007e00890191f3e002401980f3009e3e8408f801f02da0ce458890e1201e0c7a027c09521020002019c09500ea01cc80c80091f4213ec09a83e8803f08ac004400180be3bac0078009029a01bc0c085b5000210dc1818419003e0b54145811e803f05b4019804e800309f418d801f00c6169434f84ad0a82158c31e80011c72005c6a3817702ea1aec011822f050e1cc2031c06305920b0c5f7401f9a92065c70c801f0a662fe2037c4fb0b51018e5f282c71c1d017e27d80fc80ab0a441b68d1680331fbc02187cc80231144026805f00aa13ec0a4806308a2407c0648009003200442418235137619d438682fd06e9018e00c845100c6144c193406388a2072c004911280ab015402f806308a2016600486b080ab017c2bc844b020e075a016c04d0045000e011802d00aa065c0078dcd199e35a450d8d2d0006350c0c08b011b75015650d8d2d049635a47b582e71b8637142e18d43006b06042d4402d82c2008e1af901900f9008601a809d004600841ca802d017209442b9808700aa004403d805900dd01ee4288893112222141d583c31e810166008838d09ea40e408f80b90ae603ac57283b9067205cc1878a0f224101568008035804600841ca8573069a) (q (ReplayFast.packedGroup 6 0x272003c005000608a4000816b09f200cc01684c704c21724047834a800b13ec001c00f000602140174003801e001c00780050002008400a85a909ee02dc0068003002205b401180490592176c00d801d20b2011c005807480230004010814d02d2004474a85f10b82004c02c8af30049004e0088015031a060400c400f801e004c01c804f0432099c7ed80f30af6113c01480271436007c029823d02220bdc022834b013a02da009c00f0432099c00080131436007c11e8a250412194c32e90190bb6012c00e4013801e086413386b702da42047d08012801f16a4007800b018200dc19980291436007c0c080528053010c0b6806f0061002e02b800b1f420152007c02b02da007c0078a24803f0004016801f00a1003e104802b02da113c2249019001e0004039802906be00f416480410a9a13dc2ed82f903d200fa015c03b02d200ac01b80c1014a07ea028c221009100fe01f803d011a0142005d0b90015000e001824080b306a400540578762002a029c4a3001501460c580d68097000c37a404980064152023c18b0191010e7d2800a8083000c886403f831607fa01ec18b017500e607a800a8067000c834402d8006416a013c13d001500960018cd08043000c667401b8006335200cc003195100560018cb08023000c64f400d99be000e00880090006005400f837a8007003400a800300d2057406e400d8022003200bc0410019004600b8015039e00440174017802a04241ca814d002a000400c801f0036005c343401b802a000c35d82b106b63c0c11d40178002006400f814d002a005c15882c909be0d6c17c809b00f2149a00bc019030200041ca814d002a1a8c0b3801705f20bb439581d8802f005400f86a3002e06041dd86d905ce184c07c840d0016147469a818d1a990066000814d002a000c00883df20c2009c13c82c903ba312417c8c42802b000400a80090032132400f8d7303de362a00ac02106b6005400c8f8709f6006a010d019029a006415885de803707b463540158032005400c814d02fa006c03b80c70b7a026c2fb8070803707843898df68033406400d8019000601cc01082b1029a0022010c24301d60b2417c8ae48033006436b801b0012059c36b839503021b6417c82e7071603ac07c870301fa07fa00dc4fb0033006400d802105f20a4400282790c69008600d800306be0b242a6401b85220d9c57b4019829a0162008c1f306c1000e0b08fa12072003c149800d0d0a0a4c1488005017e16f42fb801b02d20a4c01d829100221d14001401180760124148801103aa000c262862e801b002401080f7001a24f42b68032801b0034012803f009a006401080f70ace00cc456802d0422089c0e0890b01f6028413380830d1624542cc85d9052900b60068025007e00b2019c02501a6013400c800d01fe0b6c0f2805304220214005810301ca012c08285db03ce018434e40258032034c01087f90fea1f6483987ed04ce04a200cc009004200940a88019001a034c2e9402581a603dc00c800d0ade0094396803f021d0096006821f0031008600681150032087c07b9099001200842178f48804300843fa400d804a03dc0068865066a045443488491eca41cc42f8f5d1da2002a012c01910ca003407b8021032a093a005c033004a00e43ff80b1066a15b408d800b04a221b401e895d116e0f3c12a403d804a00e401087fe8073002c133803c801700e400582190066010c012886d004a1ffc058833520ea22da021c025008e02e44ae40338072002c0128959007a099c10c4025804a003c0198213008601441e083c311890146012800f0066084c021805100ae017446288bf0796044c79280cb00b6183445e405d804a003c01982130086014402b9155079a25cc0898f250196016c306896c80a320341e787da8087009400780330426015c197811d22a618c42f68043101a3f3c0064043804a015c00780330426438c7a0403380ae0094197800f0ade0a040288043017215cc01082510fb6030c049811307ae201c0c989dd0786189478985d903a2364a012c057101206d408c828100ba438c78f85e90c92179431d805f0ade230419980250066044a012c06300a20a0402e90e31012015c29f8961118206d408c8f1f0bd616ac02f8f2512de009443840639182015c40481b502320a0402e90e31e3e178c2ec805f0ade00e40058503052a030c4a284e704520acc07489d710e1017e140897700bb0084404405b80ae22e48aa896280af0a040458057004201ea02bc087015e15ac02d808a808700f4028804312ba094c01e804312ba035c78d85eb0c5a12c403d404380a2010c02b808a808700f4028805d008629bc45b405d80a21f6c197907280b743047f04043866a095c0da8f4e807b014401e811510ea02bc006887114de212a01ec03d008600e400586e712ed010e01e80390016016c02182510431016e01c800b0dce01ea021c03d022a15b401c800b101a0cd47f0803f1fb6189c46280f11d72186404490ab12e61714089817f014625b201ec05100b6159c01c800b021a00f446087db066a0864128831302263d1431486250c5616742ec859300860e8445e803f0e9e028c2e281d11fce039c03240438072002c1158007042e148c459403d80a2016c2b38039001608ac0218fdb01de03c404b8089022600bc08381350372) (ReplayFast.packedGroup 0 0x8009002e013401a400180060014003800102d61124016809504e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22020 : (runProg 6 (evenMask 217) (s22020,get4 s22020 0) p22020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h70 h76 h82 h86 h88 h90 h100 h102 h112 h116 h122 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u86 (R u70 Z283 70) 86) 102)
  have u72 := (R u102 (R u86 (R u70 Z289 70) 86) 102)
  have u66 := (R u102 (R u86 (R u70 Z292 70) 86) 102)
  have u78 := (R u102 (R u86 (R u70 Z293 70) 86) 102)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22020 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4805 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1369,Z6023,Z1369,Z1369⟩,⟨(R u113 Z2527 113),Z6870,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3661,Z7708,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z450 65),(R Z4995 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1606,(R (R Z6231 u82 82) u122 122),Z1606,Z1606⟩,⟨(R u86 Z2794 86),(R Z7151 u122 122),(R u86 Z2794 86),(R u86 Z2794 86)⟩,(R Z3992 u72 72)⟩,⟨⟨(R u79 Z751 79),Z5221,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R u70 Z1970 70) 102),Z6556,(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u63 Z3127 63),(R Z7272 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4204⟩,⟨⟨(R u86 (R u70 Z1110 70) 86),Z5605,(R u86 (R u70 Z1110 70) 86),(R u86 (R u70 Z1110 70) 86)⟩,⟨Z2180,(R (R Z6750 u82 82) u88 88),Z2180,Z2180⟩,⟨Z3321,(R (R Z7534 u44 44) u88 88),Z3321,Z3321⟩,Z4542⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4853 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1408 26),Z6131,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2549 49),(R Z7054 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3746,(R Z7758 u122 122),Z3746,Z3746⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5053 u76 76) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6354 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2849 127),(R Z7177 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4038 u72 72)⟩,⟨⟨Z811,(R Z5264 u112 112),Z811,Z811⟩,⟨Z2030,Z6608,Z2030,Z2030⟩,⟨Z3196,(R Z7313 u88 88),Z3196,Z3196⟩,Z4320⟩,⟨⟨Z1181,Z5735,Z1181,Z1181⟩,⟨(R u124 Z2271 124),(R Z6774 u44 44),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3437,(R Z7592 u44 44),Z3437,Z3437⟩,(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4897 u72 72),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1482,(R Z6168 u122 122),Z1482,Z1482⟩,⟨(R u113 Z2635 113),Z7097,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3813,(R (R Z7790 u44 44) u122 122),Z3813,Z3813⟩⟩,⟨⟨Z618,(R (R Z5098 u78 78) u112 112),Z618,Z618⟩,⟨Z1817,(R Z6430 u44 44),Z1817,Z1817⟩,⟨(R u49 Z2920 49),(R Z7216 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4098 u76 76)⟩,⟨⟨Z960,Z5432,Z960,Z960⟩,⟨Z2108,(R Z6655 u44 44),Z2108,Z2108⟩,⟨(R u63 Z3237 63),(R Z7422 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4444⟩,⟨⟨Z1280,(R Z5843 u112 112),Z1280,Z1280⟩,⟨Z2351,(R Z6813 u44 44),Z2351,Z2351⟩,⟨Z3498,(R Z7642 u122 122),Z3498,Z3498⟩,Z4728⟩⟩,⟨⟨⟨Z359,(R Z4926 u76 76),Z359,Z359⟩,⟨(R u26 Z1513 26),(R Z6199 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2739 113),Z7118,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3875,(R (R Z7836 u44 44) u122 122),Z3875,Z3875⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5174 u78 78) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1951 102),(R Z6491 u122 122),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7238 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R Z4146 u78 78)⟩,⟨⟨Z987,(R Z5484 u112 112),Z987,Z987⟩,⟨Z2143,(R Z6698 u122 122),Z2143,Z2143⟩,⟨(R u127 Z3261 127),(R Z7494 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4496⟩,⟨⟨(R u26 Z1299 26),Z5959,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6841,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3613,(R Z7673 u44 44),Z3613,Z3613⟩,(R (R Z4763 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4809 u72 72) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1389,(R Z6028 u122 122),Z1389,Z1389⟩,⟨(R u113 Z2531 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3682,(R (R Z7726 u44 44) u122 122),Z3682,Z3682⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z5008 u76 76) u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1631,(R Z6276 u44 44),Z1631,Z1631⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z7157 u122 122),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,(R Z4004 u72 72)⟩,⟨⟨(R u79 Z757 79),Z5241,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2001,(R Z6567 u122 122),Z2001,Z2001⟩,⟨(R u127 Z3152 127),(R (R Z7277 u82 82) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4212⟩,⟨⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5637,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R Z2187 u122 122),(R Z6754 u82 82),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3326,(R (R Z7557 u44 44) u88 88),Z3326,Z3326⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4858 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u124 Z1429 124),Z6140,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7067 u122 122),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3760,Z7764,Z3760,Z3760⟩⟩,⟨⟨(R u79 Z551 79),(R Z5062 u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1755 102),(R (R Z6383 u44 44) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2859,(R Z7190 u82 82),Z2859,Z2859⟩,(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5288 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2038,Z6623,Z2038,Z2038⟩,⟨Z3201,(R Z7331 u122 122),Z3201,Z3201⟩,Z4348⟩,⟨⟨Z1190,Z5746,Z1190,Z1190⟩,⟨Z2319,Z6786,Z2319,Z2319⟩,⟨Z3455,(R Z7604 u122 122),Z3455,Z3455⟩,(R Z4678 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u100 100),(R (R Z4904 u76 76) u78 78),(R (R (R Z190 u66 66) u72 72) u100 100),(R (R (R Z190 u66 66) u72 72) u100 100)⟩,⟨Z1495,(R Z6174 u82 82),Z1495,Z1495⟩,⟨(R u124 (R u116 Z2682 116) 124),Z7103,(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩,⟨Z3823,(R Z7802 u122 122),Z3823,Z3823⟩⟩,⟨⟨(R u79 Z656 79),(R Z5120 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1831 36),(R Z6448 u122 122),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2953 113),(R Z7223 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨Z967,Z5443,Z967,Z967⟩,⟨Z2115,Z6667,Z2115,Z2115⟩,⟨(R u127 Z3249 127),Z7446,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4456 u112 112)⟩,⟨⟨(R Z1286 u90 90),Z5851,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2358,Z6820,Z2358,Z2358⟩,⟨Z3517,Z7646,Z3517,Z3517⟩,(R (R Z4738 u72 72) u76 76)⟩⟩,⟨⟨⟨(R Z377 u6 6),(R Z4936 u76 76),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1530,(R Z6208 u82 82),Z1530,Z1530⟩,⟨Z2753,Z7122,Z2753,Z2753⟩,Z3881⟩,⟨⟨(R u15 Z735 15),(R (R Z5183 u78 78) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1956 102),Z6527,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z3056 127),(R (R Z7247 u82 82) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4168 u78 78)⟩,⟨⟨(R u116 Z1006 116),Z5493,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2153,Z6732,Z2153,Z2153⟩,⟨(R u63 Z3267 63),(R Z7502 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4504⟩,⟨⟨(R u26 Z1303 26),(R Z5974 u88 88),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6847 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3617,(R (R Z7681 u44 44) u122 122),Z3617,Z3617⟩,(R Z4769 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4831 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1394,Z6108,Z1394,Z1394⟩,⟨(R u113 Z2535 113),(R Z7043 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3697,Z7739,Z3697,Z3697⟩⟩,⟨⟨Z477,(R Z5037 u76 76),Z477,Z477⟩,⟨(R Z1657 u88 88),(R Z6292 u122 122),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2815 63),(R Z7163 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4020 u72 72)⟩,⟨⟨(R u15 Z762 15),Z5247,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2015,(R Z6583 u44 44),Z2015,Z2015⟩,⟨(R u127 Z3163 127),(R (R Z7285 u44 44) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4236⟩,⟨⟨Z1142,(R Z5659 u112 112),Z1142,Z1142⟩,⟨Z2218,(R Z6760 u82 82),Z2218,Z2218⟩,⟨Z3394,Z7571,Z3394,Z3394⟩,(R Z4634 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4882 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1452,(R Z6150 u44 44),Z1452,Z1452⟩,⟨(R u49 Z2610 49),(R Z7083 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3764,(R Z7771 u44 44),Z3764,Z3764⟩⟩,⟨⟨Z568,(R Z5072 u78 78),Z568,Z568⟩,⟨(R u36 Z1772 36),Z6402,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2883,(R (R Z7203 u82 82) u88 88),Z2883,Z2883⟩,(R Z4064 u76 76)⟩,⟨⟨Z917,(R Z5294 u112 112),Z917,Z917⟩,⟨(R u36 Z2048 36),Z6632,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z3224 u122 122),Z7349,(R Z3224 u122 122),(R Z3224 u122 122)⟩,Z4358⟩,⟨⟨Z1200,(R Z5819 u112 112),Z1200,Z1200⟩,⟨Z2340,(R Z6796 u88 88),Z2340,Z2340⟩,⟨Z3462,(R Z7622 u122 122),Z3462,Z3462⟩,(R Z4696 u112 112)⟩⟩,⟨⟨⟨Z300,(R (R Z4914 u76 76) u78 78),Z300,Z300⟩,⟨Z1500,(R Z6184 u82 82),Z1500,Z1500⟩,⟨(R u124 (R u116 Z2691 116) 124),Z7109,(R u124 (R u116 Z2691 116) 124),(R u124 (R u116 Z2691 116) 124)⟩,⟨Z3832,Z7821,Z3832,Z3832⟩⟩,⟨⟨Z690,(R Z5143 u78 78),Z690,Z690⟩,⟨(R Z1892 u38 38),Z6464,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2961 u122 122),(R Z7229 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩,(R Z4120 u76 76)⟩,⟨⟨Z972,Z5453,Z972,Z972⟩,⟨Z2130,(R Z6675 u44 44),Z2130,Z2130⟩,⟨(R u127 Z3253 127),Z7461,(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4468⟩,⟨⟨(R u26 Z1291 26),(R Z5859 u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2367,Z6827,Z2367,Z2367⟩,⟨Z3539,Z7653,Z3539,Z3539⟩,(R (R Z4746 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z4962 u76 76) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6215 u44 44) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7127 u122 122),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,(R Z3959 u112 112)⟩,⟨⟨(R u79 Z743 79),(R (R Z5189 u78 78) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1961 102),Z6539,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z3063 127),(R (R Z7252 u44 44) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4176 u78 78) u112 112)⟩,⟨⟨Z1037,Z5500,Z1037,Z1037⟩,⟨Z2163,Z6736,Z2163,Z2163⟩,⟨(R u63 Z3274 63),(R (R Z7511 u88 88) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4524⟩,⟨⟨(R u26 Z1307 26),Z5990,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2476 u44 44),(R Z6855 u122 122),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3632,Z7688,Z3632,Z3632⟩,(R Z4776 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4842 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1400,Z6120,Z1400,Z1400⟩,⟨Z2541,(R (R Z7048 u44 44) u82 82),Z2541,Z2541⟩,⟨Z3735,Z7752,Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R Z5046 u76 76),(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6332 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2840 127),(R Z7172 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4030 u72 72)⟩,⟨⟨(R u15 Z766 15),Z5260,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2025,(R Z6598 u122 122),Z2025,Z2025⟩,⟨Z3175,(R Z7307 u88 88),Z3175,Z3175⟩,Z4244⟩,⟨⟨(R Z1176 u88 88),(R Z5728 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2237,Z6768,Z2237,Z2237⟩,⟨Z3432,Z7581,Z3432,Z3432⟩,Z4646⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4890 u72 72) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1470,Z6163,Z1470,Z1470⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z7090 u44 44) u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3773,Z7780,Z3773,Z3773⟩⟩,⟨⟨(R Z588 u44 44),(R Z5094 u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1812 u100 100),Z6412,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 Z2897 116),(R (R Z7208 u82 82) u88 88),(R u116 Z2897 116),(R u116 Z2897 116)⟩,(R Z4080 u76 76)⟩,⟨⟨Z941,Z5304,Z941,Z941⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),Z6640,(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R Z3229 u122 122),Z7381,(R Z3229 u122 122),(R Z3229 u122 122)⟩,Z4426⟩,⟨⟨Z1235,Z5831,Z1235,Z1235⟩,⟨Z2345,(R (R Z6805 u88 88) u122 122),Z2345,Z2345⟩,⟨Z3488,(R Z7632 u122 122),Z3488,Z3488⟩,(R Z4712 u112 112)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R Z4920 u76 76) u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1506 26),(R Z6194 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2707 49),(R Z7113 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3861,Z7828,Z3861,Z3861⟩⟩,⟨⟨(R Z695 u6 6),(R Z5167 u78 78),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u102 Z1899 102),(R Z6474 u44 44),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u26 Z2984 26),(R (R Z7233 u44 44) u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z4138 u78 78)⟩,⟨⟨Z978,(R Z5460 u112 112),Z978,Z978⟩,⟨Z2135,(R (R Z6687 u44 44) u122 122),Z2135,Z2135⟩,⟨(R u127 Z3257 127),(R Z7473 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4484⟩,⟨⟨(R u26 Z1295 26),(R Z5870 u112 112),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u102 Z2382 102),Z6832,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3589,(R Z7662 u44 44),Z3589,Z3589⟩,(R (R Z4751 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4984 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6226 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u102 Z2787 102),(R Z7136 u122 122),(R u102 Z2787 102),(R u102 Z2787 102)⟩,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R u79 Z747 79),Z5211,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R u70 Z1965 70) 102),Z6548,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R u124 (R u116 Z3115 116) 124),(R (R Z7260 u44 44) u82 82),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩,(R Z4188 u78 78)⟩,⟨⟨(R u86 Z1051 86),Z5507,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2171,Z6741,Z2171,Z2171⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7524 u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩,Z4534⟩,⟨⟨Z1355,Z6008,Z1355,Z1355⟩,⟨(R u49 Z2510 49),Z6865,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3641,Z7698,Z3641,Z3641⟩,(R Z4783 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4806 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1376,Z6024,Z1376,Z1376⟩,⟨(R u113 Z2528 113),(R Z6876 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3665,Z7714,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4998 u76 76) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1627,(R (R Z6232 u82 82) u122 122),Z1627,Z1627⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z7153 u44 44),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u79 Z752 79),Z5235,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1971 102),Z6562,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u63 Z3128 63),(R (R Z7273 u44 44) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4206⟩,⟨⟨(R u86 Z1111 86),Z5632,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2183 u122 122),(R Z6751 u82 82),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3322,(R (R Z7538 u88 88) u122 122),Z3322,Z3322⟩,Z4544⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4854 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1411,Z6132,Z1411,Z1411⟩,⟨(R u49 Z2550 49),Z7055,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3756,(R Z7759 u44 44),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z519 15),(R Z5058 u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6356 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2850 127),(R Z7181 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4040 u72 72)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5265,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z2035 36),(R Z6612 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3197,(R (R Z7315 u44 44) u88 88),Z3197,Z3197⟩,Z4322⟩,⟨⟨Z1187,Z5740,Z1187,Z1187⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6775,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3451,Z7593,Z3451,Z3451⟩,(R Z4660 u112 112)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4898 u72 72) u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1491,(R Z6170 u82 82),Z1491,Z1491⟩,⟨(R u113 Z2636 113),Z7100,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3814,Z7792,Z3814,Z3814⟩⟩,⟨⟨(R u15 Z621 15),(R Z5099 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1819 36),(R Z6432 u44 44),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2926 49),(R Z7217 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4100 u76 76)⟩,⟨⟨Z964,Z5436,Z964,Z964⟩,⟨Z2110,(R Z6656 u44 44),Z2110,Z2110⟩,⟨(R u63 Z3238 63),Z7424,(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4448⟩,⟨⟨(R Z1282 u90 90),Z5846,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2352,(R Z6817 u122 122),Z2352,Z2352⟩,⟨Z3500,Z7643,Z3500,Z3500⟩,(R (R (R Z4733 u72 72) u76 76) u78 78)⟩⟩,⟨⟨⟨Z372,(R Z4930 u76 76),Z372,Z372⟩,⟨Z1516,(R Z6200 u82 82),Z1516,Z1516⟩,⟨(R u113 Z2744 113),Z7119,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3878,(R Z7839 u122 122),Z3878,Z3878⟩⟩,⟨⟨(R u15 Z728 15),(R Z5175 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1952 102),(R Z6492 u122 122),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7241 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,(R Z4148 u78 78)⟩,⟨⟨(R Z995 u52 52),Z5487,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2144,(R Z6711 u122 122),Z2144,Z2144⟩,⟨(R u127 Z3263 127),(R (R Z7496 u44 44) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4498 u112 112)⟩,⟨⟨(R u26 Z1300 26),(R Z5962 u82 82),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6843 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3614,(R Z7677 u122 122),Z3614,Z3614⟩,(R (R (R Z4764 u72 72) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4810 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1390,(R Z6102 u82 82),Z1390,Z1390⟩,⟨(R u113 Z2532 113),(R Z7040 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3683,(R Z7729 u122 122),Z3683,Z3683⟩⟩,⟨⟨Z472,(R Z5009 u76 76),Z472,Z472⟩,⟨Z1644,Z6280,Z1644,Z1644⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z7158 u44 44),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,(R Z4006 u72 72)⟩,⟨⟨(R u15 Z759 15),(R Z5243 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2002,(R Z6568 u122 122),Z2002,Z2002⟩,⟨(R u127 Z3153 127),(R (R Z7278 u44 44) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4224⟩,⟨⟨Z1129,(R Z5643 u112 112),Z1129,Z1129⟩,⟨(R Z2188 u122 122),(R Z6755 u82 82),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3327,(R (R (R Z7560 u44 44) u88 88) u122 122),Z3327,Z3327⟩,Z4628⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4878 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u124 Z1438 124),Z6143,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u113 Z2573 113),Z7071,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3761,(R Z7765 u122 122),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z555 79),(R Z5066 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z6388 u88 88),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2874,(R Z7191 u82 82),Z2874,Z2874⟩,(R Z4054 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5289,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2039,(R Z6627 u122 122),Z2039,Z2039⟩,⟨Z3203,Z7332,Z3203,Z3203⟩,Z4350⟩,⟨⟨Z1191,(R Z5747 u112 112),Z1191,Z1191⟩,⟨Z2329,(R Z6793 u88 88),Z2329,Z2329⟩,⟨Z3456,(R Z7611 u122 122),Z3456,Z3456⟩,(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R (R Z4906 u76 76) u78 78),(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨Z1496,(R Z6176 u82 82),Z1496,Z1496⟩,⟨(R u124 (R u116 Z2684 116) 124),(R Z7106 u122 122),(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3829,(R (R Z7811 u44 44) u122 122),Z3829,Z3829⟩⟩,⟨⟨(R u79 Z657 79),(R Z5135 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6454,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u113 Z2955 113),(R (R Z7226 u82 82) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4110 u76 76)⟩,⟨⟨Z969,Z5447,Z969,Z969⟩,⟨Z2116,Z6668,Z2116,Z2116⟩,⟨(R u127 Z3250 127),(R Z7448 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4458⟩,⟨⟨Z1287,(R Z5853 u112 112),Z1287,Z1287⟩,⟨Z2360,Z6821,Z2360,Z2360⟩,⟨Z3519,(R Z7647 u44 44),Z3519,Z3519⟩,(R (R Z4739 u72 72) u76 76)⟩⟩,⟨⟨⟨Z378,(R Z4954 u76 76),Z378,Z378⟩,⟨(R u86 Z1535 86),(R Z6210 u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2764,(R Z7123 u44 44),Z2764,Z2764⟩,Z3885⟩,⟨⟨(R u15 Z737 15),(R Z5184 u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6534,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u127 Z3057 127),(R Z7248 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4170 u78 78)⟩,⟨⟨(R u116 Z1016 116),Z5496,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2154,Z6733,Z2154,Z2154⟩,⟨(R u63 Z3268 63),(R Z7503 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4510⟩,⟨⟨(R u26 Z1304 26),Z5980,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6850,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3618,Z7683,Z3618,Z3618⟩,(R Z4771 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z4834 u72 72) u112 112),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u26 Z1395 26),Z6112,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2537 113),(R Z7044 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3703,(R Z7740 u122 122),Z3703,Z3703⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z5038 u76 76) u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1659,Z6300,Z1659,Z1659⟩,⟨(R u63 Z2826 63),(R Z7165 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4022 u72 72)⟩,⟨⟨(R u15 Z763 15),Z5251,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2016,(R Z6584 u44 44),Z2016,Z2016⟩,⟨(R u127 Z3164 127),(R (R (R Z7286 u44 44) u82 82) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4238 u112 112)⟩,⟨⟨Z1153,Z5660,Z1153,Z1153⟩,⟨Z2223,(R (R Z6763 u82 82) u122 122),Z2223,Z2223⟩,⟨Z3395,(R Z7573 u44 44),Z3395,Z3395⟩,(R Z4636 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4885 u72 72) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1464,(R Z6151 u44 44),Z1464,Z1464⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7084 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3765,Z7776,Z3765,Z3765⟩⟩,⟨⟨Z579,(R Z5089 u78 78),Z579,Z579⟩,⟨Z1791,Z6404,Z1791,Z1791⟩,⟨(R Z2884 u52 52),(R (R Z7204 u82 82) u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩,(R Z4072 u76 76)⟩,⟨⟨Z922,Z5295,Z922,Z922⟩,⟨(R u36 Z2049 36),(R Z6635 u44 44),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z3225 u122 122),(R Z7357 u44 44),(R Z3225 u122 122),(R Z3225 u122 122)⟩,Z4360⟩,⟨⟨Z1201,(R Z5824 u112 112),Z1201,Z1201⟩,⟨Z2342,(R Z6797 u88 88),Z2342,Z2342⟩,⟨Z3464,(R Z7625 u44 44),Z3464,Z3464⟩,Z4706⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z4916 u76 76) u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1501 26),(R Z6186 u82 82),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7110,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3842,(R Z7823 u44 44),Z3842,Z3842⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z5144 u78 78) u112 112),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1894 u38 38),Z6468,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2971,(R Z7230 u82 82),Z2971,Z2971⟩,(R Z4122 u78 78)⟩,⟨⟨Z973,Z5457,Z973,Z973⟩,⟨Z2131,(R Z6683 u44 44),Z2131,Z2131⟩,⟨(R u127 Z3254 127),(R Z7469 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4470⟩,⟨⟨(R u26 Z1292 26),(R Z5863 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2369 u38 38),(R Z6828 u122 122),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3546,(R Z7655 u44 44),Z3546,Z3546⟩,(R (R (R Z4747 u72 72) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4963 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6216 u44 44) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7131,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3971⟩,⟨⟨(R u79 Z744 79),(R Z5191 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1962 102),Z6542,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z7255 u82 82),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,(R Z4178 u78 78)⟩,⟨⟨(R Z1045 u22 22),Z5502,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2164,Z6737,Z2164,Z2164⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7517 u44 44) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩,Z4528⟩,⟨⟨(R u26 Z1308 26),Z5995,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2477 u44 44),(R Z6858 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3635,Z7690,Z3635,Z3635⟩,(R Z4777 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4846 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1402,Z6122,Z1402,Z1402⟩,⟨(R u49 Z2546 49),(R Z7049 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3739,(R Z7753 u122 122),Z3739,Z3739⟩⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R (R Z5047 u76 76) u112 112),(R (R (R Z510 u66 66) u78 78) u90 90),(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6343,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2841 127),(R (R Z7174 u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u15 Z767 15),Z5261,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2027,(R Z6599 u122 122),Z2027,Z2027⟩,⟨Z3177,(R Z7308 u88 88),Z3177,Z3177⟩,Z4250⟩,⟨⟨(R Z1177 u88 88),Z5729,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2238,Z6769,Z2238,Z2238⟩,⟨Z3433,(R Z7583 u44 44),Z3433,Z3433⟩,Z4648⟩⟩,⟨⟨⟨Z141,(R Z4891 u72 72),Z141,Z141⟩,⟨Z1471,Z6164,Z1471,Z1471⟩,⟨(R u113 Z2632 113),(R (R Z7094 u88 88) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3774,(R Z7781 u122 122),Z3774,Z3774⟩⟩,⟨⟨(R Z589 u44 44),(R Z5095 u78 78),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1813 u100 100),Z6416,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2902 116),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u116 Z2902 116),(R u116 Z2902 116)⟩,(R Z4092 u76 76)⟩,⟨⟨Z948,(R Z5307 u112 112),Z948,Z948⟩,⟨Z2083,Z6647,Z2083,Z2083⟩,⟨(R u63 Z3232 63),(R Z7400 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4428⟩,⟨⟨(R u26 Z1236 26),(R Z5832 u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2347,Z6806,Z2347,Z2347⟩,⟨Z3491,Z7633,Z3491,Z3491⟩,(R Z4718 u112 112)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z4922 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1507 26),(R Z6195 u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2719 49),Z7114,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3866,(R Z7829 u122 122),Z3866,Z3866⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z5168 u78 78) u112 112),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u102 Z1900 102),Z6479,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2986 u60 60),(R Z7234 u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩,(R Z4140 u78 78)⟩,⟨⟨Z981,Z5461,Z981,Z981⟩,⟨Z2136,(R (R Z6688 u44 44) u122 122),Z2136,Z2136⟩,⟨(R u127 Z3258 127),(R Z7489 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4486⟩,⟨⟨(R u26 Z1296 26),Z5915,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u102 Z2391 102),(R Z6834 u44 44),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3591,(R Z7666 u122 122),Z3591,Z3591⟩,(R (R Z4753 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z4987 u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6227 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u86 Z2788 86),(R Z7140 u44 44),(R u86 Z2788 86),(R u86 Z2788 86)⟩,(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R u79 Z748 79),Z5215,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R u70 Z1966 70) 102),(R Z6551 u44 44),(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨(R u124 (R u116 Z3117 116) 124),(R (R Z7264 u82 82) u122 122),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,Z4194⟩,⟨⟨(R u86 Z1053 86),Z5591,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2173,(R Z6743 u44 44),Z2173,Z2173⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7526 u44 44) u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩,Z4536⟩,⟨⟨Z1356,(R Z6011 u44 44),Z1356,Z1356⟩,⟨(R u49 Z2524 49),Z6867,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3642,(R Z7700 u44 44),Z3642,Z3642⟩,(R Z4800 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4807 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1382,(R Z6026 u122 122),Z1382,Z1382⟩,⟨(R u113 Z2529 113),(R (R Z6877 u44 44) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3670,Z7716,Z3670,Z3670⟩⟩,⟨⟨Z459,(R Z5005 u76 76),Z459,Z459⟩,⟨Z1629,Z6242,Z1629,Z1629⟩,⟨(R u102 Z2796 102),Z7154,(R u102 Z2796 102),(R u102 Z2796 102)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u79 Z754 79),Z5236,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,Z6563,Z1977,Z1977⟩,⟨(R u63 Z3140 63),(R Z7274 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4208⟩,⟨⟨(R u86 (R u70 Z1112 70) 86),(R Z5634 u112 112),(R u86 (R u70 Z1112 70) 86),(R u86 (R u70 Z1112 70) 86)⟩,⟨(R Z2185 u122 122),(R Z6752 u82 82),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3324,(R (R Z7547 u44 44) u88 88),Z3324,Z3324⟩,Z4550⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4855 u72 72) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1425,Z6135,Z1425,Z1425⟩,⟨(R u49 Z2551 49),Z7056,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3758,(R Z7761 u44 44),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z531 15),(R Z5060 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1712,(R Z6359 u88 88),Z1712,Z1712⟩,⟨(R u127 Z2852 127),(R (R Z7183 u44 44) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5267,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z2036 36),Z6615,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3199,(R (R Z7319 u88 88) u122 122),Z3199,Z3199⟩,Z4326⟩,⟨⟨Z1188,(R Z5743 u112 112),Z1188,Z1188⟩,⟨Z2300,Z6781,Z2300,Z2300⟩,⟨Z3452,(R Z7596 u122 122),Z3452,Z3452⟩,Z4664⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R (R Z4900 u72 72) u112 112),(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z1492,(R Z6171 u82 82),Z1492,Z1492⟩,⟨(R u124 (R u116 Z2678 116) 124),Z7101,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3816,(R Z7798 u44 44),Z3816,Z3816⟩⟩,⟨⟨(R u15 Z622 15),(R Z5101 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1822 36),Z6444,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2932 49),(R Z7220 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4104 u76 76)⟩,⟨⟨Z965,(R Z5439 u112 112),Z965,Z965⟩,⟨Z2112,Z6658,Z2112,Z2112⟩,⟨(R u63 Z3247 63),(R Z7429 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4450⟩,⟨⟨(R Z1283 u90 90),(R Z5847 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2354,Z6818,Z2354,Z2354⟩,⟨Z3510,Z7644,Z3510,Z3510⟩,(R (R Z4734 u72 72) u76 76)⟩⟩,⟨⟨⟨(R Z375 u6 6),(R (R Z4933 u76 76) u112 112),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u26 Z1519 26),(R Z6204 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2745 113),Z7120,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3879,(R (R Z7845 u44 44) u122 122),Z3879,Z3879⟩⟩,⟨⟨(R u15 Z731 15),(R Z5177 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1953 102),Z6494,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7243 u44 44) u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4158 u78 78)⟩,⟨⟨Z1004,(R Z5490 u112 112),Z1004,Z1004⟩,⟨Z2145,(R Z6712 u122 122),Z2145,Z2145⟩,⟨Z3264,(R (R Z7500 u88 88) u122 122),Z3264,Z3264⟩,(R Z4500 u112 112)⟩,⟨⟨(R u26 Z1301 26),(R Z5963 u82 82),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6844,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3615,(R Z7678 u44 44),Z3615,Z3615⟩,(R (R Z4765 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4812 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1392,(R Z6104 u82 82),Z1392,Z1392⟩,⟨(R u113 Z2533 113),(R Z7041 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3684,(R Z7736 u44 44),Z3684,Z3684⟩⟩,⟨⟨(R u26 Z475 26),(R Z5029 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1654 u88 88),Z6287,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2806,Z7159,Z2806,Z2806⟩,(R Z4008 u72 72)⟩,⟨⟨(R u15 Z760 15),Z5244,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2004,Z6579,Z2004,Z2004⟩,⟨(R u127 Z3154 127),(R (R Z7282 u82 82) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4232⟩,⟨⟨Z1130,(R Z5647 u112 112),Z1130,Z1130⟩,⟨(R Z2214 u44 44),(R Z6757 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3392,Z7567,Z3392,Z3392⟩,Z4630⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4879 u72 72) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6146,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2594,(R Z7081 u122 122),Z2594,Z2594⟩,⟨Z3762,(R Z7768 u122 122),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5069 u78 78) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1765,(R (R Z6398 u88 88) u122 122),Z1765,Z1765⟩,⟨Z2875,(R Z7195 u82 82),Z2875,Z2875⟩,(R Z4056 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5292,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2040,(R Z6628 u122 122),Z2040,Z2040⟩,⟨Z3213,Z7333,Z3213,Z3213⟩,(R Z4354 u112 112)⟩,⟨⟨Z1192,(R Z5749 u112 112),Z1192,Z1192⟩,⟨Z2338,(R Z6794 u88 88),Z2338,Z2338⟩,⟨Z3458,(R Z7613 u44 44),Z3458,Z3458⟩,Z4684⟩⟩,⟨⟨⟨(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100),(R (R Z4908 u76 76) u78 78),(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100),(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100)⟩,⟨Z1497,(R (R Z6178 u82 82) u88 88),Z1497,Z1497⟩,⟨(R u116 Z2686 116),Z7107,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3830,(R Z7818 u44 44),Z3830,Z3830⟩⟩,⟨⟨(R u79 Z660 79),(R Z5140 u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,Z6456,Z1871,Z1871⟩,⟨(R u113 Z2956 113),(R Z7227 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4112 u76 76)⟩,⟨⟨Z970,(R Z5450 u112 112),Z970,Z970⟩,⟨Z2121,(R Z6670 u122 122),Z2121,Z2121⟩,⟨(R u127 Z3251 127),(R Z7452 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4460⟩,⟨⟨(R u26 Z1289 26),Z5856,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2361,Z6822,Z2361,Z2361⟩,⟨Z3525,Z7650,Z3525,Z3525⟩,(R (R Z4740 u72 72) u76 76)⟩⟩,⟨⟨⟨(R Z379 u6 6),(R Z4955 u76 76),(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u86 Z1541 86),(R Z6212 u82 82),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2774 u38 38),Z7124,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3930⟩,⟨⟨(R u15 Z741 15),(R Z5186 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z6536,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u127 Z3061 127),(R Z7250 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4172 u78 78)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z5498,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2155,(R Z6734 u88 88),Z2155,Z2155⟩,⟨(R u63 Z3272 63),(R Z7505 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4512⟩,⟨⟨(R u26 Z1305 26),Z5982,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6851 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3619,(R Z7684 u122 122),Z3619,Z3619⟩,(R Z4772 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4835 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1396 26),(R Z6114 u88 88),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2539 113),(R Z7046 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3719,(R Z7749 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R Z5039 u76 76),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6310,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2834 127),(R (R Z7166 u44 44) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4024 u72 72)⟩,⟨⟨(R u15 Z764 15),(R Z5254 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2022,Z6588,Z2022,Z2022⟩,⟨(R u127 Z3165 127),(R (R Z7289 u82 82) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4240 u112 112)⟩,⟨⟨Z1154,Z5690,Z1154,Z1154⟩,⟨Z2229,(R Z6765 u88 88),Z2229,Z2229⟩,⟨Z3397,Z7574,Z3397,Z3397⟩,Z4638⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4886 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1465,(R Z6152 u44 44),Z1465,Z1465⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7085 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3769,(R Z7777 u44 44),Z3769,Z3769⟩⟩,⟨⟨Z586,(R Z5090 u78 78),Z586,Z586⟩,⟨Z1808,Z6410,Z1808,Z1808⟩,⟨(R u116 Z2886 116),(R (R Z7205 u82 82) u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩,(R Z4076 u76 76)⟩,⟨⟨Z938,Z5297,Z938,Z938⟩,⟨Z2050,(R Z6636 u44 44),Z2050,Z2050⟩,⟨Z3227,(R Z7361 u122 122),Z3227,Z3227⟩,Z4366⟩,⟨⟨Z1202,Z5827,Z1202,Z1202⟩,⟨Z2343,(R Z6799 u88 88),Z2343,Z2343⟩,⟨Z3465,(R (R Z7626 u44 44) u122 122),Z3465,Z3465⟩,Z4708⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R (R Z4917 u76 76) u78 78) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1503,(R Z6188 u82 82),Z1503,Z1503⟩,⟨Z2700,Z7111,Z2700,Z2700⟩,⟨Z3847,(R Z7825 u44 44),Z3847,Z3847⟩⟩,⟨⟨(R Z693 u6 6),(R Z5145 u78 78),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z1896 u38 38),Z6471,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u26 Z2972 26),(R Z7231 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩,(R Z4124 u78 78)⟩,⟨⟨Z975,Z5458,Z975,Z975⟩,⟨Z2133,(R Z6684 u44 44),Z2133,Z2133⟩,⟨(R u127 Z3255 127),Z7470,(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4472⟩,⟨⟨(R u26 Z1293 26),(R Z5865 u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u102 Z2379 102),Z6829,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3572,Z7658,Z3572,Z3572⟩,(R (R Z4748 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z4965 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6219 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7132 u44 44),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R u79 Z745 79),Z5209,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 (R u70 Z1963 70) 102),Z6543,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R u124 (R u116 Z3106 116) 124),(R (R Z7256 u82 82) u122 122),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R Z4180 u78 78)⟩,⟨⟨(R Z1046 u22 22),(R Z5503 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2166,Z6738,Z2166,Z2166⟩,⟨(R u127 Z3292 127),(R (R Z7521 u88 88) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩,Z4530⟩,⟨⟨Z1341,Z6000,Z1341,Z1341⟩,⟨Z2478,Z6863,Z2478,Z2478⟩,⟨Z3637,(R Z7692 u44 44),Z3637,Z3637⟩,(R (R Z4780 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4851 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1405 26),Z6124,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2547 49),(R Z7051 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3742,(R Z7754 u44 44),Z3742,Z3742⟩⟩,⟨⟨(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90),(R Z5050 u76 76),(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90),(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6348 u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2846 127),(R Z7175 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R u15 Z768 15),Z5262,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2028,(R Z6600 u122 122),Z2028,Z2028⟩,⟨Z3194,(R Z7309 u88 88),Z3194,Z3194⟩,Z4252⟩,⟨⟨(R Z1179 u88 88),Z5731,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2240,Z6770,Z2240,Z2240⟩,⟨Z3434,Z7584,Z3434,Z3434⟩,Z4652⟩⟩,⟨⟨⟨Z158,(R (R Z4894 u72 72) u112 112),Z158,Z158⟩,⟨Z1478,(R Z6166 u122 122),Z1478,Z1478⟩,⟨(R u113 Z2633 113),Z7095,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3810,(R Z7782 u44 44),Z3810,Z3810⟩⟩,⟨⟨(R Z590 u44 44),(R Z5096 u78 78),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1814 u100 100),Z6420,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2909 u88 88),(R (R (R Z7214 u82 82) u88 88) u122 122),(R Z2909 u88 88),(R Z2909 u88 88)⟩,(R Z4094 u76 76)⟩,⟨⟨Z950,(R Z5309 u112 112),Z950,Z950⟩,⟨Z2084,(R Z6651 u122 122),Z2084,Z2084⟩,⟨(R u63 Z3233 63),(R Z7404 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4438⟩,⟨⟨(R u26 Z1241 26),(R Z5834 u112 112),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2348,Z6808,Z2348,Z2348⟩,⟨Z3495,Z7636,Z3495,Z3495⟩,(R Z4720 u112 112)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z4924 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1510,(R Z6196 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2727 113),Z7116,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3868,(R Z7832 u122 122),Z3868,Z3868⟩⟩,⟨⟨(R Z697 u6 6),(R Z5172 u78 78),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u102 Z1905 102),Z6488,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3018,(R Z7236 u82 82),Z3018,Z3018⟩,(R Z4142 u78 78)⟩,⟨⟨Z982,Z5463,Z982,Z982⟩,⟨Z2141,Z6695,Z2141,Z2141⟩,⟨(R u127 Z3259 127),(R Z7490 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4488⟩,⟨⟨(R u26 Z1297 26),(R Z5935 u44 44),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R Z2397 u78 78) u112 112),Z6835,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3593,(R Z7668 u44 44),Z3593,Z3593⟩,(R (R Z4757 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z4988 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6228 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7141,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,(R Z3982 u72 72)⟩,⟨⟨(R u79 Z749 79),(R Z5218 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6554,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u124 (R Z3120 u122 122) 124),(R Z7265 u82 82),(R u124 (R Z3120 u122 122) 124),(R u124 (R Z3120 u122 122) 124)⟩,Z4196⟩,⟨⟨(R u86 Z1058 86),Z5601,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2175,(R Z6747 u122 122),Z2175,Z2175⟩,⟨(R u127 Z3299 127),(R (R Z7530 u88 88) u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩,(R Z4538 u112 112)⟩,⟨⟨Z1357,Z6015,Z1357,Z1357⟩,⟨(R u113 Z2525 113),(R Z6868 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3654,Z7701,Z3654,Z3654⟩,(R Z4801 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4808 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1388,(R Z6027 u122 122),Z1388,Z1388⟩,⟨(R u113 Z2530 113),(R Z6880 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3680,(R Z7717 u122 122),Z3680,Z3680⟩⟩,⟨⟨(R u26 Z465 26),(R Z5007 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1630,Z6244,Z1630,Z1630⟩,⟨(R u86 Z2797 86),Z7156,(R u86 Z2797 86),(R u86 Z2797 86)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u79 Z755 79),Z5240,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1978,(R Z6566 u122 122),Z1978,Z1978⟩,⟨(R u127 Z3151 127),(R Z7276 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4210⟩,⟨⟨(R u86 (R u70 Z1122 70) 86),Z5635,(R u86 (R u70 Z1122 70) 86),(R u86 (R u70 Z1122 70) 86)⟩,⟨(R Z2186 u122 122),(R Z6753 u82 82),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3325,(R (R Z7551 u88 88) u122 122),Z3325,Z3325⟩,Z4552⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4856 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u124 Z1427 124),Z6136,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7057,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3759,(R (R Z7762 u44 44) u122 122),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z550 79),(R Z5061 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1737 u38 38),(R Z6362 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2855,(R Z7184 u82 82),Z2855,Z2855⟩,(R Z4048 u72 72)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5285,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z2037 36),Z6616,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3200,Z7321,Z3200,Z3200⟩,Z4328⟩,⟨⟨Z1189,Z5744,Z1189,Z1189⟩,⟨Z2318,Z6783,Z2318,Z2318⟩,⟨Z3454,(R Z7600 u44 44),Z3454,Z3454⟩,Z4672⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100),(R Z4902 u72 72),(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100),(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100)⟩,⟨Z1494,(R Z6172 u82 82),Z1494,Z1494⟩,⟨(R u116 Z2680 116),(R Z7102 u44 44),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3817,Z7801,Z3817,Z3817⟩⟩,⟨⟨(R u15 Z634 15),(R Z5116 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1825 36),(R Z6446 u122 122),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2952 113),(R (R Z7222 u44 44) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨Z966,Z5440,Z966,Z966⟩,⟨Z2113,Z6659,Z2113,Z2113⟩,⟨(R u127 Z3248 127),Z7445,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4454 u112 112)⟩,⟨⟨(R Z1285 u90 90),(R Z5849 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2355,Z6819,Z2355,Z2355⟩,⟨Z3512,Z7645,Z3512,Z3512⟩,(R (R Z4736 u72 72) u76 76)⟩⟩,⟨⟨⟨(R Z376 u6 6),(R Z4934 u76 76),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R u86 Z1528 86),(R Z6207 u82 82),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2750,Z7121,Z2750,Z2750⟩,⟨Z3880,(R (R Z7848 u44 44) u122 122),Z3880,Z3880⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5179 u78 78) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 (R u70 Z1954 70) 102),(R Z6516 u44 44),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7244 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R Z4160 u78 78)⟩,⟨⟨(R u116 Z1005 116),Z5491,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2146,(R Z6731 u82 82),Z2146,Z2146⟩,⟨(R u63 Z3266 63),(R Z7501 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4502⟩,⟨⟨(R u26 Z1302 26),Z5972,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6846,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3616,(R Z7680 u44 44),Z3616,Z3616⟩,(R (R Z4767 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4827 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1393,Z6106,Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R Z7042 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3686,Z7737,Z3686,Z3686⟩⟩,⟨⟨(R u26 Z476 26),(R Z5035 u76 76),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R Z1656 u88 88),(R Z6290 u122 122),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2814 63),(R Z7162 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4018 u72 72)⟩,⟨⟨(R u15 Z761 15),Z5246,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2009,Z6580,Z2009,Z2009⟩,⟨(R u127 Z3162 127),(R (R Z7283 u44 44) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4234⟩,⟨⟨Z1135,Z5658,Z1135,Z1135⟩,⟨Z2217,(R (R Z6759 u44 44) u82 82),Z2217,Z2217⟩,⟨Z3393,Z7569,Z3393,Z3393⟩,Z4632⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4880 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1447,Z6148,Z1447,Z1447⟩,⟨(R u49 Z2608 49),(R Z7082 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3763,Z7769,Z3763,Z3763⟩⟩,⟨⟨(R u79 Z557 79),(R Z5070 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1770 36),(R (R Z6399 u88 88) u122 122),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2880 u52 52),(R (R Z7202 u82 82) u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩,(R Z4062 u76 76)⟩,⟨⟨(R Z887 u22 22),Z5293,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u36 Z2047 36),Z6631,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3219,(R Z7338 u44 44),Z3219,Z3219⟩,(R Z4356 u112 112)⟩,⟨⟨Z1199,Z5751,Z1199,Z1199⟩,⟨Z2339,(R Z6795 u88 88),Z2339,Z2339⟩,⟨Z3460,(R Z7617 u122 122),Z3460,Z3460⟩,(R Z4694 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4910 u76 76) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1499,(R Z6182 u82 82),Z1499,Z1499⟩,⟨(R u124 (R u116 Z2688 116) 124),Z7108,(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩,⟨Z3831,Z7819,Z3831,Z3831⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z5141 u78 78),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1886,Z6460,Z1886,Z1886⟩,⟨(R u113 Z2958 113),(R Z7228 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4118 u76 76)⟩,⟨⟨Z971,Z5451,Z971,Z971⟩,⟨Z2125,(R Z6672 u122 122),Z2125,Z2125⟩,⟨(R u127 Z3252 127),Z7454,(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4466⟩,⟨⟨(R u26 Z1290 26),(R Z5857 u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2364,(R Z6824 u44 44),Z2364,Z2364⟩,⟨Z3536,(R Z7651 u122 122),Z3536,Z3536⟩,(R (R Z4744 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z4959 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1549 u78 78) u90 90),(R (R Z6214 u44 44) u82 82),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7126,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3931⟩,⟨⟨(R u79 Z742 79),(R (R Z5187 u78 78) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z6538,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u127 Z3062 127),(R Z7251 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4174 u78 78) u112 112)⟩,⟨⟨Z1023,(R Z5499 u112 112),Z1023,Z1023⟩,⟨Z2156,Z6735,Z2156,Z2156⟩,⟨(R u63 Z3273 63),(R (R Z7507 u44 44) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4522⟩,⟨⟨(R u26 Z1306 26),Z5984,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2475 u44 44),Z6852,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3620,(R Z7687 u122 122),Z3620,Z3620⟩,(R Z4773 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4838 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1397 26),Z6118,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2540 113),(R Z7047 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3733,Z7750,Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R Z5041 u76 76),(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6323,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2837 127),(R Z7169 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4028 u72 72)⟩,⟨⟨(R u15 Z765 15),Z5255,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2024,Z6595,Z2024,Z2024⟩,⟨(R u127 Z3166 127),(R (R Z7292 u82 82) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4242⟩,⟨⟨Z1168,Z5692,Z1168,Z1168⟩,⟨Z2236,Z6767,Z2236,Z2236⟩,⟨Z3399,(R Z7577 u122 122),Z3399,Z3399⟩,Z4640⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4888 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1468,Z6155,Z1468,Z1468⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7086 u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3771,Z7778,Z3771,Z3771⟩⟩,⟨⟨(R Z587 u44 44),(R Z5091 u78 78),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1809,Z6411,Z1809,Z1809⟩,⟨(R u116 Z2891 116),(R (R Z7206 u82 82) u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩,(R Z4078 u76 76)⟩,⟨⟨Z940,(R Z5303 u112 112),Z940,Z940⟩,⟨(R u102 Z2059 102),Z6639,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z3228 u122 122),(R Z7378 u44 44),(R Z3228 u122 122),(R Z3228 u122 122)⟩,Z4424⟩,⟨⟨(R Z1204 u22 22),(R Z5828 u112 112),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2344,(R (R Z6801 u44 44) u88 88),Z2344,Z2344⟩,⟨Z3467,(R Z7629 u122 122),Z3467,Z3467⟩,(R Z4710 u112 112)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z4918 u76 76) u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1504,(R Z6190 u82 82),Z1504,Z1504⟩,⟨(R u49 Z2706 49),Z7112,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3854,(R (R Z7826 u44 44) u122 122),Z3854,Z3854⟩⟩,⟨⟨Z694,(R Z5147 u78 78),Z694,Z694⟩,⟨Z1897,Z6472,Z1897,Z1897⟩,⟨(R u26 Z2983 26),(R Z7232 u82 82),(R u26 Z2983 26),(R u26 Z2983 26)⟩,(R Z4130 u78 78)⟩,⟨⟨Z976,Z5459,Z976,Z976⟩,⟨Z2134,(R (R Z6686 u44 44) u122 122),Z2134,Z2134⟩,⟨(R u127 Z3256 127),Z7472,(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4482⟩,⟨⟨(R u26 Z1294 26),Z5867,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2380,Z6830,Z2380,Z2380⟩,⟨Z3575,(R Z7659 u122 122),Z3575,Z3575⟩,(R (R Z4750 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4980 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6220 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2782 102),Z7133,(R u102 Z2782 102),(R u102 Z2782 102)⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R u79 Z746 79),Z5210,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1964 102),Z6547,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z7258 u82 82),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,(R Z4186 u78 78)⟩,⟨⟨(R Z1048 u22 22),(R Z5505 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2169,Z6739,Z2169,Z2169⟩,⟨(R u127 Z3294 127),(R Z7522 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩,Z4532⟩,⟨⟨Z1343,Z6007,Z1343,Z1343⟩,⟨(R Z2479 u44 44),(R Z6864 u44 44),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3639,(R Z7696 u122 122),Z3639,Z3639⟩,(R Z4781 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4852 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1406 26),Z6130,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2548 49),(R (R Z7052 u82 82) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3745,Z7755,Z3745,Z3745⟩⟩,⟨⟨Z512,(R (R Z5051 u76 76) u112 112),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6350 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2847 127),(R Z7176 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),Z5263,(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨Z2029,Z6603,Z2029,Z2029⟩,⟨Z3195,(R Z7310 u88 88),Z3195,Z3195⟩,Z4318⟩,⟨⟨(R Z1180 u88 88),(R Z5734 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,Z6772,Z2241,Z2241⟩,⟨Z3436,(R Z7587 u122 122),Z3436,Z3436⟩,Z4656⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4895 u72 72),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1480,(R Z6167 u122 122),Z1480,Z1480⟩,⟨(R u113 Z2634 113),Z7096,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3811,(R Z7789 u44 44),Z3811,Z3811⟩⟩,⟨⟨(R Z591 u44 44),(R Z5097 u78 78),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1815 u100 100),Z6424,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2912,(R Z7215 u82 82),Z2912,Z2912⟩,(R Z4096 u76 76)⟩,⟨⟨Z951,Z5311,Z951,Z951⟩,⟨Z2104,(R Z6652 u122 122),Z2104,Z2104⟩,⟨(R u63 Z3235 63),Z7412,(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4440⟩,⟨⟨Z1273,(R Z5839 u112 112),Z1273,Z1273⟩,⟨Z2349,Z6811,Z2349,Z2349⟩,⟨Z3496,(R Z7638 u44 44),Z3496,Z3496⟩,Z4726⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R Z4925 u76 76),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u26 Z1512 26),(R Z6198 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2731 113),(R Z7117 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3874,(R Z7833 u44 44),Z3874,Z3874⟩⟩,⟨⟨(R u15 Z726 15),(R Z5173 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1923 u69 69),(R Z6490 u122 122),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u63 Z3037 63),(R (R Z7237 u82 82) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4144 u78 78)⟩,⟨⟨Z984,Z5481,Z984,Z984⟩,⟨Z2142,Z6696,Z2142,Z2142⟩,⟨(R u127 Z3260 127),(R Z7491 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4494⟩,⟨⟨(R u26 Z1298 26),Z5939,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2401,(R Z6838 u122 122),Z2401,Z2401⟩,⟨Z3595,(R Z7672 u122 122),Z3595,Z3595⟩,(R (R Z4761 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z4991 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6230 u82 82) u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u102 Z2793 102),(R Z7144 u122 122),(R u102 Z2793 102),(R u102 Z2793 102)⟩,(R Z3984 u72 72)⟩,⟨⟨(R u79 Z750 79),Z5219,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z6555,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z3124,(R (R Z7267 u44 44) u82 82),Z3124,Z3124⟩,Z4202⟩,⟨⟨(R Z1075 u69 69),(R Z5604 u112 112),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2177,(R Z6748 u82 82),Z2177,Z2177⟩,⟨Z3318,(R Z7532 u88 88),Z3318,Z3318⟩,(R Z4540 u112 112)⟩,⟨⟨Z1364,Z6016,Z1364,Z1364⟩,⟨(R u113 Z2526 113),(R Z6869 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3656,Z7705,Z3656,Z3656⟩,(R Z4802 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22020 ok22020)
