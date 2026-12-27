import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s23515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 6509830169) (lf 9298140881439586730008) (lf 6509830169) (lf 6509830169)) (node (lf 990906280788394124) (lf 846770192662364202) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16980517101) (lf 6789167522324991524902) (lf 16980517101) (lf 16980517101))) (node (node (lf 684626317392527492) (lf 92361929850915) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129204361715851) (lf 9297942731852075089960) (lf 129204361715851) (lf 129204361715851)) (node (lf 990909030104334484) (lf 6567707497755597504520) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880279) (lf 8707800049377184710706) (lf 16577880279) (lf 16577880279))) (node (node (lf 1543675923) (lf 5756068777307456864272) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 1008926169741606956) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 8560262102494514708488) (lf 14832853149) (lf 14832853149)) (node (lf 8658034785) (lf 8560280156475442823248) (lf 8658034785) (lf 8658034785))) (node (node (lf 7969822190145161576596) (lf 8264979093723850162192) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1507488) (lf 16644735096) (lf 1507488) (lf 1507488)) (node (lf 1941733) (lf 8117504218126684389388) (lf 1941733) (lf 1941733)) (lf 3522875))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 1876137) (lf 10469343260) (lf 1876137) (lf 1876137)) (node (lf 8191291231262545068174) (lf 909830485197799484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 8707745999584586399782) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 360483) (lf 11476885643) (lf 11476885643)) (node (lf 3154468903) (lf 8855446054063609479208) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348761) (lf 8117315064743311228936) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905708339384) (lf 7748569360841078079544) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10182728842672787832836) (lf 85771570872336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639145) (lf 7600896323561772761134) (lf 12416639145) (lf 12416639145)) (node (lf 1827035) (lf 8707529812508821061644) (lf 1827035) (lf 1827035)) (lf 3195149)) (node (node (lf 14698111115) (lf 8265105194513416765456) (lf 14698111115) (lf 14698111115)) (node (lf 14295801989) (lf 8265105228598277226574) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 7453250299084138692628) (lf 1908841) (lf 1908841)) (lf 3162443))) (node (node (node (lf 1155205) (lf 13086588963) (lf 1155205) (lf 1155205)) (node (lf 100617059360903) (lf 100066027552796) (lf 100617059360903) (lf 100617059360903)) (node (lf 15101206673) (lf 936859779543466058) (lf 15101206673) (lf 15101206673)) (node (lf 132507124990184) (lf 7453367404769078444074) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1171471) (lf 138546787147820) (lf 1171471) (lf 1171471)) (node (lf 3154452497) (lf 116560446799916) (lf 3154452497) (lf 3154452497)) (node (lf 67626072694859) (lf 8560090965708674318344) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 8707773033276978577468) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 9297915697060171284496) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 8043744282121173909550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1013431976446263456) (lf 7231925394598193938444) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391773)) (node (node (lf 86322065875085) (lf 756688303235072024) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 9150666047623862812768) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 8560117993903508357140) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3293523))) (node (node (node (lf 13355835527) (lf 83567380365336) (lf 13355835527) (lf 13355835527)) (node (lf 12416524455) (lf 819747494782402600) (lf 12416524455) (lf 12416524455)) (node (lf 8043744303020015894674) (lf 1062977062656868447) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1126035163082014898) (lf 8560136024794692288562) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 9346855575561) (lf 13826023502) (lf 9346855575561) (lf 9346855575561)) (node (lf 12550824083) (lf 14630469676) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956382669815962) (lf 7453367386077380771848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104127525053) (lf 8117477227315245695044) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1253401) (lf 954858788178214928) (lf 1253401) (lf 1253401)) (node (lf 1548475) (lf 8855446061760190873654) (lf 1548475) (lf 1548475)) (node (lf 1892547) (lf 7748479264659274694668) (lf 1892547) (lf 1892547)) (lf 3211569)) (node (node (lf 86441664369572614215221262) (lf 6862972505321892069400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906463941) (lf 936825694683004940) (lf 15906463941) (lf 15906463941)) (node (lf 15772246187) (lf 8707745989688981749780) (lf 15772246187) (lf 15772246187)) (lf 3375457)))) (node (node (node (node (lf 548869) (lf 3260781) (lf 548869) (lf 548869)) (node (lf 1319069) (lf 756690502258327580) (lf 1319069) (lf 1319069)) (node (lf 1062970472298741900) (lf 1062942977796333610) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7584211023) (lf 8707664934791293583398) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 878304193193394216) (lf 1138699) (lf 1138699)) (node (lf 128655344099466) (lf 9297978760649094119464) (lf 128655344099466) (lf 128655344099466)) (node (lf 103367511432038939215052822) (lf 7674512142180183867400) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 8560262125584258891826) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422740499) (lf 6862873421732043227152) (lf 3422740499) (lf 3422740499)) (node (lf 1107986675685277862) (lf 1117015860944044076) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16980386013) (lf 6124985642184786214924) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 8560280160873489334360) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 113259361976336) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 138552827412566) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 8560235083095773691916) (lf 7047274567) (lf 7047274567)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 1008892084880769052) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 1044938474623066172) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 8117540261217354580006) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 14227439651) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 9298239969427482083368) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549291054346977304) (lf 6789167505832317108232) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8389615723) (lf 8707836081472738623544) (lf 8389615723) (lf 8389615723))) (node (node (lf 1243008891927830532) (lf 8855139796094808195088) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1515673) (lf 14228504622) (lf 1515673) (lf 1515673)) (node (lf 53332555800657) (lf 7231871351402665394188) (lf 53332555800657) (lf 53332555800657)) (lf 3326221)) (node (node (lf 15944730714125) (lf 8855446040869469945872) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834057990151) (lf 981902380738756694) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 8707628896098669903892) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293515))) (node (node (node (lf 1613957) (lf 756683906732064784) (lf 1613957) (lf 1613957)) (node (lf 1035923583082487942) (lf 14228357148) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1728595) (lf 1044946171204460618) (lf 1728595) (lf 1728595)) (node (lf 974963) (lf 8707746001783609655338) (lf 974963) (lf 974963))) (node (node (lf 5301723147) (lf 13087653934) (lf 5301723147) (lf 5301723147)) (node (lf 7583670313) (lf 1080963973643681836) (lf 7583670313) (lf 7583670313)) (node (lf 104576584825607806998102042) (lf 7969822176946659196936) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 8560226102284798001212) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 9664036880) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 9298140893534214635566) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 8560090967907697573900) (lf 876647) (lf 876647)) (lf 3359007)) (node (node (lf 88521223348365) (lf 783709901133545496) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328519691862294538) (lf 882780300131205128) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1925227) (lf 7453331363877431509012) (lf 1925227) (lf 1925227)) (lf 3211609))) (node (node (node (lf 7305658333200028598407) (lf 1080971123154092056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 981877083783659560) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510599237843) (lf 6567671468958578475016) (lf 121510599237843) (lf 121510599237843)) (node (lf 204517485248626) (lf 7674728338052042227762) (lf 204517485248626) (lf 204517485248626))) (node (node (lf 44531361882121) (lf 15033983072) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685090995) (lf 16912449580) (lf 12685090995) (lf 12685090995)) (node (lf 68725718605853) (lf 8560172030501967134728) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548160517701820) (lf 8707800059272789360708) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 48929945329673) (lf 9150368766067990708240) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548445) (lf 138550948364346) (lf 1548445) (lf 1548445)) (node (lf 1089999768121016514) (lf 8707709956493916209164) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3227955)) (node (node (lf 1826977) (lf 8855220865286147522584) (lf 1826977) (lf 1826977)) (node (lf 15906463885) (lf 1044912086343999500) (lf 15906463885) (lf 15906463885)) (node (lf 68726792478765) (lf 8117477200926966628372) (lf 68726792478765) (lf 68726792478765)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 92369446043676) (lf 15100813465) (lf 15100813465)) (node (lf 44535523106831) (lf 1062947375842582578) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 8707691956389057855526) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885804043) (lf 1080956277062393896) (lf 2885804043) (lf 2885804043)) (node (lf 7315234859) (lf 8855274917277769089064) (lf 7315234859) (lf 7315234859)) (node (lf 135804116164807) (lf 8559955857719852957704) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121032793) (lf 8707908135768241799218) (lf 8121032793) (lf 8121032793))) (node (node (lf 10403094675) (lf 8264825971336519286800) (lf 10403094675) (lf 10403094675)) (node (lf 31339772715033) (lf 1135043453861691436) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353181) (lf 6936642381429482881036) (lf 16980353181) (lf 16980353181)) (lf 3318163)) (node (node (lf 3959644171) (lf 131951059927056) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 136354475212896) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 8707854071681992327180) (lf 16577798375) (lf 16577798375)) (lf 3260741))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 6715398554930970476572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192721) (lf 909834883244310596) (lf 62128917192721) (lf 62128917192721)) (node (lf 8657969261) (lf 8707664936990316838954) (lf 8657969261) (lf 8657969261))) (node (node (lf 9887580933094851559428) (lf 123158389325868) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218677297294) (lf 116559909863468) (lf 96218677297294) (lf 96218677297294)) (node (lf 123709622509721) (lf 7748398197666958622728) (lf 123709622509721) (lf 123709622509721)) (node (lf 8255266875) (lf 7674728343549600366652) (lf 8255266875) (lf 8255266875))) (node (node (lf 14295408787) (lf 6420223621556246741008) (lf 14295408787) (lf 14295408787)) (node (lf 16711622809) (lf 138550143057966) (lf 16711622809) (lf 16711622809)) (node (lf 106390194929471084095471648) (lf 6789167508031340363788) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3277077)) (node (node (lf 33537319477269) (lf 9298239956233342550032) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027736550504384708614) (lf 1135026967092887642) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803303) (lf 7453286327881157722132) (lf 136905372803303) (lf 136905372803303)) (lf 3178833))) (node (node (node (lf 4764803079) (lf 837748699420712976) (lf 4764803079) (lf 4764803079)) (node (lf 3825541159) (lf 136349911810076) (lf 3825541159) (lf 3825541159)) (node (lf 12470512453668770955282) (lf 990906273606893648) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255332435) (lf 8117540263416377835562) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745239183) (lf 878304194132918326) (lf 11745239183) (lf 11745239183)) (node (lf 11216124825265393434640) (lf 116560715268140) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 121510733373595) (lf 7231970428395444469768) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389501021) (lf 8560262131081817030716) (lf 8389501021) (lf 8389501021))) (node (node (lf 12282175639) (lf 981863889644126224) (lf 12282175639) (lf 12282175639)) (node (lf 1126003273486385306) (lf 9150666020136072118318) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 876611) (lf 7748461250260765179916) (lf 876611) (lf 876611)) (lf 3522847)) (node (node (lf 6936696433977169445004) (lf 927825091356885016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14698504331) (lf 666609717040283660) (lf 14698504331) (lf 14698504331)) (node (lf 16040960235) (lf 8560136008302017871892) (lf 16040960235) (lf 16040960235)) (lf 3440987))) (node (node (node (lf 79790579942186610048679940) (lf 878301993364799516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160329) (lf 1134999473395957800) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510330785941) (lf 7453115184498247565320) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 8560172053591711318066) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520417976457) (lf 1008919579315667022) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515669) (lf 1117005965339246636) (lf 1515669) (lf 1515669)) (node (lf 1567320846287716380) (lf 8707773004689676255240) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056431) (lf 8117540278809540624454) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107210760) (lf 7600878292670588829712) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516155) (lf 117661569302606) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 8117450174931155845132) (lf 7047258181) (lf 7047258181)) (lf 3359031)) (node (node (lf 1237135) (lf 117657945423896) (lf 1237135) (lf 1237135)) (node (lf 15906611409) (lf 882786897200971796) (lf 15906611409) (lf 15906611409)) (node (lf 13429734148749317144620) (lf 8117504222524730900500) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 8855193845887406506012) (lf 319523) (lf 319523)) (node (lf 131405666967751) (lf 1044936275599548472) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194287) (lf 8117414160427787976742) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403029131) (lf 100059182366755) (lf 10403029131) (lf 10403029131)) (node (lf 7315365933) (lf 8265069178910537269288) (lf 7315365933) (lf 7315365933)) (node (lf 9076798002144061472918) (lf 6789149491433807593480) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456473) (lf 8707746009480191049784) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7748434236364146507923) (lf 6198808649475800924176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515703) (lf 8043600166933097791534) (lf 1515703) (lf 1515703)) (node (lf 778331) (lf 7748299120674179547148) (lf 778331) (lf 778331)) (lf 3260681)) (node (node (lf 12550643867) (lf 9298086833846011674640) (lf 12550643867) (lf 12550643867)) (node (lf 178125514752004) (lf 138555109113976) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040911015) (lf 8707610881700160389140) (lf 16040911015) (lf 16040911015)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 127005338443943) (lf 8264925057125391384604) (lf 127005338443943) (lf 127005338443943)) (node (lf 15101206735) (lf 1044942872669577284) (lf 15101206735) (lf 15101206735)) (node (lf 132507192107217) (lf 7231970447087142141994) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9887652997286160605188) (lf 136347495268387) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1071952929991475342) (lf 1135002771930857516) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1117015867454570648) (lf 7231925392399170682888) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980599003) (lf 8707755018878469062716) (lf 16980599003) (lf 16980599003))) (node (node (lf 117108525670533) (lf 7600815242275805528080) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 981901278676992046) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764496) (lf 7969759128750899150860) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408153)) (node (node (lf 51131384569877) (lf 85772107743256) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575865442498) (lf 1135043459767304312) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835899561) (lf 8117369114535909539860) (lf 136904835899561) (lf 136904835899561)) (lf 3293521))) (node (node (node (lf 9597689991) (lf 1008913528579162128) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 1135023664799907868) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361361107) (lf 990910671653404760) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 8560118010396182773810) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 13087752250) (lf 11745222791) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 1135009369000722476) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 8117414143935113560072) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 8707908141265799938108) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159239) (lf 1134986279256424464) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 14228570166) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 8707691942095406694412) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 8117414157133615890572) (lf 1008889885857513496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14832771275) (lf 846753702135431180) (lf 14832771275) (lf 14832771275)) (node (lf 16040943819) (lf 7674728321559367811092) (lf 16040943819) (lf 16040943819)) (lf 3277149))) (node (node (node (lf 92919001325703) (lf 963877533110681628) (lf 92919001325703) (lf 92919001325703)) (node (lf 90068884478223274941366282) (lf 7600842277067709333544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307415701) (lf 8117197971152999383048) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130803) (lf 7748569357542543196210) (lf 16712130803) (lf 16712130803))) (node (node (lf 936828446616682632) (lf 1080983770423492698) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772796967) (lf 136353669906476) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853205) (lf 8707800026287440527368) (lf 14832853205) (lf 14832853205)) (node (lf 8658067577) (lf 8560280153176907939914) (lf 8658067577) (lf 8658067577))) (node (node (lf 101715631349897) (lf 8855256889685120040976) (lf 101715631349897) (lf 101715631349897)) (node (lf 12617973920) (lf 136353267253326) (lf 12617973920) (lf 12617973920)) (node (lf 15906709733) (lf 8117477196528920117260) (lf 15906709733) (lf 15906709733)) (lf 3359035)) (node (node (lf 2214830105) (lf 138548666662936) (lf 2214830105) (lf 2214830105)) (node (lf 14832672909) (lf 1062930883168428052) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091627) (lf 8707836061681529323540) (lf 139104396091627) (lf 139104396091627)) (lf 3178857))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 6509830161) (lf 8855446045267516456984) (lf 6509830161) (lf 6509830161)) (node (lf 1062963874826322060) (lf 846770194809847850) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1135039063399416036) (lf 6936741474914936373286) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 756683911430455428) (lf 92363473387560) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102266259726474) (lf 100066832859176) (lf 102266259726474) (lf 102266259726474)) (node (lf 990910679573102740) (lf 6936642379230459625480) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16577880247) (lf 8560235103986494619698) (lf 16577880247) (lf 16577880247))) (node (node (lf 1812111379) (lf 6198790635077291409424) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 1117012562409111596) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 8707836055084459556872) (lf 15101305045) (lf 15101305045)) (node (lf 8657969249) (lf 8707854109065387671632) (lf 8657969249) (lf 8657969249))) (node (node (lf 7969822186296669536392) (lf 8855274904083629555728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1597507) (lf 119861129461846) (lf 1597507) (lf 1597507)) (node (lf 1876165) (lf 8560226075896518934540) (lf 1876165) (lf 1876165)) (lf 3244349))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 1876101) (lf 927827290380140572) (lf 1876101) (lf 1876101)) (node (lf 8781650092566125297806) (lf 936852082962071612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 8117477210822571278374) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 548908) (lf 13624369291) (lf 13624369291)) (node (lf 7449468967) (lf 9150593959243499175976) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 8560036922513145774088) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905708208312) (lf 7969930289725995352120) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1243008891927830546) (lf 954848892573417488) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 12416639129) (lf 8264979110216524578862) (lf 12416639129) (lf 12416639129)) (node (lf 1827031) (lf 6272640659568023879692) (lf 1827031) (lf 1827031)) (lf 3244301)) (node (node (lf 14698373275) (lf 9150548910053085855760) (lf 14698373275) (lf 14698373275)) (node (lf 1026937276495052932) (lf 9298122896727891165262) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642343) (lf 7674611227969055965204) (lf 66528037642343) (lf 66528037642343)) (lf 3195211))) (node (node (node (lf 13221601413) (lf 878285499884830736) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 954863187030097948) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174948497) (lf 945866978798223434) (lf 16174948497) (lf 16174948497)) (node (lf 132507124990160) (lf 7674728333653995716650) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1140973575) (lf 138551552344108) (lf 1140973575) (lf 1140973575)) (node (lf 7583686697) (lf 963870381587218476) (lf 7583686697) (lf 7583686697)) (node (lf 67626072629275) (lf 8707664918298619166728) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846250171) (lf 7748569363040101335100) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910035) (lf 783705503087034384) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648939) (lf 8265105211006091182126) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 7748434228663000907788) (lf 876645) (lf 876645)) (lf 3440925)) (node (node (lf 103914386186389) (lf 6420223625954293252120) (lf 103914386186389) (lf 103914386186389)) (node (lf 12175328519692063694914) (lf 9298240000213807661152) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117020816129425576) (lf 8707691946493453205524) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342675))) (node (node (node (lf 11208417415) (lf 107212584615960) (lf 11208417415) (lf 11208417415)) (node (lf 11342766217) (lf 837761893560320040) (lf 11342766217) (lf 11342766217)) (node (lf 8929188018558074372242) (lf 5460866824533992112136) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389599347) (lf 8707709977384637136946) (lf 8389599347) (lf 8389599347))) (node (node (lf 1140973581) (lf 1736899) (lf 1140973581) (lf 1140973581)) (node (lf 16308986035) (lf 15033172012) (lf 16308986035) (lf 16308986035)) (node (lf 1810525) (lf 7674728314962298044424) (lf 1810525) (lf 1810525)) (node (lf 139105000063196) (lf 8560199085085080240196) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 13745439023113) (lf 8043564121643404345360) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091067) (lf 9298239977124063477814) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 7969840193544191967244) (lf 1990891) (lf 1990891)) (lf 3244337)) (node (node (lf 1319067) (lf 95667712540696) (lf 1319067) (lf 1319067)) (node (lf 13624713357) (lf 945832893937762316) (lf 13624713357) (lf 13624713357)) (node (lf 9224444023324234301610) (lf 7453376399873705295892) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408225)))) (node (node (node (node (lf 90119) (lf 3309933) (lf 90119) (lf 90119)) (node (lf 15100813469) (lf 6420223628153316507676) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 936846585403932722) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 7231952430489609371686) (lf 7584210991) (lf 7584210991))) (node (node (lf 1006739467) (lf 981891932425502760) (lf 1006739467) (lf 1006739467)) (node (lf 1053944579064422538) (lf 954865386858692648) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 119311441748167) (lf 7748299118475156291592) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 8707836078174203740210) (lf 2039929) (lf 2039929))) (node (node (lf 3422773267) (lf 83572547584016) (lf 3422773267) (lf 3422773267)) (node (lf 1107986675685277846) (lf 1135030259721961516) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16980353237) (lf 6272559594774731063308) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 8707854113463434182744) (lf 3260675) (lf 3260675))) (node (node (lf 1946378259) (lf 14228258832) (lf 1946378259) (lf 1946378259)) (node (lf 680003) (lf 123159932829786) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 8117540246923703418892) (lf 7047274535) (lf 7047274535)) (lf 3178821))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 1080949679992438812) (lf 56628540153895) (lf 56628540153895)) (node (lf 62128917192783) (lf 1062952873400721468) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 8707854085975643488294) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15944059559947) (lf 14227628076) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971431) (lf 819750793317302316) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709622509781) (lf 6936741458422261956616) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389615707) (lf 8707908139066776682552) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876947) (lf 9150287701274697891856) (lf 10268876947) (lf 10268876947)) (node (lf 2039993) (lf 123156980039726) (lf 2039993) (lf 2039993)) (node (lf 106390194929471084095537232) (lf 7748380185467472363532) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3457297)) (node (node (lf 33537051025429) (lf 9150593946049359642640) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027736550504854511682) (lf 1008923978503028822) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 108807751488355205487820840) (lf 6936777493816350752788) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342667))) (node (node (node (lf 1105927) (lf 878294295977984016) (lf 1105927) (lf 1105927)) (node (lf 1035927981128999046) (lf 119857237147676) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12470512453668972421186) (lf 1062960569982378058) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1007731) (lf 8117477213021594533930) (lf 1007731) (lf 1007731))) (node (node (lf 5301723143) (lf 981891932828155950) (lf 5301723143) (lf 5301723143)) (node (lf 7583670289) (lf 1116992771199516716) (lf 7583670289) (lf 7583670289)) (node (lf 121510733439179) (lf 8117396129536604045320) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615725) (lf 8707800054874742849596) (lf 8389615725) (lf 8389615725))) (node (node (lf 5838921751) (lf 927820693310373904) (lf 5838921751) (lf 5838921751)) (node (lf 846779546229620890) (lf 8855446057362144362542) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 942183) (lf 8707664920497642422284) (lf 942183) (lf 942183)) (lf 3408159)) (node (node (lf 121506840682645) (lf 819738698689380376) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291233317385788735498) (lf 909801897895477256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 7674692292762348781588) (lf 7315742795) (lf 7315742795)) (lf 3277145))) (node (node (node (lf 1122313) (lf 878294296783290396) (lf 1122313) (lf 1122313)) (node (lf 12416524425) (lf 1008898681950535720) (lf 12416524425) (lf 12416524425)) (node (lf 119311307530437) (lf 6789032397843495747592) (lf 119311307530437) (lf 119311307530437)) (node (lf 204517216764004) (lf 7748515314347014651954) (lf 204517216764004) (lf 204517216764004))) (node (node (lf 5435957261) (lf 16107724912) (lf 5435957261) (lf 5435957261)) (node (lf 1515699) (lf 116562057609260) (lf 1515699) (lf 1515699)) (node (lf 68725987057693) (lf 8707745983091911983112) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104060407996) (lf 8560280149878373056580) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 48932092846101) (lf 9297942718657935556624) (lf 48932092846101) (lf 48932092846101)) (node (lf 2072765) (lf 9150566947541339553850) (lf 2072765) (lf 2072765)) (node (lf 1876069) (lf 7305793435686459179020) (lf 1876069) (lf 1876069)) (lf 3277107)) (node (node (lf 1269911) (lf 9297942723055982067736) (lf 1269911) (lf 1269911)) (node (lf 14832771269) (lf 1062926485121916940) (lf 14832771269) (lf 14832771269)) (node (lf 68727060930605) (lf 8560199058696801173524) (lf 68727060930605) (lf 68727060930605)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 1319057) (lf 954855490448588828) (lf 1319057) (lf 1319057)) (node (lf 100949364644900102929465358) (lf 909828286174543928) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 7231970444888118886438) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033287691) (lf 1080971124227833896) (lf 5033287691) (lf 5033287691)) (node (lf 59927477723179) (lf 123156577386536) (lf 59927477723179) (lf 59927477723179)) (node (lf 9076798002144061571270) (lf 8707529810309797806088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121032761) (lf 7674728341350577111096) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161191059) (lf 8855121781696298680336) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136297) (lf 6863008546213539004462) (lf 66524279136297) (lf 66524279136297)) (node (lf 9298167940976811344028) (lf 7231790286609372577804) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3326211)) (node (node (lf 6107389979) (lf 136349106503696) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 138553498501216) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 8707908114877520871436) (lf 15638257863) (lf 15638257863)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 6862972507520915324956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1513271053890756686) (lf 936856481008582724) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7584194641) (lf 7969822195638356869162) (lf 7584194641) (lf 7584194641))) (node (node (lf 9887652990688889487364) (lf 131948911886371) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130853629149350) (lf 1008901980485435436) (lf 130853629149350) (lf 130853629149350)) (node (lf 1117015867454570708) (lf 8117333079141820743688) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8255135803) (lf 8117450201319434911804) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525703317) (lf 6715371526736136437776) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416524441) (lf 8265069182209072152622) (lf 12416524441) (lf 12416524441)) (node (lf 106390194929471083827036192) (lf 6936741460621285212172) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3293461)) (node (node (lf 51129505521685) (lf 9298275985030361579536) (lf 51129505521685) (lf 51129505521685)) (node (lf 98531217821735768159698950) (lf 1080987070099226720) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404841) (lf 7674647256766074994708) (lf 132506789404841) (lf 132506789404841)) (lf 3211601))) (node (node (node (lf 2617368583) (lf 837748700024881168) (lf 2617368583) (lf 2617368583)) (node (lf 2751782921) (lf 138548935098396) (lf 2751782921) (lf 2751782921)) (node (lf 120410953392339) (lf 1062963868517261392) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255332403) (lf 8560262121186212380714) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892722831) (lf 13087719478) (lf 13892722831) (lf 13892722831)) (node (lf 1369155862459154448) (lf 1008908577555300396) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 138003407855819) (lf 7453331357280361742344) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389500989) (lf 8707836083671761879100) (lf 8389500989) (lf 8389500989))) (node (node (lf 14429659287) (lf 1008885487811002384) (lf 14429659287) (lf 14429659287)) (node (lf 1126002723126591642) (lf 9298239972726016966702) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106994141370981130044981282) (lf 7969822179145682452492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 8117288054694580748428) (lf 116558433452056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129207314800843) (lf 747674510333100044) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 8707709960891962720276) (lf 16846266603) (lf 16846266603)) (lf 3539291))) (node (node (node (lf 9739988966106397196292) (lf 878304192388087836) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936279962468488) (lf 6715398561528040243240) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 117112149942421) (lf 7674476113383164837896) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 8707746006181656166450) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697043081) (lf 1080977173353726030) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548437) (lf 1135020364117164076) (lf 1548437) (lf 1548437)) (node (lf 1567320846489067548) (lf 7969930263337716285448) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2023663) (lf 8707854103567829532742) (lf 2023663) (lf 2023663))) (node (node (lf 101715094462601) (lf 954863186224791568) (lf 101715094462601) (lf 101715094462601)) (node (lf 516151) (lf 119860592590926) (lf 516151) (lf 516151)) (node (lf 893029) (lf 8560172032700990390284) (lf 893029) (lf 893029)) (lf 3424567)) (node (node (lf 1826959) (lf 123155503644696) (lf 1826959) (lf 1826959)) (node (lf 14832771213) (lf 909808494965243924) (lf 14832771213) (lf 14832771213)) (node (lf 13429788193594314407980) (lf 8560226080294565445652) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260771)))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 9297915703657241051164) (lf 352291) (lf 352291)) (node (lf 131405532717255) (lf 1044936275599810616) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 8560136018197622521894) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476770955) (lf 100060054863916) (lf 11476770955) (lf 11476770955)) (node (lf 7315234829) (lf 9298086847040151207976) (lf 7315234829) (lf 7315234829)) (node (lf 9076798001593970114710) (lf 6936723444023752441864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 7674755362948341383224) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220629) (lf 702640709660016656) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 8264961095818015064110) (lf 12416639145) (lf 12416639145)) (node (lf 778327) (lf 7969660049559096819724) (lf 778327) (lf 778327)) (lf 3293449)) (node (node (lf 14698127515) (lf 1008922874427998224) (lf 14698127515) (lf 14698127515)) (node (lf 1459221259480481796) (lf 981901280824475726) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 6567806583544469602324) (lf 16577781927) (lf 16577781927)) (lf 3227975))) (node (node (node (lf 1122437) (lf 3506559) (lf 1122437) (lf 1122437)) (node (lf 100616656707719) (lf 8855220867485170778140) (lf 100616656707719) (lf 100616656707719)) (node (lf 16174948559) (lf 1062957271447494724) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 7674692304856976687146) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537246859) (lf 136347495456812) (lf 10537246859) (lf 10537246859)) (node (lf 3154485289) (lf 837769590141796396) (lf 3154485289) (lf 3154485289)) (node (lf 1117015867454554264) (lf 7674647250169005228040) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 16980598971) (lf 7674755365147364638780) (lf 16980598971) (lf 16980598971))) (node (node (lf 14295474325) (lf 8264898028930557345808) (lf 14295474325) (lf 14295474325)) (node (lf 33539064487979) (lf 1008922876441264174) (lf 33539064487979) (lf 33539064487979)) (node (lf 8302034753247350751392) (lf 8560054939110678544396) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3424537)) (node (node (lf 51131384569869) (lf 8043483061248158040088) (lf 51131384569869) (lf 51131384569869)) (node (lf 963883583311200390) (lf 8855446079352376918102) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803241) (lf 8560090972305744085012) (lf 136905372803241) (lf 136905372803241)) (lf 3162451))) (node (node (node (lf 11208302727) (lf 1135014318145765392) (lf 11208302727) (lf 11208302727)) (node (lf 3825541129) (lf 8265123215508996046876) (lf 3825541129) (lf 3825541129)) (node (lf 120410819158163) (lf 1062968266563772504) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 7231970451485188653106) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 963877535123947578) (lf 13892706439) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 13825065004) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191345281055680184474) (lf 8560136001704948105224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 7453376426261984362564) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429642887) (lf 6715398548333900709904) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 131953610063926) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 7231970430594467725324) (lf 1876163) (lf 1876163)) (lf 3195179)) (node (node (lf 221207) (lf 1080947480969183256) (lf 221207) (lf 221207)) (node (lf 15906513099) (lf 882782499154460684) (lf 15906513099) (lf 15906513099)) (node (lf 16040943787) (lf 7969876226739257507860) (lf 16040943787) (lf 16040943787)) (lf 3293533))) (node (node (node (lf 92919001325701) (lf 981891931620196380) (lf 92919001325701) (lf 92919001325701)) (node (lf 90068884532266470469812234) (lf 954858789788827688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 990910679573217476) (lf 8559919828922833928200) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16712130791) (lf 7969930286427460468786) (lf 16712130791) (lf 16712130791))) (node (node (lf 936836693155233928) (lf 1117012567442522202) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407855638) (lf 138552693194796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766869) (lf 8117513223126915891208) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067569) (lf 8707854105766852788298) (lf 8658067569) (lf 8658067569))) (node (node (lf 119307817394313) (lf 9297978747454954586128) (lf 119307817394313) (lf 119307817394313)) (node (lf 1540280) (lf 14363033686) (lf 1540280) (lf 1540280)) (node (lf 15638241477) (lf 8707773006888699510796) (lf 15638241477) (lf 15638241477)) (lf 3391803)) (node (node (lf 2214830097) (lf 1080980469002928152) (lf 2214830097) (lf 2214830097)) (node (lf 15906414733) (lf 882796792805621798) (lf 15906414733) (lf 15906414733)) (node (lf 16175177963) (lf 8560280123490093989908) (lf 16175177963) (lf 16175177963)) (lf 3211625))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 9298167903037351002136) (lf 10805813401) (lf 10805813401)) (node (lf 1062970472298791052) (lf 882798991828877354) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1957999) (lf 6936777503711955402790) (lf 1957999) (lf 1957999))) (node (node (lf 756688309946753158) (lf 107213658357800) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128655344124075) (lf 8264961092519480180776) (lf 128655344124075) (lf 128655344124075)) (node (lf 1761367) (lf 7231790284410349322248) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 8707809056576439468082) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 684626311150501904) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 1135026961187029036) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218709) (lf 8707854069482969071624) (lf 139103322218709) (lf 139103322218709)) (node (lf 3162371) (lf 8707908152260916215888) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576584) (lf 9150422809263519252496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 565315) (lf 123159664394326) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 8707800028486463782924) (lf 1892455) (lf 1892455)) (lf 3326269))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 15302197380) (lf 116558701887516) (lf 15302197380) (lf 15302197380)) (node (lf 8781650092566125265038) (lf 990895278490615868) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 8117504232420335550502) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 1597484) (lf 13624500363) (lf 13624500363)) (node (lf 61026049777679) (lf 9298167911833444024360) (lf 61026049777679) (lf 61026049777679)) (node (lf 66526963769369) (lf 8707610875103090622472) (lf 66526963769369) (lf 66526963769369)) (node (lf 136904768684216) (lf 8117504242315940200504) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1243006692703223812) (lf 8043483056850111528976) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622839) (lf 8855274920576303972398) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 6789149493632830849036) (lf 1827023) (lf 1827023)) (lf 3260685)) (node (node (lf 8043618171440365453450) (lf 8265123208911926280208) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 8265123242996786741326) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 7969759133148945661972) (lf 66527500754985) (lf 66527500754985)) (lf 3244363))) (node (node (node (lf 1220741) (lf 878287698908119056) (lf 1220741) (lf 1220741)) (node (lf 819750800968704134) (lf 8855256896282189807644) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 132506252353681) (lf 972888576562495562) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124957392) (lf 8117450191423830261802) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3154255887) (lf 878301994572759086) (lf 3154255887) (lf 3154255887)) (node (lf 7583686673) (lf 981884780365135916) (lf 7583686673) (lf 7583686673)) (node (lf 104576584825608357357961242) (lf 7231952413996934955016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 7969930291925018607676) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910023) (lf 819734300642869264) (lf 1677910023) (lf 1677910023)) (node (lf 103916399583387) (lf 8855419035764380090414) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 7969795157547918180364) (lf 942181) (lf 942181)) (lf 3490077)) (node (node (lf 121506572230805) (lf 92369177608216) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175256455500754599946) (lf 630578720997998600) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621465768) (lf 7231970434992514236436) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 13355901063) (lf 13355901063)) (node (lf 15637749927) (lf 11274649640) (lf 15637749927) (lf 15637749927)) (node (lf 8929206032956583854226) (lf 6124949611188743929864) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389599333) (lf 7305793456577180106802) (lf 8389599333) (lf 8389599333))) (node (node (lf 18143082815497) (lf 14362894422) (lf 18143082815497) (lf 18143082815497)) (node (lf 133603213598867) (lf 16107044908) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 7969876220142187741192) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105000063164) (lf 8707773037675025088580) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 18143619751945) (lf 8264925050528321617936) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107357) (lf 113262180548666) (lf 12685107357) (lf 12685107357)) (node (lf 1925315) (lf 8117414146134136815628) (lf 1925315) (lf 1925315)) (lf 3326257)) (node (node (lf 1319063) (lf 7600842268271616311320) (lf 1319063) (lf 1319063)) (node (lf 15906611403) (lf 972854491702034444) (lf 15906611403) (lf 15906611403)) (node (lf 1941613) (lf 7674755343157132083220) (lf 1941613) (lf 1941613)) (lf 3440993)))) (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (node (lf 10805780625) (lf 6715371533333206204444) (lf 10805780625) (lf 10805780625)) (node (lf 44535523139655) (lf 990889780932476978) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960495) (lf 7969822193439333613606) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885787659) (lf 1008913530189774888) (lf 2885787659) (lf 2885787659)) (node (lf 4094009387) (lf 8043618178033072422952) (lf 4094009387) (lf 4094009387)) (node (lf 135804250415315) (lf 7969660047360073564168) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147497) (lf 8560280139982768406578) (lf 8121147497) (lf 8121147497))) (node (node (lf 5570453523) (lf 954846693550129168) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685179542) (lf 1117024657037197356) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832803997) (lf 6567707499954620760076) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 8707908156658962727000) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 119856431841296) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 138553095848026) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 8560262104693537964044) (lf 6912794663) (lf 6912794663)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 1116978477548273692) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412305) (lf 1062952873400983612) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 6936777505910978658346) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740957888523) (lf 117660831105068) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384971407) (lf 837765192095219756) (lf 131403384971407) (lf 131403384971407)) (node (lf 136903762043093) (lf 7231889363602151653384) (lf 136903762043093) (lf 136903762043093)) (node (lf 8389615675) (lf 7305793462074738245692) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312403) (lf 9297861653864642740240) (lf 10537312403) (lf 10537312403)) (node (lf 12416524441) (lf 131953073193006) (lf 12416524441) (lf 12416524441)) (node (lf 106389051217826615441096736) (lf 8117315066942334484492) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3178773)) (node (node (lf 51129237069845) (lf 9298167898639304491024) (lf 51129237069845) (lf 51129237069845)) (node (lf 12027664488512300269574) (lf 1080981572541087830) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 7231925398996240449556) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359055))) (node (node (node (lf 1006706695) (lf 107212047745040) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981531652230) (lf 123155772080156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12470404365078690807826) (lf 945870277333106768) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 942163) (lf 8117504234619358806058) (lf 942163) (lf 942163))) (node (node (lf 5301985295) (lf 1008913530592428078) (lf 5301985295) (lf 5301985295)) (node (lf 7583637521) (lf 1135007169977434156) (lf 7583637521) (lf 7583637521)) (node (lf 138003542139091) (lf 8560117987306438590472) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615709) (lf 8707809062073997606972) (lf 8389615709) (lf 8389615709))) (node (node (lf 10268893331) (lf 116557896581136) (lf 10268893331) (lf 10268893331)) (node (lf 1126003273486450858) (lf 9150593962542034059310) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 843843) (lf 7231952416195958210572) (lf 843843) (lf 843843)) (lf 3440927)) (node (node (lf 103914654638221) (lf 837753097467297816) (lf 103914654638221) (lf 103914654638221)) (node (lf 14698537163) (lf 990866691188293640) (lf 14698537163) (lf 14698537163)) (node (lf 7315742763) (lf 7969840197942238478356) (lf 7315742763) (lf 7315742763)) (lf 3359067))) (node (node (node (lf 13745036271623) (lf 107212853051420) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637881001) (lf 1080956277062205480) (lf 15637881001) (lf 15637881001)) (node (lf 119311307530389) (lf 6936606350433440595976) (lf 119311307530389) (lf 119311307530389)) (node (lf 204517485199460) (lf 7969876243231931924530) (lf 204517485199460) (lf 204517485199460))) (node (node (lf 5435957257) (lf 16644595832) (lf 5435957257) (lf 5435957257)) (node (lf 1548467) (lf 981897974504865836) (lf 1548467) (lf 1548467)) (node (lf 1567320846489067610) (lf 8117459179931387346952) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 115457138689183988937637950) (lf 8707854102468317904964) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48932092846089) (lf 6863008529720864587792) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091037) (lf 8855446063959214129210) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 7453367388276404027404) (lf 7315726437) (lf 7315726437)) (lf 3309875)) (node (node (lf 1269903) (lf 100065759117336) (lf 1269903) (lf 1269903)) (node (lf 15906513093) (lf 846758098034458644) (lf 15906513093) (lf 15906513093)) (node (lf 13429788193594314408036) (lf 7748569341049868779540) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3228021) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 7895963154052764991516) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929432590) (lf 936849883938816056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 7453331373773036159014) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033517067) (lf 1135014319756378152) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 131952670539816) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191327264458147414166) (lf 6272640657369000624136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8120901689) (lf 7969876246530466807864) (lf 8120901689) (lf 8120901689))) (node (node (lf 14161207443) (lf 9150269686876188377104) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 100067235512366) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 10537361555) (lf 138548129792016) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 136355548954736) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 6272640663966070390804) (lf 15638257831) (lf 15638257831)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 100617059377319) (lf 7600842270470639566876) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513271052884099088) (lf 945863680263340100) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584161873) (lf 8560118005998136262698) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887652997286160605194) (lf 131948912074796) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130853629149326) (lf 1080959575597105196) (lf 130853629149326) (lf 130853629149326)) (node (lf 1008925627905638552) (lf 8707628889501600137224) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16980599027) (lf 8560172059089269456956) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268876933) (lf 6862945479326081286160) (lf 10268876933) (lf 10268876933)) (node (lf 16711622825) (lf 9150512897748741242926) (lf 16711622825) (lf 16711622825)) (node (lf 123709890961617) (lf 7231889365801174908940) (lf 123709890961617) (lf 123709890961617)) (lf 3326229)) (node (node (lf 33537050976269) (lf 702645107706527768) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 1117015867118256224) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 7748434233061047418900) (lf 136905372803301) (lf 136905372803301)) (lf 3244369))) (node (node (node (lf 4764852231) (lf 878304191582781456) (lf 4764852231) (lf 4764852231)) (node (lf 7046766631) (lf 1008922875233304604) (lf 7046766631) (lf 7046766631)) (node (lf 133605092925651) (lf 990907373118521426) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 8707854088174666743850) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 981891933365026870) (lf 11745222795) (lf 11745222795)) (node (lf 1369155862324903952) (lf 1080966172666970156) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 120410684874907) (lf 7674692286165279014920) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389369917) (lf 8560280145480326545468) (lf 8389369917) (lf 8389369917))) (node (node (lf 12282159251) (lf 1080943082922672144) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 9298276001523035996206) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 8117396131735627300876) (lf 1892581) (lf 1892581)) (lf 3227943)) (node (node (lf 8117414157133615939732) (lf 963853888912719896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8634058124478159274122) (lf 765688908842614796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 7305793440084505690132) (lf 15906726091) (lf 15906726091)) (lf 3178845))) (node (node (node (lf 9740061023700435124228) (lf 13087506460) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 6862972514117985091624) (lf 1400875) (lf 1400875)) (node (lf 121510599237829) (lf 7748263089678137262088) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 8707755013380910923826) (lf 7986798647) (lf 7986798647))) (node (node (lf 720655664502898824) (lf 981902379597906006) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103366442500244) (lf 123159530176556) (lf 103366442500244) (lf 103366442500244)) (node (lf 15101305051) (lf 8117504215927661133832) (lf 15101305051) (lf 15101305051)) (node (lf 1958111) (lf 8117513259410799607882) (lf 1958111) (lf 1958111))) (node (node (lf 119307280507017) (lf 8043600150440423374864) (lf 119307280507017) (lf 119307280507017)) (node (lf 516143) (lf 123159127523406) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 8707745985290935238668) (lf 7315693637) (lf 7315693637)) (lf 3506487)) (node (node (lf 999887088542466190) (lf 131951596797976) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15906513037) (lf 936830092729516052) (lf 15906513037) (lf 15906513037)) (node (lf 13429788191944845590572) (lf 8707800032884510294036) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 783712100156801052) (lf 417827) (lf 417827)) (node (lf 113813078204559) (lf 1062950674377728056) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 8707709970787567370278) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 107214597963820) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723149) (lf 1135023665605214248) (lf 59927477723149) (lf 59927477723149)) (node (lf 1777753) (lf 7231871349203642138632) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 7969903268128231079992) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15944596496403) (lf 6420169578360718196752) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416639129) (lf 8855256906177794457646) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 8117234002149041668108) (lf 778319) (lf 778319)) (lf 3326217)) (node (node (lf 12550627475) (lf 1117009265485086736) (lf 12550627475) (lf 12550627475)) (node (lf 1459221259480481796) (lf 1008922878588747854) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 6789167512429386874900) (lf 15503777959) (lf 15503777959)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 127005875314855) (lf 9150368772665060474908) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027448465) (lf 990900776048754758) (lf 14027448465) (lf 14027448465)) (node (lf 132507057856721) (lf 8560136020396645777450) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10537279629) (lf 136352529055788) (lf 10537279629) (lf 10537279629)) (node (lf 3154485265) (lf 12214255660) (lf 3154485265) (lf 3154485265)) (node (lf 1794139) (lf 7969795155348894924808) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 8117477222917199183932) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295408773) (lf 8855193839290336739344) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 1117009267498352686) (lf 32439015923739) (lf 32439015923739)) (node (lf 1013431976714764448) (lf 8707628891700623392780) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490073)) (node (node (lf 85837127663781805736280084) (lf 8264843990133075312664) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035941177349128326) (lf 9150666042126304673878) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465828) (lf 8707664924895688933396) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227987))) (node (node (node (lf 13355786375) (lf 878287699444989976) (lf 13355786375) (lf 13355786375)) (node (lf 7046897705) (lf 8855446047466539712540) (lf 7046897705) (lf 7046897705)) (node (lf 133605361377491) (lf 1044956066809110620) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 7674692309255023198258) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 981891933633462330) (lf 13892968591) (lf 13892968591)) (node (lf 12550856883) (lf 1736748) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 8707709954294892953608) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180221) (lf 8707755023276515573828) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429905047) (lf 6862972500923845558288) (lf 14429905047) (lf 14429905047)) (node (lf 68723570745373) (lf 138550679928886) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925351) (lf 7453331359479384997900) (lf 1925351) (lf 1925351)) (lf 3309867)) (node (node (lf 221199) (lf 1116976278525018136) (lf 221199) (lf 221199)) (node (lf 14027415693) (lf 891789698409218060) (lf 14027415693) (lf 14027415693)) (node (lf 16846250187) (lf 8117450179329202356244) (lf 16846250187) (lf 16846250187)) (lf 3342685))) (node (node (node (lf 92919001391241) (lf 1008913529384468508) (lf 92919001391241) (lf 92919001391241)) (node (lf 102816082649227) (lf 8855220874082240544808) (lf 102816082649227) (lf 102816082649227)) (node (lf 990910679573217428) (lf 8707493781512778776584) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712130775) (lf 8117504239017405317170) (lf 16712130775) (lf 16712130775))) (node (node (lf 936836693155217544) (lf 1080987068958376032) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730989123407757334) (lf 1008923970718318636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733455517) (lf 8707809033486695284744) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067553) (lf 8117540284307098763344) (lf 8658067553) (lf 8658067553))) (node (node (lf 119309428007049) (lf 102264245534736) (lf 119309428007049) (lf 119309428007049)) (node (lf 12617973920) (lf 14631469146) (lf 12617973920) (lf 12617973920)) (node (lf 1908965) (lf 7748569336651822268428) (lf 1908965) (lf 1908965)) (lf 3440955)) (node (node (lf 6509830173) (lf 8855401009271242670104) (lf 6509830173) (lf 6509830173)) (node (lf 15906611341) (lf 990883183862710310) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091621) (lf 8707854076080038838292) (lf 139104396091621) (lf 139104396091621)) (lf 3228009))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 9150666008041444212760) (lf 10805813393) (lf 10805813393)) (node (lf 1062970471896088716) (lf 936842187357421610) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7584211047) (lf 7231925408891845099558) (lf 7584211047) (lf 7584211047))) (node (node (lf 756688309946753156) (lf 878297596123529256) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 128654538793098) (lf 8855256902879259574312) (lf 128654538793098) (lf 128654538793098)) (node (lf 103367511432038939215151126) (lf 7453151213295266594824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 8117540267814424346674) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 6420151563962208682000) (lf 5570207763) (lf 5570207763)) (node (lf 828762948696850582) (lf 1080987063388209196) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123709890928797) (lf 8707908112678497615880) (lf 123709890928797) (lf 123709890928797)) (node (lf 3187075) (lf 8707854110164899299410) (lf 3187075) (lf 3187075))) (node (node (lf 7969822190145161560200) (lf 9297996761853464100880) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 581699) (lf 136353804124246) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 8117513225325939146764) (lf 7449944167) (lf 7449944167)) (lf 3350935))) (node (node (node (lf 873778601320824964) (lf 3187075) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1368103) (lf 981870486713892892) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 1044938474622804028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 8707800042780114944038) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 113262784528428) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 9150666016837537234984) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1549304248956297302) (lf 6567806576947399835656) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2056315) (lf 8560262128882793775160) (lf 2056315) (lf 2056315))) (node (node (lf 1243008891726479364) (lf 8264843985735028801552) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1515689) (lf 9150422825756193669166) (lf 1515689) (lf 1515689)) (node (lf 1843297) (lf 6936723446222775697420) (lf 1843297) (lf 1843297)) (lf 3293453)) (node (node (lf 1286173) (lf 9298140877041540218896) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 8855446074954330406990) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 8560054943508725055508) (lf 66528037642281) (lf 66528037642281)) (lf 3260747))) (node (node (node (lf 13221666949) (lf 756683904920084496) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531660455) (lf 102265050841116) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1080987069898670224) (lf 990902975072010314) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132506990739664) (lf 8560172049193664806954) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 5301739535) (lf 878304193596047406) (lf 5301739535) (lf 5301739535)) (node (lf 3020234769) (lf 1008906378532012076) (lf 3020234769) (lf 3020234769)) (node (lf 104576584825608357357895706) (lf 7674674271766769500168) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 8117504244514963456060) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 837748699420786704) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393259) (lf 9150566940944269787182) (lf 138001394393259) (lf 138001394393259)) (node (lf 827459) (lf 8117369110137863028748) (lf 827459) (lf 827459)) (lf 3522845)) (node (node (lf 103914386186381) (lf 8855193843688383250456) (lf 103914386186381) (lf 103914386186381)) (node (lf 12175328513094792527882) (lf 846751503112175624) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117024664621449384) (lf 7305757411287486660628) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424599))) (node (node (node (lf 13356032135) (lf 981891931351760920) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 116559507193896) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206034056095482002) (lf 6272523563778688778248) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1675407239156744292) (lf 7453367409167124955186) (lf 1675407239156744292) (lf 1675407239156744292))) (node (node (lf 1140957193) (lf 14631329882) (lf 1140957193) (lf 1140957193)) (node (lf 1089973376620322962) (lf 16643981356) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332555816989) (lf 8117450172732132589576) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104999932092) (lf 8117504248913009967172) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 31337759285257) (lf 8855220860888101011472) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091067) (lf 123157785346106) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 8560136003903971360780) (lf 1990851) (lf 1990851)) (lf 3162419)) (node (node (lf 1319055) (lf 8264925054926368129048) (lf 1319055) (lf 1319055)) (node (lf 14832722061) (lf 990868890211549196) (lf 14832722061) (lf 14832722061)) (node (lf 68727060930667) (lf 7969903248337021779988) (lf 68727060930667) (lf 68727060930667)) (lf 3473761)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 1319065) (lf 6862945485923151052828) (lf 1319065) (lf 1319065)) (node (lf 61028331806791) (lf 1044932977064665138) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449927727) (lf 8560118003799113007142) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033271307) (lf 1080956277062172707) (lf 5033271307) (lf 5033271307)) (node (lf 3020251149) (lf 8264979106917989695528) (lf 3020251149) (lf 3020251149)) (node (lf 135804250415303) (lf 8117233999950018412552) (lf 135804250415303) (lf 135804250415303)) (node (lf 8658034793) (lf 8707854092572713254962) (lf 8658034793) (lf 8658034793))) (node (node (lf 10134659219) (lf 7895891089861657165840) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 1135039055815114796) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 6789068428839538032652) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293443) (lf 8707908158857985982556) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 123154966773776) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 131956428636256) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 8560280119092047478796) (lf 16040927463) (lf 16040927463)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137479) (lf 1134992876326191132) (lf 56628540137479) (lf 56628540137479)) (node (lf 62127843434513) (lf 891820484734795844) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194665) (lf 7231925411090868355114) (lf 7584194665) (lf 7584194665))) (node (node (lf 24740957921293) (lf 119859854393388) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 11677319212) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441764505) (lf 7674611221371986198536) (lf 119311441764505) (lf 119311441764505)) (node (lf 8255332411) (lf 7453367414664683094076) (lf 8255332411) (lf 8255332411))) (node (node (lf 117108525670547) (lf 756683905188560912) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622825) (lf 136351119769646) (lf 16711622825) (lf 16711622825)) (node (lf 106390194929471084095537184) (lf 8707610877302113878028) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3227925)) (node (node (lf 18143888187405) (lf 9150666003643397701648) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736546106338197510) (lf 1008926177526284378) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 7305712375291212873748) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 878297594512916496) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 131951865233436) (lf 1384489) (lf 1384489)) (node (lf 12470512451469747699730) (lf 972891875097378896) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 942131) (lf 8707800044979138199594) (lf 942131) (lf 942131))) (node (node (lf 9731956875) (lf 1135014320159031342) (lf 9731956875) (lf 9731956875)) (node (lf 1369119578441187344) (lf 12482723884) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 138003542139083) (lf 8707691939896383438856) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067565) (lf 8117540273311982485564) (lf 8658067565) (lf 8658067565))) (node (node (lf 10268893319) (lf 963849490866208784) (lf 10268893319) (lf 10268893319)) (node (lf 1126003273486450842) (lf 9298167915131978907694) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942187) (lf 7674674273965792755724) (lf 942187) (lf 942187)) (lf 3490079)) (node (node (lf 103914386137229) (lf 10200907800) (lf 103914386137229) (lf 103914386137229)) (node (lf 13893197963) (lf 1062924286098661384) (lf 13893197963) (lf 13893197963)) (node (lf 7181262891) (lf 8117414150532183326740) (lf 7181262891) (lf 7181262891)) (lf 3391835))) (node (node (node (lf 22541666230281) (lf 878297595318222876) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749897) (lf 1116985074618040360) (lf 15637749897) (lf 15637749897)) (node (lf 121510330785989) (lf 7231754255613330292744) (lf 121510330785989) (lf 121510330785989)) (node (lf 204517485248612) (lf 8117450195821876772914) (lf 204517485248612) (lf 204517485248612))) (node (node (lf 82209907356971112272592904) (lf 16913031292) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1548473) (lf 1008919572671741996) (lf 1548473) (lf 1548473)) (node (lf 1567305453124927516) (lf 8117477194329896861704) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2056439) (lf 8707908145663846449220) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210772) (lf 100065222246416) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 14228766798) (lf 16980091037) (lf 16980091037)) (node (lf 860261) (lf 7674728317161321299980) (lf 860261) (lf 860261)) (lf 3326259)) (node (node (lf 1826971) (lf 14228324376) (lf 1826971) (lf 1826971)) (node (lf 14027366541) (lf 846758100181942292) (lf 14027366541) (lf 14027366541)) (node (lf 110016824881924623630630956) (lf 7969930269934786052116) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 1843361) (lf 8264898035527627112476) (lf 1843361) (lf 1843361)) (node (lf 114912858300615) (lf 990893079467360312) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 7674692302657953431590) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722763) (lf 107214061027372) (lf 9597722763) (lf 9597722763)) (node (lf 4094009357) (lf 136350717116456) (lf 4094009357) (lf 4094009357)) (node (lf 9076798002144061571222) (lf 6567788562548890320904) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445145505848) (lf 8560172056890246201400) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161240211) (lf 9297843639466133225488) (lf 14161240211) (lf 14161240211)) (node (lf 66524279021593) (lf 954863188238057518) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 7674512144379207122956) (lf 794719) (lf 794719)) (lf 3211529)) (node (node (lf 10537361547) (lf 8265069165716397735952) (lf 10537361547) (lf 10537361547)) (node (lf 178127595151426) (lf 138554572243056) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040911047) (lf 6936723450620822208532) (lf 16040911047) (lf 16040911047)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 96218610196615) (lf 954858788983521308) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513271053890756624) (lf 990899676537126980) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507192107241) (lf 8707691958588081111082) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887652997285959254020) (lf 131954482479148) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130853629116558) (lf 1116988373152940076) (lf 130853629116558) (lf 130853629116558)) (node (lf 1117012018962530456) (lf 6936777487219280986120) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 16980599019) (lf 8707746011679214305340) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295441557) (lf 92368640737296) (lf 14295441557) (lf 14295441557)) (node (lf 16711622809) (lf 9298086850338686091310) (lf 16711622809) (lf 16711622809)) (node (lf 123709622460577) (lf 7748398199865981878284) (lf 123709622460577) (lf 123709622460577)) (lf 3375385)) (node (node (lf 51129237020685) (lf 6420169582758764707864) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151111) (lf 1135030265627770976) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789388457) (lf 7969795161945964691476) (lf 132506789388457) (lf 132506789388457)) (lf 3260753))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 1117009266290393116) (lf 31338833174537) (lf 31338833174537)) (node (lf 118211795902611) (lf 1062964968028889170) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 8707908131370195288106) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 1080971125167358006) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 1116994970222805036) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 7969840191345168711688) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 8707854098070271393852) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642899) (lf 1116971880478507024) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 8855274924974350483510) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 8560117989505461846028) (lf 1925349) (lf 1925349)) (lf 3309863)) (node (node (lf 8117414155484147122316) (lf 981868287690637336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14027415749) (lf 801717705861644300) (lf 14027415749) (lf 14027415749)) (node (lf 15906726059) (lf 7453367392674450538516) (lf 15906726059) (lf 15906726059)) (lf 3244381))) (node (node (node (lf 9740061028098481635332) (lf 927848736091652124) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32438747504683) (lf 95668786282536) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510599237781) (lf 7969624018563054534664) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 8707773027779420438578) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674566190327676371080) (lf 1008926176385433690) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499191) (lf 131955623329836) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 8560226073697495678984) (lf 139103322218715) (lf 139103322218715)) (node (lf 137455464202462) (lf 8117540281008563880010) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 119307280490633) (lf 8264961079325340647440) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685090977) (lf 131955220676686) (lf 12685090977) (lf 12685090977)) (node (lf 827461) (lf 8707754992490189996044) (lf 827461) (lf 827461)) (lf 3522871)) (node (node (lf 1318945) (lf 136349643374616) (lf 1318945) (lf 1318945)) (node (lf 15906611397) (lf 990873288258060308) (lf 15906611397) (lf 15906611397)) (node (lf 13429788193594314358828) (lf 8117540251321749930004) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 1384581) (lf 819740897712635932) (lf 1384581) (lf 1384581)) (node (lf 8781650092566125297862) (lf 882808887433527356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 7453367402570055188518) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 107214866432044) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 9298140890235679752232) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 7969741112153366380552) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708339416) (lf 8117477220718175928376) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 15944596496389) (lf 6715317483540607893520) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711622839) (lf 9297978763947629002798) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 8559955859918876213260) (lf 1843423) (lf 1843423)) (lf 3178765)) (node (node (lf 14698111123) (lf 1135023663994601488) (lf 14698111123) (lf 14698111123)) (node (lf 1459221259480481796) (lf 1135023668155351118) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266164902) (lf 6936741465019331723284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 107212852977692) (lf 10000375941) (lf 10000375941)) (node (lf 127004935774343) (lf 9297942725255005323292) (lf 127004935774343) (lf 127004935774343)) (node (lf 16175079633) (lf 1062958370959122502) (lf 16175079633) (lf 16175079633)) (node (lf 1085498367919587536) (lf 8707709972986590625834) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 702640716170477700) (lf 138546786959395) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583686701) (lf 927841584031383596) (lf 7583686701) (lf 7583686701)) (node (lf 51133398278219) (lf 8117369107938839773192) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 8560199080687033729084) (lf 16846315707) (lf 16846315707))) (node (node (lf 7822122132367603810436) (lf 9150341744470226436112) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 94905178124558541550665754) (lf 1135023666007867438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714698912) (lf 6936777489418304241676) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375389)) (node (node (lf 85837127663781805736280076) (lf 9297861658262689251352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035945575395639430) (lf 9298167939321234718810) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579048063144) (lf 7674674278363839266836) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277139))) (node (node (node (lf 11208351879) (lf 83565836787736) (lf 11208351879) (lf 11208351879)) (node (lf 7046766601) (lf 783718697226567720) (lf 7046766601) (lf 7046766601)) (node (lf 8929206034056162730178) (lf 1062970465587028060) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 8117414167024857743410) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 1080971125435793466) (lf 1187857) (lf 1187857)) (node (lf 16308953267) (lf 14362001452) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029609626) (lf 7305793433487435923464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067049149) (lf 7674755369545411149892) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7896026202252887867526) (lf 95667175669776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1423205656064000028) (lf 8855364996966898057270) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1990887) (lf 7674692288364302270476) (lf 1990887) (lf 1990887)) (lf 3506479)) (node (node (lf 188431) (lf 1134990677302935576) (lf 188431) (lf 188431)) (node (lf 14832722117) (lf 909804096918732812) (lf 14832722117) (lf 14832722117)) (node (lf 16846250155) (lf 8560172037099036901396) (lf 16846250155) (lf 16846250155)) (lf 3318163))) (node (node (node (lf 6198790635083801870468) (lf 1116999920441557020) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167055019) (lf 9150368779262130241576) (lf 129205167055019) (lf 129205167055019)) (node (lf 972894631594852500) (lf 6124985639985762959368) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130743) (lf 8560226096787239862322) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1135039060579942512) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1117010363385823276) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 8117540244724680163336) (lf 16980353243) (lf 16980353243)) (node (lf 8658034801) (lf 8560262142076933308496) (lf 8658034801) (lf 8658034801))) (node (node (lf 6789122479188201341064) (lf 7600896307069098344464) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1540256) (lf 15034122336) (lf 1540256) (lf 1540256)) (node (lf 15906676933) (lf 7969930265536739541004) (lf 15906676933) (lf 15906676933)) (lf 3506491)) (node (node (lf 2214797329) (lf 8265123213309972791320) (lf 2214797329) (lf 2214797329)) (node (lf 1062970472298791108) (lf 1062940778773078054) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175177957) (lf 8707908119275567382548) (lf 16175177957) (lf 16175177957)) (lf 3260777))))))
set_option maxRecDepth 524288 in
private def p23515 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f123d6c8350f591de641a87788ee320d43b8480f901e205a3ecc80f0fb11f2e40787ca8faf20743eb47b5903a1ed23d2c81d0f491e0e40e87828ec720743b14723903a1c8a3e4c8290f911ece41487b28ec320a43b047ef904e1fba382c8270e091eee41387ba8ddb20f43764833906e1bb23fbc83b0dd91fd641c86ec8fe720cc37645538fe6154a3f8c7f10aa51fbe3f785528ea31fdc2a9474f8fea154a0f0c74f03c11d363a881e08e931d340f047138e920782008c71300211c3e38780108e171c2c00847058e0a004219fc371067d0d061b883408993146426444c58a321312243c51b090d122628d8488882b147420a43c587120f121e4c38907910f0e1c483c288a30e2c228452f8a2e14ba295c5170a5514b628b852c9f3f09947ea403d871a00f27bbc2631f793dbe2e78f9e9e870e147a14f6380ba3d8a292c3871edd14862908f7688f315ec23c44278a4a109a26cc52109b10f561c883d488431494210441f8a4a107a212c5250849117e1c9845e88cf0e4c2334461872611821dfc38f077d126e291849a8933148c24c44978a46125a1dec38f07790ee61c783b887770e3c1dd446587261192249c5230925125629184948a7b147c29e4f198c2e3c62270c52109c1137629084dc89b7148426d44df8a42137a29dc51f0a7514e628f85388a7f147c29f4ff58b023dfa1b6c20906d93fce30c86449f17041416c8f8b024d3fc60b78fef8fca1cee411873a8e971d2c0f04fed806a0e7a7f5c1271f333e641cf477390461dca7f4c6190c813f9e335839f1fcb1e4c40c4fe3820a0e727f0c20906fd3f7e39988188bfb166c2ca86a08bf317e42fe85689fbb1bdc15781f49fb7036406a80269fb300642ad82249faf158400f82489fab16547c2801304953f4e0c681bc8e8f15e42e145338f121d1a106c20d02fd0e8e28b8532807b00f41d14fd18b2a170a7e7c6150c2615a27e6c7e51043208c4104c9199b631ec0da8c909f933f247e681b90376318a7e6cc8f036a31e27e5c5950b7d3f266418c6d036e33627cbc5831f2d0e761c28035024a3e641ce4fc787260e3423f4fc593ee01bc4c94fc3872217842b44fc18ac2007c1254fbf83c607ac0bf4fbd8076016c03f4fbb9f6e3ee602d824a9f6f166c2cc86f685b3087416c44638726044c2314fb58d760d3a7d9c39308c53ec6400871b8fbe1c6a7d7c38f0b260ef27d6c595048d3eae2f080a5051134ce69e8d33052235a269ec299051a34f278bc2971e2d16be2b885ae9f530acc7d3c6210c3a15a21ccc38507312e4625184a117213e967d2816d02d2343a7d2cd5302ce346a7d1c0eb01da31aa7d0cca91b3a05a47194ca5994a0954683439b80660e6a7cfc21b012a09ea3c9c7df0f2506160f181eb03091cce3ef87329f3b0c5c3354f9b870a06dc7a18f711f331e5439ac7870e693e5e02482249f2b15742af86c69e37167478d437d842e0df27c9c21706fd0db61b6837e9f23084c1bf4f8f870a0e6e2ba839a9f1b02347b34e418ae639027c5c0fd0e591a6e34d86f69f1305a40924767812a09e22a0c64f020a19b479682da81fb209c3b340f981fa079c07c41878a3e085c2a04183830607940c342fb86e60bea7c3c7170f193e162be82249f0700bc1cd4f818afa3dfe02082249efb1f8c3a0c82f0e811ade252881e8d6b1adc35a85689ef7084c06880fa9ef30c941c044c7831e131a211c52501ba108a7bbc6bd08b213723f4c7eb0fd13dd636186130ded3dce10b838083b3034410980f483af075c0f181d89ec3154c7b085f49ee304140934f6f8b1a015c1d8471790521c5a7b6c5cb1d393dae2a7866c9ed31b442fa4f67805603a40594f658e0e1e2a1cbc385072d3d8e2ad855507793d8640188270fdd3d7e368866c9ebb18b47adc5cb0be13d660d38126873f0e141cf4f578b9a0a542f847318da617ca386c7910e1a1cc40934f558f1e201e40e880681e3073407880be9ea70a847194f518da619b27a7c62f0b593d3640185f09e971c3440b866c9e931a240ae830a8f431e84413878a9e8f039c6644f458c5e17c27a1c577006a0e7a7a0c6370ded3cfe08381269e7b07f40f0852f0e9220d43f04f3b8716193408384509e73203c3984f37829219c40b886970e7b1cf43f588249e6b10ec799c6170c853cc60f381e5056e1bcc1864f278c320ada40fc373028e19cc17e86970ee220d440f4087813602fa042c087002602122fbc51f0a81072634c86f68383156c0e081c91e4d0c062ca82670602018c12545f38bee150c2f941118b9617d2087c111021e07d2796c767104e204a3a9cf2d0ea5108e31184229e5f149431184269e4f07d40a78063021e3c7c0ab815e9e4b1494211479d8fbe1e723accf250eb11e5e41387a08e0f1c1c3cb4007800e00147934f2d904e1fe2795c8270eb13ca63cc87a29c831b4c2fa47fb8b9a172c72047bf8e1a1efa384c7090ff53c9e19d864f05b51dae386876a8f331c243cc475d8f4a20743de47118e221d72792c82710051ea62be85830b023bba388c7110f5111e623c8f209e47209c3a94f21871a0e8a395c8110e55055e0ab815b004d3c7e0ac8155004d053e0a7814d004d3c7632185790c893c6e033824a9e33148421d83cd084520ae3bc883510553c5e14d828f1c7d3c566aa80e719953c4e31986351db13c4631986351d21) (q (ReplayFast.packedGroup 6 0x13c0b380709ea319347a850e78d2619aa872c5cd0fd5438e04784bf0791436e02890daa1c318b42d650dd8b12437286fc0751f6216b286ec6350b59436e20683aea1b3039c05950d78b1216b286ac80b0e4e433a794cf29078d3e1e017839f1f0e01d2869c0130449430614290c1050505de3b98748807300e40bb8080a1a3203c33550cf811a02ca866c7090b590a2e2f080a50515432e2e783c6a04b40943ba50c99fbe207a85bc56f216d268625184a51341268e4d18915094226aa863c51d019a078285bc64f216d43160b4869113ed430e2ce8067049943062ae801b049942fe2c483aaa17b122c85dc05d077d42e604a85cf079142de348866aa16b0fec0e950b38a6a12ea23cc04708f142c602485831e413e763698299161d0c4e327810506260b643b680fd0e66204c7ce812486270c4418990af824a3f7c3354f458ada3d12856c08d016d42ae2bd8f20a153162402883b088c7122c23150a78caa04341c550a5808e3c82851c64f0cd5421e251908696ef0dc435687f293132ddc4c48b75085e263a4c4c431085626225bbc99116ee10b45c750a18b761902813c65d204d111635686d8842b0854222853ea13f07ac270509d894a14ba3d7c203018e1ebc1d14077809e00bc03b909b9f0e0e6284cc18d0d5a0cfa84bc2170a7d425633b814b05f9424e1099091866a0e02847c35d04ee405a846c35d06b62b52845c21306fe0bbc1c0508989d606fa843c1490ce2121a842c7730ef941ee04d907aa1031ab41b886fb142e2a1454c90170ce64202841c77b106542063bd851d0c1220ca83fc32b070141f6417852ea0f70a2483cc5571efd1dde3bb87eca0ef0c641c0507586c24042837c21320dd41ce2748bb6a0e310f4577500383fa063c27390030a5d41be1938380a0c70c5483148358d5a063441a506d862a051c33982fca0d71a4434a8eaa972327cc5c88b84a0771aac81d4b05837206ec68d4a27944e2c142738a2e944f13942758a26a0d3057424d4fef84023fba4dfc4e5137d419e3558f9a970f08040b849f1a0ce2e1c25289f0a0cf127c25089f6a0cb051c0a48ac2a0c7051c8304115822e04540fa50618e0208042528feea0bf0dac7c8417f865205fa82ec19906a1416e38185eb0d56139436c50598c46037421250498296412282bc09b16f3175c14345c7932610b45bc45c58b8a15542e34233809e08ca825c623209541562ef8288a0a71aac36c47398ef61ce20aac155060d1ebe20987af0fcd414616682cb14dd1bb63bb86ec9f371bf47cd504f9fb60ada826c3930722136a825c0dd056d412633b82faa08f108c7d58ff687a30f440d084dea08b07b47924b6b8d5a1aac5b5504386420e02299c533037d4106281853e906320c40de503f809e162c387403f807e02fa81ec3710ef21c4c19f814105ae0c2a81dc18f098940e60f684de8fe31c243f850378b3a019c1df4ff781ba3fda81ac0b30e521e52819c7090f1940c603582270b4209ca7c6cf8d0a5d030606087128f9f1f3c3f1470b8f8a1f841d141458afa170a0a1c14502860b643b5870aa02b063480a502f832a065c013501586b64052816c729101940ae34086f6a0531afc1a790278cb21bda812c7e90745408e01980b6a043177c145501f83f6406480ec35b0c1d406e3f4852ca03313ac37e844ea02f063480ac6ad0681404e2eb8284a00f066c8034fef87463fbc0b8501185620adc30e8288a01f07c40bf4f1f9e3e0c32806c0cd082920b636284e08667083c19983808c1f1ab40c6837109d61bf40fe85170fc21f8c3bc8741102e0d0419f81bd037e1b64416808d0b9a193c08285f110063cac07e87ef04f20b6433a860f0fe505460a8830a8c0f03f43f782d90cea181c3f942e58d7e0674172835290631d043a545338a6620c2805c05b04913e6e7cd844e8c7f186431f50098b2a092207bc1ed01ed401e1e684de8267081409981d2a00b068c36284de81a3034415a50039efa06fa800c01b05113ffe0c681be9ffb3f941cb4ffb8e821ce27fcc61905693fde31182b49fcf15ec2c985c29fab1efc3c84fbd8d5613127cdc6d91f1b205c3f14f898fe61f827c1c7130fc13dc610483808e1f1c3c3a74f698af216fa7afc20f07013cf60f087f69e6f15dc7f34d3d901e154a41ec6fd107713ac2974839810e02fc06a82b0906f18641594835868220be3c087ec905b15cc36c48298a2e3cf20e0c03f0381150610e8540904f128c79b4823852e34f240fc02d1f11207618a881e902315cc7af47eb8ae63da235bc3150d6d1f7e1c28f828f1300d47cd47678b9e1d9a3c3c2951f19131e28c84c681e300dc0784531806a3dc213dc21b04f509e610d827887970e241e5444f8a2e14c21d5c38707550ec61c383b085fb0dcc17e4233843208ca118c21904610f1e1c483c6854f0dd415342db843a0b6a1c5c38b089d0eb61c383ac875f0e1c1d743b3870e0eca225c38b089511361c5844c88271474209474d8f121d323c0c7890f011dde3c4877683c31fac0f047458fd61d12008c78700211e163c387848ecb1e1c3b247298f0e1ca238ec7870e391dbe3c3876e8e1f1f7c38747db8fbe1f6a3dcc7df0f711c9e3ef87268f831f7c3e047af90221eba3e3c8230f8d205e417882c8f9f20bc3e7477b905e1dea3f9c8350fe51c4e41a87128f9b20d43e647c5906a) (ReplayFast.packedGroup 6 0x1fbc07e85cf05b638fc19c916e863b1bc41f986e907ba0fbc2ab831d0f02336617591968f03402c7f08a7114c60d6c504431d8de21ba40e0862f14da2c3c12f86f10dea0bfc7dd80f3063a3dda17fc6d119b107062ab8ec11d6e30ac6168ed705e2374c17580351e86465c731878b0f2a1e448b7864f020a03f43cb87bb0e6a203c71f8f39024a02542e78781079104562ab8115038240cc14c8e4f05fe389c15590faa0670704157826120ba389a657cfe1195d389e127856b1c4e162c2c1826b1dd233e470bc02f2316268e027878b0f2a1e34791871d0e1243fa0e0c56b1d96160c130826b1d62385c66a858b0fbe40cc4d14115822a070417fc2ff05320a5c6c242ff9abe0a6c76541c183821bc483482551c4e385c31786e505fd41a62ab86f10b06100c372919105d617663789069069a0d3c14381a30c4617620e0c5570aaa070472791998556092400d82868383155c37882eb232e1b940e051978de20d341a782ab01420a1a0e0c14d2322402c0e0508d85560a12805c37f1fc232bc16682131236251c1ad89588383097c2aa8cd520160aac0e04115855e0454157908d232b1bc48c9c2eb22af0dfc0f1834ea11b155c8b78e4f232209547138e1720bb18bc17fc6d3161d0abe37886e4822b155c2aa86f1022a091c12482ff00360a1c727834d23222abc1618ae4822b155437886f505560abc08a834d06a2417417f910f03c602647dd801301f602fa08ac041029a0aac727919104be1bc437a8115038232bc3178cf91c770c647dd4caf9456423458741c184be393c37886f51cba3b2c71d8cd50b060bc43178fbb1d620c7c6e58b0d006a193c8ab407f82f201fa08ac14d0556393c157855b0dea02f405d9193038204520a6c5590aaa0bfc887801d05cd045608a9195195d045637a805b00fe009c0bc814d022a065408c519599f232ec317833b15a9464e37886f519aa016c03f831d1f7546467f091909c9f464c14c828d1c9d464e76582911c7546465048a6d14e2298c317835b1d95439e2b790e6a1d3095c87450e18ada438288bc02b222d268e2b689a2a0cf139483347af885a1eba844c1fd211145ce0fe9172a2db139c8b6470b893e1c2a8c7c033073d04462ba81109ebb15b47ae50c786ea431a839c4e720e505fe107817ea31b12945c046b78e021ada13cc29504f108ce12c8232a1330d6c84c446388da118a820c217208140660fe9018a00f1404803439b870a0e6a3b3c21b0ecd14ee01d853aa31715c43ef4279811a173413c51898b1e164437b42fb8ce60bea8c3c57d04e5461604d80970569460e5c5898d085a2dca29dc26f1f09082e105853aa3031bcc37886611f9d45fe0f581e503a517662ec83d4a2fb09c4042517b80c207d28bcd17901da03ac63b517999e6039c6bf517784d602128bac58b046145ce273852ea2e31f5c3de461b8c3615a2217c53f03c6079c26f86f11e491056063842f0c1210528b7c09b051145b60c79168a2d707f40de516983fa06fa87bc64f05b11c2e38082010e16421a79cc10721ed1c6638c8f390249400e3809002a2cf098c0414451897e1144871403f839e00fa8b2c03b0449458e07e821d0fde0b6c2e49122873b00d41cf878b01fa041416c906d073945863c788070bd9457e7918714a1f7026c143479f8e3a1e7a3f8c7f10b591d3e87d874ea2bb172c3f7515b83d20e028acc1bb016d455e2e6821b0ada0e141cf878b0f1e1fbc40385a30be1405e2069016a2ab162c02782590461454e2eb8288a2a3005c79047a18f420e7a8a7c73702e145362bf8f20a297175c3015105897e4412386c70d0731452641087f4a02f015c2c683ae937f19347ef8f3e8fa708043e8c7010a5e3f3434b47818c9e1cd42bb83850a620414336866b03f2063c4df82db05b213a4262835b028e1f443e987730f021d348368053202d451e327866ca28b052410084a10dfa3fc429751438f423e3a8a0c575072d44fe0278704a27b12fc3688b8ca2773d2c3c8513988d600f2872c29521c944de2b18466a26b02942f083d4a2673ce43c88398a21300d48848f428197006c05f40c98192032c3825131824a3f7e7ef866c940b0dac3734a0186160c3416f823d0ad127fe1b481d4937726ec50289ff09d62802502c4e709d22812884d1090f2944be30086e2a25b12a43e4c7c90f1944ae22186448fff203c3ff51298226118287fc5ad21fe01d2893c5cb224b15d487649bf8ca61ab416d4337841e0cdc1c049bd86ce3ed24ddc9bb137e26f27a7d0330b59268e12f8f4e81ef078c07b49a19342268a891c3390511448634e85c288a3153c22846518ca2195419f47259e721c9288fc64d10211f063e0876ca23b0d0c144511b8d72136288cc6910b51445e07480b8a22b023c05944b5897619f425a5111811e4442889c58900a20eba888c5cb078d436e2c490daa21f0bfc125510d8d761b92119c58b0465442e3e191098e6a0492834c0a3014a0d423b1c68920d11d563b18754a20f0b6c298835b0cd91df634b88210ef91d0e4108742a20b043432a8450a207431c3fb5101801e0b6a87fc2c5046143f62e685f49003200487dc793072d43e6407880881230b6c3b7875080a708640488053002143de25f8450a1eb164c85e50f38e0a1cb2878c8071c8143be875880b0be943b61cf8f550be143ae3c98f42a1d3))) (q (ReplayFast.packedGroup 6 0x160c1aa822105e60bb41b0836b0b560c2c19e80e314c2241416689c081c7179c2ab856b0c0a3a5c6e08e5901c6198c1c280351e860874082908d05121e2c707808901fa08be3f78705045e0b62530c315062e2982071cc1918363a5c6e08e5901c638d23c0c781129132be04d82b09807079c0e680870561181e7f883a28b5741444ab422b8b56054603f81510afa0bbc37986a10f5215ac11086f3070207941078eab05e60bb46ff8e91061600d41898a6114de0c544e0415180fe181c33a8c290456088437886f50de629b460182ed1f7605447bb422b8456097412f8cce994b3ec403a46078cea181c614c2130701181e2be82210c0d309e66780e71ab1181e37986a10c0d1e061628aae81f710f407d467585de01fa318c50b0dc5181e53282cd0b4e255a079c25f194901fe079878100fe0dea17fc15d046a0c32115c22114d902e63398696816b02e400180b4844701747d7407f8de21b94110857d0b06155c178807f05360a641488d671d6a374471e916f05d60ce4730864f020a32d20ccc199069d01fe378837f03c601fc17f919d201501fe1bf821303ce078c107857d0aae1bc437a822b14da276c4aa806f0582336c55a822305d60c647dd807f069e4004158422b8afa0bc46e885831d6a0dfc10981e303ee3f847c9856b0c0a18cc318833d0da21b2c7a1878b0f22203c33a85e70afa38f40e08e1b043203f42c18eb505e237441c28c29184e155c2b586f105d60c64730834f0c9e041430382850fde19ac87b82db0fc2188c115844f210119d61788dd11852309c17580e31cc10cf653882cd12b1038e082864f0b9a086c3188633006a0e1436886cb1e861e2c3ca80fd0c0e1fbc39a90f705b61f8439f86750a62049419e844f0fee051c0df81e101c6254a3c0c37b044203cc6578781051a0a5c2ab857d1b26395c8ca916e8f0303cc65786f10dca1e0265ac2db21d61db2657c57d1db103ce079837a9807095412e8e10980343cc093489180360202447c02f1047013c8aa915f00e9176601a864f1e6d0bfe3788a7105fe464c53142ff86b64642079c22101e5053631a8ae4822b01741de40f381e6045431a86f10dca3e7437886e505e2160c2ab82ff05360a440a6882304aa349c17585d890470a4414d85830c6a15ac448888f155217a46008d271ab6162c4114c0185e2160c2ab856b05d617642c588231c72371472d916f0c9e041419c8090904720042d645d99b2e384c7018e051e8645bc32781050f160ce407e82da829b0bc42c1856b0c0a089c0e088231b3e38e46008c03029a00d47a18e2d0f161e44327810501fa203c79b82db05b219b43478673073a1ab437642ff85e2160c31a855714da095412f82ff1b2e384c01a8f43224e1e3c70a880705d63d142ec85cd1f56380a17fc6f10dca2c3c37a82ff1c7610a407c8c6d01d6255217fc2f10b061bc437a8e3b1906334417f803507ce43fa08ac6350852155c2c182f1022a32bc14682eb196a33648b78d2f9f56100a66cc6f122ad32d66d48e491c623d0c32781050f161e5407e873505b60d5c2984caf8de21b94178858314da32bc12a8339104638846cc8f4305d61e2c70480fd1937193c08282da9047155c66c411585e2160c31a85551d6e374c7a1878b01fa2a541788dd30de21bd412a825f1e723872079c115044203ca374cf4f073d18962c58e168b5718bc572431d8b1616b2079c31d01e6160c17885ab05320a5c4118d751a4207047a18d2f0f160954791862522aa45d463e80570dd235da2d5c2f10b0616ac12a825f19360a6c69981c11a4d326e70e906919b916ae37886e50ad6189464d862f05362244554888f14fa34cc6ad8d110bd20aac7a18d270f161e342c587090b56198c3f74c9b9ad23adc6e98f171e8607043c58e1d1e46326a312c5570aaa0a7c15e82bf0c4a10f449e4c9ba2aa45d466e80571d721ba620c8f628383155c2aa919881e71bc41f986e90b42155c02082f103820a641468c9b05920b1c12a825f196a38ac65286d501e532d61759069232e45bc65a4c9b851a0a647f08c9b2116021a64dce551b521b540dc8a1a83831bc41f986e907ba0fbc2ab81c10c5e0a4453482c704aa097c7138e1919361b44079c0f31361389e1759069232e45bc6554a698c5e2a520e0c2eb05e20704713431d863a40cc82e8a68a21f202c3c9918ea0bb1bc42c186e514ca095482e910ea33b0bac1a7510f85e234bc7108d991e8606d43ca82eb0e6a14c47044a69a0660c7437885830dca29a412a8d271c3a384c3178033161e1b4470c83d9224e3852534ca6d0c5e0bc45345033a0660c742ab86f10b060bc483486e5221e097c8ce862f19b232ba8cecc7d19d6324c0198f43036a1e5439a87292337049c00780b6a21f29c488791919fc22822887c35b19b2298a819c31d0de21b942aa8583206618bc5368b0f04be41a46688c6d05fe00cc1ec90ffa24e334a834c6f10dea38ea819c2f10de21bd475b8dd31e861e2c07e8a6904be3ce666e805b1f76443c17b8e631c7f041487b4a6994e2299c71f85030a1a13e45358a0914d207f48334e3f9ba635a40eb8ed7036e282218ec6f107e60fbc1ee86e9063a38fc3c0d1950f01393e0f1837e9c7f0bc41758e270c5e29b458782550da23862713c5570ad63b0470e8eb71ba6398c1c482190b163d0c32781050f16) (q (ReplayFast.packedGroup 6 0x2bfc4ee8af111222b2c0a4820106e619dc1d187e50fc21f1c3b987f3090e122422483a9074e13044ab82cf18520c3c84a44c18a2e1bc430280c70f5e1c4c1e084c30312138458142ffa1161c0c079862320a2105411a833305fe052e28b86f10c0a27444e5890513aa0dcc0a586730406031c24f83a30f5e1f943f083c10f8e1fcc38984870986062422484e113ad0bfe38180f30c46414420a82350666297c10083a30fca208417f837b0702078c8cf820107461fa428b86f10c0a2afc56189450e1619c43d784490782138456284c10fee0dc41b08aba85ff0c9c82842358642410c11a8f3081e7188c828841506661874310807f0de60bfc079909321220cd40fb81e503ce08241bd907515c61c0c5705075877a006c11b907495c3145c24c849b093a0e4c1d18adb139e2af44a48a210fc215a41b98147018e1174389818f15c103ce573862301e61056571842b15b503ce57180f30de6414417f83330c46273c83784a50dfe08041d187e50fc220843d68415064e467e18a90319c1e418c81880b8882b251420a8abe81e703cc571519d864e46661b5837a81e7121414f9051049e03cc37f86f305fe0ccc4e78e0f1579465e45e8568914f229c2b442ff86420bfa8cac2df0615412633b814b0de21bcc3e387732091464e10084a5213a3e743f25051a11641428c8c15709314126243904908920b5c33050518c320cf4572500b86c20dea03fc07f20a229fe2ff84430afa191a49fc93f058e0aec4b4493f94fe0af449f4ff1a01629aa7ddcff114112a9e4a682c114cd2a8e7dd8a708a5b2a9c2964a99813e0a1a547c4430c8d2a160f5849a942f1dec3a54a0786ea2a64551851d0df22d4418c8361142e2a145038a8e9f1b3e34222518d8d5a1fd28b4c14706322b2a354c6a9045a0242376c2290d5a1bb28afc6ad1f3a1fd2503c0cd03f2281a8abc18d183543fe0c68147105143ce3398b76a0a3088482850d7a13a2c4480c8a2ca13b1294834c7010745414603f861920a241a4840508d9ee6420e1778f92a103257c15d8936a0d301fc8288619057a41761638a76a0a329944a4807f0c320b04557503388d2101a812cf9d031a1d22805c95305822aca800c905058227227ffca6f12ae0b0455b4ff192360b0450e4fbb92b20b0455c45ab8b562a827d8c3291ebd32be6579010927b25e45af8b6316ae24f45224f9d828e1cec410817104be02e27becb09062a2b1a411c8230c0d3dde3128b0c9d573aac5834f63864a1a822d5c9a9058e2c1a0e0c5ab059207027a7cf7d0a5d2a9e7be91688f3f0144854879f00e926be55382c7135d3ce63498d829d5726a415e8b4a9d3324a415e8a3a867b0cf474bc2c90ea9387670e8a6505862aba72cc6f3066a1a8272ac2bf059625a271ec2bf0596256a3c0c7811c770afc165895e8ddb0dcc33b86ed212938e6165898e9c6f264c1658ae69c6b13d429c4e318a0614e2716c1d7144138ae0a382fa9c4f07f41ab8ffe9c331c04707407f8b0201fa708c6710911383e1008d589a7b34f43364d59a0da12948124bad89422eb20afcca521ad043e087815e9a9b19cc18a86968d971b2c3f94d258976114c25c4cb58b1a0eca64cc0ed02e105760ae830c984f00740404c03864e3dca52fca5f112114ce0c7853320a52ef6307901883b7076c0de4b5186d23f8255ac6ad2105281e0c686ad183524f621688018d5a13ac7cd47559c32299233acb2d0eaa29b44aa82c1156916be40085ae84572f0450384a1177903ce2c68057045608c2071c4bb097211a424d407f844201fc33a8cb480ff19d4071807f18060884079462596a20af44d740f38afa03ca0e0c93f05962a9a079cc29165a0a7c1c0820f03ca3dcc2b586f30b061a846ac8c9903823cc4708842901e6189449e89a9135e244c4bc8e0f20c518961638c27138e2a845538a870536418c6928d570c4a3532079c2cb01e60a6c3178d569c231bcc614838103ca083c3508d5919320d846974d599ab2384416389c7154e0c546668a869c2324f44d783171225356616582c9127e240c18a8933199b0bb41854c99993235641478e3699330a6c1488d30980719d4071807f04421bcc2aa83811852082459681e5008202fc60182ed00360c2c12542559c1e333412a8c989c1f097c1298e0e81e73aac6678e9901e6223c7084e1796a60af44d841c78132071a596ce1705960afc1648930952b387454a82bb1659387615f82c914ed386e03382489c330b2c49b4caf81aa32ba3a9c58b22aa1d4c2d647f18b161fc270bce17127a0aec4b34e17857a0b1c53e4e1592260af44f4499193220af45964e05952a0b1c4c84d77a31a27ba411c02d10451c5638a807499b335dc66c4dc1894a400a6bbc6350c6637fa66ccdf50c5e37ca56ac36106d62b5458784eb0c1e14ba65ac3811852083c0424c1b8ce6051c79e4301860207d260cc701040212941d140cb8026032a52fc4a509462bf2448c9dd1612128457f479d859a25320e3c1c7017d1d563ce82c3059a250a167c2310eaa0b3a3cec92f058a297a2f3c01511210cf653282cd129108ae3ab879d0a49054612f8a6481c701fc2be80e3116622d41aa86f305de0d841b583690d423dcc1c08ad5161e28ac5868b0703ee083c37c860f09d642744ed40e38456054403f86750702083c0f281f718523dcc2be86f30d42) (ReplayFast.packedGroup 6 0xbee0208086859f188c30c8527088e26242528701040201fc30e862101e61bcc3188801046a0c9c167838106f612e4104835506c20dac751831505f625e2400c6190c62381407946318c461864293844713121294100807f0c3a188407986f30596200411a8327059e0e041bd84b904120d541b0836b1d460c5431848019d2e03ca244c201213a1f9441084a50e02051c6ac848920c5148627185208ddb3c5c699419986ca0b8c0cc42fb96be291449e8b5716c60bec14888348d530c540ee463192e2247c4b6897b085617ac400460f90960b2c4494141838226ba079c1410c1e03cc30ac5bb1cb103ce0798c2906560502079c0f30c2a2aba30dc32d030518564a482c114c9183e30d8ae485f7080c21683a282833ec40a0418b8ce6051c1ba86f903f21dc438987f320da0bec0c586a8828342340a043a59efe089401d80f884930c2c1848159049105060a0905f07490b7e37882de874b183c4ee89d90e02145c03f88630c36276c7e780f313920504109837f18520c3c30289df074a272c4e9832702960ba433b89c1139a1bb44ea460f8282183c30a905f1621185630783a515962c2428b807f117a186c5868fcf01e62adc0a0821306fe30a418786050dfa2be4193814b05d219dc5378ad70dda2bfa307c1410c3603cc03f860f160e0e9482f8ac70c2e2bbc28e88b11f9e2acc109837f18520c3c3028b0b0df22bd4193814b05d219dc5038ad30dda2bf2307c14104260dfc614830f0c3603cc03f86050a2e080438084a5074a183c30b8b5120be0c9c0a582e90c6218545668a2f15722bcc5388ad906e6051c06690248c2b129438082010a2e03cc03f86050c2a2104297885f89d62882420c6730fca1f847ce88ac8c2b185c50f8aab157e2aec30a84eb06ea03340c6867720ca20a2318cac115f619cc1b984a50e02080428b8a671f3a46345684615913a3f3a307c4a50e0208041878ac920be0c9c1b48b0f14da28ac22ac4eb1f3a1f9429743a58c3e050216fc6010c610776100909d1f9a28920a0c61b01e601fc0a08fff161a22ec45c895713ba2c2430b820315e210b4193838106f608241aa8a2d02960dac56b8b110c1e435a0a0c61b01e601fc30286f302822c1c4a98ab3116227647f8861703fe0dd47e78aef0a3a0c9c1c0837b03ca0824514814b06d62b4c585818d0df21ab48ca8ac7028e19cc88141419152186c079807f0de61c040a0838106f607dc0f2820906aa07744ed890510c6217c43089b50c2e3f3c0a5836b13a211544e689df085a183c1d141dd82820dec1aa8381041207dc38085170c3603cc03f86f3094a07744aa89431236185c1ba814b06d6252c4a38959019a063435684eb0a5e20a43f08147207a25120eec4a502820dec1aa8381041207940fb87010c3603cc03f88ab0c2e077418a82df143e226444d8abf02960dac2168abb074a2b3216fc701094a22ac30a86170c260d54379830b116a0d8416f88a71f9e10b41c1884110da227c1d2c60f2139077630d870106f60e040fb8209094a22ac30b81e500fe1bcc0ee83a510da288c7e7842d213a1f944108a25232a287a1d2c61b0e020dec1c081f704121294455861703ca145c079807f074a22d41b0836b15b22ae45798acd06e20634062842d028e3e0c84e48b58de60c2c1b582df11863f3a1d2c61b0e020dec1c081f704121294455835503ca03cc03f84eb0a5e1f943f0873b10421de41d2814b116a051c51280ed170d22d644d88b4944b12943809030916b2aec44c860e874b1bcc18582d721320d8444f82df1f9d077630d870106f60e040fb8209094a22ac0f280f300fe1bcc7dd81dd074a22ce8ca8fce91570d5445988b515aa28aa22ac49d093e2754227c455092d05065a888a901e605041938fbb094a080418787010a2e03cc03f86750c2e0c640a583a5128625144a3894b089e0dd40a3818d019a1d221d2c07f01e619d40a5861b0de20e94551836b0c021b920a5c3611c9e052a227c92f1f3a25121d2c4a50e020804275852f0fca113c531835b0749113e1608f9d15550e964408a631106183a0eec897058222120a5c6130de20d3c1a882e3050e008c7e741418e02145c30d80f300fe1bc44ed89051392218c4da8a5f0c2e080c0628fcf06422744216814b08aa05043f09019089e277c271912e82830dd430286f30f5a40340ee83a50e26050424d48a996a22bd45538a2506f6186c1aa8af7129a22a4455861706c20dac5758ad115f610b45de4aa7864e03cc5538ab094bf40044e0461b8c3630a407989d7864e3872456cb7714c522462e88602904714340eb41db83f214bc3f287e30e761d040ed816e8f03163c2de461f863230a230dc0f30f01130e30f861a8827130c20947af85c60d3a079c0f30c322b92381c217212103ce0798c0320a10776378860503ba06240c7841313ae0f0422e84e08cef1bc437984550cc1197e1c9838f115a1d8c44e415b892e124c0ad83bc89830e4c1c784928913208c05c43a78726197c2b442cf86660dec1c081e503ce41d424d8499072612ec22a856881e7188c20a80f3059e2b8c82883330e06273c1d383a989422b7a1d3d051046a145c84881f707461f8455e833506f618141b5836115be2ba4567867716ed0b3e1678ae285ff1ab40c68f3c859f03cc3119051082a08d4199824f053e181428b870305fe)))) (q (q (ReplayFast.packedGroup 6 0xcf619e8e04874f01841de41419f6205020eec1dd057a420217fc5db050d0aee7db824c854f0bbc1bf422d804204fa0c5c4f909b10506845814082970bbc614414181e6062c15382bd0576240c8ce82a7031603cc15e82bf1226245c5a8890102822444116890c8283062c07982a7057a245437c82bf122601fc0a082e902962422174c4eb211e11243bf829b0e8a389a153c141031603cc48382c713860a9c60189e6854f01fc0798907059627a416389c3233a27ac1538b51136d0a9e30b89e5085a02bc27590190fc61d04713814b13c1062e0a080f3054e24fc60182a701e60ba415e818b16a224aa0c5c18b02820a9c07982e9057a26cc17f8f7701e60af44d586170b8e0e9a224c35d211e11164158444874f03cc03f82bd135640643f08779211e052c4c242e982820bfc0c582a71eee03cc49f89691806050403f8b5501e62d341748b5114790ba630b8b35085a02bc27590190fc6052c3a08e27164d062e0a080f30316467449f418b83160dac7c942a7a11a062a116c43f2081077682e895e8317062c82f818b01e6077415e82bb045a467449d422d854e062c0ee814106d60db407982bd05760dec1168327123108b61bd830f05d2129438082010a2e185c36480f3057a0aec03f860502960c9c49c8847109224cc49a8277031a051c11642e986324662153c18b0282417c174422d8ce60dd406690c70ebe20943fb82a701721abc358822d0ade34f2174d19d0ce90b7e193837a831703cc0ee82bb028218140c582df0c2e0ba46148f91064e281c55242e98c2e03cc15e82bb06ea01fc30286f3135a21644cb893b0df23f3c28e8b51064e052c49383811302079484786ad232a1dec4bb867310650b7e0c580f303ba0aec17f81411d5641bc550418b81e6077415e82bb06ea0bfc0a0807f0c0a145c38084a503162d4416f814b074e30a47c8830f06320c9c1748a0d143621ac50786731f9e1ab43fa8a130cee412450a43a796a2248216fcb511d3241bc50c418b894a1c0410080f303ba0aec1ba82ff028201fc302818b042630a41bf8319064e0ba41aa83610892185c16f889515362a2454e8fcf230203340a38459074e2a7a16fc701057613ac29787e10fc61de440b908f05be2a2c4448a8d1f9e11648c044498e02145c1ba8aa9150e2a443398ab5211d062e2528701040203cc15e807f0892052c0c5830f062a0e040f2845512f625b4275907d211d1156379919506163f3c16b885b10aa4264275907c831701fc0a58617094a1c0407982bd05760dd43028631031625044cf885b1332261c4bd83271f9e03340c6814707020e9c41481e30a42269a0c5c4a50e02080428b837509d614bc3f287e10ee61de4847885110a625b44bf86731c5603343f986530cca062a224c0f3057a26c433a84eb064e14bc1bd87e106c21de48478982874f139c0c7882885bf13ac38090030536414a0eec14101e6077482f836b06f60c9c59682df12c20b1c53d41dd85fe050403f860503ba30a418783a708922d440a58319064e28c451f8a39141628cc1b986730df2145c10084a522bd1126109837f06d228ea1d3c1dd04260dfc614830f05fe050403f8605074e185c30f814b064e0ba422a88cd169e2ccc58d8b231f9e460437c851d06e619cc356844916761fd433b87c7210e2d0a22ac1f90e02129422a8b1f119e2cfc5408fcf23023e7422c87e522e62d2222ac4a50e0207e430284eb0a5e1f943f087c70f9a115431087010a2e231c87988c48c433f3c8c0867708921164843903b1681115653d8f9d162d0e9e0fc830f16962d4c38084a509d614bc18c83270fca2c747ce8a7c83bb0bfc0a080f300fe1bcc0ee830f062a0e040f28209074e28c474c886f11650e9e1bd8355070207940f181f701e601fc22a83a71636256c58f8701094a02bc0a58835031a2c4a1d3c61306aa1bc437a86f306160c347db83a7232a3f3c1c8884f09c202bc4658dc1119911561aa8b4b16a6259c38084a5015e0d8441a818d1649077617f814101e618c422a875503ba2d4451c41dd8c2e2d4448e8a310c4228d419381dc8eab2d4451d44558c6203cc03f860503f21d5430b814b08aa25945a78b3316362c8c37c86ad0a3a031c1b9915688ab07e428b8701094a1154193837b06aa20044b5895b12ba13ac35683730ce63e242974801894a1c040fc80af1002063441a8b1f03ba2cda41ac4eb1e9e4222400cb131642077621681dc88ab129438081f9100224c44b5845512b520061638a8114f229cc53a84eb018e0dcc87f475583f22d2c5a9867512ce2c7438084a509d6051c29783270fca077439d8c988c631bcc18c838106f607946664621923a0b1c50545ab852234ea17fc14105fe275c61442ff9c7603ca167c01b01b240420e0ced31d9614d476b4141a1160504167861901e6188450189131ee60b1c19389c68283186416782ff03822f047b980f321160c9c0a041c1a11603cc16582ff059e18644d58c0303810bfe5a8908b05fe3dcc30c863101e60c9c70242ff8c620b3c30c908b05fe46742d542ff8c32188c30285ab14ba2e9c5e189a9046a07e428e86f9018e0c9c5b0837b06e619cc0a3836105fe2db2318d08b0c4303cc16482cf0c423dcc19387548c4338e407942cfa116186416789f5059e03cc165890a859f18641678b95211638dc167d08b059d) (q (ReplayFast.packedGroup 6 0x28d624a849303e21bcc2124a259436062c2148e311449108620f84210de628ce0f8849a945f07b427049dd8a36145c5c24987883e10843789038905b136426d86f120891e6e0d1882c885f13fc26c418b885e146428b8b8b085e147428b8b750852117c4ee879b0316107c1c78a32831727743cd86f1130e114c0c54987885e145c5bf479b8a36145c5c2842f945e10bc27a85190a36140c5d4442f945e261c4ee8429085e28bc3cd4a33883e3c9424583b503da1b042704a2f8956146451784f516f91b0635e86c10ad128be214909693bb146c28e8a2f079a2dc451783cd13ba28bc1e6851d09562dba517c987143612ac5124a238aee463a50cc5771431286e28c8517171508b600a822c942b16443408568808f011c2398f20940f010405f49e5836e1e9c4efc7d909dd1ede0218f208f4300cc3d089fa8f6b2f8c5118bdd178a157c3da43cb8a3a146404a85cf07951ed685e8be48f63280c4f28a0c8ad715242f6413f803a04fa22fc5830b0215ac22f851d0a2e30ec3da87b70f62281a3dbc79714060f9c61847b588be2f6c2be8c39187618b4214864705362b922b5c45f0ad615f461c456b88be30dc2b58581187515ae28e85170c5a10cc3db87d91419117e2b58a1b08be16043da83970f16277c3dd8a1293bf10a43c5878d0e0e1ecc4fe89df18ae30fc62d848b130e0ffc1e6879a93bf147428b89de930f146428d8b828f37147428d8b7088bf286c2ac856b0a3a145c3cd80330f6a28641cf878b0f1a1c1c3cb87b313fa27ec219862d0b02315c61f8c4b18b6132c245846908bd1e6e2b5879b14261efc3d2c791072d1e6e50d898707fa286c27185590ad6147428d85170f3627f43da87a51e861e343d984330c5a315c62d8c3f091611a422f84f517551ed628d85170d220e5c3e484a68f4b15642b5851d0a2e0e5c3c687b3145d1e6e2b5851d0a32145c3cd87070f6a1e943c58433073e18b400183c5142928be219862d18ae2fe462d8463187d261e2b5851d0a2e16045f5862d130e10ca4fdc51d0a3227ea511cbe317a22f742318be4943715ac50d851d0a2e288c1cb4a258a322df2511c78d0f66281a50dc57d0b02318250cc39f1faa284a50acc5f17d60f9c6254a138a32146c326844a930f261c1cb4a0f8a32146c3268a0d22e2112a506c5190a2e2832505c5190a3619345058f8e941b1b442764a0b9faa112a503c6330865280e28e85190b960f0a500c169095127f628e851b217d27ee04783c493e306dc27749eb878a27963cb87d493bf18b421949dd8a2e14745ba49db83ca125232ac05107590b6632a82d88793172c1e449d78076016c8b349cd8cfe1bda033c067139927562da85b10ad1274603f8f1c8dc31864370897e939b16741de44998d0a12624e5c34720a926be30c8f27135e0aca4e4c55d0aae170a370c6e1030f10fc0c34933942201bc4dc46e18c32272c29a86430bf63e4c4e586190a6a190c3708f730a3e0c9c1b089c909ea24ca4e5c43f212d0c061808f2693933e4c7b9861906320d844e18289138f0acc15a80d90495270e00d80d504963c9a32bc65b0cae1bda4e0c6810dee196c24d49af81aa0a224d0c17d22f90e9e7d78593074e019c793499f8b2a092a4ccc59504ce0c9412549878f6a1e3a4bfc43f0c89099e1338fd092f707ec1ae80af037d1f06327810d21ee1f041c549718af216f24b4c67b0cf215a24b0c32b1ee117e62fc86790d41252e198832d0b8925060a484a31c2124fe2f9902d016913c67a1888f09e124f62bb85310c9e3f7a49dc043215524e62ea83d4926b46242de49339f2a4622290d037056e188c290493187220e34203491987220e342b2855b0c060ffa030c061077d24364528026920715542ae8602919f0efc0308f249187017404148bd83f60d7405785329177174c30148b98a161baa45ac5b30b6e1ad2094c5bb0c89048e09480050245057e028862f0ada097c0af48b38702079c79348b1805a43a2456c5731ea1113e340844e91570c5471548a98c224032344c02f0731066635f819882bb1a240ae48a78b3a386a048c21d0121050e0a3814290a318dc428489f8e0214ba44ecf55072d226e01d886e91332dfc5c0849f16f521ae4358bb2912713b4447c7d70f1d21be2c0822490db1ca440685f28b331664123486b975a27ea20ac41515c9218e24581188e1f0254865405780ae1c3a106c14f041921860178f3690b709644474853901e193433648518b1e15e42e0484f897612cc0a9849a90972a5c54984a51389212601a8f368a5b07f42964847843e009a2e3c9ef0b8e2e02420c2ef04e520ee24c845886370c6c500483395c612944e744578976115c25c482fa03220bc80a4455893a1152415c1eb03e2029c0a748239a9e039c66348018276208a3fac6f9094a20ea3c0c11b02dd1116222901488ab115422c477b9c9a0a84712475f9d461a4c77f44f789ee1b8a3aac3f91e051d1602b8cb4889318dc22446f59aee2dfa358c16113411abe1c081e50619165e67985971d4519de31a86b68ccb06ec496452d831a14b2329c443080518c62758f8c845708ac32986311405194e25284a3177518c624f89fc8c433b2c3178ec88c0b034c21045c789462dea2cbc1671bdd14862cb83b888b327c45c8445589824642224c5790f010aee37886f50575026604c809703e9) (ReplayFast.packedGroup 6 0x14bc21484e3090204ec308887b0f36413426c898710e607ac377887716ee126c207894110f10136477838f072601343b182318a4e12e420d404d809a0c3c18a8f7110e1013610086fd092a0e341c982310902138c29787e510420134550850d10e108c624a811b027605bc0a38870809b080437e8517092a0e0c1c683930ee6013433182a5028e19cc4558d4d20da05bc10e81050ade09642c5804f023600b479f84810e5a138c79180fd0fde14bc8ba82310fc218345bb42a5871a0e4c438819182761434240404d8ee61254100804d02de051c469404d892a080437e8517071a0e4c08d802d0902138c29787e10fda013408181270e5a03f40c888e70326234c118ca87115506461c1839107261e6c27e8873107e21c40c8913f20d901363e684e3005a12541c883931f7a239c3cd84fd10e618444388b770d2e22ac3a6906d054a161c082804d04b208c409387330ead18461c783930ce219cc44a46058c22440a250c8f50ec6235224ac495093a24c4471442b871e0e44214842b0c0a238224ac8e3119a127446c849509422192466c8e30a0623a2311c37503e62332260c8f10c46233224ac8e5093a125426088f910ca23a425288ec91f3140c47148d9871a0e4c46c4495871e0e4c24a41ef83de1bda46cc13708fd214e4298808910f07cc44348d78dfa20d220dc8f910ae236446b841a91f3009400f802300322434479c2bd119307cc46448d9871a0e4c179847f11c5235e1788fc711c5231637786a28e4b0dcc1ba88c4885f10bc011838d0a2202f439248859466109a0f9d08b03e62d4443a48698c32008c2b2832713ba0e040f38acc86070c0c12546df841242420f9c88503e6229436f86e110ae188c47488e103f623bc1ae80af09c610b480c87e30e8228d48b68391072623643cd88e68dbf215c0d38023003202fc27186231fb208d4165855b0aca180c0578391072623cc47f88d70dbe0d7443488f90f362b6446f88fd0d5a2a94148882e90d30dcc063851d03f6063c0df873f0e26051c19988688dbf0e341c884290805183e1b08f9283e7221442b81a703e646648ce801f0ac20dac18c837f0496079c30782b683e7008c2b281f307020dec0f3836305123fe20f9d19d004615941c8839315a20dfc1b186df051207cc5178ff895a318640f381e915a23c9c37b83031f812b666018fd895ab078c1bc488590ae2d444424ad385120aca307c60f01e52b16104832706d20de2442c023003202fc4424931871a0e4c23d489590e21d8c43c488590ea2b4c1c8838d080210a44988ac503f62b5444a85e50ab615941c883930c062214370835d111a419c552888b0d4e136256ac2c711492b4e1b58ad28c1f0b1c3074ad3926218041c8838d0802188c7c9844695a3008c2b286f10d762b3614482b483e7009400f80230aca15844d78289034a092c7fc81e703e607c41c083031fb92b261c8839322352b161c68391080e008c2b28ac513ba0c9c1448381158f079c7fc4ac58ab615948ce860291ef0d8c7278fb490f721ec27484eb11ed21ee43e84e510f512560a98494898319f42604ac382761202217c39107261ae421746238c460e3c1c880dd084d185e30b841e8a2b037479741d5864a19fc18581e51ef106562aa855f0b621452096c195025a07524ffc20913fd1dde10087f50eee22aa55fcf1b20950c8e107832307012aee285848089a71bdc2698464956b1b6c37b4ab187ca3c92232c65708c92a9e32186450b261d1a552c4eb03fa3e6a266c4cd0d8d2a8e26984808ba317442e986f6954312940a38315170d2a2e545837e8a27144c3924a9f9f4e15a42eb82b4953b132c2894a9b8ba2175c06847318d263c32310cf130c410a6614c8730913b22742f94a9181d606d405a4a8d80fe224253dc5d714f52a2e0f382b68bef08442fb4a899ea63832543c64f05b52a062b8858b0dd129f60d58103024d09ee19d910104f529ee8a98285013e0ada53cc0351fd529d601d808094e7175c8b74a6f840641a252fcf9902451d8607986408eb729944a4806f139d0b463ad876105a1057e015815e94bb105c0334a458b6a25a251fc24b1f5a017c15a4a39828e05dc4554759852617d43ac8f6e946b06341ad81be8a6713a429944258c2e0edc212422f811e456210cc0fd0432193c082822e8a47148c8154a258abe15642e1444f88b2113c37a49dd86c20b7a173d02705cd116e3268107215d067e0cf845b09b511261348449056d1d361b981470e99095e12b82590d2d1ebe35f87ae9273240c7b4482da10a0bf216cc31902b9043608682d8821f043c0fa4725880224e420445bf8aba155c2df47058aba155c2de45159f9e1902111c417044502de01881b5016d086e0228f84811b086c046870489c31c9409240578432015a0afc0e702bd124681a87de88bf07941c0441d9f9e19121e9c593077106860d083d28837084c1bc41a383461b141a743b58b2642ea0c5c4290316289471a83b487a7067c01343b58a3a145c5ba8a250316117c28a842908360e4c4ee845d09860f4c24883b50d821bda1e9c4c3083e10941e981f1093215a220dca25079a10a4512882d0a36145c20d84f91755106e512818b085228d420e86f30de2106c84f8496883b10a4512841d03e2138220ec429031628d451284970dde1074270c3cd1e4910760f6841d09c1))) (q (ReplayFast.packedGroup 6 0x15dc7a191090f220c5486841e983d2456a3abd13707a91d3601a8a5e8e1b00d438647378c9e198a392c66d0a9e3902360c6d1172d1ad6496892509ca249a0f4c1e9054d133e09d89fe85af133c551420d8632083416b830a8d5717ec2ff85068c2b185409441cd839a021a13dc64f0ae61b4c2e6866d10263cac07e827a8d3f09b47cb4671820e0e2a331c5770da244ec7c7406580ca45ea32fc4e91179194e05285e1050d18c67e88f2681b7036c0134625914e108c03342d180a203b465290dc80030004006812484f30a3c16882788c47177c283401980322a7a0cac0190329184600c904e8c1b0064522460b80321b02304c0191429068600c81a0883b006420e4607803240ba302c019116917e600c85f88ad300644b4456780323c7a2b2c01913a9158600c882a8637006418d455b8032211a261c019098514f600c91808a5f00647d3452b80323f3a28fc0191f51143e00c86b4829f00640a741578032055a013c019004d141e00c85688a0b395431244fd8da217ca27dc76d0f7210d2260c1050c9e02421c1c1fd070512ae0fe88d686fb1c041be442581b61092250c6790d3d125604d89ca8913062c5fa445f831630ca217c18b18a110ae0c58c0a8843062c60a441b8316301a209c18b17c1103e0c58c528727062c6204391831631321c7c18b189d0e3600c8fda87071bf4318437d862a464a0a1c21d02850ba637e82e886f307e43fa431381a63c92108c2110a7d0a8e0c58c22832719cc0a383750a32064c0f08c1b0eea0a8c17e42d783ca0de2164c1e707010a9622f830684ef393c1a5420d8dde0d8456a834e80fb006403e820c846316541348fb88453122c81b41f3806a15dc18941bd972629342748b8a809b1bcc34f402380321afc36189d4803f357c76381b71b95006645280230032424c026401980320afc16488868033008c7ec80192126215a00cc8eb01be07cc0118fd9065e06f400f8561003221a41268333010209ca0f9c02304523f620dec023063e008c0f981bd1fae117c06042298b7623aa10ac427088d06f6011867f021e23aa0c8c6f30d4105be1bd814985da075202bc58d020e015a087c5bb0d41030633f830c809b23cc42b40238046238a012c51d0c09008e4768025021e23a4026814900462194214838f07261d8c3808495071a234c0a38315083605ba011c02304520132011c38f072605243b1810f11d2008c02683830722085421081910182037c3808383092a06f460c852b10ce139c217885c837b1f843d687e510421c0424a886511a623840a383150ce6383c6a6906302de095c01684890f3e22a20c8c7010a2e26240c888570fc2080c43288eb11ce06f446988e10f5a051c3398609018e1c4c20987f2842b0524087804d04ee103c2238a05071e0e441c986ef0de222120c8c495183229bc421416f8402181a0a4c10f009a0e341c984b90a1611ea087c023009a1414472838f072612ac4ed853c818310ac475402380460096026838d072604dc55d402390ca0134011838311cd008e02682d70462043c2078215029212541b580230e6e0a940b8402386d607cc10a81490a3612141c18025003e008c1c683930ee2030443e862310b2063c0c88712821f08c416b804d09821cdc20782150ee2052428d84850706009400f8023071a0e4c0f9836b0942030628f8505042e0df424086e706321aec39281a502de043c0c980c0898308c4026814905ae12541c68393081e08541b584a10a0a0df4240830f0f0112861b5885900de0b7c446441b82362aea207d05f009908c62428230870713ec56442d7809a143c1c68393158509de285804c84530e341c886010a160ffa10ac1f903fe2112026c04d06663f620c4c277105d013602688e9031221d41c683930276141c24041bd86ea23220c4c04d031223a20c8c0c7018a13020c4c1a7004600640c480bf0a06110410a89188313156c2b2838d072206243018503087e10020c4c38d0722140c203416f83e6231c18c832711a22224114906c809b2194477804d032207cc24a84eb0dfa07f429787e10ef2062447d88cb02de046c0de88dd211e22ba0dec49509d61bf40fe852f0fca20843b9873b06c206f446a877720da2a846a682d704b20bd4193888a837b0d8418c82dd05e905be24a84eb0dfa07f429787e30e821f9439d838f072606f446e838302de45140a384a087070d84152c30f06f506f61ad8fd28313125427586fd03fa14bc3f18741071a0e3c1c883930f3613e4240904d09b2046c0c481e303d61bbc0de849b06aa0d6c46d8379061e45120c8c18f092a13ac37e81fd0a5e1f8c3a081f3054a0d541b0819112f60e0a0c8c4eb0dfa12540fe852f0fc6205c35586d90bca063c41a80a903e61fa428b838d0722106c207884d0322194c45b441b89d61bf424a81fd0a5e1f8c40b86ab0db217940c7883501521f843bc838d0722416c14a901510aa194c46f42a5831e1aac24a84eb0dfa07f429787e3102e0a941ae883505361b62152c1f309d61bf40c782a4881f159c2ad85650ac2465a152c2a5070712540fe852f0fda145c44b8375018a20a43a681490cbd0a967c8884c8323225c1ba860b0fee19c4339865e809b0e341c9804d03222172026c38d072601340c8887e809b080447786fd0a4e145c24a838d071e0e441c9804d0e6e1cec3e287e51832) (q (ReplayFast.packedGroup 6 0x22163b18c6e90fb1a4c43f8885053621f43b18e90910b35cc3b18d4890ff347c14d8dfe90fb1a4c777487b8a16101a40bc81713ee21e643b829b0a6521de7d28c6a902f21dc14d881690ef354c3488d5690cf2a742014817a0d63aa23a9c83f0ea6205c16482b4907f4674432475384c20cd40a082b28d071a0c3438fa102d20a3c63546ed98f20a3c65946e9976a2ee42758a568d8b1b140b589ee8d8b27bc0b38ce50ec632f2358cda5051e346a343ce33051e354a341cd0f051e367233bc6870d06141a24fc92b130a26ac41789b2845708ac16586b1093d197e48582cb13e9197630581a109bd187653d82b28b5b2d6c165896e868b264c1658b94863f26cc4d58aa512550b1e4bc89131c3226a2050c3450142454a022c6771c3100a616f8029008a0b1c2be8f851efe005437682ff050e177c4e4869b06f50b1e014887d0c820dec1958140851b41e487d404580520b7c146857d1efe1bb443e861915163e14022857d1fa23e7c2ca831f0cfe20fc30e82f50046177c305865d0d8d0a3643e8fe900530b7c2c08ff510de226c0098015005216b45bc9009058e18f41d2828d10f2197c43d428d85be160401482c70c7a0e9443780130b5a402400a8b7911363fd4146829718ce348c32fc2530ea50b1e16385ad8052197c43b8f9e863f3f4418f8f9e80530b7c437801511363fd47cb802916f20dec7c888670ea616b443d825310f10b1e16f8a9480530b7c43780150026179443e861906f600a42218f930cbe0dfc322832b06320ca4113830303ee079c21485d10dee3fe414486c50d76217416389c50dd22a4a42ec995131e419c4c64029852e0b7c43e86190c4e21bc02280290026226c7fa8f9705d6197c7f086450632092c2c283f110ba31bc6318c691f921cf242ec85d1ae6344c6b8825f0372284242ec1791a3e352442e8d8e82f3097c0bc487d85be1b96845833c8c3b143c37241998c3a14bc0cc82888f830be43e0486388ea101230acfdf024d060630a81410c8904ae09588630301216e2b486a08d873ce46a7465f86f60cac0a08a8a8a67370c66781691d510f4605486c30bca0ff41e8885b0a66197a42dc6c30eee0afc29985eb12d51dde4948983135226c417489668cbf0af45a98a3b0cbe2d12361c85b0d860af45a9835d14751b0e494835d13610d461a886c30eed21ce64a8e0102ce365241cc041107116b614682971a4634ec63385ad1a691fde4398d5e8b5b1fdc15f85ac90f7380c1478d2690f332ac1478c6c90ef0c641bd487583224282439c0eb01ce3352438cf3901da21a63498c7a90cf21bc0098319048921962c0914a90bb06e439e43038b360c0a0b6c16d02ce37e2182c82b060a1744283453385960afc48e896b0a66258a42dc2cb057e24741ae896a90b3059c4dd48579cb20502429c27f0eef08843bb484d83ce04b2414c84d0fbd205e37986a102811fde2d682cb10b51f8e0338eac89f713ec87b46e9952e386454141798ae21ba20b9c17902e607d22d6c04f0b16097c01785710b591dfe21d83b88ea724dc15e8a768b5b1d4c2d682bd19491dc6027858b21bd1d7631b85b30af21fdc28346078c0e07d2221c44314fe0e9220ec4430bfe17ec2b2841c8bcf143c37145dd8c161772078c33306f60e042f380f08eb31b7441a474b8b661aaa226c44d12911d0630584d88db31bcc32145bd80621ccc393919a8183030418685910b7911362268ada8a871b441508b30889b10b4571444b897e150c2a290e30eba112a1e4c7970f760f24007844c8d671f2c253458f8b86163c32146518c261dc22eec5dd07a9135e26b81ee89c325f45b2842d16cd131e2e68758898b182c26f44518ae61b4442984fc8047008c37b4057870e015a222c107036e00c4228872d024d0cfe2e590e285bb00c4270911480af19342b9808f0062172c02b420d89d6139452541e1833a009a0d4c02b21b104d60f3900e825704ac09a838c831f278c15f89ce82872c5415f8abc823f10ec322411d866a16ec0878e590cf619e435590a0821b0b741b0820c80a71acc0fe84a5113e1f843e684c70712063c26287e30e821de43f2877306e21c048b6916b06820cfc328808f023e04740a190a710521f0c029876f20da0432049cfc30bae100a031c06300be07d2046c1050c9e15dc7a191090f161e543c880fd0f2e1cd44078e3f05b61c3c29890a30cda051c0c6901503f21be43bf853303c2024c1e240558aee00cc3278387020a3d0c3ba873d0f161e440fc8f37035203f44078e3f05b619b40a386ad0df21b642228817011a01543a546718c9a19c242ac46f2161213612f858b13451cf689985308c4712943808d4d0e7a2a820f4c67f1ec507560ea883f1056188a032c1e900c917460f485d089a707a4269446583d21192423c1e9156907260f481c885cf07a4173484583d22702421c1e912690c060f48300813307a404c465783d2195a41fc1e9139920d60f49188905707a481347f783d240a23fac1e91f6d1a6e0f4869a8fe707a47a047ed83d23dd237bc1e90ded07d60f481f48fd3003c00280b28f8b09a47c047af8c5a3d5a3cfc0ff22111e6e2c687ee8f03193c17c8e3f1e5a439a3bbc7af0a0d1dd62bb8fe28ee317ec321476d88ea42c2168c25f05a1127e488890f093e2452228c7970f7611423b1cf430f1603f4082864f1c7e) (ReplayFast.packedGroup 6 0x11fa08ec57912e2240c36e8842821f164c24c40f18dee1fb440b40d190ae148a03fc131004d013635f8352808b0114026807f1f62021203fc04d01a22a54547804d11360112026c045021e013413580f0809b0aec08e804d0c8201fc0a084a10a55013615d86010576060424e818f03b2013485041d983b20aea115cb2f057a264a0c7c181093a0aec022802904d60b2c179814106663dcc32286f507da0b3a0c0c2bb008a04740c082cb03b1060608e82bb008a0b2c0a0864500520114176811d05960bcc131826b01a20fb47b98b5106c2404c34386b103020fc424186e90455060611e8686823b0aec08e804504d621d40ec411d821e0aec0228029066609ac13182f307023dcc53a81e500ba0604199863907da047425c884507e21aac03e859e821f0aec087818e877f36fc7508d4f1d36111475243219b7e3a847498f431faa19c2165c26b0d49043e15d804504d621d4087867908390aee83782ba858f0bb415242bb81a238ec15d42bf969a28f45aa882f164d0aee0688990855338cc1488ea8847f0c5458d423d8d26394c1478d8c845738a478487811d0d01f625c85ad09750116022807d005208ac320807f05de184c42d423b810e026c1b282828457011403e81d98282190203ec0d103b201f40ee40a792b62594354890680fb01142fd86010bfe17940ec80d100520d5417682f31082300c193838100fa07dc0f181410c8a10a41fa83ed07b60fc421d8067014e1fd426f822b0d55029e193838103ce078c2fd802906c20a1405381f7043e300c30083330dde115411d823f1f2a156c26d819f08ae1a1c36286b08477050430085ff0bca00a41aa86ab0c1608ae32b885d09020af459442218cae3eca10ac3cf1e490766022821320fe063e0a0912a82ff05fc4c182bd164905fe16582bf12b903d671e80f48287385c16582bf12d50116014836900520dac02240979c2a0b2c15f890680fb0cd442d404581a20114596809700520d8419382ed1ee601f40b783231e92141411584b9019e179414d81d90d26363203ec0d1008a2cb419382731ee600a41798361012e430403e833710fa1274067829b052234c46338d0b02ce197a03ec0d1008a2cb4193827300520d8486082271ee60bcc10f8221012e14140a1807d031e0b1c0c1817f093a15840a780cf079e0a6c22386c2831f00a40688b2d064e3dcc1b08097085218d43bb8fa301d621c20a1c5050282430c11385e51206180c067824d0baa127402f84270306262416340f592f20af458e40cf80520d540678777057a2d2c5a98a3b07062c92067c02906aa0b2c15f891d12d625741c18964808b187c022888c80fb01f42d58d9280fb0a3c14d8e56808b424c04b80f90882084c07a80cf0852034401482f305de087c03e8273044e22940228b9513ea38645ad4045857e050c0c78045165d025e0148369055200a406882bb165a07a42fe8a07012e02740a0832104e608ec7b9823d05da3d241df82148bfb0aec5038097013a00a415480d105762cb41908f7305da05bc1918f49028214141158f25097226243af42bb8c3e0aa60a580d1165a0ccc068814b165a00a41b482ef140e3dcc139801b013a025c861824d0576109c2fe82a8858f22bc16382bd16962c7470c89e8915f0b2c15f8965120e38644ad48a596560afc5c7414b829600a226cc25b04a2327a140c48309b20a0244bcb3b146e2cf48018b38912b004c0e38062911b034454a45339f420a4429941d99aa60a6c75440d181a207647fc81e707020bbc01448898cee1bda443c029067a1b7415982b500be222219ec903151a271a0ecc1d9066e0504443864101a3034437241d981a20764155d08b0109076615581d9110e03447f4833c90fb0cac35242aba116221c15582ad0c8221f2155c2ab00520d8465742ab910e034415586410dc9222e30c85690ded22263fa824a910f00a4068886f002a21fe1b0915290fb034419e48698cae1aaa42bc5d3102f1afc28347538a461a14283473196d63e6a2d6c48d0901034606880290c321914214864105e61604370823506660fb41f882ef070222cc0f382270472006432b8481023a2e045ac8b7f1c3227ba25aca7306ca021a167c3f109050a06524889917022dfc8018b7c8233195c24040d18502046456280d08233098c42b82b281a30a043a9802905e60bb410f885705de034415a81ed03ce07c406a8135071a02fc08c8f732122115c40b85ad05360a4469c8d0b18ce431469d428180520da4199802906c20c9c845828104e60b3c53a428180520d847d583271ee6422c10f808706d6088417682f30ea6098c11c823705021a9440b85ad05361cc435288170b5a0a6c1a289f7096a0fac82389890d8512d635288170b5a0a6c32e84b48b5b1a942d689f702db05b4649816b1a051cc63528817068a21f44fb45ada0d61cc225ac6a5102e0d142d689f6868b3e94631816b18ed0aa64c4834485030aa411b823900520d847d583271ee6422c10f8087046a1d4c14084b508ea101421484471e5e0efc256834490b326cc5b5831e8b5b21a43498d8f10b221fa25ad0b1050308dc01483611f560c9c7b9908b043e021c11082ed05e61d4c2d6909103c6079435085690502156c08c9033096916b601483611f560c9c7b9908b043e021c11a8753080610a41a2c3450cbe16b43548e39171d))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec04f80bf0c6e15e47b9838103ca079c7fc80a1097200fc2fd85070c1220ac422830b218500fe02285bb1ee6028425c8485013e02fc1c081e71ff23dc42d986370c7a15e4014815d05e617ec28386090cae148c07886a70dba182c02983f707c23c940538181013e00fc0a580eb01da460c6388c75097e1bb2053c0bf008a18f41c081e70c6e0f847928f710052027c7fc81f71ee616ec01f85e502960d540688859014e0efa029c045017e15e4014803f1ee63dc41c081e7014217ec31b85bb097216cc28385230dba1824078860b0d4e195c41582f302ba121425d849d013e3fe40fb863d0232138c1f28f25026205b419080cd00a6064a0b6cfa301d603b4634888518c504c605f85e5029600a41aa80d106422164053c189014d03460a5818f12be24844ca82e909c102860228265008a02fc1c081e501420a9418686590e95028602280bf070207947b985b30b7615e411f8507089e011405f8637029615e42d9823f0a0e195c01482f3013e16ec01f863d0d0e45e410f816d026208f44b983151339027e05f80450052034414080a106ee0c0404f887e839f19dc18540d185020e041078045005202fc0f38f270b2a07942bc85d70a0e03442eb86370af2073c3a389cb03aa270a068c0451e4e165411386e1007e02fc31b863d029616842dd82350892034442284b908b245e4485899312de1adc4c74281817e00a41b09012845b0d1443b41cf8af2222c41a874681a318dc31e8579074e037482380d10a4105b68a683f708f900fe05f80450c6e052c014816d039e461401f817f1f01073e0228029029602fc0b681dd038f0bcc0bfc63d07fa425c2dd833309760fec31b81190e9505b605f80450c6e052c014817f039e05b42bc87471fa220d424a883682db071c1c08f7902da22544cf41cf81aa05fe014814b017e01142bc83e90c7a0ff429c86370b7616cc19983fb039e05fc21183a7064e0fec054835507023dc40f281e71ff2006424a8657108a0a020e7c3fd007e073c116886908f505fe193817e847f17ec05f417f805201140a580bf0c6e0ccc29d83fb0b6616ec31e83fd0a7202a42bc835507023dc40f181e707d21aac2628f250cae04c411e86f5112e165c15e9183133626748018922817f02fc0bf86e482df0bbc7c2838106c205bc00a81e71f3e40420bfc23f02fe011401482ef070205bc0f38f9f1e4d08fe0a0817f017e011401482ef0afa3e141b08015047e16fc7e58ad2847f0e040f38630839b349424d41c783ce16d42d886191ff23c9c0ea81cd0026267a0bfc0bf01ab052c0ee40bf81aa0cdc06a832f017d05b634d8495056502fe02280d50b7205fc0148265038e3dcc84881e7056e1bcc378852f02da02fc11d82ed0cc102fe02280d5029605fc132909103ce0ac482580bf088e34bc02280d502fe0994825814b017e111c2dc909103ce0adc29786f10de60ac436f802906860d8c330823f08d2102211fc867081105b60a58045017e071c01482f30a7605b432f423b88d642c20e3c17f00520114132814b038d08ae201840909ea44d206ac02902fe01141328141056e035415980bf06c21c1414441c786d220e20bfcc03008a14ec0e380bf029605fc19b8097066a1b7c01482f302da076624e80ce838f02fc0bf80450b720cd436f814b140e0bec067809d093a1a8c46286f30bc615a20bfc327017e071c01482f302fe060a0e3c0bf0296025c0e3802905e605b40bfc49d06d2033e0a5802906c20dac067829b02fd071e1938333038d05fe0a5814300520d541b48361019e05fc2f58777057a08fc0c68a3a838f052c05f8505008a025c13281c7093a052c05f80450b4200a4020836905da0d841b5823b019e0a940a182910bd603d437c8777062a02e415e81ff195220945a586d101da406a0e3c14b017e00a40e3809705e6060a0e3c04504ca052c01481c7008208ea0e3c14b017e00a417982ed0a660a9418a80f4817f0c9c05f804504ca22ca05fc0450a760ccc05f802905de3dc20c7c14b059506260a58053062a25d448f84e712ed02fe014804505de3dcc2dd81410c8610a413280bf097205741b0836b030301142dd814b045606040c482bd05522caa0c4c14b0312263a066c02906aa0af40e340a7829603340538901122e0ba44844053829600a41aa8053062a063c15e8b130d5a2c7a0c7c975123e07644bb4053829600a41aa8315057e0af45898b191462014c0c742bf819a25d448f81d980a625b205fc02905e60bbc05f818102db05b443c41c793ce26dc05781d88303052c48582bd13c502fe02285bb0282190c1f78429066602a42db85b3029600a4177826500820bcc17682a507023dcc1b4836106d6071c11d80bf03ee0fcc010809d098a060424e807d0dee1a9c0c982bf0597263c15e8b2a857f00a41aa8189057a0764154c6a9162906260a5897d014e24840c48994832700a41aa8193057a0afc5aa8b4705222d3427287308327052c0148355063e0a4424f40cd814e26b44c0891112ee26944cb86f9062a03340c941d9936e26ec29689e083033dcc0a0814b00520d5424186f508ca0aa40c0823d0dd2076444b831520e60af44ba426384c624e215dc6dd10a21bda131c7591ed108fe5a58b53095628ea0b6c345053605b211ec47f13dd076618a8a42831f08fc4f341819ca20a4478541318cae) (q (ReplayFast.packedGroup 6 0x1a641bd8361233225840c7819306ea179431b85d10aca02847fa821b02ba00a43ad8311013e0464558844c82bb107c014895312b2251c0d0891a813f322467187631975025e63282a118cd025604b809504e6071a04ac1cd03ee18f404b818f032602540148949139e2b9c8bc83150972057455e40958702079c2bc837b05e63dc42d986370c7a064c02083e907fa027c065817f0cba4664792814b077a02520e6c1f70c6e18f41a68747154e12e41bd838123320d842c888351f2a07940e6423da2f209fa0fbc23d069210a401481f7058e0dea1a4c0970db200a44e78ae7062a1abc55e423d812e071e014823c812f0d2404b863d038e107c0c9827f805225220e3c097031e00a431b8193129209fc41b8aaf05822a2453281c706f509fe2bc905714e6412c13f844d03ee3e021a4c27304aa060a184c44f0692115211fc90512ae254c3548944812f0af40c78375047e12e40ae8429092a00a40fb8096843f039c10f40978702079c793837b03261d6c6628ccf18d600cc1848097195112560c7837508520e04104837b06aa064c05480cb07e60f740148f81230e16cc020865d233a27745718a21029614b4567423f8702079c7938cc900523a540178ea90326189c24a8d5301ce08fc4a186531511125674a862707ba449c74e43498066173489243098326189c14a85cd0eb64494662427f84fe222433b8349061107ee0fd89108407080c0fe8900819f138c06744918aea45847c7418f893a018413985bb031d098e21f8e30821f043c283860904c511262bd8fd0826f04dc224445784a2096c64e44559c02094c654444f998a094c70544498af64292221c8cf07a5018e00e806280c33dcc030423d847a29921bac0f30c850c464e98a6706222b0204bc361012d060e0148a6480c301840c1813702db00a456e406182da0184352416d805229940b6834d00c200a411e83751d4d0d360b681930c4e01840148f7106f646641b0831f0eb6332412e8d00863f22045358883141229c4531901d054908f64e7831715cd05b603080290d4a05aa030c061063e1122030c16d089215e401481930c7a18dc22785b1047a110c2b185d50ba23c941a6867d00c10b567b8837b23320d8416a44499852115422485c488ab05b4014862703261d6c6818f97043633946468575089e08f42e485f121d6202a227c57d02da00a40c9875b19923f4426c8a64889319d40b7837a88871d6c2268cf285a712fc169416d805205b40b5867d0d45107e7d18822863f15e418f41a58b2a28fa031c01b034a018a006c00d22110da60178072863f171418f8368857307b415c441d8f221a44359413d8cde1514334407f827a01fa164c2c91e49103627489a4869f27cc037898e869b130c20f41e1869a0d3c13e81e085d3158c17443d58a0610221e8cb85171213945c143cf837606d46ee43bf8c1613721d4ca6106222b2a1c1cf950ded0dd65328ae70b4e2b921b4c5690d450d4e7638d81036a37c21a2cabf20b10cbe6c581b51bed0c967fb8fab0a29024e2ae855701250c8636b81bb127d0c7e2ae85570b810c06180828a861b37bc6bf81b51d890c2e0d183d48603068c89a42f98a06120a174c5590c050b565048a6b14e2068453142d38ece1c4485c42cf864a1aba165c56d0f5d0afe01a873c857b00a43b042bb80523d12159c02905a90aa601482d2845b1afc11642a583fa20f214dc59b0ded0a5e0178490804b0dd4012429186e628e2147c297152103ce01480f2850b0cec26040959ca23bc47148efd012a3bda141c1e506fd024e2b1809281a3034420142818f160e7a13cd0f90bdd028631b80a0847f08fc7b68ea884c7195c24b4249893a20ea120d115205a3d6a11fce951aa63aa474e8575006617c48169114847b1834351422d85c60d3210fc2a104f1083e32b8740841b055c245806882b716ec0ad88748327064c61441f7939e2b8c57381dd8d522af20ecc029139d06460c88644837b1d4c37b41a186b60e0a0c9c3270885029e12380a70489063e014816a831300a40798644830343547ab416d939e0ea4571416b90662b9a0adc5f90cf61a8206ac56f01a9052e0de820d14a6139c5c641438342136a098c5070d0a167a011c5690045047675a8e610bb2374207accd11906176465b40d584b21dc2068c3d509a21022067c4a50fa502562e78095081a3ca480b40cd8bbe0a1202ac78900a9030628386771056092205fceb71ba61dd473140a78aaa434a04bc2850506155c00a8224808b0904013403f93860a12014c029008a052c05f803f012e2cb413180a701820c9442888868183029c04b814b007e011405f8b2d0702079c42882b4814f025c01f8029008a02fc13185790bae452c2b482ba812f011429d8333014e00a4022826505de025c16482b0812f029c05f8029008a0994177803f0af2052c04b8f73023a424436f81f703ca030407a80cd03b200a4177803f1ee60bcc1168683051e21cc17c82ed019e05ac6cd40cd829600fc0148045017e04741778f7305e615e41fe8a0707f60d841b580cf151a22ec0a183d1093a1bdc37d84830cfa21aa053c0bf007e20fa04fc041096900fe022853b1f6200fc0538045013e02fc2bc814b03ba3fe441b80d91331029e01f809f0702079c7fc80d4814320ac2b2403f864e00fa029c15b03e23c9201fc0450b66) (ReplayFast.packedGroup 6 0x1a040de4053821e18f431b85790e9617ec32b868102da014c1f0824a84fb0fdc0d14277821e18dc0d190b107ee1d2c32b847d04370bcc1bd41bd80a6124a0b6c1bd092504c644c85f70b8d043e7cb853b00c23e1400a82ef02620bac10d85fb021e05b413b82ce821f15e43f988350c1a170a029c5930886014c087424b88f605b20a8c02902a108e62e28fd1012907de12e8a68801b00340fb413182622de211bc1690e9908b62be826d0b264482112c26d1f0105e6317856d005205e42a490ec842309ac44d414d80520532106caaf058225220fac0f3211619d443282b5067a079c83b41f18d5a0d6c55241eb873e1f7c24c41e18aea18b444e41cf839e092c04a41a384da0da20cec43922690666447839e830b42b481690fc827f330c3698cb6827300d42bb89be825b075c07b8a208257422c01d826f1185036e31690ec809b0dec02680db0b020bc4175806304c204c444d822500260c0c095812d056a07b40fa834b013e00a40e3894882573fdc44d80db01e60ad442381f5005228847e4801f0eb60844226404d809a03cc30e404d8b0204ac01d804902720bbc1768367012a2194026413986f616041758131045904ae2c0886f05ca09f409586f30de214bc096829105c60d9c3738661137a0c9c0f081a30a1607ac17a9129027e01e41068184825718442c082e505c221bc1b0858105ca175c308819d137a219415b81f103ce007419381e106a21d7437782730b3e0364095831081b716047fa804106de036c53985d701361aec1b3813920be281c1fe819906c904e611b82390272141a1b7cff50b0204b48c284d903260dba1b2c61d0c220adc1b2884c89b3160409691851fea180c54d836f958a281a096c6191121036e82f83fd01e601048c282b501b6281c0f3836f0259125e32781050c29056e19a815a858728745048497058628ac0c9891a89ab1c0437e8b1088ff1b4c6ad44319efa27621c1c5730ed21dac07e88070aa6204c2f685a30ccd0dde0c989368107422c041436984ca09bc04a41318bae0c9c437801522a604c42c0819300c63fcc30c802304ce2a2a123c029089904c6193886f002a0bac2c0915311ee452a08ccae5129210c4571406380c618f406ec3270656171203ec32922ed018e0319177065a226a031c3f5064e091c09886390232135417883f107b60fb4300843b00ce0da418c832906562d441bb836100fa037414d838300c50da618c83f105e20464123842903ae089c194832b005213643ad8fc8848f0da4098c11902620c9c1ed84470632017a098c32702323e4c18c836b06c2240c12582470036454c19e411989b611fc26a82f107da160431c8329065612ec25c83f100fa046424085d1091604c226dc36908ff0c9c8418447209619d2167c483059e11fa26cc9b51452287c70c8a2c89ab0bc41f683f1090605b21b4c63912fd0a161b48ee51bc239cc72483890b9e0a12197c5110dd50a1e2ef828681ef03dc582832e81ef37346b181b71d9d02f605e80f6840f218c20140f7840e03dc0e842e180420b848a944d3960213a458544d1836a35d2266c5510a8e17d2261c5cb05750c0618084068983442c79d449b837a126a25bc57706d315bc2b98eee86b315cc87741f7805e426c1b4409f813e07dc5298359148d027e04f8ae8822f15dc89d40a3822e028c26a8756896b06dc27944a18c521b2a0fdc1f903f5080e10187d0893f36146fa81b51d9512660198c62872f15c41cb4497805228741608a08892b33540da8c7288af05f415544559572287455681a11565113e3ce8af680c7018c30e4363870a0e1c76d41ff8a2e146c28e8ba081df07fc077429b848e16647ca829a86a733fc0738d8a8613039c68b42ad855a0c22011c5b500450a4e149827a859f174c16742ff86c64432148c5db05210836009820c8333066417f435190a60d420bcc02f02f104e617181e0825f04e40978026803f007c1a942ad81da03ac63c42038402080a148c2ad153103160628290863719dc18d420f8abe083a213cec50d223b2202fcf1b0a2a017a06bc0d709863c9200fc31f003d0ac6138894b0555013628f82b103da01321c6c1b51b050c4600b8c26857315c42d74215804e035c10a40dd8972349415c40d98a42036406e83ba85cb147c1728310869b039c644434984da171218fc1b90376345a188c38d05610c266c080e719e90b5664780e71a390a5e36a8a5280c7018c125424580160a5a0e2c6910ccd04fe0e2813e83eb07b40f381d081b70e3415a405f914e09142cc805f084d035e06b80da83971a4409e41c5839607140fa42cf8db6196c26642c7836a363a15cca8509b50a864f6806f12dd08b6116834b0a5e0ae209fc013027d06f637786f3037907de1ab835d16d1070e0e18fbe83e713e420341cd806a00bc64140959ebe02520e3c7f701d603b4636418f8a0612da0bfcf471aa5057630286e2819b123426940959ee602540c782bd0bca09cc01480cd05aa096c128825d19450336139802904aa0b5204fca2106b62b3a04ac095013e19fc167409f812a16ec0c781930c4e0dec1c0896123320d841a681e70d323c9c04f863b0c7a1bdc066815d04360bb40bf80290eb60c7c22b825118fe07cc64b417f812a16ec0c781930c4e00a43ad831f18d60c24667415d812a16ec7c0409f812a0e040f385bb069a))) (q (ReplayFast.packedGroup 6 0x104178803b0052179417783f300fe0abc1978509010a09ec0728df31b4e021c189814e81cb0bc4014803b00b6036c1f980850c9e08742f282ef00fe0abc32286d30ae603946eb8dd90712172c7ae862d1ec20c9c4048a6d101e169433340e585e200a401d805b01b60fcc04285e505de01fc157864501ca37943168ae481cb193c3698573022203867a58808810b0bc401d86d300520bac0428dba81a30cec263407f81b60fcc02d82f100761b4c014857305d603442fa8809101e01fc8a38dba80ff00a4178803b0da60bac03f864f010901fe2b985f51012203c46088bf0bca3d8433385a50b4629c403f8b0e81a317942e485cb0b9a37ac6f28da10c5a034206dc02900761b4c17785e501c9034687d863f161d020e135845680b70274178803b0da600a42b982eb07ce0f8c1ee8083010a193c149866d1026205440385f3099a17d431685491b4637c402d8dd8810b36b40f08db281070bc41758083044a36ea041c2f100761b4c01485730c9e0a4c3368813102a201c26685f50a9208946fd8da71bbe016e331800522c501662b982790cd900ee01d82ef05e2016c6e4805905d636ac32783e31b8a0734331808480b7172c1c4805900760bc417782eb1b56193c10e80290ae6016c127826104da365c6e8862f0fe1016e2e580410ae63e5c7c28dc51ba2073433180db1b9e0fcc6e5405984d600ec02082f105de0bac6d5864f043a020c122801b00ba016c6e28dc71b2e163402c80d10b960f746e440d1870a15cc3f7878b228102161f38dce80b30e146d5864f043a15cc3a785c90b9617346e48d9f051a45bc82c830a80770bc417782eb1b56193c10e85730bca3444070826b0076091c6e280330cc6373c041804b0036016402e805b1b8e365c2c682671b960e7c3c5870702120ebc2e485cd0816367c11580d1029e05cc042426787361e2c08485cb07b23722123c0e1048b09ac0f5c58322c9042e02e808282130e1c3cd40e185e20bbc08482ef05e234440708d9f0b9a320c01582eb1b56193c10e80290ae60e140738179219e04bc6e8871f0c4e09b42be824481c30bbc1788d11190603840858dc5070a00ac17882ef05d636ac327821d005215cc07381791ba209b42be81eb1b92172c88a82410e3e189c122c7ef0b0a17020f5c64f0056198c6e7828b053e07ac1ec8dca83d7039c0158f8f0c661e543b282a882170bc41778c8301c200a4688802b01ce042c7d58dc8821715cc2e591150e52090440686330fd6372c1f58dce81c30bc4177833901c204266e28c831a2200ac01480e70ae604246e783df1b92090431983eb1b95042617780290bca138c36880e58dd62ba2070c2ef05e23444641802b05d636ac3278bed17de00a42b9866303d61e2c3ca80fd0e520b6c00781090fd2042c81180e101ca20c2118c66d1fca462a10ac68b027907f62b9824083f71ffc2d441f3820a193c89841ef820e432445641c983fa07ea0e3c38906c5071684589a0819b033411041c38ade07120cfc29d0641065e12783a8831f1ae427b41898c8a005432141818c8a018c320415785ae07ca0a9c0291441053e0c98029082904ee1938272826b062433a40d7a096167482c4043879a401c1ff84050d7a010c3db819f01ad04ce2b882451f0d04be2ba81808253064c4a440cb83921a6c030407f8346191a034cd870916362a010c0e901a9005613e80148033063c25c401580a616ec2bc86370c7a064c0e38069002a006c01086010e9608547d781a308f20fec8a683e1041e01fc014844d144209c400c407f832e45fc0998845097101a609781c70b7616cc2bc86370c7a014c0c985fb0c021d2c03484bb0966054c304807f0026032c2128f210802144c2ee81ee80d3068c1f0819300a60e8423c85fb038e16ec31e8069097204a40ab807f084a091a034c05308f216cc31b863d095e053c29d832d088601fc09a826500d104be126813b03460fec0eb812f026614ec19681c2825f16cc12681c70276068c1f0812f0326091c094c63d005204a2097c6370c7a014c30b8f250886122c1db81ed03ce04bc85a848080ff014c118807f08d6068a03fc1c70b76014c03f8333097101fe2d985790c6e18f424d83bd00fe120419383e1059107be22e81ef09b9093685881a28463071c2dd8053066612ea0e3c63d212d04a62d98637025215e4029819307ee0fec1368019049a08c47b9823f097611ac29d841f038e10c41c08f7106d6078c1df8a268463014c1fb85b30c6e04a42bc8231097214fc0f285fb063509361aa831f1c5900660c9805300321a742bc82671c4a0a440148a6504da006612680191d4a0c8c1558cf504b6060a126c0190b6618dc094857900a60c8c7b984b904630b641828f4880332d440148053093a15e431b85e503260adc09485b3049a0dec7b9838106d608fc25c81e503ce402c00c901304621dec22a40198c3a411c00c80671089093619982b6846308c412680cb05590ade7af802903260aac3ad8cf4852309441298ea5134233d213bc4eb081909c651384d284c70bcc178837a82b305641834179805e05e2125c271055508f623490b2837b15dc336416d82d2116a098c4d11bc1014e087863700a60fec3a583fd0cae092a029c053021e09dc13885bb0c7a064c11e813104c60cb422c405380a6043c31e86370af21d2c2fd83e50cae) (q (ReplayFast.packedGroup 6 0x6d405a8d791b22351c2b783890b9608743278111870619b464d881506ae43c2087c005009a0bbc1788fc9005a001c6b28ebd1dae15bc014862f01ce0902085ced50da63c3a084d0b105de0fbc400815281f303e40dc81b71acd03e61638ed4816b06d405a40e58b7a202a01dc03b04da15f42c9832b0b85038e08384c081c335140b48c6881bb193c7c540db8062021a067c70d1dd900ee136857d1efe1a7c01d40b58da63642043c02d006a31ba01dc03b05e20bac177800704da15f404380dd065602d451285c31fa214ac06d843b0652033c2c88a25139222e441a837f1516055c36381e50696038c18040db800e037405a80cf04da15f4177832b0b86164401d840906520a0c07140cf887e0f5205ac03b000e09b42be80dd065602d421f858e816b0ca425d403b85e20bbc002804d04da15f404380dd0656064c2d0830f0b86164418c8329016a061c0678a4114a226e4526803b0c45033e05a8193019e036c141824881b703dc06d84e305423f143398203069d033e42589c515062a5c54980f70ce6033a06dccd7036a31da05ac20903a1015675b8eb91ad230ac7318c2d00a9021e0f182a6810b35bc0da8eb080fb1b4c2b9872480b7016c2a7835880c715dc082864f220d0136845807c800f084419380630b020bbc1d2804d0cea160403183a505de01347fa800705e202147e4858100c60e94177813506563ec408787471f260dfc116859103ca038a042c58100c60e94177804d00522d44161408398de0afc6344073995a0afc653403d836a0d746378c690c9e00f2031c06305de3e42024c6450d3a014a003c007064e064c039403d822e0e62003c2ef1f22001a01dc9331241001e1778327009a19d2002c2f1000a00ec0038c93010600ec1788007010a01240028c93007a37fc323825f19b20fe4178803b05de374c6fe86eb0daa0c9c554408580920fbc17880050076001c64980839bc200bc01e8dff0ade020c13088291b31020e00382f1007600f40028c9302a237fa024c2f1007600f40038dff000a324c1778d210052097c07380492116020c1f581331bc1020e6908dd31bfa1bac0eb86d50cc90126014864701f233644aa4007864e0bbc7c88063007a0bbc0268134800b09ac0f5826b08ae09ac01e803b05e20bbc17582111bf236f46e98dff1bc212dc327869121463cdc4098005006603f416d8d21000e0ce483d8da8807b00f4024832b00a60d22024c03b05e20bac6de864f0d3e3784024868b066221841258c9280930bc401d857d04da17147e88193009201f464940499b32064c1368253126e039c024407380523ec43ad403d85e200ec01e869d038a15f413685c51fa201cc014812901d60d32039c26d00923fd46318d091a2e03b4129837680930894690403d8d3a07142be826d0b8a18f47e88c931b3200a41298a64807701cc01d86d3007a012402dc5730cda3f941cd404980e600f402d82f100761b4c01485730092345c33681e11032205468f8793100e1f7c2f98c630c4e0ac2024c073007a012402d82f10ae60f6468e8ffd102101ce024805b05e201cc68983d700e60bc402d8029007600f4369857301ca345a039c04900e60f5c024807307be00f402d82f100761b4c014857305de19b440d88150f0a201c04286d3003e0d7a039c03d05e200ec369802900e6377c0418dd90ae618b407085f281070bc40398ddf016a012401d8083190a039c317819f07b23772039c2f1016a0714642822d0d3a09b42d0849d007a012402d803b0da600a42f282ef05d601cc2e2819301ce0f640eb86eb079e24b2039cdd500a236b42b98dd9010e199c074802b0c6617cc401880b101a03f438d87270f7201cc03a87e9086e094c87b8701103902d617880b5048a036c29d8dde81b70bc401d86d3016a09146ed803d0052070c40a88070c5e17ca05ac04905e202d464283d705e200ec0248c8901d618cc1ef819f191d02d601e82f100761b4c0148573016a036c6ec80e5810e19b2039c0e900561c74394807300163d9a043c0871029036e17882ef0bca00ec369805b01b60f6402440db83ae1bac1e7848314b102d602483d70092016c178803b0da6179417783df03ae1bac07c80b5003e039c49640b581d2265201ec04900b60bc401d86d3005215cc175854f0a96193c3268d0d1b6a17d4401880b10121c1c38d87270f26203c09e839b0d1636b42c1803d1b6e1a446dd826d0a763f9c6408daf005601441d884a301ce01ca01ec46b007a0f7c1eb8c811b7236cc0dd91168093016c178803b0da600a42b982eb009202d42a7864f0bea34348878dac816b0bc402d804900761b4c01485730cda206440a8793100e17d42e58d150736375a043c807010b18cc2f9407f84da0512024c03b0da600a403f864f0092172c042404985e200a401d807f0092193c02d86d30ae6345464380e70cda206440a8727100e02d42f981bb0c6637a41f58de4809309ac29d804902160bc403f864f00761b4c01482ab02fa021c2b98deb1bc6379c317858903861a440fd40878b96193c042c57301c217d203fc58300b60bc401d86d3005215cc1758d0d1b62172c04785f5101620244028727101e1c2403f8dbb0c5e02142a5864d1b6a06a46409139223236da042c5730cd901fe047853b190200ac7b3822f1b660fac6dc405b81b60fe411280db00b6) (ReplayFast.packedGroup 6 0x17c1c481c71c3e02461308624811b17243fd90fb1ef60bea02fc21d00bd021e003803b096e003c0268ce719c633ac6748c6f193a0f9c31686d304c218946708cdf038e172c2c4808680db193c10e80050372001c01d84b7009a01b46738ce319d633a463783e70c5a1b4c2c58ce10712172c043c7ef100617b2036c64f000a04140dc8007007612dc0d382eb05e200b4027806d1dda3bbc09883e70b16096477282850712026c17d916301be1c52036c0050372001c01d84b705de1b4c0368eeb1ae60f9c77180d11c8e026c1938f7f0aae0a2419c854080db1b4c3278105043a06e42c58259008a021477383e71dbe0e242e5805f81220d5c7b040458da618b487087f90ffa009607e880719360d5c2f94011800e00ec007804d000a0bbc7588cd11d6e3ad4016862d0022384c07680d4802300ec1778eb5001e3ac40038eb70c5a0bac72d8005020a0134668802d096e09841688ead01da0042010c0070076003c026800505de0bac0548031036a02146688e5b1d6e3ad407481050c5a008470982610022057c75640119e36019c17b840b09f5003e01d804d000e001417782eb016a12dc012800f00da0114043805f036a3acc72d8eb71d6a0f6410e81050c9e3abc1c4808f0b9640fc709826100221eac3a891110b12102c3f14011820a08743b780111c7e014417b8f1b1d59017e002804d016a0094007806d008a069c003803b096e0bbc175805f1d6639bc7768d710da60f7477080d11c8a422c17d405f800a013405a8025001e01b40228007007612dc17782eb07e60f646ba8d5b1ae635046b6847f043a193c1c485cb070638fc64d82f706ae3d842c585891a52017c6b5408799ce33441f981b518dd01b6018802d010e0fcc673404585d60014003804d016a009400780451dda33ac73983f307b208740828d751dca0e240478c0101ba013c02882f71c423b7402fc26100be019a022c2eb05de0014003803b016a009400784b705e201147598eeb1cde1b4c10e864f00da0f7477083890b9603441c18e4519360ce48b7855701170c9c7bf406d9d6635c40eb829d1441011617582ef000a001c026803b016a003c25b83f307b201b47578cd11cb63ad46ad8389011e172c10e81050c9e01143d587512222162c2c4840b0fc6384a036c02905de001c3698a21065e2ba2022c7350e520484008806d0161003e1c28025000e00ec05a84b7000a0bbc7a1878b0f2a1e4407e8735101e003c05483f307ba011410e81050c9e14c471f8c9b00c6428c88481bd184a3b5475e8ed70ce61a3c0fc85cb146a02ac3f74045800e00ec02682eb1d1a3a3c0bc8cbe801f00147a18791101e1e5439a8035004a001c01d804d05de0bac17880450116048c2988f3f02c2003c69f8d4b01c2350c36982150479003e0028f430f2a1cd401a8127001e1ca40149022811700147a18791101e1e5439a878b01fa00d41c28025000e00ec05a84b70852013417782eb011602b410e81050c9e326c03190a3221206f40f88cdd1db235a4348808d211607044c740ad9cc606d46a5408b85e20bac1778005000e013401d80b5004a01141ec84b7061e022c0568d4902f231a2056c0050076013417782eb036a043c65b408b9e861e4440787950e6a1e2c07e8035070a0874082864f1c7e326c03190a3221206f41b9867303f2051c367808b0bd21fbc05d80ad052a08644169014817706340df8bd91ace02ae39f858716ed022e36781f9031a022c0df8bd91ace357439f84a1224d022e0fc86ad031a1ca41c2808b015602340088bc719a6336c0618f3d0c52449a045c18d0166433c88a808b202a308450b408d815601b400840459e861e3c4038791101e1e5439a878b01fa011429880631f9203e40bc8ed6808b3a3c72f8d4700830a7403e4025800e00ec05a84b70852013400282ef05d60bc427186eb004a010406d81d7080e0f04022839f14f21e543c88105020e040c39a880f0fb2048c04686d1102213c409e84f30c9613243e78c18811b0a5c731404581b6138c37584b7008a3adc73986d5092d01163688a52808302d401283dd011a0104177800709c61bac01d84b708520134002830f0daa032407b8035073e13c409c878b0f2a1e4425e87070f2e1cd440787d914fa049c091866d027a13cc00780ff0202153c3258649094a149c3808c190e1641843f287e10ee620843d687cd11561a5c26490a9078e294c1e88b5d115202ec16c8045166103de0028007009a00ec05a84b7004a0f7404686d501920bac7388e67197239cc2e580290c5e097c15d8059100a152c86640c9927a125c327802d0cda33ac6708ce9102a172c40382ba811b001c00282ef05d6042475b82bf1cc500961778007016a013400282eb035a06e40db81b301ee0f74003803b096e013400282ef05d60c3c0848cdd1d6e3b647608c2b1cc630b401683851fda1dd4046821d020a193c424878b02c60324118868f0d1a3c8c07e87490d9a009471f877322aa0bf2084c2ef007601341758109196e396c087c1791cc10426177803b000a193c4088819102a1e4c4038f431d6a130c75740f7836e06e406d8d5b1ad21cdc69f40b580760134003800505de0bac17883ef07ae0fac0848fc901f200b405a81b9036e35a469f8d5d0ade1b4432781f3102205a440980f70f7608ec8828d60816b001c00282eb021e)))) (q (q (ReplayFast.packedGroup 6 0xa740c2803d1cd2390c049804f0ed21e0c1af404f814a448c64d403d8c5a21b488b4009804a00842b7801f001a003c0268007000a0bbc175803d19a2338c369862d0012013c405872700aa0a3c0414055809a007c010856f004a00f41778cd10da6003c671862d05d60014003800d0012013c40184e31972193c10e80a907ce021c670858b07124572027c5f30bda0a742e58c6f07ce3382004ccb90c9e0414369840907fe339c04e8811092e0a4c4098815001201cc403856b22c50096012803d864e3e5a012c0250d92007c006804d000e001417782eb1d6e33ac73986d5005a0414067803d0a1a049c39680fd19360ce404f403d803e001c0268ceb001e3ba4177800d05e2292405e80ed13150096010856f003e00340268007000a0bac0128ceb1ce600b424b402580420034007803b000e0bbc85888b9009a001c00282eb0c8e009467c80290c6a2c3a012c6470ade00b424b8e811e222e5a010c01f001a003c01d804d000e001417782eb00423c147488ed91a0e1ea4082802d024e1cbc391828f0116364a010c00f0076013417782eb0ae600846608cf719b6193c369866d102a201c3198298804300140168573001a003c01d82ef05d600847648e7f0da6125a010c005005a15cc00f800d001e00ec00382ef05d6008424b86d10da6042c75a83f90eda0f7c02c4021805a15cc7388e6121621b4c45c89bf1d0608ec2378e891d1a14a45c9820b14a5007e006800f00760134003800505de0bac18780350aee3d0c3ca87910e6a203c298842b003e39846608e91181e39fc11b86d30cda04f402a864b0c921bfc34b862b2291007e00782eb000a00347a187950e6a14c42158035024e040c08081231e7e1e44407878b0e0e001c2bb804d003e3a046618c111d0a08dc0b28e8b009e38241148e752152444c20887490f8e421c24386490cd5007e00f80051e861e3c4038791101e017a00fc005001a3d0c3ca87350a62001c02682ef05d632dc0bc8e62801b009418782f105d60bbc0028007009a00ec007801f0042003405484b71e861e443c7880f100e00f47308e9100bf00a403e403d9e861e4440787950e6a1e2c07e81050c9e38fc64d8063214644240de8ed919b61be40fc81690da202e43a18a34804b0c3c17882eb05de0014003804d0076003c00f8021001a02a425b8025007a335465d8cf90da63d0c3278116807b3fb43c587950f2203f439a880f007a33740318cc2807b3fb43c8880f0f1603f4316803500aa1b4409f87751c7e326c85b81f9028e05c47fd8a34804b0c3c17882eb05de0014003804d0076003c00f8021001a00d425b918b0f161e543c8870701fa1cd4407803d031600940dc81ab0362018c027806d001e001c1758e8f07ce39dc86d8e7501223822027d18b0f2a1c743c58f230b160964027915504660ae403b80c500e90096007801f000e00ec25b8021061e0bc417582ef000a0134006803d23161e44407878b01fa02a402f8e63185602fc64d90b70c9e428c0fc8163031a06f425586210316462c3c687b3006a00942198437073a031c0bb405f803e05e4010403d800e0bbc01e81791d9500f6002918b0f22203c3ca87350f1603f400382eb00c605e4740402584b22a02006c4b70812009402f8fed0f161e543c8878f01fa1cd44078807007a003401a8063015a01b631686d300ab3dac248400d896e00340bc8d68801b03a47f68791101e1e2c3dd800d02c205a40bc80ad00aa3b4c851868b0032121424590a71d9900f601e80f518da337465b8691035e0b2c32787751c7e326c0de814702e21ce480a403d806a06d401e807d18f9017e24a8179093d00966488025071a3b22012c4b70fbe1e2c3ca879101fa1cd4394880f004a06d40318d48804b398476c8d67023a193c0828e3f19361e1c33981bd103e4054367877c803f003c01d804d000e001417782f12162007c0128c9101f21db41ef846f00be0164764405f836a36246c981ef1b19016600282ef05d639846b38ebf1da20414074816900520b72012c03b000e001417782eb07c60fe401280590372398476c862100be3afa02cce8d1df23c3c08580290c66193c2e58058804b3b240dc8f00803f42c40078007000a0bbc1788045003e0094765849f03721d52012c03b009a001c00282ef05d60bc42b6806d07f2009475d8ec71cba188402fc5cb00bd00962b681b91cfa18bc012406d880a081c237830d00da06d463981ef1af901b67618d5f19aa109c018816c803f0f8c1ef801e804b1b4c327866d1026009440a405f8da2193c0148058808b001c007803b0c8e0532010c005034e008400881b9000e00ec25b800f009a0bac0228e6f1a8239a47388cb91ce60f9c31686d31cce172c2f688031016201438387970f721c2486d8e6500be102c0338e0704b20c7202fc70f086a38bc06f82fa808b001401080110372001c01d84b7001e0bc410e864f00da021c01680451dd23bb477781311c420f9c130862505a23b72022c021034e004400281b9000e00ec25b82ef0da601147758d7307ce3b8c0688e471f220bea022c0110da6001410e864f000e00ec25b80450a921534088404580420044369800503720874327800f00da021c177805f010a097c022405f800a00440dc8007007612dc00782ef00be0f9c3758ee70c5a191c5cb405f800a04140d3804d011a) (q (ReplayFast.packedGroup 6 0x1e840058c47008201b2005c039000e002c08d83950a3a14640268a1b0a6a10e417c8b9a809b145c27a84f90a0201cc52a843b087a013457a400b806615cc1cf87910fb228343e5878b0e0e002c02083d900db146c28b8c59011231740368a01179901b6095908b13ae30f40328bfc808301541ec8c3d008a01945e68bfd2116275a005c0330ae60e7c3c887d9141a1e8428c8517188e002c62284690a6a2ebc27f8bb6801700cc2b9839f0f421e3c4038791101e010409e8c210d2a0bbc60940078072001c005806d07ae0fac62386d1141a1f743ed8735103201d40db823b188a072c624853b179605a40914075800e002c1eb806d17e611cc858406d8016001c01c806d1886284c3de87d7141a0fac623406d87ae002e00380391862002c0038c310072000c28e851b00da30dc3688a0d0fb220248728c0500ea06740c783cd1746114c5cf407594360f34039c51d0a2e07fc2298b9c80db001c036400b986a283c00540078072147488887a70fb228340038c37078202a400185190a2e01cc43d850d09f2140c5df8a5b174a10ec21e804d160101ce28e851900e613d421c8b9a80e7147428c8517173a2ebc21d84ff17662edc2f58af4800f147488887a70fb228343df8a13000e0fac11d8c54800f0fac28e91110f4e1f6450687bf1426203c2b98c5918aa42c42398bf7000e30941768005181a305c34a90a280db0f6461840658a3a146c3a2404d8bd602bc4d44047811e147428c89eb00f900e6001803918760f5c6258583011e000c01c8c3b0a3a14641e287a70f7e1f645098c57008e2fe403e83eb18bd00e60018577006600e462d804f0f4231846258063187e013450c8c5680c7000c0278c610a36145c1cc878b0f221c1c3e58045094e12a45e7869502c2092c60e404d8a3a14642c9841707722dcc2298b6e807315dc0018039187e013462b80550f42312a02ac48b082e0eec0ff80a30a6e0192026ca130f7e1e445114039800600cc2bb851d0a32146c28b87a11432312c62b804d18be288c3c587910e0e1f6402283ad09de2f3c02581b7211600e45fc404d8a32145c29a84cb1715002e1ec8c36800701b4001845f00c6020c03a804d17b601cc5f883f113f61e9c3d187bf0f32002c5098c348017160422f800b185e147428d89fd075a0eac2928c3900a216145fd863d0b8209a45e4400b822611b4231848b0abe15641dc84610832083a001c0830aee1e8403a808300e601345e884130a2e000c5f3853508ee00a457a40038826147428c851b0a2e000c3c587910e0e1e5c3dd87d9078a0f0c50984ed001615245f186c9076601ec5ee40038aee147428c839f00060bcc1e28bd90f4e1b543ec805480eb020c039806d009a01d42c08085010e15dc3d08be517ce02245f4863d00f21a2429d8bc48113146c28b8691094e1f241cb40878a32145c5ed8bf1186e27ec3d387d909de06ec1798c1e810b0134036808307e201d603a8412810701cc0368063009a2f7c1c98c3117e6020c1f88c468107017c36a82f3184101ee231848b0abe1dfc174407380da018c02685190a2e01dc039807a809f146c28b804e80fb146428b89f080f701dc28e85190a2e2f6c5ef83f11e862f9c3c5879101fa1e5c3ec83cb078a0f0c2778bd5011217240dc828917b20ce41a18c9b17ad01e63c587910f2e1f641e5805517aa1b248a5407380e630c41f88f43188e01e43c8407380e6146428b83f113f6279461b4079836e277a03bc413072601d622f80738aee1e82036c063009a0fb42bf8413072601b41fb842e80db146428b89fb0f4e1efc3ec806d13e21222036d0a508e6284c1c84063809a0f6c209806307c2117a031c0630a32145c511805f0f221b543ec82a309de06dc179848880c70f94217405f8a32145c4498a2280b71a54253405987323d944fe404f883a0e62026c04d009d015628c851709d9013e28c851707ea0fa41fe83fb08360e4c22f842f07961e9c3cb87d90f1613b47a186d509120bcc151404d80520fd482b851d0a320fa42118aed14e60ff480240458a3a146c32a402580f601e4012403d8282062201dc029155e25241628ae4804b081430340218c323de40ea8ac68033093c00c8fb10555007e369805a8033007c0108ca304a20062010c25d0031007e12d8019800a0952008c29d1c81003e0db8184801b34140738d908013039c0768d84800f0a742e5808f1c8240b405b4005801a003c003800505de0bac010856f004a00240168011216222e400c86d3137e125c00f80451cf208ec73d401f8d2205a45cc833113f1006600382ef002242c445c8025001e00ec32386210d82003c1778007007618843238011216200240068a4f05de001c01d86210c8e013417880bd0a1a00a476380ed12a9004600c801f002100660028009005a0094010856f003e003400782eb0da6006424b8e6880330094010862d053200140068021004a002400786d3009a001c17782f1003220143848809101e202c39984e310221bac091854b14a6438405e806f13290066404880f10161ccc4018707003e0bac0028009005a0034010856f004a1b4c4df803d009e39ac73783e71cce436c7328123027a05840b4868b1cda122c00c404f8da600b42b78496807b00943698005001200b4010856f003e0034007800705d600f424b8d40807b100c016856f0da6) (ReplayFast.packedGroup 6 0x5401481930b76007c2268f0280130024682800d01da0fbc781400987f20fac0048cf901d631f200bc01108f209bc2dd8015008e010401b801708d600d201bc037001901066fe803788ea00d600f84ba802f00442dd8015049e007c31384bb097211d42428f070c9a041c1c587c30eca0aca008c5bb006e011400b8041002a138c0ae803508f216dc2d9863b07ae10fc01c8741009a09b4027801102ce3dc44dd401189c600440a5404f81ce3542026c0350082005c21f83d7002a16ec026848509720584083864d005a038c09284bf0e66206440880e71af5013600b81070c9a010421f85b30b6e138c31d803907ae1d0400a815d07161f0c39a814b005a3d6201cc46b22a200e200bc041006a138c23c85b70b66013c235893b1e42013400b863b0071013e00a8041006a11e4313804f07de00a40768ded08a237d2027c041006a11e402683d70b6616dc2718741002a057423c80e71a42346489e8d14809b03b4184404787de0112020c5bb006e0102022c5bb0079010601a847904de00540208c9318fa03ac67c83d719e208ec2228cfc808300d423c826f0c4e0104022823b191600a427e81b701c9011623c8045005203ac27e8c8910060f5c3cb833f190d01160838031036e049c3998819223d0106014823b08a231d201ac04109c616dc2dd80150b6609b40ae801f09c6064c7b882df05da14f432183d70e8200d435a40438e3222c2020c4e30b6e16ec2d9846b1e42005c0a08039819a088423284c5091a135a01bc3ef007900d613b89a709ce26b2019c0e71b0d00be00a8f32804f00a4012c9cf15ce2af470c8ae2803f10fc01e401d95c6288400dcacf203e2ba2001c0030e25004610281d322fe07b40128fbe801f24142528201001e1f9444f84e3002225641b68a2109ce254435c8a048023227c27182a509ca253451089510336133a007c673062a051c38084a50e761dcc4108b8705fa353412b806b044e168409d892e801703cc322805306e9001e003800b025608b40d1857d0471002e2c9863b0bca189c2bd847907de14ec79a8faf07a6019c1d3801300360074242848b091e1bdc07885e72042002c0078011011e172c00f8729101a00a43f5401f805206a2008c627002234ac2a18d36802312fc1e48803005213f2007c029001e319c04b82d318e9003e0088c8b196215cc3688031001d00462e584bf08960f247a6400b891e122c242849d045a159c17380110016332c65f8ca10f8233ea008c48500d234b46aa87c11a8d002e015802901ce07f2003c5e50b263cd408a806700160fbc003400b8c76179479a800b080e15ec7f3824f0b260f4c24786f70a1e3ebc00d83a700ce0454313828700522ba43688cef1af2388c10f8e4a8017164c1eb822314ba001e03f80948007001c0058011003e000c1f58be68007001c00f800317d6004400587b107ae2f7a00fc01107de002a008c2630022009c00f802f0082015400580030a32145c01a8037006601143cb87bb14260f740218f431896317c3c883cb0fb2302427781a705f500de013801f005e15dc140403580062fdc01c8bf8804f004400580070006009a00fc0110016001c001801f004f2f6c61d8c370f620f74618401f80b60044013801f04c62fda00fc0030022317c0058035003e0132013c05b00aa000c02f803500722f3c0138c61006e316c031812b187d00de0018035007201540138c610f8a2ffc01b811b009e30fc0238064809f002c02a80110a32145c11190f500ba0ed42408143010212c45d74027806e00d401c8003009e016462d8c3f00ba02040b0817502f602643cf802680bf000c02f826317f1017e2bb8a0d0fb21e9202dc0550022002c003800317d62f9c5e28a0f141a01043ea80350e0e1e5c5018bdf13ae2f4c03287b517ba02241118be880ab002c28e851700521104838404d87ba311a01cc5770071011602280479eca3d0a021c577073e1e443ec800b003e283462a8c47187a015462c40418aee001c0018beb17ce00e60cc8a0c8067146c28b868902d244b200fd14314050046005800700060fcc1ec8beb17b62f7c2e58a030f2e1e2c4018f4317a20bcc5ec80291c81002e0058007082600441fc845e8023001c209800b0006103c13184891e861e2c3cb8a0307ce0e4a005c003081e10bc005845f141a1f643c88f4304c61222005c007082610bc001840f07c61ec41c94007800e000c207800b0722007c21786d100be117c008848908e6160c28e851905e60a8c37581bb173e2ec40218a588023011c1c986d10a2e12d43ec880921ca106c05285e10fb620640db80310ae6204424b854f0856004488e82a2803f001c001840f00160e4400f838f08d200cc858845e8067002c1c8801f071e11a40548519072a01dc2658b7c803f15cc28d85170072117c019839f0f221f2c02084a705461a5414e801f08420bc424440418a36145c253869505de108201cc00b10aa0e42005c00b08be00e41c98a0f07be10ba01cc51d22221e9c3df8a12801700cc5054007807215cc003803314160e7c3d087910fb228340058c4307b23152005c007007215cc3d0800b00820f645f984710a3a145c5bf843916dd01060198573073e1e443ec8a0d0f961e2c38387a1188e2fdc28d851700823164178805b182d002e01c8007006615cc1cf87910fb228343e5878b0e0e))) (q (ReplayFast.packedGroup 5 0x180422a400f801616840148fb10eb607244ab8953001e0c5c3808945104e253c00882d8801300a48458013211a00547d882ab001603cc00c83170012251c4a9800f031a1c044a28319002e0dec8cc835512b20de427581a10d5a12ac3f081db0bca00c43bc864106821124097875b198900268468019062e005400f82c101e6060418c800b01e600a422689c9001226bc559837d155500262ca80090349007e1608fb10556069c00580f300523e8c00b838100c2089c0f28067097221148cc80110c82179435584550486009200ccfb103920054005802912ae2b5c5848af1058201bc063842d156e000c1c081e71ff209d441791991621000e0c68371061e45a40014015893a061c0148fb1001605aa001c003229d004e0148ae4801b00a406b844c8017093c005800d0032004c78d80a70656402c192401383d20036005824f066e0aac079832b0702079c00680130b6a16c421d8f350c02194478c80c100460a6c00b4013849e004c33a800d8656002c12780150876003200ac37b02920d12006c00b01e63fdc195837b0026093c19b82ab00c2032c1a3832501b212b400640138016093c19b82ab01a6084c07d400d8052113a005c00b00260af4009800d0326005200bc24f1f2e0252006c32b0702079c1bd80130b6a002c0ca824f066e0aac01086191ff2270c006401580520832009c00b049e0cdc1558029065630a47b9837b002a19d43ad898919f2331c0fb816f19ed002e0058005049e46640fa400b802e093c19b82ab01e6002c4e880490c8a0e0434c85b103ca17440508f851f2e004c0e740178656005431e85fb0bfe216a00acc291ee6111a008c57d1fa100364e580ca801300fc1444007801e2512000c00104da086a000c5bb007a068c00280090b6e16cc0c985bb02820fac000824d08fa195c00a85e707ae14ec1d083ef0852007c014800704ca04b4176800d047e2ba41a9817f08623dc442f400d85b205640aa865d08cd00262dd801f005205ac003c53b034604dc30d80018346000421d802e8003004413785b70b7616cc31380090eda003431d83ef07ae001c01c8479049e09b413280170052000468e82d51bd200ac0fe4001805a00046bc8ef51c463a7c073810702ce010a000c573005a00a47ad880b0e661c6c01a8167000204940388107006500d60148d551e2a090200bcc8f18f233bc67d8ca100ae33b2006c5b704da08ec1bd82ed0a7a0622004c5b70b76005411d800908ea0fac79086d900263ebc00f884e8013005413780110012005c0b08479049e34146fe8029005a00341f783d71b223bec04780b30e421c5c038804b00a23ebc779400d8022) (q (ReplayFast.packedGroup 4 0xa40038001000a056c38186df066a27740c884290c4e228c450801d129100160028f71005227745108007000a3dcc01e84290c4e00a48ce88a31142252400d8ae2800f001c0148c0315c5001e00380090a4e262419980290076273c5738005046a0772003c0090a4e262401490910dbe079c079803b14420ad48ce89dd04ea001a004c3271ee646745628029007604645718ae914423fdc13a837b105e0d84567400795d220bc567400380522994001908b059a09fa001c1830052000c572860f1f6200a44e78fb10326002c0798029000e255c58482c100de04341b08ab7032e2b2c1bd8a8b001a051c0c0859502d61d1c7f782ff09a9001e7d88193005200244a9810d000d00260c980f300520b040378009156604341b08aab06f6188c2d081808013002c004800d832603cc21483750c8a00343a340098016043407983611516089c7d88026800700a40018b511441000e84580090026000c10b843f0a7e0ff41ba4003801e3ec4014875b129200a47d8800b02d6069c05482c100221134571800b0052005407780030e562b5c3f38c18802b077c0638af1062e4182001c1f9001600a4077872b0fce0e8c60c84d500064662007cfb103b100260148fb1139e422c009908d001203cc08f8015034e003c1608011805210ec79a90470bca) (ReplayFast.packedGroup 0 0x108b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23515 : (runProg 6 (evenMask 217) (s23515,get4 s23515 0) p23515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h42 h58 h82 h86 h88 h90 h96 h100 h102 h122 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s23515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),Z5050,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1972 102),Z6305,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u102 Z2793 102),Z7295,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4189 u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1065,Z5221,Z1065,Z1065⟩,⟨(R Z2187 u122 122),Z6735,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3056 127),Z7616,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4733,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,(R Z5408 u86 86),Z1375,Z1375⟩,⟨(R u102 Z2383 102),Z6875,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3270 63),Z7827,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z614,Z4845,Z614,Z614⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R (R Z5772 u36 36) u42 42) u100 100),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7018,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z905 82) 90),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2025,Z6503,Z2025,Z2025⟩,⟨(R u127 Z2850 127),Z7360,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4273 u36 36) u86 86) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1130 24),Z5307,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2249,Z6775,Z2249,Z2249⟩,⟨(R (R Z3119 u122 122) u128 128),Z7667,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4758 u36 36) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u96 Z1425 96),Z5446,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6899,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3373⟩,⟨⟨(R u79 Z659 79),Z4890,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1756 102),Z5824,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2647,Z7074,Z2647,Z2647⟩,Z3661⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z3910 u86 86),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z960,(R (R Z5117 u36 36) u100 100),Z960,Z960⟩,⟨(R u102 Z2071 102),Z6603,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R Z2907 u88 88) u128 128),Z7445,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z300,(R Z4311 u86 86),Z300,Z300⟩,⟨(R u24 Z1188 24),(R (R Z5345 u42 42) u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2312,Z6815,Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z7710,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4783,Z512,Z512⟩,⟨Z1471,Z5494,Z1471,Z1471⟩,⟨(R Z2505 u128 128),Z6961,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3452⟩,⟨⟨Z702,(R Z4921 u86 86),Z702,Z702⟩,⟨Z1871,Z5869,Z1871,Z1871⟩,⟨(R Z2696 u100 100),Z7115,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4059 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z998 82),(R Z5195 u86 86),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2131,Z6703,Z2131,Z2131⟩,⟨(R Z2961 u122 122),Z7585,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z354,(R (R Z4560 u36 36) u100 100),Z354,Z354⟩,⟨(R u90 Z1267 90),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2347,Z6840,Z2347,Z2347⟩,⟨Z3223,Z7744,Z3223,Z3223⟩⟩,⟨⟨Z565,(R Z4806 u42 42),Z565,Z565⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5647,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u113 Z2532 113),Z6986,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3546⟩,⟨⟨(R u15 Z741 15),Z4954,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1956 102),Z6075,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2745 113),Z7135,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3814,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z5057 u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1976 102),Z6343,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u63 Z2814 63),Z7330,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z4208,Z194,Z194⟩,⟨(R (R Z1074 u81 81) u86 86),Z5246,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2214,Z6741,Z2214,Z2214⟩,⟨(R u127 Z3063 127),Z7624,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4739,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1389 u95 95),(R Z5413 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u102 Z2388 102),Z6885,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3320,Z7843,Z3320,Z3320⟩⟩,⟨⟨Z618,(R (R Z4860 u36 36) u100 100),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5778 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z7024,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3620⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z922,(R Z5084 u86 86),Z922,Z922⟩,⟨Z2030,Z6523,Z2030,Z2030⟩,⟨Z2860,Z7388,Z2860,Z2860⟩⟩,⟨⟨Z247,(R (R Z4285 u42 42) u86 86),Z247,Z247⟩,⟨Z1167,Z5311,Z1167,Z1167⟩,⟨(R (R Z2264 u36 36) u42 42),Z6781,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3126 63),Z7680,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4765,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R (R Z5466 u36 36) u42 42) u100 100),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2465,Z6922,Z2465,Z2465⟩,Z3380⟩,⟨⟨Z676,Z4898,Z676,Z676⟩,⟨Z1783,(R Z5838 u42 42),Z1783,Z1783⟩,⟨(R Z2668 u36 36),Z7080,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3668⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3983,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z966 u81 81),(R (R (R Z5150 u36 36) u42 42) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2083,Z6619,Z2083,Z2083⟩,⟨(R u58 (R u49 Z2914 49) 58),Z7451,(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4332 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1195 24),(R Z5349 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2321,Z6824,Z2321,Z2321⟩,⟨Z3177,Z7715,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,Z5502,Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6968,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3460⟩,⟨⟨Z708,(R Z4937 u86 86),Z708,Z708⟩,⟨(R Z1896 u38 38),Z5991,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2700,Z7120,Z2700,Z2700⟩,Z3726⟩⟩,⟨⟨⟨Z139,Z4112,Z139,Z139⟩,⟨Z1006,(R Z5203 u86 86),Z1006,Z1006⟩,⟨Z2163,Z6718,Z2163,Z2163⟩,⟨(R u58 (R (R Z2988 u26 26) u42 42) 58),Z7590,(R u58 (R (R Z2988 u26 26) u42 42) 58),(R u58 (R (R Z2988 u26 26) u42 42) 58)⟩⟩,⟨⟨Z366,(R (R Z4576 u36 36) u100 100),Z366,Z366⟩,⟨(R u90 Z1315 90),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2358,Z6845,Z2358,Z2358⟩,⟨(R Z3227 u128 128),Z7752,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z580,Z4811,Z580,Z580⟩,⟨(R u96 (R u90 Z1538 90) 96),(R (R Z5671 u36 36) u100 100),(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6990,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3557⟩,⟨⟨(R u79 Z746 79),Z4963,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1960 102),Z6091,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2762,Z7148,Z2762,Z2762⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z791 79),(R (R Z5063 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1984,Z6441,Z1984,Z1984⟩,⟨(R u63 Z2826 63),Z7341,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4243,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1080 24),Z5255,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2229,Z6745,Z2229,Z2229⟩,⟨(R u58 Z3085 58),Z7630,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4747,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1402,(R Z5417 u86 86),Z1402,Z1402⟩,⟨(R u102 Z2394 102),Z6890,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3326⟩,⟨⟨(R u15 Z632 15),(R (R Z4865 u36 36) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5784 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z7032,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,Z5089,Z940,Z940⟩,⟨Z2050,Z6539,Z2050,Z2050⟩,⟨(R u24 Z2874 24),Z7421,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4300 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5320 u42 42) u86 86),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2275,Z6787,Z2275,Z2275⟩,⟨(R u63 Z3139 63),Z7690,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4769,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1436 90),(R (R Z5472 u36 36) u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2478,Z6934,Z2478,Z2478⟩,Z3417⟩,⟨⟨Z683,Z4902,Z683,Z683⟩,⟨(R Z1789 u36 36),(R Z5846 u42 42),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2678,Z7099,Z2678,Z2678⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4001,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z975 24),(R (R Z5155 u36 36) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2108 u42 42),Z6639,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2929 49),Z7479,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4424,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1205 24),(R (R Z5356 u42 42) u86 86),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2330,Z6829,Z2330,Z2330⟩,⟨(R u58 Z3194 58),Z7724,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4794 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1497 u95 95),Z5506,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2519 49),Z6976,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3467⟩,⟨⟨Z718,(R Z4944 u86 86),Z718,Z718⟩,⟨(R u102 Z1906 102),Z6031,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2727 113),Z7125,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3737⟩⟩,⟨⟨⟨Z162,Z4140,Z162,Z162⟩,⟨Z1016,(R Z5207 u86 86),Z1016,Z1016⟩,⟨Z2169,Z6723,Z2169,Z2169⟩,⟨(R u63 Z3024 63),Z7594,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z390,Z4636,Z390,Z390⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5395 u86 86),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6861,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3254 127),Z7787,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z590,Z4830,Z590,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5762 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6997,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3572⟩,⟨⟨(R u79 Z751 79),(R (R Z5015 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1964 102),Z6131,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2776 u38 38),Z7154,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5070,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2009,Z6481,Z2009,Z2009⟩,⟨(R u127 Z2841 127),Z7349,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4261 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1091 24),Z5288,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2240,Z6767,Z2240,Z2240⟩,⟨Z3105,Z7650,Z3105,Z3105⟩⟩,⟨⟨Z455,Z4751,Z455,Z455⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5438,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6895,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3355⟩,⟨⟨(R u79 Z647 79),Z4882,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5788 u36 36) u100 100),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2633 113),Z7066,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z950,Z5098,Z950,Z950⟩,⟨(R u102 Z2058 102),Z6559,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2888,Z7434,Z2888,Z2888⟩⟩,⟨⟨(R Z273 u38 38),(R Z4305 u86 86),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1181 u95 95),(R Z5326 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2293 u100 100),Z6808,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u127 Z3153 127),Z7703,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z503,Z4776,Z503,Z503⟩,⟨Z1447,(R Z5489 u42 42),Z1447,Z1447⟩,⟨(R Z2501 u128 128),Z6941,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3433⟩,⟨⟨Z690,(R (R Z4911 u36 36) u100 100),Z690,Z690⟩,⟨(R Z1812 u100 100),(R Z5852 u42 42),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2688,Z7103,Z2688,Z2688⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,(R Z5177 u42 42),Z980,Z980⟩,⟨Z2115,Z6675,Z2115,Z2115⟩,⟨(R u113 Z2953 113),Z7575,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4476 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),(R Z5362 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,Z6835,Z2342,Z2342⟩,⟨Z3201,Z7730,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z555 79),(R Z4798 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,(R (R (R Z5610 u36 36) u42 42) u100 100),Z1509,Z1509⟩,⟨(R u113 Z2527 113),Z6980,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3517⟩,⟨⟨Z723,(R Z4948 u86 86),Z723,Z723⟩,⟨(R u102 Z1952 102),Z6059,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2738 113),Z7130,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3746⟩⟩,⟨⟨⟨Z175,Z4168,Z175,Z175⟩,⟨Z1046,Z5214,Z1046,Z1046⟩,⟨Z2177,Z6727,Z2177,Z2177⟩,⟨(R u127 Z3045 127),Z7612,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4700,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1343,(R (R Z5401 u42 42) u86 86),Z1343,Z1343⟩,⟨(R u102 Z2379 102),Z6867,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3265 63),Z7812,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z608,Z4835,Z608,Z608⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z5766 u36 36) u100 100),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 Z2568 113),Z7012,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3589⟩,⟨⟨(R u15 Z759 15),(R (R Z5020 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1968 102),Z6163,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2781,Z7165,Z2781,Z2781⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),Z5051,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1973 102),Z6307,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2801 u86 86),Z7296,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4191 u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5237 u36 36) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2188 u122 122),Z6737,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 Z3057 127),Z7620,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4734,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1376,(R Z5410 u86 86),Z1376,Z1376⟩,⟨(R u102 Z2385 102),Z6876,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3272 63),Z7828,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z615,Z4846,Z615,Z615⟩,⟨Z1659,(R (R Z5774 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7019,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5080 u86 86),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z2027,Z6507,Z2027,Z2027⟩,⟨(R u127 Z2852 127),Z7373,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4275 u36 36) u86 86) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1136 24),Z5308,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2252,Z6776,Z2252,Z2252⟩,⟨(R (R Z3120 u122 122) u128 128),Z7668,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4761 u42 42),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u96 Z1426 96),Z5450,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6917,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3375⟩,⟨⟨(R u79 Z660 79),Z4892,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1762 u100 100),Z5827,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2652,Z7075,Z2652,Z2652⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3976,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,(R Z5120 u42 42),Z961,Z961⟩,⟨(R u102 Z2072 102),Z6607,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R Z2909 u88 88) u128 128),Z7446,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4312 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u24 Z1189 24),(R Z5346 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2315,Z6816,Z2315,Z2315⟩,⟨(R u127 Z3165 127),Z7712,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4784 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1478,Z5495,Z1478,Z1478⟩,⟨(R u49 Z2510 49),Z6965,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3454⟩,⟨⟨Z703,Z4922,Z703,Z703⟩,⟨(R Z1892 u38 38),Z5870,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2697 u100 100),Z7116,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4060 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z999 82),(R Z5196 u86 86),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2133,Z6713,Z2133,Z2133⟩,⟨(R u58 Z2966 58),Z7586,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4564 u36 36) u42 42) u100 100),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1268 90),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2348,Z6841,Z2348,Z2348⟩,⟨(R (R Z3224 u122 122) u128 128),Z7745,(R (R Z3224 u122 122) u128 128),(R (R Z3224 u122 122) u128 128)⟩⟩,⟨⟨Z567,Z4808,Z567,Z567⟩,⟨(R u96 Z1530 96),Z5651,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2534 113),Z6987,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3547⟩,⟨⟨(R u79 Z742 79),(R (R Z4956 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1957 102),Z6079,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2750,Z7137,Z2750,Z2750⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z788 79),Z5058,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,Z6423,Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z7333,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z195 1),Z4236,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1075 u81 81),(R Z5251 u42 42),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2217,Z6742,Z2217,Z2217⟩,⟨Z3071,Z7625,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4741 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1390 u95 95),(R Z5414 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u102 Z2391 102),Z6886,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3323,Z7844,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4861 u36 36) u42 42) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5779 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z7027,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R Z5085 u86 86),Z926,Z926⟩,⟨Z2038,Z6525,Z2038,Z2038⟩,⟨Z2862,Z7393,Z2862,Z2862⟩⟩,⟨⟨Z249,(R (R Z4287 u42 42) u86 86),Z249,Z249⟩,⟨Z1168,(R Z5314 u86 86),Z1168,Z1168⟩,⟨Z2269,Z6782,Z2269,Z2269⟩,⟨(R u63 Z3127 63),Z7685,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4766,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z5469 u36 36) u100 100),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2475,Z6926,Z2475,Z2475⟩,Z3395⟩,⟨⟨Z677,Z4899,Z677,Z677⟩,⟨(R Z1786 u36 36),(R Z5839 u42 42),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2669,Z7096,Z2669,Z2669⟩,Z3670⟩⟩,⟨⟨⟨Z88,Z3984,Z88,Z88⟩,⟨(R Z967 u81 81),(R (R Z5152 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2104 u42 42),Z6623,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u58 (R u49 Z2917 49) 58),Z7464,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R u15 Z318 15),Z4352,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1198 24),(R Z5350 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2326,Z6825,Z2326,Z2326⟩,⟨(R u58 Z3182 58),Z7716,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4791 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1494 u95 95),Z5503,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2515 49),Z6969,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3462⟩,⟨⟨Z710,(R Z4939 u86 86),Z710,Z710⟩,⟨Z1897,Z5999,Z1897,Z1897⟩,⟨(R u49 Z2706 49),Z7121,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3729⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,⟨(R u82 Z1010 82),(R Z5204 u86 86),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2164,Z6719,Z2164,Z2164⟩,⟨(R u58 (R (R Z2989 u26 26) u42 42) 58),Z7591,(R u58 (R (R Z2989 u26 26) u42 42) 58),(R u58 (R (R Z2989 u26 26) u42 42) 58)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4580 u36 36) u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5390 u42 42) u86 86),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2364,Z6846,Z2364,Z2364⟩,⟨(R (R Z3229 u122 122) u128 128),Z7763,(R (R Z3229 u122 122) u128 128),(R (R Z3229 u122 122) u128 128)⟩⟩,⟨⟨Z581,Z4812,Z581,Z581⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5700,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2541,Z6992,Z2541,Z2541⟩,Z3559⟩,⟨⟨(R u79 Z747 79),Z4965,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1961 102),Z6095,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2768,Z7149,Z2768,Z2768⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z5066 u42 42),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2001,Z6463,Z2001,Z2001⟩,⟨(R u127 Z2834 127),Z7343,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4244,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1085,(R (R Z5273 u36 36) u100 100),Z1085,Z1085⟩,⟨Z2236,Z6746,Z2236,Z2236⟩,⟨(R u58 Z3086 58),Z7645,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u65 Z441 65),Z4748,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,Z5431,Z1403,Z1403⟩,⟨Z2397,Z6891,Z2397,Z2397⟩,Z3327⟩,⟨⟨(R u15 Z634 15),(R (R Z4866 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5785 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z7034,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,Z5090,Z941,Z941⟩,⟨(R (R Z2051 u36 36) u38 38),Z6543,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u24 Z2875 24),Z7429,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4301 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5323 u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2289 u100 100),Z6789,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 Z3140 63),Z7693,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z498,Z4771,Z498,Z498⟩,⟨(R u96 Z1437 96),Z5484,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2479,Z6935,Z2479,Z2479⟩,Z3418⟩,⟨⟨Z684,Z4903,Z684,Z684⟩,⟨Z1791,(R Z5847 u42 42),Z1791,Z1791⟩,⟨Z2680,Z7100,Z2680,Z2680⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4003,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z976 24),(R (R Z5156 u36 36) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2110,Z6647,Z2110,Z2110⟩,⟨(R u49 Z2930 49),Z7480,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4432 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u24 Z1206 24) u32 32),(R Z5359 u86 86),(R (R u24 Z1206 24) u32 32),(R (R u24 Z1206 24) u32 32)⟩,⟨Z2338,Z6831,Z2338,Z2338⟩,⟨(R u58 Z3195 58),Z7725,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4795 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1499 u95 95),Z5507,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2524 49),Z6977,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩,⟨⟨Z719,(R (R Z4945 u42 42) u86 86),Z719,Z719⟩,⟨Z1911,Z6039,Z1911,Z1911⟩,⟨(R u113 Z2731 113),Z7126,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3741⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4144,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1021 u88 88),Z5209,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2171,Z6724,Z2171,Z2171⟩,⟨(R u63 Z3025 63),Z7595,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z392,Z4640,Z392,Z392⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5396 u86 86),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6864,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3257 127),Z7792,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z599,(R Z4831 u42 42),Z599,Z599⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5763 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6998,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,Z3575⟩,⟨⟨(R u79 Z755 79),(R (R Z5017 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1965 102),Z6139,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2777 u38 38),Z7155,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5072,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2015,Z6483,Z2015,Z2015⟩,⟨(R u127 Z2846 127),Z7350,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4263 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1092 24),Z5291,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2241,Z6768,Z2241,Z2241⟩,⟨Z3106,Z7660,Z3106,Z3106⟩⟩,⟨⟨Z459,(R Z4752 u86 86),Z459,Z459⟩,⟨(R u90 Z1422 90),Z5439,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6896,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3357⟩,⟨⟨(R u79 Z648 79),(R Z4885 u42 42),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5818 u42 42),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2635 113),Z7069,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3885,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z951,Z5099,Z951,Z951⟩,⟨(R u102 Z2059 102),Z6563,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2891,Z7437,Z2891,Z2891⟩⟩,⟨⟨(R u102 Z282 102),(R Z4307 u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1183 24),(R Z5340 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R Z2294 u100 100),Z6811,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u127 Z3154 127),Z7705,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4780,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1452,(R Z5490 u42 42),Z1452,Z1452⟩,⟨Z2502,Z6943,Z2502,Z2502⟩,Z3434⟩,⟨⟨Z691,Z4916,Z691,Z691⟩,⟨(R Z1813 u100 100),Z5857,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2691,Z7104,Z2691,Z2691⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z987 24),Z5183,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2116,Z6683,Z2116,Z2116⟩,⟨(R u113 Z2955 113),Z7578,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4492,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),(R (R (R Z5374 u36 36) u86 86) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2343,Z6836,Z2343,Z2343⟩,⟨Z3211,Z7733,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z556 79),Z4800,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R (R Z5614 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6982,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3519⟩,⟨⟨(R u15 Z731 15),(R Z4949 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1953 102),Z6063,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2739 113),Z7132,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3747⟩⟩,⟨⟨⟨Z181,Z4172,Z181,Z181⟩,⟨Z1048,(R Z5215 u42 42),Z1048,Z1048⟩,⟨(R Z2183 u122 122),Z6728,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u127 Z3049 127),Z7613,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4704,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1364,(R (R Z5402 u42 42) u86 86),Z1364,Z1364⟩,⟨Z2380,Z6870,Z2380,Z2380⟩,⟨(R u63 Z3266 63),Z7813,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z609,Z4837,Z609,Z609⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R (R Z5768 u36 36) u42 42) u100 100),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2570 113),Z7014,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3591⟩,⟨⟨(R u15 Z760 15),(R Z5039 u42 42),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1969 102),Z6255,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2782 102),Z7167,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z785 79),Z5053,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1974 102),Z6311,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2806,Z7321,Z2806,Z2806⟩⟩,⟨⟨(R Z192 u100 100),(R Z4192 u86 86),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5243,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2189,Z6738,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z7621,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4735 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R Z5411 u86 86),Z1382,Z1382⟩,⟨Z2386,Z6879,Z2386,Z2386⟩,⟨Z3317,Z7830,Z3317,Z3317⟩⟩,⟨⟨Z616,Z4847,Z616,Z616⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5775 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z7020,Z2594,Z2594⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R Z5081 u42 42) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2028,Z6519,Z2028,Z2028⟩,⟨Z2855,Z7379,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,Z5309,Z1148,Z1148⟩,⟨Z2261,Z6777,Z2261,Z2261⟩,⟨(R (R Z3123 u122 122) u128 128),Z7669,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4763,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u96 Z1427 96),Z5451,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6920,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3376⟩,⟨⟨Z669,Z4894,Z669,Z669⟩,⟨Z1765,Z5828,Z1765,Z1765⟩,⟨Z2656,Z7077,Z2656,Z2656⟩,Z3665⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3980,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z964 u81 81),Z5124,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2076,Z6611,Z2076,Z2076⟩,⟨(R (R Z2910 u88 88) u128 128),Z7449,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z308 15),Z4320,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1192 24),(R Z5347 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2318,Z6819,Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z7713,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4786 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1481,Z5500,Z1481,Z1481⟩,⟨(R u49 Z2511 49),Z6966,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3456⟩,⟨⟨Z704,(R (R Z4927 u36 36) u100 100),Z704,Z704⟩,⟨(R Z1893 u38 38),Z5955,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2698 u100 100),Z7118,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4084 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1000 82),(R (R (R Z5198 u36 36) u86 86) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2134,Z6715,Z2134,Z2134⟩,⟨(R u58 Z2976 58),Z7588,(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨Z364,(R (R Z4568 u36 36) u100 100),Z364,Z364⟩,⟨Z1280,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1280,Z1280⟩,⟨Z2351,Z6843,Z2351,Z2351⟩,⟨(R (R Z3225 u122 122) u128 128),Z7746,(R (R Z3225 u122 122) u128 128),(R (R Z3225 u122 122) u128 128)⟩⟩,⟨⟨Z576,Z4809,Z576,Z576⟩,⟨(R u90 Z1532 90),(R (R Z5664 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2535 113),Z6988,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3551⟩,⟨⟨(R u79 Z743 79),Z4958,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1958 102),Z6083,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2753,Z7145,Z2753,Z2753⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z789 79),Z5060,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1978,Z6435,Z1978,Z1978⟩,⟨(R u63 Z2821 63),Z7338,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4240,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1078 24),Z5253,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2218,Z6743,Z2218,Z2218⟩,⟨(R u58 Z3073 58),Z7627,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4744 u42 42),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1392 u95 95),(R Z5415 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u102 Z2392 102),Z6888,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3324,Z7846,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4863 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5782 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z7028,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,(R Z5086 u86 86),Z935,Z935⟩,⟨Z2039,Z6527,Z2039,Z2039⟩,⟨Z2871,Z7412,Z2871,Z2871⟩⟩,⟨⟨Z255,(R Z4292 u86 86),Z255,Z255⟩,⟨Z1171,(R Z5315 u86 86),Z1171,Z1171⟩,⟨Z2271,Z6783,Z2271,Z2271⟩,⟨(R u63 Z3128 63),Z7688,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4767,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1434 90),(R (R Z5470 u36 36) u100 100),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2476,Z6928,Z2476,Z2476⟩,Z3412⟩,⟨⟨Z678,Z4900,Z678,Z678⟩,⟨(R Z1787 u36 36),(R Z5840 u42 42),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2670 u36 36),Z7097,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3988 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z969 u81 81),(R (R Z5153 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2105 u42 42),Z6631,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z7470,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u15 Z320 15),Z4356,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1201 24),(R Z5351 u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2327,Z6826,Z2327,Z2327⟩,⟨(R u58 Z3183 58),Z7721,(R u58 Z3183 58),(R u58 Z3183 58)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4792 u42 42) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1495 u95 95),Z5504,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2516 49),Z6972,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3463⟩,⟨⟨Z711,(R Z4940 u86 86),Z711,Z711⟩,⟨(R u102 Z1899 102),Z6015,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2707 49),Z7123,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3733⟩⟩,⟨⟨⟨Z146,(R Z4128 u86 86),Z146,Z146⟩,⟨(R u82 Z1011 82),(R Z5205 u86 86),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2166,Z6720,Z2166,Z2166⟩,⟨(R u58 (R (R Z2990 u26 26) u42 42) 58),Z7592,(R u58 (R (R Z2990 u26 26) u42 42) 58),(R u58 (R (R Z2990 u26 26) u42 42) 58)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4584 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5392 u86 86),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6852,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3247 63),Z7764,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z585,Z4826,Z585,Z585⟩,⟨(R u96 Z1542 96),Z5702,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2542 49),Z6993,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3560⟩,⟨⟨(R u79 Z748 79),(R (R Z4981 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1962 102),Z6125,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2774 u38 38),Z7152,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3845,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z5067,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2002,Z6467,Z2002,Z2002⟩,⟨(R u127 Z2837 127),Z7345,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4252,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1086,(R (R Z5274 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2237,Z6764,Z2237,Z2237⟩,⟨(R u58 Z3087 58),Z7647,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u65 Z447 65),Z4749,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R (R Z5433 u36 36) u100 100),Z1404,Z1404⟩,⟨Z2401,Z6893,Z2401,Z2401⟩,Z3351⟩,⟨⟨(R u79 Z645 79),(R (R Z4867 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R (R Z5786 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z7053,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z948,Z5094,Z948,Z948⟩,⟨(R (R Z2053 u36 36) u38 38),Z6547,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u24 Z2878 24),Z7431,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4303 u86 86),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5324 u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2290 u100 100),Z6791,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u127 Z3151 127),Z7694,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4772,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u96 Z1438 96),Z5486,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2491,Z6936,Z2491,Z2491⟩,Z3420⟩,⟨⟨Z688,(R Z4905 u86 86),Z688,Z688⟩,⟨Z1808,(R Z5848 u42 42),Z1808,Z1808⟩,⟨Z2684,Z7101,Z2684,Z2684⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4004,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z977 24),(R Z5174 u42 42),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2112,Z6659,Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z7484,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4452,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u24 Z1208 24) u32 32),(R Z5360 u86 86),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2339,Z6832,Z2339,Z2339⟩,⟨(R u58 Z3196 58),Z7727,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4796 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,Z5508,Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z6978,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3501⟩,⟨⟨Z720,(R Z4946 u86 86),Z720,Z720⟩,⟨Z1923,Z6043,Z1923,Z1923⟩,⟨(R u113 Z2732 113),Z7128,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3742⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4152 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1023,Z5210,Z1023,Z1023⟩,⟨Z2173,Z6725,Z2173,Z2173⟩,⟨(R u63 Z3036 63),Z7603,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4676,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5399 u42 42) u86 86),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u102 Z2376 102),Z6865,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3260 127),Z7804,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z600,Z4833,Z600,Z600⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5764 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6999,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3578⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5018 u36 36) u100 100),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1966 102),Z6143,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2778 u38 38),Z7156,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5073 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2016,Z6487,Z2016,Z2016⟩,⟨(R u127 Z2847 127),Z7351,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4264 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,(R Z5297 u42 42),Z1096,Z1096⟩,⟨Z2242,Z6769,Z2242,Z2242⟩,⟨Z3117,Z7662,Z3117,Z3117⟩⟩,⟨⟨Z460,Z4753,Z460,Z460⟩,⟨(R u90 Z1423 90),Z5440,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6897,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3359⟩,⟨⟨(R u79 Z656 79),(R Z4887 u42 42),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5819 u42 42),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2636 113),Z7070,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z952,Z5100,Z952,Z952⟩,⟨(R u102 Z2060 102),Z6587,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2897,Z7441,Z2897,Z2897⟩⟩,⟨⟨(R u102 Z288 102),(R Z4308 u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1185 24),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2295,Z6813,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z7708,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4781,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1464,(R Z5492 u42 42),Z1464,Z1464⟩,⟨(R Z2503 u128 128),Z6944,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3437⟩,⟨⟨Z694,Z4917,Z694,Z694⟩,⟨(R Z1814 u100 100),Z5860,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2694 u100 100),Z7105,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z988 24),Z5187,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2121,Z6691,Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z7581,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4496,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1262 90),(R (R (R (R Z5375 u36 36) u42 42) u86 86) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2344,Z6837,Z2344,Z2344⟩,⟨Z3212,Z7739,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z557 79),Z4801,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1520,(R (R Z5616 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u113 Z2530 113),Z6984,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3524⟩,⟨⟨(R u15 Z732 15),(R Z4950 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1954 102),Z6067,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2743 113),Z7133,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3749⟩⟩,⟨⟨⟨Z184,Z4176,Z184,Z184⟩,⟨Z1063,Z5219,Z1063,Z1063⟩,⟨(R Z2185 u122 122),Z6729,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 Z3050 127),Z7614,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4712,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1366,(R Z5404 u86 86),Z1366,Z1366⟩,⟨Z2381,Z6872,Z2381,Z2381⟩,⟨(R u63 Z3267 63),Z7823,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z611,(R (R Z4839 u36 36) u100 100),Z611,Z611⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R (R Z5769 u36 36) u42 42) u100 100),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7016,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3593⟩,⟨⟨(R u15 Z762 15),Z5044,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1970 102),Z6279,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2790,Z7168,Z2790,Z2790⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z786 79),Z5054,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1975 102),Z6323,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2811 63),Z7322,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z193 u100 100),Z4196,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5244,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2212,Z6740,Z2212,Z2212⟩,⟨(R u127 Z3062 127),Z7623,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4736,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1388 u95 95),(R Z5412 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2387,Z6881,Z2387,Z2387⟩,⟨Z3318,Z7838,Z3318,Z3318⟩⟩,⟨⟨Z617,Z4848,Z617,Z617⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5777 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),Z7023,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3613⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3866,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z917,(R Z5083 u86 86),Z917,Z917⟩,⟨Z2029,Z6521,Z2029,Z2029⟩,⟨Z2859,Z7381,Z2859,Z2859⟩⟩,⟨⟨Z244,(R Z4284 u86 86),Z244,Z244⟩,⟨Z1155,Z5310,Z1155,Z1155⟩,⟨(R (R Z2263 u36 36) u42 42),Z6780,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3124,Z7679,Z3124,Z3124⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4764,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z5452,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2454,Z6921,Z2454,Z2454⟩,Z3378⟩,⟨⟨Z671,Z4897,Z671,Z671⟩,⟨Z1782,Z5832,Z1782,Z1782⟩,⟨Z2665,Z7079,Z2665,Z2665⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3981,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z965 u81 81),(R (R Z5128 u36 36) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2081 u100 100),Z6615,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2911 u88 88) u128 128),Z7450,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z309 15),Z4324,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1194 24),(R Z5348 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2319,Z6822,Z2319,Z2319⟩,⟨Z3175,Z7714,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),(R Z4787 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1482,Z5501,Z1482,Z1482⟩,⟨(R u49 Z2512 49),Z6967,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3458⟩,⟨⟨Z705,Z4934,Z705,Z705⟩,⟨(R Z1894 u38 38),Z5987,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2699 u100 100),Z7119,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,(R (R Z5201 u42 42) u86 86),Z1005,Z1005⟩,⟨Z2135,Z6716,Z2135,Z2135⟩,⟨(R u58 (R Z2987 u26 26) 58),Z7589,(R u58 (R Z2987 u26 26) 58),(R u58 (R Z2987 u26 26) 58)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4572 u36 36) u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1287 u81 81),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2352,Z6844,Z2352,Z2352⟩,⟨(R (R Z3226 u122 122) u128 128),Z7750,(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩,⟨⟨Z579,Z4810,Z579,Z579⟩,⟨(R u90 Z1533 90),(R (R Z5668 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2537 113),Z6989,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3553⟩,⟨⟨(R u79 Z744 79),Z4962,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1959 102),Z6087,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2755,Z7147,Z2755,Z2755⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z5061,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1983,Z6437,Z1983,Z1983⟩,⟨(R u63 Z2824 63),Z7340,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4241,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1079 24),Z5254,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2223,Z6744,Z2223,Z2223⟩,⟨(R u58 Z3082 58),Z7628,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u65 Z434 65),Z4745,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R Z5416 u86 86),Z1394,Z1394⟩,⟨Z2393,Z6889,Z2393,Z2393⟩,⟨Z3325,Z7849,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4864 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5783 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z7031,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z937,(R Z5087 u86 86),Z937,Z937⟩,⟨Z2040,Z6535,Z2040,Z2040⟩,⟨(R u24 Z2872 24),Z7413,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z261,(R Z4296 u86 86),Z261,Z261⟩,⟨Z1174,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1174,Z1174⟩,⟨Z2272,Z6786,Z2272,Z2272⟩,⟨(R u63 Z3137 63),Z7689,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z492,(R Z4768 u86 86),Z492,Z492⟩,⟨(R u90 Z1435 90),(R (R Z5471 u36 36) u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2477,Z6930,Z2477,Z2477⟩,Z3415⟩,⟨⟨Z682,Z4901,Z682,Z682⟩,⟨(R Z1788 u36 36),(R Z5843 u42 42),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2671 u36 36),Z7098,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3992,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,(R (R Z5154 u36 36) u100 100),Z970,Z970⟩,⟨(R Z2107 u42 42),Z6635,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z7472,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u79 Z328 79),Z4368,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u24 Z1203 24) u32 32),(R (R (R Z5353 u36 36) u86 86) u100 100),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2329,Z6827,Z2329,Z2329⟩,⟨(R u58 Z3188 58),Z7723,(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4793 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1496 u95 95),Z5505,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2518 49),Z6975,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3465⟩,⟨⟨Z714,(R (R (R Z4942 u36 36) u86 86) u100 100),Z714,Z714⟩,⟨(R u102 Z1901 102),Z6023,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2719 49),Z7124,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3735⟩⟩,⟨⟨⟨Z158,Z4132,Z158,Z158⟩,⟨(R u82 Z1012 82),(R Z5206 u86 86),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2167,Z6721,Z2167,Z2167⟩,⟨(R u58 (R (R Z2991 u26 26) u42 42) 58),Z7593,(R u58 (R (R Z2991 u26 26) u42 42) 58),(R u58 (R (R Z2991 u26 26) u42 42) 58)⟩⟩,⟨⟨Z375,(R (R Z4588 u36 36) u100 100),Z375,Z375⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5393 u86 86),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6859,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3253 127),Z7766,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z588,(R (R Z4828 u36 36) u100 100),Z588,Z588⟩,⟨(R u90 Z1545 90),(R (R (R Z5761 u36 36) u42 42) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6994,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,Z3561⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5014 u36 36) u42 42) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1963 102),Z6127,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2775,Z7153,Z2775,Z2775⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z5069,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2004,Z6479,Z2004,Z2004⟩,⟨(R u127 Z2840 127),Z7346,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4256 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1090 24),(R (R Z5275 u36 36) u100 100),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2238,Z6766,Z2238,Z2238⟩,⟨Z3096,Z7649,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z450 65),Z4750,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1414,(R Z5436 u42 42),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6894,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3352⟩,⟨⟨(R u79 Z646 79),Z4879,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5787 u36 36) u100 100),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2632 113),Z7057,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z949,(R Z5095 u42 42),Z949,Z949⟩,⟨(R (R Z2056 u36 36) u38 38),Z6555,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2886,Z7432,Z2886,Z2886⟩⟩,⟨⟨(R Z272 u38 38),(R Z4304 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5325 u86 86),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2292 u100 100),Z6807,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u127 Z3152 127),Z7695,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4774 u36 36) u100 100),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u96 Z1439 96),Z5487,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2498,Z6940,Z2498,Z2498⟩,Z3432⟩,⟨⟨Z689,Z4906,Z689,Z689⟩,⟨Z1809,(R Z5849 u42 42),Z1809,Z1809⟩,⟨Z2686,Z7102,Z2686,Z2686⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4012 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z978,(R Z5176 u42 42),Z978,Z978⟩,⟨Z2113,Z6667,Z2113,Z2113⟩,⟨(R u113 Z2952 113),Z7486,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4460,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,(R Z5361 u86 86),Z1235,Z1235⟩,⟨Z2340,Z6834,Z2340,Z2340⟩,⟨Z3197,Z7728,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z551 79),(R Z4797 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,Z5595,Z1508,Z1508⟩,⟨(R u113 Z2526 113),Z6979,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3505⟩,⟨⟨Z722,(R Z4947 u86 86),Z722,Z722⟩,⟨(R u102 Z1951 102),Z6051,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2733 113),Z7129,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3745⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4160,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1025,(R (R Z5212 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2175,Z6726,Z2175,Z2175⟩,⟨(R u63 Z3037 63),Z7610,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z401,Z4696,Z401,Z401⟩,⟨Z1341,(R (R Z5400 u42 42) u86 86),Z1341,Z1341⟩,⟨Z2377,Z6866,Z2377,Z2377⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7808,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨Z606,Z4834,Z606,Z606⟩,⟨(R u96 Z1644 96),(R (R Z5765 u36 36) u100 100),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z7007,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,Z3579⟩,⟨⟨Z758,(R (R Z5019 u36 36) u100 100),Z758,Z758⟩,⟨(R u102 Z1967 102),Z6155,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2779 u38 38),Z7163,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z904 82) 90),(R Z5075 u86 86),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2024,Z6495,Z2024,Z2024⟩,⟨(R u127 Z2849 127),Z7354,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4268 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,Z5306,Z1129,Z1129⟩,⟨Z2248,Z6774,Z2248,Z2248⟩,⟨(R (R Z3118 u122 122) u128 128),Z7663,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z470,Z4755,Z470,Z470⟩,⟨(R u90 Z1424 90),Z5442,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6898,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3372⟩,⟨⟨(R u79 Z657 79),(R Z4888 u42 42),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5822 u42 42),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2645,Z7071,Z2645,Z2645⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3902,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z953,Z5101,Z953,Z953⟩,⟨(R u102 Z2070 102),Z6595,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2906 u128 128),Z7442,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4309 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1186 24),(R Z5344 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2300,Z6814,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z7709,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z507,Z4782,Z507,Z507⟩,⟨Z1470,(R Z5493 u42 42),Z1470,Z1470⟩,⟨(R Z2504 u128 128),Z6960,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3451⟩,⟨⟨Z695,Z4920,Z695,Z695⟩,⟨(R Z1815 u100 100),Z5865,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2695,Z7111,Z2695,Z2695⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4057 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z989 24),(R Z5193 u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2130,Z6695,Z2130,Z2130⟩,⟨(R u113 Z2958 113),Z7584,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4504,Z353,Z353⟩,⟨(R u90 Z1265 90),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2345,Z6839,Z2345,Z2345⟩,⟨Z3213,Z7741,Z3213,Z3213⟩⟩,⟨⟨Z562,(R (R Z4803 u36 36) u100 100),Z562,Z562⟩,⟨(R (R Z1526 u26 26) u32 32),Z5629,(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u113 Z2531 113),Z6985,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3542⟩,⟨⟨(R u15 Z735 15),(R Z4951 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1955 102),Z6071,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2744 113),Z7134,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3756⟩⟩,⟨⟨⟨Z188,Z4184,Z188,Z188⟩,⟨Z1064,Z5220,Z1064,Z1064⟩,⟨(R Z2186 u122 122),Z6732,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 Z3051 127),Z7615,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,Z4728,Z406,Z406⟩,⟨Z1369,(R Z5406 u86 86),Z1369,Z1369⟩,⟨(R u102 Z2382 102),Z6874,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3269 63),Z7824,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z612,Z4841,Z612,Z612⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R (R Z5770 u36 36) u42 42) u100 100),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2573 113),Z7017,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3595⟩,⟨⟨(R u15 Z763 15),Z5047,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1971 102),Z6287,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u102 Z2791 102),Z7170,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23515 ok23515)
