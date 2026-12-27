import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s37387 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 7231925398996240449556) (lf 57349)) (node (lf 417827) (lf 981897981551394894) (lf 1062950674377801784) (lf 417827)) (node (lf 1613893) (lf 9298239971626505338924) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 1004423675531460664) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520453) (lf 3490139) (lf 91264834125860) (lf 11342520453)) (node (lf 59926403915789) (lf 7895990169053459496976) (lf 1098997064119550032) (lf 59926403915789)) (node (lf 113813078204559) (lf 1135020364117213262) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 14966128720) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 878301992559493136) (lf 115455700910116) (lf 12013707411)) (node (lf 7852204053) (lf 9297933718055750565916) (lf 7852204053) (lf 7852204053)) (node (lf 118211661586583) (lf 107764957872140) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284664) (lf 7231952413996934955016) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627475) (lf 927836092177694764) (lf 846774593460338738) (lf 12550627475)) (node (lf 1548349) (lf 1116994973444538426) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 134153237332004) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 882803388063301644) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335435) (lf 3391803) (lf 8707691946493453205524) (lf 1335435)) (node (lf 6715398561535624495238) (lf 1117012567442522202) (lf 1062952873400860732) (lf 6715398561535624495238)) (node (lf 13893165191) (lf 1116988373153251374) (lf 13893165191) (lf 13893165191)) (node (lf 16980484331) (lf 1004421476776607804) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476885643) (lf 3211625) (lf 891810587452260388) (lf 11476885643)) (node (lf 131403384971407) (lf 9297996761853464100880) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026216531) (lf 9298140915524447191126) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582389332) (lf 129755190755432) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771907383428) (lf 1134996725959720976) (lf 9002812839971183280166) (lf 85771907383428)) (node (lf 93696104730989123407855654) (lf 9298023790048298139676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 122605478903828) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 990866690986868744) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 864786796906020910) (lf 1062947375842721842) (lf 121506572230805)) (node (lf 68723839311901) (lf 138549740404820) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 1004423674323501094) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 891816085010481164) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 8707745989688981749780) (lf 10000343173)) (node (lf 90068884532267570048622626) (lf 702640712344371216) (lf 9002920942854914785348) (lf 90068884532267570048622626)) (node (lf 50033081278475) (lf 9150548930943806783542) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 1062972120760156228) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154239499) (lf 3408249) (lf 101162049536036) (lf 3154239499)) (node (lf 7583834129) (lf 1080943082922999824) (lf 7583834129) (lf 7583834129)) (node (lf 48933972369477) (lf 1004393985495842824) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130791) (lf 6567707497755597504520) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416376981) (lf 1080953531236483100) (lf 1098969576328790054) (lf 12416376981)) (node (lf 66524816023607) (lf 819749701456150572) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 122605479460884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 81369229328396) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221199) (lf 107214598209590) (lf 882806687403638840) (lf 221199)) (node (lf 1135012671898730668) (lf 7084369473998944649260) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16443613413) (lf 122606955855914) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 120952453726220) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 8117513229723985657876) (lf 11208417415)) (node (lf 3020251173) (lf 1134999474738790416) (lf 1098986069003403332) (lf 3020251173)) (node (lf 129757137682628) (lf 9298239979323086733370) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584194665) (lf 1099000917913403462) (lf 7584194665) (lf 7584194665))) (node (node (lf 44531361882121) (lf 3441023) (lf 990899676335603748) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 92369446404124) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 122604674154504) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621024345) (lf 74772159692808) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 972865490509791368) (lf 13087604820) (lf 93465468338218) (lf 972865490509791368)) (node (lf 67623924949035) (lf 981880387553411118) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 108864469516324) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513899808129212) (lf 118753161674764) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140627507527822) (lf 1135014320964337722) (lf 9002920936257845018680) (lf 8191210140627507527822)) (node (lf 106115557171361) (lf 9298023798844391161900) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621357445551800420) (lf 990896933328093234) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3277077) (lf 846758097832935444) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 90119) (lf 3326251) (lf 801722104512135188) (lf 90119)) (node (lf 3020201989) (lf 117660831105108) (lf 7748515319844572790844) (lf 3020201989)) (node (lf 11953940565910645915652) (lf 7084387489496965791790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 1098983324787834936) (lf 1941613) (lf 1941613))) (node (node (lf 1187977) (lf 3408225) (lf 1062940778772611108) (lf 1187977)) (node (lf 129754989961386) (lf 6863008529720864587792) (lf 1099008059235991632) (lf 129754989961386)) (node (lf 1071978770998050958) (lf 9298140911126400680014) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 1004421478253002834) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 878307490117713936) (lf 1062968266563715108) (lf 12013756563)) (node (lf 7852040213) (lf 8855220867485170778140) (lf 7852040213) (lf 7852040213)) (node (lf 9076798002144061472918) (lf 111063492804620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410180837560) (lf 8707691939896383438856) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14698373275) (lf 1080958476085461027) (lf 7969876243231931924530) (lf 14698373275)) (node (lf 68723839311931) (lf 963875884648546368) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 860288695038050342) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 1062947375842476044) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7453331363877431509012) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1117024657037197379) (lf 9002983988851651575868) (lf 8486322024707295297670)) (node (lf 14564253893) (lf 9298140893534214635566) (lf 14564253893) (lf 14564253893)) (node (lf 16175177957) (lf 1099000917242314812) (lf 16175177957) (lf 16175177957))) (node (node (lf 15944059559947) (lf 3342697) (lf 990889780730806308) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 8043645186436697161744) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020455122562727954) (lf 9298276037806919712880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 666607512983797768) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838659591) (lf 774708756574732316) (lf 8707691956389057855526) (lf 5838659591)) (node (lf 101717107957911) (lf 8855364982673246896156) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978123) (lf 1004400583371014164) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 7969939270536971042824) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719763613) (lf 107214061338670) (lf 990889781536456754) (lf 121508719763613)) (node (lf 68723570745373) (lf 1135024765116842070) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 1062972118746890278) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 990895278289027084) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3260743) (lf 8707754996888236507156) (lf 1105927)) (node (lf 96218878664843) (lf 9297861653864642740240) (lf 1062957271447371844) (lf 96218878664843)) (node (lf 12175328513094792527882) (lf 864793388674187322) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 1004413780866187334) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 3539321) (lf 891816085010481188) (lf 11745239183)) (node (lf 1369155863667114000) (lf 9150548910053085855760) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 64327672045651) (lf 1004406080123928584) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 7305577260705321746440) (lf 16577880247) (lf 16577880247))) (node (node (lf 14564139159) (lf 1116999920441557020) (lf 1062940778773151782) (lf 14564139159)) (node (lf 136902151184567) (lf 94569274966060) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 105014500835364) (lf 6241869909) (lf 6241869909)) (node (lf 141304224719085) (lf 1062930883167813644) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319055) (lf 1080971125167358006) (lf 882806689014251576) (lf 1319055)) (node (lf 532543) (lf 9297978762848117375020) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 860290894866645042) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 972892974139195404) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188959098322862084) (lf 3277139) (lf 8117540251321749930004) (lf 1188959098322862084)) (node (lf 33538124898341) (lf 7600833256674315042832) (lf 9002983994349209714758) (lf 33538124898341)) (node (lf 129757137682628) (lf 1116998268757901376) (lf 129757137682628) (lf 129757137682628)) (node (lf 140753663541484) (lf 1004421477716131914) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662170760) (lf 107212852977692) (lf 108857020432420) (lf 87970662170760)) (node (lf 7852204083) (lf 1116985077034582044) (lf 7852204083) (lf 7852204083)) (node (lf 102762089264516544363790356) (lf 122605478772748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643749955258445950812216) (lf 8707610875103090622472) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 972878685320413320) (lf 131954482937968) (lf 6936804531906789441586) (lf 972878685320413320)) (node (lf 94905178124558541550600218) (lf 837769597523804214) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 12818448420) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 134148203511820) (lf 1056887) (lf 1056887))) (node (node (lf 4362346513) (lf 107215269298240) (lf 101162049732664) (lf 4362346513)) (node (lf 9445602264933595545760) (lf 963864884029325356) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925227) (lf 1062972119552196658) (lf 1925227) (lf 1925227)) (node (lf 3490077) (lf 945837291111481364) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 7231952420594004721684) (lf 1138821)) (node (lf 10847144912192639614982) (lf 138551552344148) (lf 8707746011679214305340) (lf 10847144912192639614982)) (node (lf 15369543813) (lf 9297996778346138517550) (lf 15369543813) (lf 15369543813)) (node (lf 13429788193594314408036) (lf 891817742196850748) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1006739467) (lf 3514795) (lf 93463857414180) (lf 1006739467)) (node (lf 1433647) (lf 8855256889685120040976) (lf 9003002015344788996178) (lf 1433647)) (node (lf 5436465169) (lf 1080981565829988436) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 1099000918718709842) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 107212048072720) (lf 129749620686884) (lf 1220629)) (node (lf 11363716799950965997588) (lf 9150404801462079504412) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 66526426882133) (lf 122609640030220) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615707) (lf 882780299124572168) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 1116987276527599660) (lf 891810588123512882) (lf 51129237020685)) (node (lf 33539064438813) (lf 1135012670488936512) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 1004411579695415334) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 909828284765110284) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 846758100785922068) (lf 2483101701)) (node (lf 11342758024) (lf 1135043458626453624) (lf 1062952873401057340) (lf 11342758024)) (node (lf 14497136836) (lf 8855274924974350483510) (lf 14497136836) (lf 14497136836)) (node (lf 16980484325) (lf 107764957970500) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887580933094851559428) (lf 3309933) (lf 846777889042399268) (lf 9887580933094851559428)) (node (lf 3154485265) (lf 927820693713305616) (lf 3154485265) (lf 3154485265)) (node (lf 133605092909203) (lf 122609103093823) (lf 133605092909203) (lf 133605092909203)) (node (lf 138555110105316) (lf 828737101985054728) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1499287) (lf 837759151358033948) (lf 7748515307749944885286) (lf 1499287)) (node (lf 7010591510958326464662) (lf 1116978477548601372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388745191374922) (lf 1004410478975811604) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 68727329366109) (lf 9003074032256896827400) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939732) (lf 1080971124630487086) (lf 9003074055346641010738) (lf 8117414157133615939732)) (node (lf 103916399599773) (lf 1135039058768003184) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047258181) (lf 1004400584847409194) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 909834881834975244) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 9002920916466635718676) (lf 4764803079)) (node (lf 102816082649227) (lf 837761899331797008) (lf 945863680867319876) (lf 102816082649227)) (node (lf 13893197963) (lf 981886979388637242) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 1004421477447696454) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3391869) (lf 990895278289027108) (lf 11745222791)) (node (lf 102816619585683) (lf 9150666003643397701648) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158293) (lf 909832137216704520) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 666607518621007880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416360585) (lf 95668787241006) (lf 9002812842170206535722) (lf 12416360585)) (node (lf 12953526441) (lf 1116987276863143980) (lf 12953526441) (lf 12953526441)) (node (lf 51133398294557) (lf 105015306240036) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224522429) (lf 97859890610188) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269903) (lf 878307492936286266) (lf 891813886658396216) (lf 1269903)) (node (lf 1581247) (lf 9150422824656682041388) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 891817741525762098) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 1062968266563715084) (lf 3293449) (lf 3293449)))) (node (node (node (lf 145136608681990) (lf 3359063) (lf 990873288862040084) (lf 145136608681990)) (node (lf 4094009381) (lf 8855211853688846254096) (lf 8117540281008563880010) (lf 4094009381)) (node (lf 61028331806795) (lf 9150566950839874437184) (lf 61028331806795) (lf 61028331806795)) (node (lf 17181843694) (lf 1062972121162809418) (lf 17181843694) (lf 17181843694))) (node (node (lf 87970662170760) (lf 878287698908119056) (lf 115454224498724) (lf 87970662170760)) (node (lf 3422855189) (lf 6862963500321660567580) (lf 3422855189) (lf 3422855189)) (node (lf 48934106587207) (lf 122606686879756) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 7231925392399170682888) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107144219) (lf 783720904101576748) (lf 7969822200036403380274) (lf 6107144219)) (node (lf 103916399583387) (lf 981884785599922230) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241787937) (lf 118760074313764) (lf 6241787937) (lf 6241787937)) (node (lf 974959) (lf 846770192460890124) (lf 974959) (lf 974959))) (node (node (lf 10805813393) (lf 1080971125838446656) (lf 8117513249515194957880) (lf 10805813393)) (node (lf 565315) (lf 1135001672419541036) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 1004406083345154104) (lf 7315742763) (lf 7315742763)) (node (lf 3490079) (lf 1062930883167944724) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 7748461254658811691028) (lf 1138823)) (node (lf 100616656707719) (lf 1117010368419266646) (lf 9002920938456868274236) (lf 100616656707719)) (node (lf 12027736546106338197510) (lf 9150449847353957941294) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788191944845590572) (lf 122608163618876) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5033385995) (lf 3228003) (lf 1098971775351734308) (lf 5033385995)) (node (lf 7449468967) (lf 837748701165731856) (lf 1062968266563846232) (lf 7449468967)) (node (lf 1728595) (lf 1135026961187029076) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 1099000919121363032) (lf 8389599349) (lf 8389599349))) (node (node (lf 5704425477) (lf 1080953530431176720) (lf 6936777503711955402790) (lf 5704425477)) (node (lf 65424767508519) (lf 9297996768450533867548) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885015) (lf 14966128652) (lf 16711885015) (lf 16711885015)) (node (lf 16980599027) (lf 9002893888271801679880) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280076) (lf 819750800632234030) (lf 945853783786258482) (lf 85837127663781805736280076)) (node (lf 4362575901) (lf 117659019165780) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 1004418176765280294) (lf 1925351) (lf 1925351)) (node (lf 1056893) (lf 101162049536012) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 7748515297854340235284) (lf 4630618117)) (node (lf 1400875) (lf 6715317483540607893520) (lf 7969885260326791331908) (lf 1400875)) (node (lf 14497136776) (lf 1080963973643927606) (lf 14497136776) (lf 14497136776)) (node (lf 9298240007368016167084) (lf 1004423676336767044) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652997286160605188) (lf 3482023) (lf 101160438923300) (lf 9887652997286160605188)) (node (lf 7583686673) (lf 9150512881256066826256) (lf 7583686673) (lf 7583686673)) (node (lf 1089988771729391762) (lf 1004384089891045384) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896951) (lf 990866690986311688) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 927848736091652124) (lf 891803991053746214) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 9298140883638609985564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696388194831515674) (lf 122605479264276) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 114852675792889672658288700) (lf 828743699054886924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270363) (lf 878304194132918326) (lf 7969840217733447778360) (lf 270363)) (node (lf 139101174472877) (lf 8043564137036567134252) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315693605) (lf 891817740988891178) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 107759119400972) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 81370840432660) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 963862688898400272) (lf 8707836088069808390212) (lf 8633859947400709554314)) (node (lf 14832722117) (lf 8855401027962940342330) (lf 14832722117) (lf 14832722117)) (node (lf 62129856946281) (lf 1062958376529264710) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 3539325) (lf 909834881834975268) (lf 1187857)) (node (lf 837769598262853778) (lf 783718704608559132) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327403610181) (lf 1004418174752014344) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926621122665) (lf 828737101985251336) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14563942537) (lf 107214867333178) (lf 8707709972986590625834) (lf 14563942537)) (node (lf 1116998273120780456) (lf 864786797241565230) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8389369885) (lf 105015977410596) (lf 8389369885) (lf 8389369885)) (node (lf 139104127525053) (lf 108856349065228) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1564823) (lf 981891933633462330) (lf 9002902921859335503928) (lf 1564823)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 122607492530226) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 1099008059235991564) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122439) (lf 3539287) (lf 9003074038853966594068) (lf 1122439)) (node (lf 7315365933) (lf 6862972500923845558288) (lf 1098993765584617552) (lf 7315365933)) (node (lf 12322920481182758551566) (lf 963883575726997582) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7852679219) (lf 122610042732624) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 878296495001272336) (lf 129749620490276) (lf 5570207763)) (node (lf 4094107669) (lf 7895981168451274506268) (lf 4094107669) (lf 4094107669)) (node (lf 12618104419557713788950) (lf 122607492284428) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956283577) (lf 7969795155348894924808) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361555) (lf 837764099630121004) (lf 7231970451485188653106) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 864793394311331898) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585337443753328672) (lf 12818645028) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2105583) (lf 93465468026892) (lf 2105583) (lf 2105583))) (node (node (lf 12953329809) (lf 1135014321366990912) (lf 8707836081472738623544) (lf 12953329809)) (node (lf 1614019) (lf 8855419034664868462636) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 1004413779926663224) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 9002758786880050085908) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 7305712375291212873748) (lf 90117)) (node (lf 1368227) (lf 1080977171206242382) (lf 1098979471933636664) (lf 1368227)) (node (lf 1459221260487139394) (lf 9298276000423524368428) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846250155) (lf 105015709335608) (lf 16846250155) (lf 16846250155))) (node (node (lf 1122437) (lf 3539291) (lf 945847186716147748) (lf 1122437)) (node (lf 59927477723149) (lf 8855220860888101011472) (lf 1098999263142838352) (lf 59927477723149)) (node (lf 131405532684431) (lf 8855401038958056620110) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 129755190755408) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 837759150552727568) (lf 1098993765584617508) (lf 14161191059)) (node (lf 4093943829) (lf 7084333436405832597532) (lf 4093943829) (lf 4093943829)) (node (lf 9076798002144061571270) (lf 122608700391436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 828737103596027912) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698111123) (lf 107213927120940) (lf 8707709977384637136946) (lf 14698111123)) (node (lf 4362575931) (lf 1135009371954053178) (lf 4362575931) (lf 4362575931)) (node (lf 876647) (lf 134155384815652) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 891810587452260364) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597579) (lf 3440955) (lf 9002839851673342902292) (lf 1597579)) (node (lf 8486322024707362447522) (lf 1135026965952036954) (lf 1098981670956695612) (lf 8486322024707362447522)) (node (lf 15503909063) (lf 1135002771931168814) (lf 15503909063) (lf 15503909063)) (node (lf 139104127639725) (lf 990896933999181884) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624369291) (lf 3228009) (lf 97861903990820) (lf 13624369291)) (node (lf 131403384938639) (lf 7600923328666862616592) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618214931) (lf 9150666042126304673878) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028083) (lf 129757338239080) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 1135014318145765392) (lf 828753596270444582) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 927827290783072284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 860278798225293332) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 74773770665992) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730843) (lf 878307492130979886) (lf 1098976173398556722) (lf 121508719730843)) (node (lf 4094009373) (lf 981902377785966678) (lf 4094009373) (lf 4094009373)) (node (lf 1990851) (lf 105014501376038) (lf 1990851) (lf 1990851)) (node (lf 1056881) (lf 909830483788398604) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 9002893894868871446548) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 8043483056850111528976) (lf 945863679390908484) (lf 90068884478223274941366282)) (node (lf 58829174300683) (lf 9298140897932261146678) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194347) (lf 1098986074036666436) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3424633) (lf 1062950674377408548) (lf 5301985295)) (node (lf 1369155863667130412) (lf 1116971880478834704) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 64327403610195) (lf 860280996443275272) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130775) (lf 6789068426640514777096) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563860629) (lf 1080971123422527516) (lf 9002956955159259398182) (lf 14563860629)) (node (lf 8120705081) (lf 837764099965665324) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029609626) (lf 1062972117538930708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245757) (lf 945837291111350284) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551816850932691550222) (lf 963877534855512118) (lf 7748515317645549535288) (lf 10551816850932691550222)) (node (lf 1135012671898730652) (lf 819749695819005996) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906676933) (lf 1062972119015325738) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 6979977228) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3293521) (lf 945837292588253204) (lf 13355901063)) (node (lf 4094009387) (lf 6420241635954756255760) (lf 9003074065242245660740) (lf 4094009387)) (node (lf 14765605060) (lf 8855365002464456196160) (lf 14765605060) (lf 14765605060)) (node (lf 7584194641) (lf 111063492853834) (lf 7584194641) (lf 7584194641))) (node (node (lf 5435957261) (lf 3473791) (lf 107759119400996) (lf 5435957261)) (node (lf 4094107699) (lf 963862689703706652) (lf 4094107699) (lf 4094107699)) (node (lf 64327672045589) (lf 1062972116733624328) (lf 64327672045589) (lf 64327672045589)) (node (lf 66527500640313) (lf 972852292208590856) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 972878685320429716) (lf 117659019796566) (lf 8117540263416377835562) (lf 972878685320429716)) (node (lf 67623924883483) (lf 1080959579355742254) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980353181) (lf 122608834625572) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 120952453365772) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2214830097) (lf 927847087293972544) (lf 945857082321141816) (lf 2214830097)) (node (lf 141300197728441) (lf 8043708252224643252268) (lf 141300197728441) (lf 141300197728441)) (node (lf 1621361843598311524) (lf 1004423675128807474) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326229) (lf 882786895388770324) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3522863) (lf 8707664924895688933396) (lf 155655)) (node (lf 10773348923200854310916) (lf 119859854393428) (lf 7969876248729490063420) (lf 10773348923200854310916)) (node (lf 11953940565910645915652) (lf 837765193840148526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930667) (lf 1099000916973879352) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11342585993) (lf 3440993) (lf 1098969576328445988) (lf 11342585993)) (node (lf 15839109290) (lf 7084369458605781860368) (lf 8117540285406610391122) (lf 15839109290)) (node (lf 1071978770998018190) (lf 9150666037728258162766) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 1004423677276291154) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 927831143100301328) (lf 1098997064119549988) (lf 14161240211)) (node (lf 11363716799950966112292) (lf 9150368772665060474908) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 9076798001593970114710) (lf 122609103093772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 9002839845076273135624) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 1080958479508570156) (lf 882803390479368242) (lf 8043618171440365453450)) (node (lf 4094124077) (lf 981890283158061120) (lf 4094124077) (lf 4094124077)) (node (lf 942147) (lf 1004403883113906214) (lf 942147) (lf 942147)) (node (lf 1958111) (lf 1098976173398310924) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3375425) (lf 846758099175309332) (lf 1089541)) (node (lf 101716168335497) (lf 1117024662070427760) (lf 990895279094595644) (lf 101716168335497)) (node (lf 13356277897) (lf 9150666020136072118318) (lf 13356277897) (lf 13356277897)) (node (lf 16980517101) (lf 1004411581708681284) (lf 16980517101) (lf 16980517101))) (node (node (lf 15944059559941) (lf 3178861) (lf 97863514603556) (lf 15944059559941)) (node (lf 1071961176664227982) (lf 8855301925681393827856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222074355730) (lf 122605479125012) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138555110105330) (lf 74769206706184) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5838921751) (lf 878296495806578716) (lf 846767994779959334) (lf 5838921751)) (node (lf 135802102669491) (lf 963856087936303132) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398212635) (lf 1004403881905946644) (lf 51133398212635) (lf 51133398212635)) (node (lf 9298289549712696230074) (lf 9002956938666584981512) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730837) (lf 963877534318641198) (lf 9003001997752602951730) (lf 121508719730837)) (node (lf 106115557187757) (lf 1080983768611553370) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 1098983323579875366) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 103361072824332) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 9002902902068126203924) (lf 1006706695)) (node (lf 129204361732267) (lf 774711504548495376) (lf 1098986069003206724) (lf 129204361732267)) (node (lf 12175328519691862294538) (lf 8855301948771138011194) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 108864469598278) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 3187075) (lf 909830483788398628) (lf 13892722831)) (node (lf 1466419) (lf 8855419019271705673744) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 1004410478170505224) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 7453151213295266594824) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805747849) (lf 1135014318951071772) (lf 6789203553321033809962) (lf 10805747849)) (node (lf 12416639145) (lf 963864889532268588) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 122606686879780) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719069) (lf 1098959680723648524) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564833) (lf 1116999922186387510) (lf 8707746009480191049784) (lf 1564833)) (node (lf 516155) (lf 7084387488397454164012) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 1004406082942500914) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 1098993765584617484) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188959098322862084) (lf 3391829) (lf 972858890352525332) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 774698306382430224) (lf 9003074066341757288518) (lf 24741897609229)) (node (lf 15839494340) (lf 1135012667535818816) (lf 15839494340) (lf 15839494340)) (node (lf 140753663541484) (lf 1004423676739420234) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662170760) (lf 107215269134371) (lf 1098987168514752548) (lf 87970662170760)) (node (lf 4094058533) (lf 1134999475544096796) (lf 4094058533) (lf 4094058533)) (node (lf 102762974726248130400632852) (lf 12818087948) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643491687329514818043960) (lf 765686710423339016) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269787) (lf 136352529449080) (lf 7231952437086679138354) (lf 1269787)) (node (lf 103916399648939) (lf 864791195288076342) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 14965932068) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 846767993437601804) (lf 1007735) (lf 1007735))) (node (node (lf 270353) (lf 963877535526600768) (lf 1062950674377605176) (lf 270353)) (node (lf 1153027620231151776) (lf 981879282807242796) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449976939) (lf 1098983324385181746) (lf 7449976939) (lf 7449976939)) (node (lf 3522845) (lf 972858889278357524) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 7305739396888977145876) (lf 1204357)) (node (lf 100617059377319) (lf 981902379597906006) (lf 9002893916859104002108) (lf 100617059377319)) (node (lf 1630279) (lf 864786791604420654) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623630630956) (lf 1004411581171810364) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1812045835) (lf 3539297) (lf 972870983906312228) (lf 1812045835)) (node (lf 3154468903) (lf 9150404794865009737744) (lf 1098993765584797778) (lf 3154468903)) (node (lf 62127843434513) (lf 1135024762163740756) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727329415253) (lf 1004423677678944344) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946329107) (lf 963877532305375248) (lf 134148204068900) (lf 1946329107)) (node (lf 1499191) (lf 7084387479601361141788) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 122610042732556) (lf 8120901719) (lf 8120901719)) (node (lf 8389615675) (lf 7748515291257270468616) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 1116999921515298860) (lf 8707755013380910923826) (lf 51131384569869)) (node (lf 68723570860077) (lf 963883581229940814) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 1004413778718703654) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 101160438923276) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 8707709960891962720276) (lf 4630585349)) (node (lf 101166412513416) (lf 756690508969115664) (lf 1098981670956892220) (lf 101166412513416)) (node (lf 118760544960648) (lf 864791189650931766) (lf 118760544960648) (lf 118760544960648)) (node (lf 139104127590573) (lf 122608700489796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652990688889487364) (lf 3342701) (lf 882806686598234148) (lf 9887652990688889487364)) (node (lf 7583686701) (lf 7896134284241535614992) (lf 7583686701) (lf 7583686701)) (node (lf 133605361344659) (lf 14966128703) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 846751500762972168) (lf 2023543) (lf 2023543))) (node (node (lf 1761431) (lf 878304192388087836) (lf 882796793409601574) (lf 1761431)) (node (lf 9076653869361651925158) (lf 1134992876326518812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 1004411578487455764) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 68726792364093) (lf 81366276538380) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990895282853224602) (lf 1116988376039227438) (lf 7231970454783723536440) (lf 990895282853224602)) (node (lf 139100906021037) (lf 1135043456814514296) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047258149) (lf 860288695306485802) (lf 7047258149) (lf 7047258149)) (node (lf 1157563659344281792) (lf 107757508788236) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 945837291111841812) (lf 4765048839)) (node (lf 129205167022219) (lf 864783497096069136) (lf 8707809066472044118084) (lf 129205167022219)) (node (lf 15772377291) (lf 1080966172667183162) (lf 15772377291) (lf 15772377291)) (node (lf 16040714415) (lf 1004423676470984774) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 3416479) (lf 103361072824356) (lf 13892706439)) (node (lf 133603213631667) (lf 9298239956233342550032) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076869) (lf 1004413776705437704) (lf 51133264076869) (lf 51133264076869)) (node (lf 2039929) (lf 8707529810309797806088) (lf 2039929) (lf 2039929))) (node (node (lf 14563844233) (lf 107214062026798) (lf 7969822195638356869162) (lf 14563844233)) (node (lf 136902151184553) (lf 1135001675372658732) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718605853) (lf 122607492284452) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 101158828146700) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564827) (lf 927848738104918074) (lf 7969885253729721565240) (lf 1564827)) (node (lf 1564859) (lf 9297996777246626889772) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 1004411580500721714) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 1098997064119549964) (lf 3326217) (lf 3326217)))) (node (node (node (lf 145136608681988) (lf 3408215) (lf 9003001981259928535060) (lf 145136608681988)) (node (lf 3020201997) (lf 9150359758868735950864) (lf 9002983996548232970314) (lf 3020201997)) (node (lf 61028331806791) (lf 9298140903429819285568) (lf 61028331806791) (lf 61028331806791)) (node (lf 17181843692) (lf 1099000918181838922) (lf 17181843692) (lf 17181843692))) (node (node (lf 10738606216) (lf 92369916657680) (lf 118753162035236) (lf 10738606216)) (node (lf 7852154917) (lf 7084324429206577840156) (lf 7852154917) (lf 7852154917)) (node (lf 65426781003847) (lf 105014769303564) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 7305712368694143107080) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959644179) (lf 878297596391964716) (lf 828760194950823986) (lf 3959644179)) (node (lf 138001394393259) (lf 1080963977402253366) (lf 138001394393259) (lf 138001394393259)) (node (lf 8657772625) (lf 122610042732580) (lf 8657772625) (lf 8657772625)) (node (lf 14093889000144529899582) (lf 882798990016725004) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12953329821) (lf 1116998271643877440) (lf 9002956965054864048184) (lf 12953329821)) (node (lf 581699) (lf 8043744281021662281772) (lf 581699) (lf 581699)) (node (lf 8255266891) (lf 882810542673657912) (lf 8255266891) (lf 8255266891)) (node (lf 3522847) (lf 1098959680723779604) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 7969822183543728963604) (lf 1204359)) (node (lf 127005875314855) (lf 1135024766928781398) (lf 972880879511273532) (lf 127005875314855)) (node (lf 12027736550504384708614) (lf 9298023799943902789678) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314358828) (lf 945860937725395004) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5033517067) (lf 3309923) (lf 828760191729549348) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 7896044212248988041232) (lf 1098997064119681112) (lf 91277957943849737030778894)) (node (lf 50033618231379) (lf 1117024657037197396) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306045013) (lf 122610311299164) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182981046450943836164) (lf 1080971122617221136) (lf 7231925408891845099558) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 864776895999770652) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777879) (lf 129757338238988) (lf 1777879) (lf 1777879)) (node (lf 16980599019) (lf 9002902895471056437256) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663780156267462668) (lf 878301994572759086) (lf 972875381953134642) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 119858042454100) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 972882534013272102) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 1062950674377408524) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 7969876226739257507860) (lf 2483200005)) (node (lf 32438747504683) (lf 6862891436130552741904) (lf 8117459212916736180292) (lf 32438747504683)) (node (lf 14497120392) (lf 1116992771199762486) (lf 14497120392) (lf 14497120392)) (node (lf 1957999) (lf 107759119401023) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3277173) (lf 945857082320945188) (lf 1171471)) (node (lf 4362444817) (lf 9298086833846011674640) (lf 4362444817) (lf 4362444817)) (node (lf 1089990970752647314) (lf 105012487553032) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798647) (lf 1062924286097981448) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 107212853379100) (lf 972868784883367974) (lf 14429642887)) (node (lf 1515577) (lf 9150666010240467468316) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 1004418175557320724) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 846758097832804364) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270359) (lf 864791194952532022) (lf 8117414170323392626744) (lf 270359)) (node (lf 139101174472861) (lf 8855220876281263800364) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564549) (lf 105014769614890) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 1062957271447273484) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 1062930883168305172) (lf 13355786375)) (node (lf 8633913990596238000266) (lf 981877087407915024) (lf 9002983993249698086980) (lf 8633913990596238000266)) (node (lf 15906463941) (lf 9150548933142830039098) (lf 15906463941) (lf 15906463941)) (node (lf 7584211053) (lf 1062972120894373958) (lf 7584211053) (lf 7584211053))) (node (node (lf 44531361898509) (lf 3359103) (lf 107757508788260) (lf 44531361898509)) (node (lf 1089973376620322978) (lf 819747501627588636) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48933972254741) (lf 1004421473286946824) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306077785) (lf 846751500763168776) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14564139169) (lf 105564391891008) (lf 9002857878166480322602) (lf 14564139169)) (node (lf 1531963) (lf 927837192024866862) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 122608163455012) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 111055640756236) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826967) (lf 1080966176089964602) (lf 7969903268128231079992) (lf 1826967)) (node (lf 4362575929) (lf 8043645201829859950636) (lf 4362575929) (lf 4362575929)) (node (lf 15503777959) (lf 945860937054306354) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 747678904554389524) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11342520455) (lf 3277145) (lf 828753594659684388) (lf 11342520455)) (node (lf 7315234829) (lf 7084333429808762830864) (lf 990910671452045392) (lf 7315234829)) (node (lf 12322920481182758518798) (lf 981897974504915022) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7718199347) (lf 120959097602128) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 783715955024183312) (lf 134148203872292) (lf 5570453523)) (node (lf 7852236857) (lf 8043555121041219354652) (lf 7852236857) (lf 7852236857)) (node (lf 12618104419557713690646) (lf 105015708942348) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905641107641) (lf 801715507442368520) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537361547) (lf 878304193461829676) (lf 846774591849726002) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 102265856360506) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585337443753263136) (lf 14966128676) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 2105567) (lf 1062942977795899404) (lf 2105567) (lf 2105567))) (node (node (lf 303139) (lf 113255335444515) (lf 9002983986652628320312) (lf 303139)) (node (lf 1630403) (lf 9150566939844758159404) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 122607895183416) (lf 15906726091) (lf 15906726091)) (node (lf 3309861) (lf 9002776801278559600660) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 801722102901522452) (lf 286725)) (node (lf 1400995) (lf 1117005970372755534) (lf 9003074058645175894072) (lf 1400995)) (node (lf 1459212463387459588) (lf 7084369475098456277038) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15772246187) (lf 122607895380024) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342520453) (lf 3318163) (lf 972868784883023908) (lf 11342520453)) (node (lf 130304812884139) (lf 9150368766067990708240) (lf 129749620686928) (lf 130304812884139)) (node (lf 1071978770998051014) (lf 9150548944137946316878) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 129757338239056) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 878304191582781456) (lf 990910671452045348) (lf 12013723795)) (node (lf 7852236837) (lf 783712102706954268) (lf 7852236837) (lf 7852236837)) (node (lf 8191327264458147414166) (lf 108864469516300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521802424) (lf 7969822176946659196936) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12550627467) (lf 963877534184423468) (lf 9002857882564526833714) (lf 12550627467)) (node (lf 35738222026797) (lf 927847087629516864) (lf 35738222026797) (lf 35738222026797)) (node (lf 942183) (lf 860285396503117862) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 97861903990796) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3506491) (lf 7231970434992514236436) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1117024657037197347) (lf 9002956967253887303740) (lf 8486285992611741450374)) (node (lf 14430036103) (lf 8855401021365870575662) (lf 14430036103) (lf 14430036103)) (node (lf 15906726061) (lf 122608163815484) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624500363) (lf 3260777) (lf 945853783786012708) (lf 13624500363)) (node (lf 855780147877691534) (lf 864770298930003984) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 63228026183699) (lf 9298239994716249522262) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104933028069) (lf 134155384815720) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691175955) (lf 92369916755996) (lf 7969822193439333613606) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 7896134290838605381660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978131) (lf 1004393986301149204) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250203) (lf 1062924286098538504) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638229) (lf 927848737299611694) (lf 972875383026942002) (lf 103914654638229)) (node (lf 8389107757) (lf 1080981569588297814) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 122606687420454) (lf 1990819) (lf 1990819)) (node (lf 1056833) (lf 103359462211596) (lf 1056833) (lf 1056833)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 891794095449096212) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 8855139796094808195088) (lf 972885277557784644) (lf 90068884532266470469812234)) (node (lf 58829979607051) (lf 9150666024534118629430) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194343) (lf 1099000917779185732) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3449251) (lf 1098979471933243428) (lf 9731956875)) (node (lf 1369155862459154448) (lf 1134986279256752144) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 48933972369429) (lf 860288693024784392) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 6936642379230459625480) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416376969) (lf 1116978477548199964) (lf 8707836071577133973542) (lf 12416376969)) (node (lf 106115288719529) (lf 864785697729937452) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956382669815962) (lf 1098983322371915796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180221) (lf 972858889278226444) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319067) (lf 981891933365026870) (lf 7969876246530466807864) (lf 1319067)) (node (lf 1135011022429847708) (lf 8043600165833586163756) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16443547845) (lf 1099000916034355242) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 129749620490252) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3342673) (lf 8707809040083765051412) (lf 13356032135)) (node (lf 3020251149) (lf 6715389541134645952528) (lf 7969939304621831503942) (lf 3020251149)) (node (lf 15839346884) (lf 981890277923520576) (lf 15839346884) (lf 15839346884)) (node (lf 7584161873) (lf 122609103142986) (lf 7584161873) (lf 7584161873))) (node (node (lf 44532435656713) (lf 3506559) (lf 1062957271447273508) (lf 44532435656713)) (node (lf 3825623077) (lf 981877088213221404) (lf 3825623077) (lf 3825623077)) (node (lf 64327135043605) (lf 1098983321566609416) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943320) (lf 1062924286098178056) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 972878684649324680) (lf 119859855032410) (lf 9002983978956046925866) (lf 972878684649324680)) (node (lf 94905178124558541550665770) (lf 1116988376374771758) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553297944732) (lf 111063492804644) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445872510601273245884) (lf 6979616780) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4362346525) (lf 927848738507571264) (lf 972878680488017976) (lf 4362346525)) (node (lf 869299194305118368) (lf 8855364991469339918380) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1621361844068098150) (lf 105015306682418) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375389) (lf 891794094777729044) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 9002812830075578630164) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 131954482479188) (lf 8117450201319434911804) (lf 1368103)) (node (lf 1876165) (lf 8855274920576303972398) (lf 1876165) (lf 1876165)) (node (lf 68727060930661) (lf 882810542942093372) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1384585) (lf 3473761) (lf 846770192460890148) (lf 1384585)) (node (lf 129754989961386) (lf 819734302656217104) (lf 8707836095766389784658) (lf 129754989961386)) (node (lf 8781650092016033906830) (lf 9298239990318203011150) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 122609640210514) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 927848735286345744) (lf 120953259130916) (lf 14161436819)) (node (lf 11363716799950966112276) (lf 9297942725255005323292) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1777753) (lf 12818448396) (lf 1777753) (lf 1777753)) (node (lf 8389615731) (lf 846751502105542664) (lf 8389615731) (lf 8389615731))) (node (node (lf 1286173) (lf 1080958476085649452) (lf 8707746006181656166450) (lf 1286173)) (node (lf 4094124061) (lf 1080969474960392256) (lf 4094124061) (lf 4094124061)) (node (lf 106994141370981130044981282) (lf 860290894061338662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 846777889042399244) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3408193) (lf 7969840197942238478356) (lf 872488965)) (node (lf 101166412513416) (lf 1135039058432458864) (lf 8707854098070271393852) (lf 101166412513416)) (node (lf 14564253833) (lf 9298239972726016966702) (lf 14564253833) (lf 14564253833)) (node (lf 139104396091565) (lf 909834889686761540) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740957921293) (lf 3195245) (lf 1062947375842476068) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 9150449830861283524624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 122606687084582) (lf 133605361377491) (lf 133605361377491)) (node (lf 136355885498596) (lf 765686706262343688) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1237139) (lf 783715955829489692) (lf 9002857875967457067046) (lf 1237139)) (node (lf 101717107859607) (lf 981870486714220572) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694859) (lf 860290892853379092) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 9002983960264349253640) (lf 2072701) (lf 2072701))) (node (node (lf 846764701413228692) (lf 981891932828155950) (lf 1062947375842918450) (lf 846764701413228692)) (node (lf 106115557187741) (lf 1135026964140097626) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 1099000915765919782) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 1062952873400696844) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 7748542319452104507412) (lf 1543577607)) (node (lf 102815948431499) (lf 783718703803252752) (lf 7969939303522319876164) (lf 102815948431499)) (node (lf 14698537163) (lf 9150449853951027707962) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 122608834707526) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 3219847) (lf 103359462211620) (lf 11745222795)) (node (lf 3959873587) (lf 9150566924451595370512) (lf 3959873587) (lf 3959873587)) (node (lf 64327135158341) (lf 891817738707189768) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 7748299118475156291592) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458901) (lf 94569275613228) (lf 6936777505910978658346) (lf 12416458901)) (node (lf 136901614297257) (lf 981879288041783340) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241869853) (lf 105014769303588) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719037) (lf 91262015537164) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1826977) (lf 1135014320695902262) (lf 9002893914660080746552) (lf 1826977)) (node (lf 516151) (lf 837764094328520748) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 882810542271004722) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 990910671452045324) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188959098322862084) (lf 3424597) (lf 8707836061681529323540) (lf 1188959098322862084)) (node (lf 59926403964965) (lf 7895981161854204739600) (lf 8117513259410799607882) (lf 59926403964965)) (node (lf 1695823) (lf 8855401031261475225664) (lf 1695823) (lf 1695823)) (node (lf 16175186156) (lf 111063493050442) (lf 16175186156) (lf 16175186156))) (node (node (lf 9731948680) (lf 13086916643) (lf 111056043720740) (lf 9731948680)) (node (lf 4094058517) (lf 6420241642551826022428) (lf 4094058517) (lf 4094058517)) (node (lf 102762974726248130400518164) (lf 14965571596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445145505848) (lf 8707628889501600137224) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946378259) (lf 138549740724348) (lf 828760193340211250) (lf 1946378259)) (node (lf 103916399648923) (lf 100066833104950) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241853521) (lf 115461539381284) (lf 6241853521) (lf 6241853521)) (node (lf 1007727) (lf 882796790993436684) (lf 1007727) (lf 1007727))) (node (node (lf 532513) (lf 981891934036115520) (lf 1098979471933440056) (lf 532513)) (node (lf 1153027620231119008) (lf 1080958476085788716) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255283307) (lf 1099000916571226162) (lf 8255283307) (lf 8255283307)) (node (lf 3359007) (lf 990873288056274964) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 7453313349478921994260) (lf 1335429)) (node (lf 96218610196615) (lf 1080981569252753494) (lf 9002902924058358759484) (lf 96218610196615)) (node (lf 56630687948871) (lf 7896071250339426730030) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429734148749317144620) (lf 1004413780195098684) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2885787659) (lf 3162467) (lf 93465468026916) (lf 2885787659)) (node (lf 7449468971) (lf 9297978747454954586128) (lf 8707854113463434182744) (lf 7449468971)) (node (lf 7583965201) (lf 1080983764853276756) (lf 7583965201) (lf 7583965201)) (node (lf 8389566579) (lf 122610042863704) (lf 8389566579) (lf 8389566579))) (node (node (lf 5704425491) (lf 981874338628845584) (lf 1099008059235991588) (lf 5704425491)) (node (lf 31339772796967) (lf 8855274910680699322396) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901717) (lf 122610311200780) (lf 8120901717) (lf 8120901717)) (node (lf 8255332443) (lf 7969876220142187741192) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127537679366701088780) (lf 1135001675037114412) (lf 9002902918560800620594) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 1080977171541786702) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 105014501179430) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 972878680487821324) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 9002857866071852417044) (lf 1409392645)) (node (lf 101166412513416) (lf 6346382602065745772560) (lf 9003074060844199149628) (lf 101166412513416)) (node (lf 13289160840) (lf 8855301946572114755638) (lf 13289160840) (lf 13289160840)) (node (lf 15906676909) (lf 1004418178778546244) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997286160605194) (lf 3285391) (lf 891813885987192868) (lf 9887652997286160605194)) (node (lf 4362461201) (lf 8043708236831480463376) (lf 4362461201) (lf 4362461201)) (node (lf 1089990970954113218) (lf 122604673400840) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 882780298318807048) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 864780749122306076) (lf 8707745999584586399782) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 8855401011470265925660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388745191374874) (lf 1004413777510744084) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792889672658419804) (lf 747678904554258444) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990895282651873428) (lf 1116999921649516590) (lf 846777890384609336) (lf 990895282651873428)) (node (lf 139100906021021) (lf 7084333445201925619756) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 1004403883382341674) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 945863679390810124) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 972858889278717972) (lf 9597689991)) (node (lf 6862972516324592599178) (lf 927833891879370768) (lf 9002956971651933814852) (lf 6862972516324592599178)) (node (lf 14698504331) (lf 1116994970223018042) (lf 14698504331) (lf 14698504331)) (node (lf 8855513644349823500462) (lf 108864469794886) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 3441021) (lf 1062952873400696868) (lf 13892968591)) (node (lf 133602945163411) (lf 9298275985030361579536) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672078421) (lf 105012487913480) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528440295513) (lf 9002677715489687502856) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14564139157) (lf 107214598897718) (lf 846770193803214890) (lf 14564139157)) (node (lf 16711688377) (lf 819750800967778350) (lf 16711688377) (lf 16711688377)) (node (lf 8389369941) (lf 105015708942372) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527037) (lf 103358119837708) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1826971) (lf 107214866645050) (lf 891813888269008952) (lf 1826971)) (node (lf 1564855) (lf 7600923344060025405484) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 1004413779524010034) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 129749620686860) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9731907719) (lf 3424599) (lf 1062930883168501780) (lf 9731907719)) (node (lf 7315234853) (lf 9297933711458680799248) (lf 9003002010946742485066) (lf 7315234853)) (node (lf 44535523106831) (lf 9150666030031676768320) (lf 44535523106831) (lf 44535523106831)) (node (lf 1990771) (lf 115461539381328) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 107213659176976) (lf 120952453726244) (lf 1204243)) (node (lf 7852154901) (lf 7600833263271384809500) (lf 7852154901) (lf 7852154901)) (node (lf 47834326425623) (lf 122606955347980) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 801715505831755784) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959644171) (lf 819749701120606252) (lf 8707691962986127622194) (lf 3959644171)) (node (lf 138001260109995) (lf 1116992774421282870) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585337443753328720) (lf 120959097602084) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 2105595) (lf 93463857414156) (lf 2105595) (lf 2105595))) (node (node (lf 1319057) (lf 1116999922857476160) (lf 8117540271112959230008) (lf 1319057)) (node (lf 614467) (lf 8855401020266358947884) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 1004410481391730744) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 7231871355800711905300) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 8117396136133673811988) (lf 1597575)) (node (lf 100617059360903) (lf 1080983768276009050) (lf 990895278289190972) (lf 100617059360903)) (node (lf 14430101703) (lf 8855364992568851546158) (lf 14430101703) (lf 14430101703)) (node (lf 139104396091627) (lf 1004418178241675324) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 3342691) (lf 846774590507466788) (lf 11476787339)) (node (lf 96218744414351) (lf 8855274904083629555728) (lf 9003074076237361938520) (lf 96218744414351)) (node (lf 63227757764691) (lf 1135039055815114836) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121131093) (lf 1062972122370768988) (lf 8121131093) (lf 8121131093))) (node (node (lf 10537312403) (lf 1116982327450206224) (lf 7305712385186817523750) (lf 10537312403)) (node (lf 65424633258023) (lf 8855301932278463594524) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 134155384815628) (lf 16711885015) (lf 16711885015)) (node (lf 16980599003) (lf 9002920909869565952008) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736230924) (lf 837765199141748782) (lf 990889780731052082) (lf 85837127663781805736230924)) (node (lf 35738221912093) (lf 131952670539860) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892547) (lf 1004421475300212774) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 1098979471933243404) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 8117450179329202356244) (lf 4630683653)) (node (lf 25841543503883) (lf 7084252365015470014480) (lf 9002902928456405270596) (lf 25841543503883)) (node (lf 1663051) (lf 1135007169977679926) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 107764958167108) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3252619) (lf 972878680487821348) (lf 3154255887)) (node (lf 7583834157) (lf 963849490866536464) (lf 7583834157) (lf 7583834157)) (node (lf 8929206034056095482002) (lf 122604673597448) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 1098953083653816328) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 91266445082662) (lf 14429905047)) (node (lf 4362543159) (lf 9298239962830412316700) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029675210) (lf 1004421474092253204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 882786895388639244) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270351) (lf 878307492667850806) (lf 9002857885863061717048) (lf 270351)) (node (lf 139100905906333) (lf 9150368781461153497132) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852564517) (lf 1004423674591936554) (lf 7852564517) (lf 7852564517)) (node (lf 3252619) (lf 1098986069003108364) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 1098959680724140052) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 1080956279210246160) (lf 9003002007648207601732) (lf 8633913991695749628042)) (node (lf 15906611403) (lf 9150566947541339553850) (lf 15906611403) (lf 15906611403)) (node (lf 7584211049) (lf 1098987168514752575) (lf 7584211049) (lf 7584211049))) (node (node (lf 44531361898505) (lf 3383707) (lf 945863679390810148) (lf 44531361898505)) (node (lf 1089971177395601554) (lf 837761900137103388) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327403610133) (lf 1004423672310235144) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077753) (lf 882780298319003656) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14564139145) (lf 107215269986368) (lf 882798992432857130) (lf 14564139145)) (node (lf 33539064487979) (lf 95668786593838) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 107764957872164) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131196) (lf 5369004044) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564815) (lf 1080971125435793466) (lf 8117477220718175928376) (lf 1564815)) (node (lf 8657575993) (lf 8855301941074556616748) (lf 8657575993) (lf 8657575993)) (node (lf 13282196226605860044900) (lf 1004418177570586674) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326221) (lf 801722100888141844) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9731907717) (lf 3359067) (lf 846767993437601828) (lf 9731907717)) (node (lf 33538124849165) (lf 7600842263873569800208) (lf 118754235842640) (lf 33538124849165)) (node (lf 12322920480632667160590) (lf 1080977167783460942) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16577896691) (lf 122610311200848) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 878297594512916496) (lf 972892974139195428) (lf 10134659219)) (node (lf 3825508373) (lf 8855211860285916020764) (lf 3825508373) (lf 3825508373)) (node (lf 119311441748167) (lf 122607894986764) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956054201) (lf 8707664918298619166728) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550643867) (lf 864785697394393132) (lf 7969840214434912895026) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 963872586113663034) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585337443484827680) (lf 129755190755364) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 2105535) (lf 1098971775351734284) (lf 2105535) (lf 2105535))) (node (node (lf 319523) (lf 113262784577614) (lf 990893080071340088) (lf 319523)) (node (lf 1663171) (lf 9298140892434703007788) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 1004418177973239864) (lf 15906726059) (lf 15906726059)) (node (lf 3326245) (lf 6789203541226405904404) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 7969795161945964691476) (lf 548869)) (node (lf 1466531) (lf 1135020368882270286) (lf 7305793462074738245692) (lf 1466531)) (node (lf 1459221259480481796) (lf 8855256906177794457646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023324234301610) (lf 1062972119954849848) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11342585993) (lf 3375457) (lf 91266444738596) (lf 11342585993)) (node (lf 12617883818) (lf 9297942718657935556624) (lf 134148204068944) (lf 12617883818)) (node (lf 999912930287337614) (lf 8855419053356566134862) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 134155384815696) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 864780748316999696) (lf 118754235842596) (lf 14161207443)) (node (lf 7852236821) (lf 7895990175650529263644) (lf 7852236821) (lf 7852236821)) (node (lf 9076798002144061571222) (lf 122608834625548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315055288) (lf 828737105206640648) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14698111115) (lf 981891932693938220) (lf 882803388868755506) (lf 14698111115)) (node (lf 35738222026781) (lf 105564391243840) (lf 35738222026781) (lf 35738222026781)) (node (lf 843811) (lf 1004400584578973734) (lf 843811) (lf 843811)) (node (lf 2023647) (lf 97863514603532) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597587) (lf 3522875) (lf 7305757411287486660628) (lf 1597587)) (node (lf 8486322021408760414342) (lf 1117024659922944112) (lf 8117540273311982485564) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 8855419035764380090414) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 1062972120223285308) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 909820593553129611) (lf 3309929) (lf 972875381952888868) (lf 909820593553129611)) (node (lf 1071961176664260774) (lf 7896071233846752313360) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 9150666044325327929434) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 1099008066416705644) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691175943) (lf 107213659275292) (lf 828753597881057318) (lf 3691175943)) (node (lf 101717107957927) (lf 8043708243428550230044) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278171) (lf 1004396185324437524) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250171) (lf 1098953083654373384) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 95668451049518) (lf 9002983983354093436978) (lf 121506840682645)) (node (lf 8389107741) (lf 1117010366607327318) (lf 8389107741) (lf 8389107741)) (node (lf 1597603) (lf 1062954526560845862) (lf 1597603) (lf 1597603)) (node (lf 17249050873) (lf 972880879511109644) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 107762072748165) (lf 3227975) (lf 7748524305053594992660) (lf 107762072748165)) (node (lf 102816082665643) (lf 9150287701274697891856) (lf 107759119499332) (lf 102816082665643)) (node (lf 12175256455500754599946) (lf 9298239977124063477814) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 909835989198389318) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3506553) (lf 882808885621522468) (lf 9731956871)) (node (lf 1369155863667130384) (lf 8855401004873196158992) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 51132995625029) (lf 860290892048072712) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 7231790284410349322248) (lf 16577880279) (lf 16577880279))) (node (node (lf 14563860617) (lf 1116978477548462108) (lf 9002983976757023670310) (lf 14563860617)) (node (lf 12953526455) (lf 927836092513239084) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 1099000914557960212) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 81370839941132) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319063) (lf 1080963977066709046) (lf 8117450199120411656248) (lf 1319063)) (node (lf 1135012671898615964) (lf 8855256905078282829868) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 134156258156740) (lf 1004403883919212594) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326211) (lf 134148203872268) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3162451) (lf 9002956945263654748180) (lf 1122313)) (node (lf 7315234859) (lf 7084324422609508073488) (lf 9002956972751445442630) (lf 7315234859)) (node (lf 15839494346) (lf 1080969471202066496) (lf 15839494346) (lf 15839494346)) (node (lf 111225898279995991999184976) (lf 1004418179181199434) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5435957257) (lf 3539327) (lf 1098986069003108388) (lf 5435957257)) (node (lf 3825623061) (lf 1080956280015552540) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632900) (lf 1099000913752653832) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955258445950943288) (lf 1098953083654012936) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 972878685320429704) (lf 131952670957680) (lf 1062942977796407338) (lf 972878685320429704)) (node (lf 94905178124558541550665754) (lf 1135002774884286510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 122609103093796) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 129749620129804) (lf 1056891) (lf 1056891))) (node (node (lf 270365) (lf 105564055699520) (lf 990893079265935416) (lf 270365)) (node (lf 1153027620231151800) (lf 9150512896649229615148) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621361844068098148) (lf 122607492726834) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391773) (lf 81369229459476) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 6936804515414115024916) (lf 1106053)) (node (lf 10847144907794593103878) (lf 136352529055828) (lf 882808888037507132) (lf 10847144907794593103878)) (node (lf 1613957) (lf 9150422825756193669166) (lf 1613957) (lf 1613957)) (node (lf 68727060930605) (lf 1004410481660166204) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 3490145) (lf 882798990016725028) (lf 1138699)) (node (lf 15839232173) (lf 7896026197850478526480) (lf 9002984000946279481426) (lf 15839232173)) (node (lf 7583965263) (lf 981902372551442516) (lf 7583965263) (lf 7583965263)) (node (lf 9224480056519836713138) (lf 1062972121699680338) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 89619862028304) (lf 1098999263142838308) (lf 7748434236364146507923)) (node (lf 11363716799950563344404) (lf 8855256896282189807644) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 5973401685) (lf 14965932044) (lf 5973401685) (lf 5973401685)) (node (lf 8389615723) (lf 9002857859474782650376) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537050976269) (lf 1080971124496269356) (lf 9002893911361545863218) (lf 33537050976269)) (node (lf 8389107771) (lf 1116998271979421760) (lf 8389107771) (lf 8389107771)) (node (lf 1892581) (lf 1004410480183771174) (lf 1892581) (lf 1892581)) (node (lf 1827007) (lf 882806686598234124) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 8117414150532183326740) (lf 1409359877)) (node (lf 12349415590) (lf 1135039060579942512) (lf 9003002003250161090620) (lf 12349415590)) (node (lf 14564237449) (lf 9298276001523035996206) (lf 14564237449) (lf 14564237449)) (node (lf 16175177901) (lf 1004413780731969604) (lf 16175177901) (lf 16175177901))) (node (node (lf 80999653353768227677749252) (lf 3244397) (lf 1098976173398310948) (lf 80999653353768227677749252)) (node (lf 4362461229) (lf 9298023783451228373008) (lf 4362461229) (lf 4362461229)) (node (lf 120410953375891) (lf 122608834625599) (lf 120410953375891) (lf 120410953375891)) (node (lf 138554908754148) (lf 801715503818178568) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1237127) (lf 878301993364799516) (lf 882796791798988838) (lf 1237127)) (node (lf 135802102669479) (lf 1080949679992766492) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072629275) (lf 1004406080929234964) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084845) (lf 1062924286098735112) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990879889489084564) (lf 1080959579020197934) (lf 1098976173398753330) (lf 990879889489084564)) (node (lf 139101174472891) (lf 1117024660258488432) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852597349) (lf 860285396771553322) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 1098981670956531724) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 909808495569223700) (lf 2617319431)) (node (lf 129205167038635) (lf 819747500822282256) (lf 8117513256112264724548) (lf 129205167038635)) (node (lf 15772278987) (lf 9298023806540972556346) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 1004418178912763974) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 3375485) (lf 972880879511109668) (lf 13892706443)) (node (lf 92487031319406406267060242) (lf 9298140877041540218896) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 46734814781461) (lf 1004411577682149384) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 7969660047360073564168) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563942549) (lf 107213927809068) (lf 801734197529428010) (lf 14563942549)) (node (lf 16711622839) (lf 1080958479844114476) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 122606955348004) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653501) (lf 93461307228172) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269911) (lf 864793393975787578) (lf 7453376419664914595896) (lf 1269911)) (node (lf 516143) (lf 8855274919476792344620) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1004410480989077554) (lf 7047274535) (lf 7047274535)) (node (lf 3260681) (lf 118754235842572) (lf 3260681) (lf 3260681)))) (node (node (node (lf 145136138895364) (lf 3490133) (lf 9002983966861419020308) (lf 145136138895364)) (node (lf 59926403964941) (lf 8043555114444149587984) (lf 9002956974950468698186) (lf 59926403964941)) (node (lf 44535523139655) (lf 9150548936441364922432) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541484) (lf 122609103339594) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10738606222) (lf 734172510832263184) (lf 111057654333476) (lf 10738606222)) (node (lf 7852236851) (lf 6715389547731715719196) (lf 7852236851) (lf 7852236851)) (node (lf 1761367) (lf 105014500835340) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 6789203534629336137736) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959660571) (lf 138551552704636) (lf 7748461271151486107698) (lf 3959660571)) (node (lf 138001394393267) (lf 963870387090407478) (lf 138001394393267) (lf 138001394393267)) (node (lf 8657805393) (lf 122609640030244) (lf 8657805393) (lf 8657805393)) (node (lf 1007679) (lf 1062940778772611084) (lf 1007679) (lf 1007679))) (node (node (lf 1319069) (lf 1080969474624847936) (lf 7969939296925250109496) (lf 1319069)) (node (lf 1597507) (lf 1116987273641623596) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 860290895269298232) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 81370840072212) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 828743700665794580) (lf 1597573)) (node (lf 127005338443943) (lf 1080981571400237142) (lf 8117477222917199183932) (lf 127005338443943)) (node (lf 12027736550504854511682) (lf 8855301942174068244526) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314407980) (lf 105015977574460) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5033271307) (lf 3195235) (lf 1062942977795899428) (lf 5033271307)) (node (lf 3154436111) (lf 7084387473004291375120) (lf 9003002018643323879512) (lf 3154436111)) (node (lf 1513271052884099088) (lf 1117012562409111636) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 68727597867093) (lf 1062972122102333528) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704491029) (lf 981891930814890000) (lf 6936741474914936373286) (lf 5704491029)) (node (lf 31339772698647) (lf 9150422815860589019164) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248486510676) (lf 12818645004) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8255135803) (lf 8707745983091911983112) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280084) (lf 1135014320024813612) (lf 909824988243640370) (lf 85837127663781805736280084)) (node (lf 4362575917) (lf 1117005968560816206) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 122606687223846) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 990893079265738764) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 7305793440084505690132) (lf 2483134469)) (node (lf 12349415560) (lf 6420169578360718196752) (lf 891820483728162884) (lf 12349415560)) (node (lf 118760544960648) (lf 981884780365381686) (lf 118760544960648) (lf 118760544960648)) (node (lf 16980484269) (lf 1004421477313478724) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997285959254020) (lf 3457393) (lf 909828284765110308) (lf 9887652997285959254020)) (node (lf 7583834159) (lf 8855364976076177129488) (lf 7583834159) (lf 7583834159)) (node (lf 981902380672499858) (lf 860268901815189512) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 972852292208394248) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 878307490923020316) (lf 9002893904764476096550) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 9150548916650155622428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388745191309338) (lf 105013293219860) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 114852675792889672658419772) (lf 801722100888010764) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990895282853224596) (lf 1135002774548742190) (lf 7748479288848530505784) (lf 990895282853224596)) (node (lf 106115557073053) (lf 783720898799976492) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315693637) (lf 882810541734133802) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 972885277557686284) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 990873288056635412) (lf 10134560903)) (node (lf 8633913991695816810658) (lf 92368641097744) (lf 8117540277710028996676) (lf 8633913991695816810658)) (node (lf 8634058124478159274122) (lf 1135009369000935482) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 122608834904134) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 1098981670956531748) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 774711505353801756) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133264076821) (lf 122604673957896) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528440164409) (lf 801715503818375176) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12416458889) (lf 102265857007674) (lf 846770195413827626) (lf 12416458889)) (node (lf 16711622825) (lf 837765199477293102) (lf 16711622825) (lf 16711622825)) (node (lf 6241820701) (lf 122607894986788) (lf 6241820701) (lf 6241820701)) (node (lf 139104664395965) (lf 107756703219724) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237135) (lf 963877535123947578) (lf 8707755016679445807160) (lf 1237135)) (node (lf 1564847) (lf 864785692092792876) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 105015306485810) (lf 16577781959) (lf 16577781959)) (node (lf 3195149) (lf 134148204068876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11342520455) (lf 3490135) (lf 1098959680724336660) (lf 11342520455)) (node (lf 4094009357) (lf 6715398548333900709904) (lf 972892974139195472) (lf 4094009357)) (node (lf 12322785372643846045710) (lf 9298239982621621616704) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7852679251) (lf 122609640030288) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 774708755769425936) (lf 6979977252) (lf 3422724115)) (node (lf 4094107685) (lf 774704903452196892) (lf 4094107685) (lf 4094107685)) (node (lf 12618104419557713788998) (lf 105015306240012) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303956283609) (lf 7748434226463977652232) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107389979) (lf 878301994438541356) (lf 9002839868166017318962) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 1135007172930797622) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585317652275527712) (lf 122610311200804) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 2105591) (lf 972870983906312204) (lf 2105591) (lf 2105591))) (node (node (lf 1581217) (lf 1135012670153392192) (lf 972878681561825336) (lf 1581217)) (node (lf 680003) (lf 9150548925446248644652) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 1004411580903374904) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 7748380189865518874644) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 828743702276407316) (lf 1204363)) (node (lf 127005875364007) (lf 1080983770423492698) (lf 103361072988220) (lf 127005875364007)) (node (lf 15503843527) (lf 1080959575597416494) (lf 15503843527) (lf 15503843527)) (node (lf 16175177963) (lf 972882535489667132) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624270987) (lf 3178857) (lf 882803388063301668) (lf 13624270987)) (node (lf 131403384971431) (lf 9150422809263519252496) (lf 1099008059235991656) (lf 131403384971431)) (node (lf 63228026200147) (lf 1135043453861691476) (lf 63228026200147) (lf 63228026200147)) (node (lf 8389566549) (lf 1099000919389798492) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537312389) (lf 1116999919636250640) (lf 801731998506172454) (lf 10537312389)) (node (lf 93694038668630720082395158) (lf 9150449837458353291292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2040025) (lf 105013292859412) (lf 2040025) (lf 2040025)) (node (lf 16980598971) (lf 972852292208951304) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186389) (lf 878304193596047406) (lf 97863514849330) (lf 103914386186389)) (node (lf 68723839311917) (lf 136350717116500) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 990896932522786854) (lf 1990891) (lf 1990891)) (node (lf 1056889) (lf 882808885621522444) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 882786897804951572) (lf 4630814725)) (node (lf 58827026554891) (lf 7600761199080276983824) (lf 8117477227315245695044) (lf 58827026554891)) (node (lf 58829979639883) (lf 8855401025763917086774) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 122608700686404) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3375481) (lf 990893079265738788) (lf 5301739535)) (node (lf 7583670289) (lf 981863889644453904) (lf 7583670289) (lf 7583670289)) (node (lf 51133264076883) (lf 860278797419986952) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130803) (lf 666607514057605128) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659209) (lf 981891931620196380) (lf 1062940778772955174) (lf 10134659209)) (node (lf 8120639543) (lf 783720904437121068) (lf 8120639543) (lf 8120639543)) (node (lf 8191345281055680184474) (lf 1004423673115541524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 891794094777597964) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 221207) (lf 927848737836482614) (lf 7305793459875714990136) (lf 221207)) (node (lf 864795044787617948) (lf 9297942734051098345516) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6778560549) (lf 105014769811498) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 118753162035212) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 7969939277134040809492) (lf 13355835527)) (node (lf 1417261) (lf 1116985076229275664) (lf 1062957271447568452) (lf 1417261)) (node (lf 15906611397) (lf 9150666026733141884986) (lf 15906611397) (lf 15906611397)) (node (lf 62129722695761) (lf 1098987173548294214) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140957193) (lf 3408255) (lf 972885277557686308) (lf 1140957193)) (node (lf 1089973376418857106) (lf 864783497901375516) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045637) (lf 105012488110088) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305946681) (lf 891787497707962376) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 828750302433935496) (lf 113260973285454) (lf 8707746001783609655338) (lf 828750302433935496)) (node (lf 32439015923739) (lf 963865989043896366) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 122608700391460) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 115454224138252) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826959) (lf 1116999922454822970) (lf 909828286778523704) (lf 1826959)) (node (lf 96718788228421268288241696) (lf 9150449846254446313516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044900) (lf 1004421476105519154) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227925) (lf 828743699055018004) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9731907717) (lf 3391835) (lf 882796790993436708) (lf 9731907717)) (node (lf 59927477723173) (lf 783705505637187600) (lf 1062968266563715152) (lf 59927477723173)) (node (lf 131405532717255) (lf 1117005965339295822) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 12818645072) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 819744752043212816) (lf 990907372917112868) (lf 10403094675)) (node (lf 7852204069) (lf 9150359765465805717532) (lf 7852204069) (lf 7852204069)) (node (lf 135804116164807) (lf 122608163454988) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284696) (lf 9002812823478508863496) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14698127515) (lf 878307491996762156) (lf 8117414167024857743410) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1080966176425508922) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 129757338239012) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 828760191729549324) (lf 2056439) (lf 2056439))) (node (node (lf 352291) (lf 963883583041880142) (lf 9003002001051137835064) (lf 352291)) (node (lf 1728707) (lf 9150666019036560490540) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 1004421476508172344) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 6936777493816350752788) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p37387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4db608b8196a6d714542bc5369819203ba9b3c3bb26cb1eac1f553638f360f7a9b0c7a3092a15ea9afc1f907d54d761f885b7080d4d6e04a8048a6b31c6c3d3879090230fec2b58569084d026e04d824281e7232c40840ed81e60724076416982d216f42dc926282d343942da90e682cb05940e38168897b043425e4323879a0c8a9abc033080e4d5603593538f7a20e29a8c033080d4d3e1fd805f01aa109a99bc3fb0ad64cdc6cb534d864e4b5a9a5c569027600a40bc81e0a69315ec0ca934791124d1646987e6a68707dc9a0c13302cd1c6e38d87190b514cfe2ff8654844b080c11252d784064b5a1f6c3d10f5e0d241f6533d87a20fb299dc1f901e54ce60b88536a5ff15ac06a92fe89130fec1558489266f019421353359062223e448888ea66704c40fb834702cd4c9638b817706cd4c8e3218790a62f1a3408682dca5c703240fc80e8836f19f42d486c10d5906d60da81c5036d47be2e88053083545c60fa80eaa2a74adc3e5c06d0f8b1fdc3dec8cd0f95162e324866e804347dc0108f05217a1f142d591530b8647e413a92b70ff21ef43ec858b23b63e5404b80b301c247928a9c02108751c2603284368e0b1c243bb87048f8b00c485e458ba64a47ec2d5858b07e21f122c5d32523f616ac2c587c5a38a170c85e91f908b247d47ca91e50e620a0432f92b70c2e1ede3dd87f88b17162c41f87c50ff64c948fd85970b2642f4184830505e63e5480d91b922e24c5c08082df06d6454a2c5c5ab080d082e3988618809300b407080b28043082c8e285c3217a47e498c80210092082c8e285c323f242f498c932523f61edc33b91ef0b161624047801f0b5616542c984bb23ca148432f844b25c61852105c20b1f2922be3de88af0c294c7e421883684171004992820b0b8d1ede3db91f904163e52401c261256d082e2d5932523f601242e191c5100620fc3e287fb217a082c00f85970b264c8c8a992b704fa0bcc8dc931f22e14c8e41f87c50ff642f42e1931723891ede3db90bc90070fc420380391f291ede30493250b5607ec98c85c70f6e0fd42f7842b23ca474c32f85cd0c2a163445588cb11291ede98c80219f2a00dc01088030f6e1fd499140218092476c05291530be2182499285c7263207ec047824506b60082998c6610c294cbe140932d8cbe4cae2f78614809342f499291fb00920104184901a809342f4024932523f6165c2ca802906120bcc80d810122e1012602490bd006e3e52105c5c3217a00fc8e240498092082c85e532986e20782450c4070c321ffe41d87bb917a22ba105c059224a07f400d932523f616ac2cb859304160c1417991b922e20b7c1b5826122a50126024805b23a61fd43db87ff00b244940fe85cd041e1eec14991528f77016c8e985cd00b244943fa87b70ffe01240fe820f0522165c2c882590f7618d48fc47bb8b561fdc3dd88a100b6474c2e693278cc21782992c5ab0b8a42f48e283f1007e4c943fd87c5107e101a992d0bd0b8a471401f85ab264a4ada98ed31d10054c9685e85c104ea47e2991c5ab256d4c86367813d06694c7e1b582dea63b232c41b531b81be3c12010c5930042007c2e291fb217a0bcc16f9170a6330a047ca5317807207fc13585bf04154c560a5813f03c14c4e2dd803d09ca102a988c68b0e520b7a987c6cf027a141a986c1e7038615e43f688dd110d1f8645a87e0a617191c33753098392071c1558785066d4c1e32482aa9dcb1c742a0461b8c3609d41398eba8c373aac13d8ee48c2f186c2c08616a60b0534339c14103c119b633687790ce54c0e2c185e081fb03fc07e81e0a603178c97ad2f50ffd4bfe3298488a5fb0f5c32982aaa5f70f5c15447658ad6194c24647638ec61dd43b252c7840e4b1a973c00700064b9a97cc56b0911212e442884a909f232c42748438f6e210a97bc0050002173c10752f59196227a979c8cb10054bc64228850a5df001400185f1048521a609981e08f831f0443452ed800e0004975c5cd08314ba63dd88a0908b1eec42252e78bde1122972c61925c7213c46588aa854b0f5c15252e191961ffa402c8bd10094b7e2e785e2a5bb040c090413b826e04ec0144135827204d401452db825e04b401443eb87a20faa96cc71d02fe150296bc065044d4b561d681f307d54b4e40f88dd119d1ac608082dc8d571ac42c986aa96eb4b4c1a1833d16e94b4e5c7833f16d54b4613a827304c23dea967d10904f63d82966d11504f63da2965d2cb097e134c8e152cba38a131c8f752c98cca198c90052c782021a0c16e52c5838e073c0d952c383de04c40b352c1840600742ce8228a57f07240e881b2a57b137c26391f2a56f07ec10552b38406166c1698228a5574adc95592b2a55b4ab495e82e305ee428a95ed17b05ca4332955d2ab21ae0b948c252bb8efa1dd4126837ca56f4adc17d82e305ee42ba95cc77d0eea05f41bd52ab85d20bfc84e49b1936227c448482b9134526c695589b1056a246a959d2b3256f4adc177830521354ade86282eb22ed4ad615b82c114f14ace858916905e646f2958c6630cca48c2957c6630cca46b2956d16d21720bac8da52ab856e0b0447e52a98efa1dec953c05d00c20782952c2b705822a12951c4c109a64182754d2a31d5200b40188f329d534a8c75f80371d514a8e017803500763aaa950c1ed07bd) (ReplayFast.packedGroup 6 0x1e7c9b5420b8b6a082a468c3d328112336019938691970f5c9d748c587924d8a205c3f1081522f62b4933691730fc49a8409b8bea026a448c26f26b522160e5930891030fcc97548038b66200a120c1ff0481090e0ff8242882f0fcc20b441b87e6106a192c3cd064908460fe8210841f07f4107444987ea1122190c3cd06410c7e1e6831e86cb0f2c1b2429b879e0a6a167c201059d20d61e492a087bf0f241ef440787e2101a201c3f10805129e1fb84a688330fcc20c44ab87ee12aa3f7c8350fdd20ce41a8832904f20d4413481d906a2072405c8351015070e44881c290df224443747e991221fa242ec89110b920a64488880801b20a4006480f9052203a3fec8290ff91f7641487dc8fa720a43e947c3910a1f0a431c88510c51f6e44287da916f22e445b485b9172216a436c8c510d92056462881490eb231443a48bb91a6234243fc8d310fd21ae469886a9043234c410489991ba22623e3c8dd0f8d21f646e887c90e32374438485591ba215240fc8dd103d205e46e8816916b22d445d487b916a21ea430c8bd10c1203645e880c8fb322f43ec485f919a217a44ac8cb11291ed646587b490cf232c433477391c61dca46fc8e70ee5236e46f8772913b23943b9489b91c21dca44cc8db0ee5163644c858c912f225c2c64895912a16323f9c89d0b191fc644d858c83871fc40e147ef8fe6070a3f6c7ef03851f1e3f681c2801b1f1c00647c38f8600323dfc7bf00191ee63dc800c8f6b1ed400647e783ce15ec44488d30fce05bc0cb88d10e261ce444388dd103e0bd41b3c3cb06cd0da61e58368888f0fd4223444b87ea112a254c3f709514a8e26d92a2a7bf07b49f853c787a64f7a772c5671dc94e8e1e893a2a76b080c9da537f8ad24dfa9dec205278d4e9e1e993a6a6d30ffc9de534d8bb64d329b0c1eb26c14c960fc9368897b1a3425e531387e24c4a988c20726214c1e1e59324a3df0fcc8f752d987ae4c1a2b0c56125b10a9e1eb82a6855b0f5c156448d8ad6123212ac20504a90966102825884af081412b453d8ace14f222bc3fd08ad1ac610386b0890f15ac24344858ad61212245c56b09150cce1ea8332866f0f5419b433987aa0ce225ac3ff09690dfe1e9837e86f30f4c1bc437787a60dda113c203044d088e10182228453080c114425b840a096a16cc20705b10b7610382dc896f0ffc25b422184060882285c5690a1514262b485088a0f15a4283433187aa0cc219ac3d506694b561e992d485b7081c16d42df840e0b7a12ec20504b9109e1fd842689770ffc25d45038ad2140a282c5690a090f9e1e883e687d30f441f443e587a20f922a2c5670a8915062b385408a7f159c29f45438ace150a9f9c3fb27ed4fb61a793f2a78b146c9f653b387fe4eca9cac2052729169e2d393c4a6cf07cc9b3530f8ad24c3a98bc207262d4c861ea9320a82303c402e82248553088411385d50551503e0cf81e0a81b040c07e937f269d502e01e840890ef224443b4819918a2062a04c24706ed501e0449405819245c27fcc17d03593fde7fb8ff8a80707cc1f5540183ee0faa9ffc05d27ea08929fec5d90e014fee30e86270b511c2602c8708a7f31e4415181e0a7ef01942ed8426a7eb0344066802888130fc420453f387aa1b140988334a7e31e942bc52bb830a4aea9f7d3dd0cd144c689884c309ba136481c5131a2621344266903aa263417c272924c89730ffc25c4ff7a7de3fdc2729130a7df13442668ff4a7db04cc8a153eb83ca0e1c0b78196a7d31394268925090e71e7c9f1849b10fa21fc46e88d3110e21cc9b581bb09f14f9e3cf85150aae4f4c9f2c1e71126065c3f5c8350fd54f8e0bb871727c3126c29a53df8e3e0de29d2d3a521ba3f8c26590e0a7bb191432185a8a7b70f540988330a7b3079c2ab93d78f3e4dac37293d59116230e46288c2a7a7079c2ab8578a7a3410c92d84c524a94f3e839925d099e4a429e6c7770efe1d6a25cc68d09714f2e0bd81aca28715a436584230a113fe67fc9143099e44da9e4cd471d22133c7225225a06a489426792128973043425c53238f524c8c9d885a8a78f0ff430285a8a78b167400e822686f70f4c1bd53c3838a073c0af53c18be202542c68243113a20264148808a77f07340ed815ea77b040c25d53bba7624ed29dcc4c5099e35cc2178d5ea76f4edc26384bf21bd4ede87e84d321b90b86170802904a206141be53b580b2089a9d9c5670ad212d29d8c5d90baa1e429d7c24706f14eb60f7815ea7570ae460c53a987fe040c25c53a78e3e0dea9d2d3a51fd2131c7f653a589c2133c87f53238f524c8a9d1c7ab07d14e861ff84b8a73f173402885e300de4e7645387d1910a1f429cdc1f502cd48f691e924108de492a1bec3d306f94e661e9871f06f94e5e0be81b2a72b1814052825aa7271e5434c8738a72307c407742ab87ae0aaa9c7c3d103e60f929c6c5b10bc54e2e15393898ca219342d4440587e21012122c1ff012a091298ec26f26394e1e2d88408a70b038c0738eb0a7071dfc3ba8706a7031e5c39c537f8266141a9bec3d30cfe1a0c1bf537b8072102a9bcc1c5039e0582205c5b708154c762db85f107e207fc04a8039048a4c74205483f910a20fa9bbc1c5039e059a9bac5c10eaa1aa29b9c7570d554dc642087e390521f8a9b7c5990b361caa96bc5db25ad)) (q (ReplayFast.packedGroup 6 0x1dd43bc87bf8a86074497c460d8e261c4462e460b868a4cf43bb8779298505d6a228198815302a40ba8b1f1676291c30582b91615182ea5c82bf15fd05d6054817515a22ab4305860d15091a562d884068c1b0acca688a728c172b442ac81e70f3252e4539860f0c162ae4247947d111222eca6b460ba8624bfc566843d0e224ce4a19873a82eb02a40ba860b27560afc5ef855926c2222445d87992995182e15f860b057251d45de460b857e52e4305835116a1182ea5c855926c2221c42a888b10da0afc24a933d0eea182c3b6871117f60624a188be7017e11e421e854509322fbc34f811709d653145a8460b8ab24d8444488bb057e1e6439c869f17dd05d62ac81e7015231d40ba947d11124d14a6641758922322c0ba870b0e22329c0c4844d28621514615860d068e4c5c305837a8c1b0f94305c3ab05622ffa0bac491191615640f3879902ea0cec305816b02e2329c3948c9b0d3e045c39c88d511ae20543f4830d033a0b2c056837b07562ffa305c55903ce1e6464d869f26da511439c41758ab2079c1f283ab17fe02b40ba82b1185505d6a1892ff194e10f40b89339288e0662054c79901522ab463a8c4d163e1254055c5590fcd02a60548b3b148e2c5ca5f80aa8227092497d40ab892a05d2054c79903ce15640548ad1153e0f2c0b787130fce123c55c80ab150a18fc089834715260b341b388251042223c46d85790d66182a089c16f0796079c99e87770ef2044c54982cd06ce2094410888f11b615e4305c6bd0a1a2b24093c13327a1044e0b781e70226221c3f28579032e143408894a6822705bc43e894501764be421e844d26722b32055d2ff282e10f42268239159a0da43068536815315640f387990c1628a45128c5f079605bc38987e70922322c34a8c2b017a251c1a38c45059a0d9c412888f0fd2070c2bc811303324db4093812b015202ac28b887b0f7d251e62f871302de15640f3933d0eee251c3f2936d1935251e40f894506ce0b3462249458796207c3e383670246201616583348d2b05bc97f9417087a113411c8ca706d24ce4306c8291049182e2ac8799092a1f9c5c083510ab21e6424a87e717024d84444934503ce1cb43558c550d3e045c62d819d20ba4a0406f81531e4d16360e8854282eb1c4c1e58ae903d60afc15c8947128a1e642bd94c727fe221c44488990c1a182c40f88bb0d2a05d41a28b11059a1aec1b2858d100a52ec1b341758d662c2c4a38945267a52f43bc836706ca530c0ba82431622201435d858ca9af1cf4a6ac69f1585534e9748896a9a30eaca67c3e506a2297aa66d4cd17fe02b40ce8117193553361d583e506a22ebaa65c24718d21a7c39e86090515532610982a7054a1e14a60547585720eac1f2947506a22d92a63c76d0cb64ffaa62c50d0a1e53145fb4c5b8a1a143c62d94c5811a4d0aa61c213055653060eb8336a97f155459854bd85960b345888213066552ee0ba8242a9730eaca3a541781aa505a34ac6950e1a4e02a5bc0b3296b1f74420416d9082101a089c11302d952ce9748838a9170f4ca4553f780824fdc01454b1a45240b4272920aa95f20242bc54ad83a203c2a55c421090d52a696b8438a94f04c40b154a58b22528e2cf86aca94321d4445547783de06ca43fc87f111114c624d8530a8eb51dc12383eb038a0724a3a549f843a0b44014535f8f624d7aa4ec247273151be0b7946ea93705e40bd8028a93306040f054978c120a3aa37c39528dd4d960fc9364a92b05f49cc54938b8a1ab2a48c7dd1165523e3158760a91b1b1c3c8548b8e460deca44c6870f21521e3d883eaa90b178ca41d2e90fed5206418888f0af951fe123944903a24e62a3ec55928f71e642bd54798f565002a3bc2470eea1de41be81d1289151d6a2494738f020df2a38c16f28df1c4c1b4546d8bfa095a7bac2731ee921a62b48868a8d71ec43385469917620b2a33c11f023a00a2a32c85d113950a605d81c128514ffe3d193ff26c1518e97488aca8c30834118545f854a0aac326825aa8bb18ac336545b8ffa2102a2cc1d702bd515e09a8336a8ab1ca42a2545383ee0d4499e416d82da065aa28c62f0cd9513e0439170a89b04c419a541b8c7a506aa25c72303020b5c1bf5449848e4beaa23c87d0fc951163f588d8a887022c07654418392075c0b0543f82620cdaa1ec059044950ee9ff857aa87305fc2a154378c7a11e2a1ac7110a6d50ce41488d6a84f07c4a135431889a4bfaa17c44d285b06243948542a8571e14284542986d208e497d5427819603baa12c0c925f5508e9a38198a8430324a0c541f82ca04c41ac541da66a15eaa0dc0bf08f14f860b8871127c1506632492faa82f194c97d541587560b7aa09c7110a69503645d88daa813075c0b353ff8e76202645d88888fe720243f953f99132221a9fbc05500ae07829f8c1f726794f660e1889ca7af191c24553d1883a14229e0c7990ab215e29ddc62f0b154ebe32482a6a717209c4495387903e0d9a9b5c10d0d1a0b7a9b1c00f003604829adc7390b6a1cea9abc3d728194c8e101932285c3081c170448987ae12229a8c3d727f14d260ff93c091430fc445042a984060aa2439c6b510e54cde28a93d6a6130f5c9c552eb84064eea950c1e72691239e1f8935691cb00c48a948e384064ffa470c51527b1237689893d091a7) (q (ReplayFast.packedGroup 6 0x55ac6f28269007e376c95b426987a60f4412f8d491b5e09a4aa28dc89bb717043fd87f7107e4ba4204938d0da61ab435586810ea6376c2638de0900700fcab8946d05e637446f288030ff61fdc41f92e908121a749c64803a56e200c12f8d491b5d54f61ea83d12a7955e613a92b6aaef35741798dccaaeb014403755738fee4ba4993557187a60f541eb956f85b60b642cd956d803608a2ab5c3d307aa37446918e5eaad304841de86aeaacf02540595565a8da0f541eb85c90b9a08a402c8cccaac700c4ab0c0512ab5557e1e983d72abb1814052825caab721043e9806ea9a7534c2f15559a9061782aabc031005e347a73ac46f1cf6148c73a4d379cf6064469b5555894e1f063e08848aaa71f1495b55478f1a1df433881dd0916345c6828d0908de199455b546d87aa0f5c6d5c5db00ca08a26d3c5991b3700641144d958fea1fec3fc884f0fb61eec22480b3092618526c6c65f0c2933be67780b29b132ab41588c189a930f4c1eb946c96d72dac6a44d858b5a4cc2691c68305b50d7604a80b6848b0d742f88244997f16b433085e696d72dac6cd8d8505ca36241ab8cbe99df1f643fc4cbf9b2a366c6c282f31b560bac6c682e51b120bc46918151197e00c467787fb256e16e4aa88da69b2b366c6c282f31b560bac6c683d307a2097c1e087552a8d33be3e88d9b1b0a0bc469182e51b12054465f80311b2a33baaa8c7550d55553e3fd954d907e101aaa5c7530d55365603980e11b2955263fb92e90ff21eec2d982750cc218542c185deaa870234119538d8b9a4e32a9dc08d02cd368e33d80fb094d366e1e983d505b631543418d23061236aa5b5cb6b2a7636125b5cd491b46366c1ea83d707a20bc41728d231b12054465f803116d62d54aa182af256d551e6d3828119dd54f6a9e83589b47368c2d98d48aa8b1d541e055438ff61f4415a8072aa83147c381553f8d024da2a9ec77d0f12367e38081550dfd366ea9e953b1b0a0f4c1ea83d11a920b9417882f305d636246918dab1b1a0d6437d8b7b1b3654fc3ab8d9f0ada3652a9fc3d307a22e0c1e181ab0aaa367aa9dc3d307aa54eaa9ec3d307aa0b346c2953b85b631543418d231b560c246a4553987aa0f5ca9bc059044154d61cd88c4aa670f2c3898898aa6307240e881acaa5f0e2409586bd059a0cf419188c5102e20aaa96c03f0806516ea2d92b6aa57081410182a6aa5312c428555278f62514aa92c7ad0cd552263459488aa471adc166833f06411cee389873aaa43405c8f683092171547e1a1869923d9044e01493f50225547697d82ab0496085c2d4551b82660582a8cc54b0e221e640f3947d074e329aa8bc09f08c93c3e0f580bf1e1e15f2a8ac1f10365544e0fb83e4aa23013c019806f2a1f4d4c202550d83121ca42a053398f324ce2a85c16f0e260d9aa84c3b32731541e3cc854b0af554161db83eaa5531de495482aaaa071af40958324a9f30d4ca7c550187520e545e754ff8ab20662a7ec559174153ee404873ca9f31ebc99e47719116223446188b70dda1dc4333542383ce05c42a694230af153de35b8324a9eb09ec13a8f64a9e709ec13a8f52a9e33e6c13990c2a9df44441398fd4a9db53b490086df253d53b636d86e324094b3e967827504e63f42307c60f0e7953ae09e850aa9d31c4462e54e78d6a1ba2a72c1790359041e085810703c151c65bf8bb128e22b9aa71c1b3272e05ec12d54e187a605f40f054df82fa0df2a6ec17f08a6150aa6dc7750ce114de38887a502ee14dc441887d1066209c4678835260e0ba439c4c8b98fe12445614ab995722b442488c8a957312542478ab8a9b3194c06a848aa9af2ab49528ad0945304ac51454d1885608daa67c5fd04b152561da9494a99b0ef431b828ea99705f49d354c78d061ab2a62c1710aa24db2a4ec17d293952fe09586bd0386206c19154bb81a208741554c4d989a060c16c54758b821aa27d7c04f04212c5e3298b1698e30a940eb8338989b4c5ca5d82da95271c4439d40a981522a4c5568c7518d21a7c6268c7116220afc5ef4c718abe3ebc3888c70989b31a434f8aad28ea3132a5ec77f0d921b3c9d48540a9771a2c2a053118efe4c4419a53818aaa4e027d7c54727013c3e23c8bd190b62232588c3b1272d2b3619886c905bd2a4e39686ab16222b445618a93075a533a549ca9f0e261a7c3cb85550e72233c40f8bd1076e0f9491783470abe2a4c5668c5b859a4c1a5e8ca9f0e2629cc30782b3150a297c62d860b18ba2a4c0dc82cd06cd2c4639686ab16220eb41f28351175e50cc1d683e502fa52e40d6815117a21a7c7d780df1e1d2f4615c8c2096232f441a88347175e50cc1db8b110d3e51d45c04c5582020b62588cc5518760b3458885470a9606cc0bf8c9696232c449b0855f110e325c40f9306a92f04f428454758aaa1c4c9c0d49727012f461f2933d076e1e4c3bb9475057e2fbc5e8869f0aaa1c4c39c949790124d82a3acc5f193607ac389869f0aaa1ce446b888f0af615e4248850d0a1e322c0938ca2a87704cc2845433857e2d4299cc579194f202439c4c5d8f3250ea62dc48f144a2ae25f3d3f505552c7e1ff83fd0a7d2c5e06a82aa96234e5c0d9817f0c1a525c9ff4a298d7a0c8a512d2ff272a505a4a3c2e9260d236e22a81870a851f9e22687e690431a7c08b90728fcf) (ReplayFast.packedGroup 6 0x173402884189b6717bc2244cef8b9a33ba6d7c327044d369e2e78fae9b0317342f14d7d864e0b726bcc6cf29d535d6213805b087535b604b85ef25ca11226b4c03700623ad26b2c7a50af5358637d93729a8b03ec6a24d4d8b7e54b26a2c67b095134de3a98d2d8b821aba68bc2b9041d34362df803f080d342637d86aa9a0320cc4644cf7a5c2083a679c5f10c2932de20487ff0c292dae00f82d890070f4c1ea8c5484170a0495b41cb8be2082a057cb6b015e097c12a81cb1a0202bc1308802815f072c5b58cb70396200c5b580af006e55c467b40af815e33cc40185b3256e1fdc97481dc99e7072c5b5946d19e534162e680510bc201b424984189a0355c46d74cf3aae237423dbc7b70c2933be0288cee996f55c46eb48078c2a201c45941cb9a2e32dc40180af0b662daca3681cb256e33cc3fc87bb1a9a17c42f78db92abe391a679c0af0b9a072c68b8cb7100616ccab992b6999b1734661c65f0bc1072e0e58b6b28da396468b8cb7100602bc2d992b70fee4ba474181dd8b9a33120e5cd01015e2daca36878d03ba1df40e583d707a2116c24580ef0ce2330c6828d0d1a12551c332846f18c60ad460e4cc383ba072c68080ef08b6117c68b8cb7100602bc2d98b6b28da0f541eb92c10406074c661806700b23514021956504524adc2cc87f50ff61fdc42787db25d23334053802919e60254ab3835d01c6392c7318d370bea040c2258e75089133ce3c6877d0ce202bc6dd8db301c619946b24ccd9a02117c68b8cb716d60f4c1eb8255050a097404780b3016e038c6794cc38f1a1df4680867103ba072c077845b1a2e32dc40180af0b662daca3683d307ae333406f92b70ff61f6cab380b31986023c6b64cf39cf6064c70b4cc39a2e32dc40180af0b662daca368cf31b72330c6dd805101c2454a68bcdb7100534064018b6b1a02097c12a8da704e6200a680ccb7100602bc2d992b7196e200c05785b30ff620fc20387fb0fb634046ba80b301c638c2662c6650bc132de4018031007e2daca3682e505e6345c65b8cc51a3f055421c4d1796d61df41ea878907ae01646a282291be638242c7859b085e1c1c3564cef88de1062057cb6b015e3514701880305ca34b266fc853100f1ff495b40af99be345c6b08ea1015e160440340af9a2e347c6b08ea119be2dac6b485e919de36fc2fa8e6d08b602ba677cd1f100600c41e983d704ba023c06f8cef256d347e4018b6b04be09ac12a8dbe900f2daca368e5500a215fc68f845b1cfe39b42378097100e10626b4cd611d42345c4018cdf00624adc5b5946d1caa1fd43fd884f107e35a471e845b1cfe39b42378097089135a64018031080d358668b880319be0a046b08e6d012e35a43fd87db009239fa6b4c803050216e401892b69ac3200c68b82810b72337c018955f1b7e4adc04a87fb0fb633ae06f80b2900735e44018ceb0be217bc6c04ceb96d633ac401827b28da35846f58d689abb11bc97392f125d9200e4018d7d16d651b46b08d790f1a07743be81cb19d600e46f28d5c9bdf0ac415d8c168faf1f5c3de806c9acb0f541e885e515560d045484d4d8b5a2dac330861504be099c13d825519e533562d6932699a317342f0480390061e343be83d707a235e46758d7d0b5a33546a685f104de0a2c335866117762f7430a82b519a222c266acd790cc235e45b5946d1ac2095412f955f1aca17bc2d685cd19a937ae2d685cd0cbe33562f094630c2933463ed9566999b07743c6848b199a3354668866501c611bc55b480390062daca36878d03ba1df40e58d791ac235746758de588b6122c6b48d6508de373633880ef0cca038c55b4807a5e21122122c245100e1f6c1ae480388022dac68f8d79080e20e497488029b6f2dac12f825504e6369e1308cf2996f00ecaab8cb683b307640e581669b033534aaf8d649aeb025404b8db72abe38b26b8c03326aa10226b6c5fd04b93556aa792b69aa300ccaad4d2daae2379212ac3d307aa0f5c12b8da704a9347e68f85b30b62357268fce3d0b7e35e267dcb3f056a2d12663d2e90bbd32ee16082b91825200ea368d610b9a17843328d6884d3167c35440afaae202bc6ae8dcd2aee0bac1728e431c1a37cc2e087551a5902beab8946d04d235846a88cc71aaa351465d803300a202bc6c082f505de347c6ac88030eb235d426f955b0811200e1e983d107860f040c681ab04be0a146ba8ceb1a9a137c4018408815f51b41348d612ae235446638d551a8a32ec028803304020fc41e983d119f6347c07b82ed1ab21d541e183c1031a097c1428d4d19d6025406f87b50faa02ba67dc5c128da35846a28cbb00a200cc6bc85cd03b21e240aa85091ae234b43a98d7509a6102441b8843083613c46b68ce58d024ea2663c3d307a20ba41718d811ab21d541e183c1031a097c1428ceb1a9a00e42038803a96a0d72134c3d307a200fc401826905d60bc41728ce50b8237ac66383c104be0a1495b87fb0fb60f4c1e883c104be0f0c0c68d2d1b660d7467d4d2d87aa0f5c35786ab0b360d5c1114cc7807e51b47088def1a5a055470f8d45198e558c20484c10d5e1a0470d4deb807e51b43aa87531c2237bc6968e2302aa387c26984092ac6331c6a2c22b2a71339601f946d1cbe3514704953d045633940288de1aab6101a6edc7550d5d09a6ab8946d1bd6)))) (q (q (ReplayFast.packedGroup 6 0x3a84558409981ba3a3404c8ea5080a18241228e6f0f16077c3bd81cd0ace15ac07284d10986350474a81530852395c740866908de321c24a80eb156903962b5856718f61e2c3bd8e810cd21cca06ec5670ad2026475293551a820fe46e04099a9d61a442028609048a39bc1fa946319661e2c3bd856b1c4a3a542178ce11af635049df80f9005e0cec37d84291d0219a472b84f509e611bc0288d1910a621443e9884500d6106406c80e501ba161c55c800d0dd6026446187ec9a33389474a8e81048a39bc2148e5708de10146d98d189af717140aa8e050a3e531c6f382e51af53896a3185690ad613c472b93f31b4a10ac670804f1c4a00c46bd4e25880a01bc3de87f71af616e495b82811a31228674683ff097a4d549728de71a820bd47524733891e3252202cd191d460914399840508c6101474d82451cde077c0e685670ad63a049728e8d0a462ccc6a088a1097e3a540a9842919c203ac72b8cdf81c211bc55a4b33839a07542b38111032206bc29184cb165910165998cdf1a821d4ca3184010d5634dc2cd86810d063a346f3840505ce1bec7024cdf8ea6518c22f93551d1a1aac69b859b0a3e1012399cea31d4a1ccc74d8cdf08be557c7028d7582aa054421d4cdf9d4a35049898e8d1aea1f8441e8cde9aeb03e46ba80350ace046c183818d1c4a1d642b253138ad255ea6e0c4bd2aed35d62728b3299bf4c4c599c45f1c7d1cce7528ea30e663704599957f1a812cce66f94b3048a39bc75280970ace2ccc71f85bb09be102442087dd016e064c712828526aa3a342918bea99bf00d401c8d411c7e2cce1228ea526aa3a3426488a19cde148c2b3856b18f63a042b6846f1d2a10a472b47339d4a0914737957f1a821ccc01b8d7a8e674d547468d7b0a4616f466f41cb84de072a122c5690ace0914746856b0e66115c00f84b68e670914746859f276509161228d18880b15a42b58e951aea5582146c5671666153464c4245ab1a3704ac28d41080a3a8c2f8878303aa35ec2dc8281006e516c146837d0e6609143968459114238fa122cea305021ccc71280370ace15940c6811d048a5644ac38de68e67389475187830ef607340ea8e9b0ec206cc39981931601564671283051d49516e01b84051d460a042dc958d1b820254a2d818d2b1e02daa2dc037080a3a8c14085b92b1a3704a2d958f8fb61fec95b558d8ace15acac1c0a50c0a115aa2dc0372b0a35042028ea30502559ca2d8e3f2b0633840708e80ab07518c0a98e9509e210ac72b545b87ee159ca2d84c7099a560c74d545b806e0a042dc945b26f5562608095878d060b7a202c5670ad617ec22d845d1d02115c71f8e9b011e029401c84c71b82101442087dd1c0609ac6bd558581f200d4ac28ea308b6117471f8e9b099e064408d87e1107a1012ac2d5852b0e562471f811103be07340ea842f19c2116474d81af1d0203ac265958b81c22902ac4c03501f20fdc267937126f5561eac2803501f204441fb946303b6073474a816109e2131472b811b0fc210ac41e937b1c7d56162b3818d0322063c74d8e252afe560e75295818eae1592abfc3091af555f63968564aaf712e4abbc2f51bcd55ce21580eaaad7230c37655658ad2159c8a955638d061abaab0c4f11cad557e17f8d7aa5e3147c3554c838ad215ac9788c82aab718ac3355371a6e2046aa31d54d28c5555e2b4856b2a9f31e42488abcaa9b1e2c3bd8670aa8f1e2c3bd866aaa8b13942678ea529d74b9474647d980d602c43e6c7d90f9951a61608b88a8c7518ca348e80a96709cc6bd54698ad615a4641cc8303be073424880ef158d518e74092f183be15a40e6856b091e12545598ea1811203aa741c04f11cd39ee0f687a50e22152c1cd953528d21ce2736c02d01be09cc72fd55300e539662b4856b1a3216c473d8d131d063a8472c86e319fa397c20488410fa6054465a95611cd9396673d8d131d063a8468c85b11cb13a8626093551a21396672c88a7107e397c2044e8399d23a846748d191cf6344c26d8e830da600f42d8840910724ba472c4e8399d23a0c67f93750d0633e41788cec9d07518c6744e7b9a3216c47418cff1cf633a401e92f1081220e49748e590da6518c1838d1ca8c71704356868305da33e273dcd191cf6397c9aa8d110b6239d43e988411152102472c84c70da6552c68a538daa9a229a73dd3551a2234642d88d1d1cbe133473d8408a6ab15a42b392c0a5e313942678d1d1a224b9634093b2a583040c25b515387fe12f2760c75903561592741ce5f0b62101c41c92e91cb21b4c7418ce92aa23a8668e830919d9345e2f08d1700d93a0e72f85b1080e39ee42087d31ce9398e7318d069ceb15a42b58153196a55d4736c06f1a0e013c731d3f319e1397e01f8cec9cb316c42b4856b271a341c9f992df19e139562d8952c8e7b1e6439e4e4b9666391e2a58b2c9c871ca40c4837c996f17bc2db8cb69c7b07dc1aa933c9c63080c1174e2d8aaa1a5c4698e23a7aa1ba270fc7ad0e0d386e1a583369c2f52cc2f04e118dc6178a706c32725660b72704c053041d380e07180b29be737cc17982f51d7d37ce76083091dad365604b85ef1b2937ae193837a99bf17d404a826b19be112a6f2c71d0a79375e2d68ccd1ba3520c95b4dbf812e02ca6ddc15b029207826dcc17f0a8936ce04b8db29b6f) (ReplayFast.packedGroup 6 0x166c3ab86ae8ae300e42d8856b0ad234cc9f98d25009e378223acd3308ea34c4251c42b197202643c581df0ef607342b3845f1a7203ac6a1866901c2197c5654475813211d404b85b10072101c41b884f089617bc2518d42888f025c01c80990b6234f42038837109e111c41c92e91a821b6c2ee848f1a71128e69e80990ef61e1c2b385650ea6351c37f86db09b2325a23ac56b0ad234cc9f98d25012e35046558567085a32e401685711a6211d42d884071a8e20dc427856508961d4c55a44758b5e013c0168097080e20dc420883925c2213c3e992e90422083c225844700da178c2f086b7018618fc2f980e10db2519423d4193813215a40e681d50ad6064c23a8d3f1a6a06bc6a385af094634c401c84df081221043e98cb11a5234cc9f9842d1a4a32e46bdc04f00dd34a66a38d3f1a52025c6a38d3f1a62137c2d78039081220dc427844708de34e2694c5690ace148c69d83ff097a337e66f8d289a8315a42b585cf0b9a34949f98d3299bf0bcc6904cb19a8e34fc69884df01321dec3c385671a7a1bfc36d8abd957a325a251cd4701321dec3c384a31a7a1bfc36d84d519622af62a68b308947128c69d85230ae12ad62f78d428ae334e40ef81cd0ace15ac214842f1a6632e40758cde89470fe404b83f50ad2159c25e8d29276612dc100859b01ea006c2178811197234cc69c802d08de01443dc88451b6d11d60c981df039a159c2b584a308c64d5423a8abd0ae210a421780eb1a8239dc7278cd908de03845588549156935060c984a308c611d455e85711a82132474381df039a10a42178e6101d6339c122c46f01c209126a0c193094611d42918abd0ae21dec3c385671a82325a2b8d3550ef61e1c2b386ff0ae2149c29184bf192d15c62b38e991d1213242b84abd8946064c231847526aa35ec2b485671b3e3a6474884bf1579367e04c86db1d12132427a4d7ba6aa02640ef81cd0ace15ac0aa8153085203ac6bd8e9119ce3a1c730852319bd35ee2b3856b0dba37f46fd8df70992148c2378c7a88eb02647398d7b08ea1b7436d8df902aa39a26bdc77b0f0e367a6a0c1550e0111d673993551cce13240ef81cd0ad611d47348e6502a603ac6454d198ad215ac2e785cd1b264fcc7244ce182aa355a66dc5690ad6173c2e68d8f27e638aa658c567192d14ae295852927b1321e1398d72965b15a42b58d9d27e6394255ec5230a26323a429c5690ad636b49f98e608ae3148c64b44a383263a7c9aa8e8b1cd6077c0e6856b0ae238e473e84a31d2610bc21480eb1a81128e26184a28ae3100423144739b424fcc7294193832611cc231452582ba37d20b6c7dd02d913ce2fe863888e74b94233847309e614947498e8b094639f474981df03b615a40e6850f0a2a15c4729842b01d633740708a591592161e1ab81668ae31dec2b487870ad6104c2378439190a054438344a39cfa025c1fa85690ad6128c2c38e52894739f40ef8569039a159c2b593f3085636840758cdd03fa013caab802d01c201b455f87c909461ed2292d2e50a4a15be74485278ada39da292c5670ad6148c27a84bf1cf214940708cdb085639442378555092a32243158c868a4b39e404b81df039a1494075842b1ca235cc2378037088e155c42987dd016114962ab8b2c89eb148c0ef81cd0ace15ac63d84f50ada11bc2488e512ae62afa27ac5670ad2323c3bd87871cf2144c64b870706ae2e6a279ce6908eb39ac2b68e6488e7119c97281df0ad207342b5842f085203ac68c8cb11cce39ac7328cd31c92338407085270a4a15245588abd0ade15c4239847509e613d49ec4d1983be073421780eb08524b942b58d191d1639f46a0ccdd0fda394a68cc1df039a10bc075842925ca15ac67085231cee336472780e108de15245584ce1839a07542b38d411af634640d98ce115f535ee2b3855717d6156431b8c989a83077c0e6842f01d6159c6a080ad0aae2afa6a0c1df039a10bc07585670ad6350463d8abf092209cc6b54d4183be073421780eb03aa159c2b58b2d1a3206cc59384911ad609f470c4d198eaa4bc2596c1cd03aa159c52181b30aaa1d545674193a5ca077c0e681d50ace34fc69a81af1a76148c0c98b2d098e12fc6988d3d085e32e469c80eb01c2290a0c9cd351a7e4b9469d85230ace064c69785570ab232643aa846699c3159c59685550c6e2ce2659c10105bd2ace9638de888170c9c963435d84de0d74a5a840a9143230c44d47ed81c211bc1228ab08b0f13c42378c788883014c2e88418880b15a42b384b72766006c2cd8810848b15a42b3856b1566126c55a40e590ea1fb206ec05b1021026620286090f161dec2b485671d0219a406e80e50882228420280991c7e16dca3184a30942161c67082450e6720dc2014245880a026471f85b7048a39bc2f783f50ad215ac427844908de395c9f9805b1b4a20440fe85c91129161e20280991c7e16dc1228e6f0bde0fd42b4856b006622e441b884f089211bc72b93f31b4a07f402787b48883037420282451cde15ac220866318f9037620280991c7e16dc1228e6f0bde518caa28d4126aa3a3424d84c11d2a054c6708033117220dc420884f0fa6112c004806e81331e2c20286090ef619a474080dd1d1a518c04c849b048a39bc0ef81cd0b0e11bc24784911cae55cc560458783be07342b58c7d092a)) (q (ReplayFast.packedGroup 6 0x16163bd85690f0e15ac429858527e610b42158b2d0dfe363c36d84d91b2e15ac0448c8a8b0b358c42983091b22129c2cd88b105e60bfc0268d5d064e1ac2253c0dd1ac603746c884a71c0912960a888b0809717242e785cd0096333c06e8e250b9e17340258ccf0b92364425284a785e20bf40268ddb1ab903961bf83c08097012c286806703b60734712811102c1012e2e685cf165a38fc65785cd0b9e012c6f38852809b15a42b58dc2809717342e78b2d1c7e05546a08e0319b600cc65685cb0afe16149728d8d099e03e420488371082219c3f187d3094e12a408d817100e601bc0f1804d0096039427d4e3f9c7e3892724d2c71b0d38fe0338111277d380e2e685cf1c06357471282fd094938962e685cf1c0b00146a24e03995e10a42e685cf1bce214c37d85c50d5a1a0c6e982f10949379e18484a4995f05544584cad8ad215ac65793f31959376e11580591b5d370e6e993f31b0d36362b4856b1b324fcc7274ccf8ad215ac66793f3198135762b4856b1bee4fcc6c54d458ad215ac7314d4384564ed2693d2e10f9134660028cec894b15a42b584a4839700140e58cec99d3077c15544f58b82376a0e5c4f5000a072c68a44f5800a13d46554cc5998a0b9417b8dca998b37c41758dc689eb22c49aa80050132116c6878d0b1a2213d42178429196a341c018805108de220473a87d31099322663d8555191113d668984bf09e932ae72c8d029163001467448918b6633123ffc5b30d2b00fc20388410ffa55e230cc89f0bb915c667a958d1a15072e72c845f1a0502de16e837e800f39c42918e8e800b0014ac68007016e116c2b881cb1a9d15c601c8d5e839735ac22d80991abe1a5442087dd01c60994ab340b7800e34846558007000a02643ff8d77016e35cc2b68d6a816f0264ac68d4f0ffe35dc05b8d5f0be209bc2d68d6b1b1a22c43ed88910ae102de2f8826f012a16b41f880390396360c9aa8d6f098e4dec98e8837108220ec1ad88670fba1eecac480b70c32354c2a98d448fff56346a785f104de16b422c8d5f0072101c41d87bb1b1a35aa398c7310d41072e1f884df03961ffc9bd4cb78d3a3272655c0071afd127e00f812083270a041358dc28163556495b4007806e02642d980050ace15ac13984750ff61f6c41f80070bf6116c22b8407011e380c7194007813211d43fc87bb04e616cc002958d000e349c0588d42800f5634145878b0ef619ac04c84750ff21eec3fd87db04e600dc2d980070326370c65b95668327159c33093310c2e2fe42f8854b1b7902c62f89330800f1e2c3bd866b01324d5422c84750ff620fc01b85b3000d001604c81930162001401b849f04e611d43fd87db195639c404b80b3196f038c7424cab813216cc01b827308ea1fdc9748661195634642f04cab8bde025c65b4acb8ace3b0224fc45f006e02642d9935508ea1fec41f954d000f101c0038e3488eb00dc2d98273256d05b6a4292b6800b064c058816d00720014aa6935508be38d404c800783be073471980ef0cca2b2a002c02d007202643c5877b0cd6001c0028e41085e338a002d355007200b404c878b0ef619ac0038475093e00122b8c42f1979127e01681df039a10bc0778cab19ad11d671a842f19b1001e016803926aa15c40038e671c6a33642158e4f1aba39da003c1df039a001423a80ef195639e2002c5ad0072001c00180050ad238bc66d85ef0cc209ec99888ab109e225422584a1093e324223ac4750cc2367a23ac1cd03be03bc2d6802d000217bc6558cd70cc209ec21593311c9a173423a4cab8cbe2b2e07185690ace2b2a2b8d3551d1e39046718e9708563a1472d84f1190505b66558d7f032602c42b3816d04ee3b046ad416d832602c422f816d1abe02642d793551ade359c2668097081215c46b5444188de11026e0cc4b057230220b6c193016232ac6bf8de7013237346e0816d1ce5379e13b8d830db2356a6e0cdc11b9b117c6af4dc1812e02642d8816d1d0e101c2b8c0e3296d05b62d8816d0ae132ae13d8cab1acd367e0ef8569039a159c73280ef01c62b2a69ec5ad1d0e214c9968d3588de34a6455884f1b6532ae04c85ad1ad64cb46558ab5115622c4427883f1b66101c2378d5f1a4b10ac6b14cb78ace1fec3fc87db0f7602dc30c818d2af932c62e7804f041d2b2e5608acb09362b1a655c0970b5a4cb4a488048956b16b46698cd7265a22ac458884f0fb636cc2488dbe8fe316cc95b46d98356159cac046758bfa096a2b8c5670ea615940c680b7012e359a252c5cf0b9a128e6a593f31ac502c669a80b11a7211bc69c80990f16077c3bd81cd0ad6373223ac8ab115a210c974841b088f144c2ee40b19a6a064c04c8d33088e02c4698847508be350a23ac56b0ad24fcc692842b1972013c01684051a7607f404b83f51a8216b42f78475113e330c69c44758f6a129444a40b1832634d4223856b0ad234cc9f98d2503fa025c1fa80991a8216c401c8407107e02c46a185ef0fe219d49d98d3b093e11d2058c0390b62101c41c92e910821f746a085670bc2128c2b2818d0162125469c44a38b6200e4203883925d235042b5856927e634942f187531a8e1b6c69e842d1a7232e40708e8288eb34d404c80390cc232dc1408d20888f34cc0e681d508ea06b42518d31013215c465c842d00b6111c4088d470b1e) (q (ReplayFast.packedGroup 6 0x12fc6474cd3809a104c1548430999f377c1788d729983144c5cc452591861ba2222d2e51c690aa615484450a4a39040e584450552149472085c11abe0c0c707875505fa0bc46fa8dcf0df632be34186a88a4b0aa42228e33055211142928b2d800a340a292c2a9088a357c026803b04ea375a222c04d0f161dec2b5852500a22cb408a802f088a18242d68669195e333432f88a718fa1f44248806c995f012c6574445965a149421792e5088a35ac74282fd1bf61bec18195511c31111608a8111009a077c0e681d501d633042378ccf08b206bc22d8d1b088a3a72667c78b0ef6342c733848f0ce2367a660c04b0ad636dc558884301c2125444f8ced0b661782596c0050396346c002852500962cb4657ccad1ad531fe28f86ac965b16b40268ccd113e22a442187fd1b6e11bc6768d0b00624adc55bd58d04da33d2292c42f0a4a27ee0028cb48a4b4b942178cd9022a1492450c2811bad149666b88a119c6551c32f85249143117c22d8cb519ba2ccc669452599ae077c0e6856b18fa12440758ac08553149415488a1000a33b417b8cfe91430bf444bc2f91ab5149645082a90a4a16c408a803d01f2102442087e305fa225a450c4011162072c36c846a912f046c2b3818d2b0233b40c88d76855316c444b803f055233f40028115081221043fe84748553225c01f85b1001a1bec0aa88b1022a102442087fd05e2228423a8cf9055232d2450c897007e16c402681551162045420488410ffa012c41c92e90bc24adc02882bf1ae1225e6768d57009a16c40028035022a102442087d302ba55d465e484d9142539a292c5b125ca34440028035022a102442087fd08ea35ba25ec79f284512862508d530606372a250c2f105da356a24ecc7d09222b02006c49d1b3a00344588d4b094236b417f81551b1512860ed878702aa362c19b82e51c91003624e8d9d009a04540068d8f0b62149420488410fa6352c17e8d8b02ba55d4660400d897a366455b8115093a367402685670ad610bc6608d97005e12846c9846f001a31ec2d685231b52117c6d044a19b2e330408881df039a075422c8da1035e33c407584458322562a006c05107e6012c2b485670ad611bc4fd8c7918f636dc250884d108a00342228896897b15a42b384bc956f15a42b380f901ee36648a98d868a4b00fc6a544bd87fe12f49728d8705ea36b224ec49d009a104c2868430893b33c455b849d08be36a224ec005022a14946c9804d0ad2182424e92e51b32551c2788d97156b197c648449d809a14343bd87870ad61bfc24e8c7f08de365a292c04d0a1a104c55b8459086112766d686db1b390aa63bd81cd00b208ac1938daf06b2166c16d83eb064e1e3c0ef82a8848b1e3c0ef830906060bf417882451b5a38a47058ded0887016411583271b5e166c596424585fa09142178524848b0bc417e8303088612746c78e0f1bea373c11586830489127617882fd06061dec3c385c5093a37c46e387070d061aa43ab8e010ada37ea24ec115009a1e2c3bd85690ad64b94657845908be127433484f1192231e42478ab51b2d32be972804d022a32bc27885271d1532be55a8ab79b4215b46cb4ab58ad208ac5cc486f848e5422122c78b03be0164122444385e20bf4181878b03be37fc6ce8e211bbe08ac02c8683048b0c9c11082db06d64bea08ac04d022a091422192e506060bf455a8e351bea21bc262815d1c6d2ad697284db09c2133c7448e8b1c3a35846fe486fa5ca00ec2d98e351996383c265939f1c721b4c9b94443848a045422183091c89110e1228115022215a42b384e527920ffc25e8d90848b04541228d5f09ca360a122c24525ca35ba122c115099e357a08ac04d022a10bc66d845f08b2091422184dd098a12749728e731a3a3a9c1408d3c888716cc7348d131cf2110c74b449d8b6634447338e771d1e110e2378d29265d09169dc8d731ade13749728d82822b1004088804d03be07342b58caf08b23aa412292e508be551c0758443022a33b46b38d7f156e35aa221ccbd0612339a122c1111d5211641228cbd196a117c6718281156909160888ea908b210040ef81cd022a33b46b38d6f01d609146b5411580a2151c1f9804b03f616ccaba939f0f921f4c3698843115236dc20d85e10a221ad43ce830906060bf408a86e90f6a231c43784e7093a22542218e7326e63852657cd5d195e132c6b78cd91cee16cc018805100de1f243e98843115236dc666846f1d1e116c7334caf9aee39f42d98ccf0fa622a46668cae9abb0fe42b48567097a4b946ae84e31b87360c6c8c2f11bd935766bb8e9f05e6378a6a2c84b0ff5336e66d92e51a8a3a7c26e8e929a8b138c26b8e9899b7336c6a0c4d709963a2266dce8b098a3a4a667ccdd005e55d255bc0e108de197c55b4caf83be073466e8e8b1d3a116c68a8e6b1cfa03ac122404d809a128e2b4856b094532b601885b3264e09d4429c8a90ffa1fc22c2c1db039a0582026c04d199e16cc7368d44894f0ed43af440b82020482026c853094e384c6c885851ac6013418188b0809b0bac17b804d08163572253ce0510a636446b18059094e166c3c781df05e20bf40268d5d064e08ac596c2db05530dac15448538ad615a49f98d4b0ad615a49f9842b1b1e10b459688531162136c2d8803d081220e49748d9700962242429c1111c09) (ReplayFast.packedGroup 6 0x1e841c083df105e20c440c87e90642548c1658bcf06fe05f40c48afd17f253145f65557a7ae2d3aaa8d0fb05d2428a6b6c6991ad955363bc93f0aa8f0bd4851554585ea42b2a9cc6ab0b8d212e031945f26520a92400c801109647ba59fc293167d0cb61968226a8fb292c15c8b3ea7af4f5ca3e9110a7af19849eb548183da52026ffc7131bfd54a60439496aa3b430c33090c0aa17210c20d4edd805e3b72a84c3710142517aa82c37104b5540619f8343178153fe0659170a9eb0ebc5a954efa86629ca4c6cb45056e2cfa4c4c6b70dd11c363d083c90cc226244c6863b056a07a45dd83df0ca6084c418882b17ca2f1c42e86b7113217b405f866101ce11ec2e68cd5113e228c44a87bb0e1a184aa75ca6b05822f5aa74c1d701d14cd69ef9335106952063d2948110694e769ce806ca9bb038c0738ebaa9b707e499e54b780a2239aa5ac6dd253952ce5ef94ad858229ca601c71727f102a60548c02a93f16442c792e30caa032c078549d97e21a645f75497a92e0ae415b8a66a92f2ed41608a62a90b2f84989c2c114e94a865a88a4b0d323f6406f8f30916f4a8498988b6a63b084c70d53138ef2434c13c947d26264c748694bc98d6e55aa05cc6b7179102d605c8003016951f633190f6a8cb0aec5c6546389222f92a2dca4b05822d12a05d3d50af94f8606482a4916f4a84888488d87362d4a333c88d116e199a950d2a127c24c9c330877907ce2f74a0590b1263b0e6c98e8c00a8470e6c600540b969e08dc117833d178e021c1098a7127ff0ad45dd53e1a64e1de495083e721aa430c1ed8bdd27af199487c53b9853e19525e9d3b907360e0c5e953b997960e3c5f053b38d3e1a74601539f838a52b29a4c10505b9349e019804f1962349c03652a1a5424d24993840d276619949cf8665218e4ee476d808b14e24efe0718f54a77338fc41c883b25d21eec66185831b094ece99393b2a6f7173c9bd53b38cca4e7c86a5349a6924a829cfd161263b1e043bc87610ac64c729bdc5e1113e229c970883f25ee101a9a4c665264e2d3a998ce17080d4cbe1a88bdca65b173c2f05327a64e09e413b8f66a64f3d5413d90d4a5d716442c792eaa63b2bf41cc9313a8022f72950d0cd254209e487c52a1a19a1e043bc90f90cc24c4c3ae876125421a942b18bed17fe2bf428a818f21e605547f35313a1f2198486691618ef230048b0839b074e2f7496a8afca2c330045e791610712500c5ee4d17809e20dc420883925c21f4c9748d16a5d70a7c112801904b14aa60508258a5431e043bc875d0ec21a942a385630aba43e4866866104f22bf45fc8bed17fe05c43cf81172541458657e9501180112269a78488822754ac0895139a712547229bc39b0a6d415e3c094daa007081ca4f4f0f84de4d2270ac6c71c2915de2a48576914300dc45047318b6a1cc2661c5ad19853b0601c84069bb71e546ed4eb78a9653a2752c4911e1d3a8ea7a94ee8c1f1e5c3074ea183ce53fa410c55b104121ce289887281570e3c0554e9baa724baa72cce5911e53a5e26c8e2483a704240e94d2983ce34a2105c03704153a562d8940a999b16b46664e938b5a4cb2746c0d125513a162a893e09c6709bc71942198f624cf209cc13904313a0601887f09c3704c470d4d69807e35a273cc6c72a5139d61ca950a9ce30ecca4e4e6f8abe5372466c1e728f90fc61f888cc813707fc04d48358f4a20d26d2c0cb27ad15862b38560801b00346d24e69a2c20a4c89e4e65838a07440774e638b9a173c89c4e598562253272bc95b055e2532728c207040a39361e08e49878e05f41bf4e3f8b6222e271ec661169d38ce04a85f1048538b626d84089c4b16ec2044e158b4a168c09d8029084a1422702c0fd0241380e22880cf090d380636794969bff15649ff4de783e654126edc5151c59371635b83229b5b0ec46d4c2471c8536862bd8bd108f5367e3d387069b3b0bf41808ee69b331e143c0868f27b9364e3908d929b2f073c0e381ae9b2705fc256855f0a8117fe2ff845688fb017c0f0421984320cda061c0c30c8211f26c7cd8f1b23039c0718eb69b1f3c7c06f8fbe841f173c1074d8b9b160bc418491a29b17417417990049b0f361c17982f12095361e8018309232935c66b891af061240226b8c2f305e241da6aed3b1254e089a0e9c1d503a634f6a4482de9a5315342bc45278a26149a67ac2cd061933c633882310c8a08a266bd05721ea0c249414cd387724d92325c64b0b51320e3bc87810eb52cd63d386fe96671ebc71e4445898a137426d84451c892c96592848f166915de28793e310fe15da591c1e7032d149e3cf94e6855339ccac68dc4848b0c2417a8d52822b01340e681d50552334c97282451a263a240028111022a149c0d780051d2606443c5877b0ad62ccc5918e6908b639e4334848f165d149e3c5877b0ad6116422f8e691d2e19a46418e78848b334c972804d0f161dec2b58527048a3444745800508b2117c08a8e671d1e19a473b8c8388de197c63e4245809a13c41228111000a072caa38c831a1d09160268cd309e215a42b588b1022a091422f8c792a8e324424786611d09091645882a919a6149c2008585048a35da293c04d0a4e12fc27885470ad207340ea8cd7165606bc088800519b715b46874cd78a9a335a293d2e50a4d335e2b4856709e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2e734866322920a4c8b3477387324cd2386c189030212ea309c0311d0201443e54241815222dc12092d1011a16442c78231046e0a7c5418259068a366a120c0a9011a22dc0548f1714e21de4120865317760ad4a298bdc8587103421a42418b5622dc0548f1714e208c41068237067616442c7865517ca0a7c1098bc704820a44161820b01be1fd43fc87f725e61eec9748e331dd6172e2f085830c290b0e45b80a91e2e1de42d58237046208342c8858f0caa0a44109945317ba29c419d8be5053e2f1c12092ef1d5a3de47408cad0ff21fdc2c187bb25d2184c2f3872d22c21c32120c0bf052218ec75d92b70fea1fe43fb92f3101a4ba416194dd0482037c7978ee90bc202542c1824284830f347bd8fd5013617842f384790b06172c3d0885910b6090440c877306c20c828afc13d066d3c5e3bc94531e2d4576aed8fd49e2f023478b4cf799ee1fd278bcf1725a22a0c14f82309e2f525c1488231053e3c5a75dc031006e3aea78bc5ab081a57bc6b492b70fea1fec979883f1e2e19848ae8e331f713c5e8af8fbb1e2e037cab34eed97aa0b045344ee99dda0a7c77455ef807e35528b0c38122c1566eacd843aa5df16ac2f88615115622cc97987fd25de4ada8aec40d1a1a4572704c5d11c1157b642e847a94cb2f041608a64a0d741ac17891a49bdf04246f755eb83ca0e84462498dab5e26345a740a9815257a604480ecaacf00dcac79566abcf00dcac780b49da73b4c1788efca93f46b417890749da305c40ba8a929be737cc76a82f11dfd1e5e3cb8ed0a5d702240fc949e833b155c5f6419b833606e40ce4efb80764ada054c0a9116d1e5e1788efa815351f4a2d877901521e5c5a792d12bca4baca8493f1054217143c6878b07c207840a2814908751e5e3cb827504e63a8caedc6651f891e5e3cb80a928b6575caed8b3316a20e0435583af16862d24aeec16f1f13045c9f3479781521714a3e945b0b2616443bc940325aa1e5c5a7827525a209cc12d9395003e0b7c7c482f11e9206ac23447978ef207cc99e94030b8a0a443c6878b0f2e09d49688273057e3a8c7dd92eb054254247b781e11a4e051430d52a196661aaa3cbd36716a61de496a8b430e26292ca0183810d224e045a440a9a8b61de49f895dd0f2e02a45a7479784ea4b4413995e706d63f641798f88815302a4aeb95dd28b60e04a3e86530f021de452595d903c61e5c5a983af0eb62d0c2a3816f2bbe065c9a2888926c11e5ea2d8b3316a20d1c5a086b70f3a0cec34c95df20ba054495086610dce231c44788cc81535774a2d83ad2bce2d3ca2d95dd075a579c1dd83e107020cec1ec85930c762d4c59983470f2e02a2af3c5930b2209d4968827304b63f6400f82f305be3e22af2c27104ea09cc7d655e386aa1aaaaf0c8cf0e6d183e2ac88cd1012183aaefc11716911e5e34c879716860b6c5a086b7059a54cc8d888bf0cc21b9aaeed45b2bb71de4a0055d99496124c5a355d794660afc56b547dab0e51f45a7545ba8ca516c5a740ab8f3202aaaeac4350876146cae9d3f3269e0a92ae8c77928a555360528464916f553404688b6ab9f0af415f8aa4ab9b0af415f8aac979f2e341a08b72916f22dc3bc93f1179d43ae84d82f51fbd2f3e5e790eb2a99572e61582b115a1572652f82bf175d56f62a3846aaa9b22dcaa695bcab8f0afc52b55c5a1f60c047f355c394ba57062478a54ab7b22dc11b95bc95072a0c15e82bf056629eaadfd2c923d619848f455bd979e5194a0295aeab430184113559d828a07829bdd5a12b3943ae0449464a14343ac7f282f5214122de45b808d26f556e6adc90e4ab7705ec0c283c4ab7309ec7ab5587ab0e0afc1598a4ca8cb519415e82bf14a54dee9bd8089116d4dee5e788b727ae561c14885ab1d4656e4206937aab734f5ca3287810f161de41a38e9aa6f756e413d8f5726f63d32adcd0e526f64222adbd0f904f63d72adac55d0eb556bead782bd05662d6245bc8b72b6716442c7940529ff53fc32a55b183120dfaad7cb8d055e2d8aad5c06504494e969a98072865b018419648b7979e22dc9d295aaab5b0d1c96b55ab881a10eaad4c5151549569e28a8a56ab3b425c1328f66a74b56743bc94532749569634e8ac0a74b1034ad2959d27ae561c1f0858f0b8e10d437d815526e64e9442555a5a7ae561c329840d0b8e10d437d815526e64fcc9d2c4fd274a2e72658c5cf1962568e97a85e0ab4309ec1338f4eab3f37cc773559da7ae5194541865304621034acdc4352b33146c9f955978a2a2b02acac51518cd388e34c8e22ab271adc34e8e239c4615f265bc699196d564635b8ddaaa130744a8482a4ab1706240bf83c4ab0f29741588b629bdf0db416f4a839bde2aac1578a82a8cb519452e5585a50e1984944484b8ca61e343c58427269e0064425557f85ea1ba2abec661249155de08b817127cd555eabb9556aaf70b346e25579a4fa198493f55778cca198c83a5557a0b6198482c4bcfa7ae2f3caab808d169d555e11b8b4e979f2f3c0469556aae71e5434c86e8aad7038c7b0555fa6e611aa5e7d3d72abe2f3aab0cf5d01be3b82aafc7792ab3514c5a74bcf916e4f5c5ee95570b1e08c41ab8bff06962f3c5dd8229056a01748b88a70979f0d2c5e38231041a2f7419d878105460a7c5e781e9289e29c25e7c6b717ba) (ReplayFast.packedGroup 6 0x1e043c5878527ba4c8c1028207228d58fe1cc838315e158f61c0838d25522f2ab1dc6a9255558e61e08bd323794aa6169837925520dea426c6b51099580e0eb80eea28f580c19c4b3fa2ca2cfc8a35621ac422f7ab1bce3314e958960e283ea832f156c0cb56098f2a5892a94c5792672222c444876b118622ec37286610e791bbe29796090cae2634a9480ed0ddd58263bc94530ef21bbc0fc83eb2c6e4b549b394db06aa0e0431d8b5116922d4c1a3879d0aaa5822b1bc77928a61de437781f907d6536c1aa9637075e0e04b025637a8a60cec5a88b4915ae2d4c3ce85152c4b079ca59561d82de0e349b65603839e0dfaa77c5f70c7153ae1018207066552ce1d385590d32580c2bc5485aa661c4c1ca92ef919e1ce25f2c08b046d192e327864a8ddf14bc3bc865728fa514c977452f8dde58dc2974bc78f2a1a5c3744325918e22fc42e881708f6525c192452f8a5e02a437788850c9229c40f5865328c62fb45f280bf1316263c9c487790c761e145ff879f0a2a15f4445888710aa11ec209948528a64c74a1d8bdd178e2fd41a08a6ca90b194c324946314e22fb45ff851503d61e7c2be888b1316263c9c487790f0a514c98e8bdd178e0d04536851b17e9419683284c120813bb61d38af294db230ca77869129cd29961ff83fb130a35e44bb452f8dde14bc442c7790f0a5872297c885290a1bbcb1b86ef0c9a194432980a90f0a52cc7769625263a2994297851317b20b04536452f8d6e123c3d1852f058207b41a08a6d1ef2222c46194ef0d221ba2297c3cd091e1e8c3c0863b14ce2f640f580bf1d4a04ac7bc843d1116221c43a88990f8e13e40b5852f093215145ed5485910a1bbca42963729661454a755485910a521437796378192513aa42c7a30dde19343288653015218ec3c294b31dda5894247808d0a364c74a1d937f14ca53ac20984ad0d021adcb1b834103da194c776848f0f021de4a408ddb070252143ae875f08be10eab1bca6717b607ac05f85491b415896b1282c112fa25fc2d4563587fe0fec2815633811608b2b18c20707fe1a342d448858ef2514c377460b868a182c1098884ac5f26444c985a8ac5b1de43c281330a3a1bfc34085068ddf1924377962ba80e516aa77c6bd02561e043c28875103253bab14c2d306f5589e183910aabb30bd485346efa64a1bbaac9c20504064f82a77c4f914521264165868e8ed31a0435646ef8ef207dc99e83470676192459986532bb22d24a7785150f3e292c5a081eb2b251bae37787690dd5589647c88f70b515766aec9462a9df53bc5ff562396ba0abc5c3562194e60ad45de561f869608a2b0ec3570a3e1c1ab0dc17f035d58660468236ac0f1a643cf9606ac2f079c51e56158aba150a063c0c7084d4e1e46781b9270d584e34f9611822e13aab07cb650562297ab06c69d0d322e82b05c69d293958265a08b430d6e1c4ca9988cf272502e644588c30d3a1ba4b0180b8ac0f580c2ba560596a22d2456b811727ce05bc5a156039116222446188bb0dd21dac9c94ebb8a123aec2815601813a0962a22cb5316ce0abc5c845258d6e14920cbc739288a065a610c6990d3e3082a57d4af0e7533c607880c719e1542646188bb0d325422affcb65055e2e3aa08c39b26694deea1e9410a5a34b449bd55fd8aaa2a92afdcbbf056a2f828a8c23b059a4542afcc01f0036035aafbc6290cd933ee67d8a4b149a0abc5294cfb99f60aec1588b58abb704f419c40a9815219b431480a8a81b2d9c1588a60a5d752bc39e47bd8f3e1a64a7d40a98f7a4baca0687790f7a514c05486092bb618c45d855db8ef2514c0fb933d16662ebc34c947d0ca60fac1c083470c7657dc57392d50f2a2dcc5bf86b72bb557de34c879529f656ceaf08a5c8c1f0e8c307540d8ef21ef4a29940ca9f7156446683a729f55036a0692eb0f7950363de80a90c121de431d95b32bae500c96a936703e60e0499e95f7057e294453087a316660d1c1e587132a8e293c34c86b7281a1cdaafbc7bd0ef256ccaeb81f3267a02a49b392d50b82164cafb83470222577e16d8eeaab6751f432987bd0152577c15f95b30746123c59995470c622984307c6990c1d577e05486312bbe57de3de877903ee4cf459995470152170c2e085ab16a657dc34c8ff32bde410aafbc5c31ae957d60aa843aabe73fcc1398f4aabe33d2c1798f36abc312445ca55db8e2654ccaf053e5a7ca15eaae4c4952b9157561a48700a13342641328f68a8c7518c53855c9891e29a2ad9ca55057e2d1aaa3d5c929dd53fe3cf8bae9dd7362c3328d719ae23baca7f91129b17362c87d95471fcd567e6f9959eaa131cdc3b586e8a9ff0bd418490aaa9bb0acc15f8a84a92f2004704541d8f3215542bc540584e209dc7b04e338ab20e8499a47bd9c66516c04487bca7ff09cc7df52ef9506525a75dc137097538ce04687bd9d7638cca02945a8f731ef43dc51618a8614f40c193a0a2932a4415d8c34a1431e94a0e88349ff714542aa86e90e7a22ec4604f798f4615f278bc7a30ae93bae6b88fee9b0f361c8504ee99ff609847f94ebb9c6602a411885c30b1e0a7c32995d49c6738cc734ca83292e29c472fd3ff17b938ce2c8858f29fd366e1d18b1c995b54240f04241a73a3342054c0a90482022cad94bbb902e22fca7348b78062397a42dc10903c1)) (q (ReplayFast.packedGroup 6 0x814145489b87320e0c58a484b90960adc1cc839b1619212e1cc839b167906f63c687810f161de4a2e405f8ef202e40de95e900be212c32494650dde07dc1f5933d028a05445b0889a91831454063489b8ef202e4324946507d602a496894ef26ce1d543b980c70d3a045caf9484b837a57a405c95870c8633ec0fb877907d6017c99e8145155a0574b07808300f2212c05480b92b0e190c322878526fe58c4b1a877919f607dc968933d068e0fac3c0889b27ba12c434080290c565834add88c106fe29b244dce5912a1212e02f81bd2bd202e4ac3864319f607dc3bc83eb267a0514556815d25a2583cac3889b0a2618ac355960d1181017e3bc81bd2bd202e402f864928ca07dc1f586ef0152318c59f94ef0eaa10e463180b90c921de4a3281f7267a0d1c1f5865125ae212c0998b61018e1a7428a88c0967f06f4af4805f017219243778c630ef251940fb83eb25a24b3c5b08133167e14440634c63817219243bc946503ee4cf405483eb02aa0524063869d16c24b44a7793670eaa57cc08b877296c31e343c5829f054232b259fcba5057e2962556c78d0f1653c4b00932880bf02e40de95e92b0e33ec0fb805f0a3604cc0b0878526fe040c05486430c8a58c43bc933d068e583c336843b008a048431592d50d565834a7888c114db14545bd8b5d22a22db2460cfd304ca459202fd5e9017206f4b07889b0d6a1de467d81f707d6561c32286470f1a1e2c4608439084e003c00d812f00be05840f0819f024123060de95e90172561c3368cfb03ee1de499e83eb0c8a191c3c6878b0292230421a85290032017c0f0862b2b1617fc23181a30ac923063bc95e9037a33ec0fb933d0292055428686090172561c19d83eb0702583c3c6878b14da0784315958b281a58343ca9573118222ec39b871114b60ac45b04a6dac1e561c0e8845f035e18ac536960928192aa6084836d05b129b656c82b11465226e52c82b116bd21661668a288a5310d421d851b084d0c9628d943a837b02e4556877928a6510c5418785263a06f415d82bd15a22a44acb8341057a0e5c41a882f11860aec35b879f2b4a1ba20dec0a901722ab43bc94532886397c5418c7127121e1498e865305222cfc15f95cd15462a2c0de85152b9d06f619f86b7079a123c3cf82bf0f0218ec1928a6d10b2222c44d8f791e2e06f40f3854708f228f421e852928722aa2192c33f0d6e123c3cf863b064a1ba434e95ce967f02e4556877928a6510c5418785263a31d48a48aab2b2a0cfc35b879f0ca6318c59f888b11861ba434e8c66a8bb4ec41144ffb8a2a307a678c51b26812ab6a2e86490ef2514c05c8cf1155a58641a5833b0c921de4a2980b929e60d2c19d877928a602e415882af155e2a2c1d286990d6e1e7c3368aa50c123fea678cbe50ef219240fa834b19e153cea7982bb03da571aa79ca7b18363014a798c12ab8f2a1c53b959114fd4c36289812b261904f609e9631067155660e8837eaa8f071cb0152d3a5a61cea556caad150a0aec60c4aad85620abc5564c03980634a2678c08b19e14c362a68171261954061ff950d144553ce0f59590a9e3180412b548f80320344a2f541184ea09cc7a45387a9e653c2959c557170d0c96463888f0afa06f40dd8324a28f340441a4e5f9cbe246415d89ee9cbf0af415f890698e331c44f882bb123531c615e82bf12112f2e4b482bd12b921361028203040e31c23b9d5d715cd1bbeaa38bae8a5f2ec415f8a60818f571c5ce40b98172221437786450c8602e429780a9166633ec3b981f50c8a191c28f8089087203c4b1680c684472174418413983ca0e641ef40b98a5e02e409c95e92c4104e605c82230a2a04e23b9c94f0b52395c4b845258a364dfa09cc1390dde02e411186450c8602a43c2852506760d0ca8094eb289a25fc16585a905a61a0c9548bcb0d3a2f845e985550e264e4c9c393388a4b149437780b9044604e405487732822517429794432bf51dce34e877317821adca2e884c967f07ac248857c909b2f846ed81eb2886299a3b9c97d0c8a190c4bf85a90f0a04c41a583350d060b4c95496388a4b02e429795e919f504e637780b9044614bc05487730c8a190c3c087850a4a0cec1a19501289a53ac09c897f15e6386c2d4963d25663e240b78bca8a4b1a743cf87810ef2213459f852515de2bcc58086b70dd2231c464888f10664f7c41a85470702523a292c69d0f3e155c29293d2967f213434e86450c861e043c281310696386c19a94eb02720b2c59f8e5f12562bcc2d491470d064acc1df91bc9cbf1a743cf8557022e4f4cb22888b12fe20542d4963d06192cfe1e386ab17c22c041cc91bc8ee72cfc3b94525ac8a222c2928bc08ee72b5c5a285570ee52cfe1a18b44909b5044b048af2844714bc5a494432c8102e6377952716a21bbc72f851501721bbc0fb8779267a14bc32192d504ae4d9c355960b2a4e19141a38223167e0cec31d960b16a6146c42640b98dde397c3bc81f707d60e0499e83470676549c56b879f0a2a155cb0293d3075e02e272fd52716911bbe377852f0ef255644c68e5f288629c2a08c5552821591e28a85572c8b0d0c3b9484d8f2a2d0c5a583cb0e262132b21c59b0b3e1952b20cbd7176e0ad453555fbabf629d2954c5630c56320a8a3d63f0702190c3c092a9228e0e6449551478f1a) (q (ReplayFast.packedGroup 6 0x17d626684e51fd1026e2fa87f3013522de2d988b68ccf1e8c333857a8bab17549dc427d84fa3dea894cb4516a20d045a04d279e1244a48e58d2724010a0e1378283211959de0f681e715bd59d626284d72521418626e84d509864182572c54915c959ce1028288ace313048815019a022408c2669018acdf16dc2d89110acdb16cc2dc85bf24bd59ae2ea8224acd359a427284cf23e559a68e684d12385599e33b86791ded5996b328ec71d9a133476a5665acca13942678f2aaccb3c642688f12acc7133c881563da1ba3f8c26890e696b70abc5ad495392d2254c15b895c979f2f3c5d7533f88fe4cfab10d2db02cd4e9626084d91e5522e645c8033274930d63468c34ab6f00ec76355678b6e05a2a59d5b704ea3f1413995b6a8774b4405c53ab9f5a456413590d4a7171e343c58107820e12da591c1710a9a2c8a969c26b2acd3fee35a84f69c3709241454cbb848e05f41d8837c984b091c1d982889503040c347421b919a4e2ca374127a5a6017c31792d30ef2514ca21805f0f0a086c093834b289a2a0431b81eb254a31dc34c808d182a597c1a19620982b17046574127a5a6017c31b94430ef2514c53b92a51502086c19f81eb0d6e4b4c2fb878518ee5644612850d0a263fec60a85d3024e1952612cc7703d6388c612849518cd2a06a21877928a6086c969805f1502598a10dd4430ef2514c4d892d30bee017c3c28cbb0696386ca2682d329d6086a7fdc50d0a2650ec60a4cbb80be510c3bc945313623fec53b92a527564b4c31b833f03d631dcac88cba9ff71e04a5983b1040a537a65dcc771ff632ea9d5d4430ef2514cb1e89b125a6017ca5993ab2cc718dc6365661902a33d2b2fcf0b01be3e72711c79f1c45593e2aa958aabe70234a3055ed8d32565e3cf85132816149a969d5ed113537060e781d7014e4b6a425cc7710960e9cacb4a6da9d20a2a44dd4430ef2514c952805f25a629b4b2795f328861de4a2992a525a629b444d95971b8205bc1c68f891975226e15a82c111363034584816f1f12307ab27c77928a607ac63b8c252c4337041c787132cba32ee65d8c66a9d31e343c5860104ba53a404e81e0abfb0f2c35b833f059a237c40e88272b533714a79c1bf06cd30960f582b505820e6c60687132cba307a536c77928a6510c4d8805f14da52ccb2f8c24a9671e043c5878503de05f41d894df035a0dec126811f023a519c96d94f329c13096969805f0f0a3094a59944d2a530a2c1b5828ea9671e143bc945328864a9463b8ffb03d61e0453b833f296614342898c15011a4f149bf812726ee4c5c32a860106fd30963bc945328864a949698c771ff607ac02f833b296614342898c15278a30927fdc2b505820d0c5848ffb2c1131deb1082c118ed4b4ea21877928a6017ca948a8118da57cca21877928a64b4c952964f02de0e347c48ac69503510c3bc945325a64a941c787132b5257f43bc945325a659843cf863b0f0a54cc35a86b7150229dca26936b0a364c3ab30c713071e1e7c3bc94530c760d2c53b86b72a6657f646795fd272556a63bc945325a61c4c1c781ed2cba2b1aa94d4430ef2514c4d8805f14da1e343c0878b0f0a598463693ab03de05f41d894df035a0dec126811f023a4b6ca3381e129e701740698e1b2c860b729d5d2a50d321e7ca79964f0ab20e9c9d58aab2a524a94ad493ab8ab24eacb22566180be597e1d9828eac9f593c522565d8d2e14542aa9338a5a74b4c54e565b90124e4a680cd012ae559667c980df1e05595e1028286acab0e9c5575653a6d635e2b28c053042157ce1de87810ef2158caf9421b843618d42d4564fab4a28f2969d2b5152d450e969946e980b450c2d44a77980a29dab26c38d071e2c823f1c7e31151592e3328663253d592634c879503d20d0ca9a8d0129cd58f6a6b88faac730c0c82e560f9976583c633562198ee0ad4616560f856a307ab05d1e90db647b2b02d1e525021b7493e5603811a08c2afdc1ed0af931b66368aae8c6718cc2d44c0791761cd2602cc050582301aaf9c6370ec152ce3cf9597296631daaf6d45100bd571e28d8126ab4b0adc51b4c35821a12ea602cc0518691cbe44c872f0dc9565e58e959585722c0a63bcc770572306a545c5bf2bdd29de5458a771521301615c8c04ab171e646d055798d321a74562555387360e6452454d792320adc4834c07856a301a53bc2b714ed31b654382b715a52a9e60a8a81954e2a0260acc1505720ad46364c258a26145461282b9056a319a612c63b0f0a3054a1d8413083a195430082890702304c1608835183a20c405f84912bd9305660a82c118494eae28a8ac794fe2a9415b8ac0954f2a9c15b8ac6a54b535c9528c75056a30aa952d2a527555516aa9806ea9e707b4b0b4a8f8d6a2a3a638d24524fe31c48795055a1e641541849280a95f3fac01b8f44a21b1564a57485b8f1a1e2c082885aa0e341c488682f1235153c612680a6a9d3028459f54b78f420f7aa2ed1a305d643eaa06d0cd22f60bcc91153298ba6109a910d2210cc2487a8b2d5451fe13c968b286650cc23c928b2cf230cc63cba8a8c68305b945260658486a0d7226c625838d16393c5e179900a9cbf173466a4cad8b6e52da638c5b92bdd318eabc86650cc64a625b0d06b220d2cfe300825c96330e0c1cc839b16312ab60e394e894db) (ReplayFast.packedGroup 6 0x9060168240a30b171435744bb8d0214ec25d4fff85e60c141848ffea01b403417883032309403681a82eb2019483691784e52419503e28f87d6a6b71b14b53530d8a221bb2975c3512a254b4e3d796e6a51b594c99052698b22167c357526594c20b045c84b139632593458952598d021aba787c3b907d53a8616691688e770454b5846bb8ad252321b2c0c927210c7e166888b110e206440f836706ca06fc11c831f041a0a9a35cc81f0ab21c4c0b7946f072a54cc39d935b1d421ae435d8f0ea47308e41b2506583e65bd280cc0fd0242050ca074e9fa9960dec39186ae9d3b0104b674e8b803e006416f82d926d6166c98792ff084d13b62bc84ed10d721ac4444e7d8f3e4c32735c7b107cd394e24888cc9c730ee4b664de3875e0faa6e2c0c927c24bec0f086512b4136f62c7859b0d5d35de1c781249a7f2ec45c88aeb056e0e1c5b3824717053456b34901899ef118cb4b846a99eb06ac1474cdda13e463c178904294d3198c995450180b6526c28081e0915f130426c8fca8cb3196491c42ad840a0ab2411d30f25ad205e36283349027526c0d647d7811a05923dbc5b90f6e082a3e1c0411c0a068498a447388e641b492c84cf251911ce83284db098a494a1f9c3f31aed090606f824087e734543eb8e3907e639ac22d8e9d04161fe43dd958d1b7a17c42dc88230c2a198c73e43f387e616cc04c43f39a2a025c2398cdd0fae38e401b882303f64adc00288170ff610ac72983f3000a204c3e1805302291f5e68a8037104616fc95b87fb107e10243eb8e9f25ca3a2c26780048faf13942668d3f26aa3a2a239cd15006e208c06f88af1cd6025c05984730fad22beac68dbd25a616fc2dc8e3908b63a72239c5690ad6013c0288472905b11bc534482384e6345240bc3091d3d204e07c80f71bc6559474547e38f360d0c462882f2a1220b23efc79925d5196693484cd24c912a633b84a88617060c087417399ee4ada092c33f059a1adc38987950d32205c40988bf119e33d418595730dce1ce439b803b09ae16b409288231cea0d9c1b281730be209b4afe8659023622bc3ef40b1807602c2092c6990e261e54166833f102e233c39b87390d6e22fc37385ad102633d4ab9830b007620641908dc50b9e0494afe865909ae156408d87e30bc156a63d8866a902f205c40f95a8a98b598441154478ab2079c99c53e38aa25314a2393e2adfb1b0c28156fb87ae19443c856f99d5e3af41798eaaadef4f7433856e3808204820c3c1872dc55bd61db9486ade704ccb78c1ef02c105d60ba8738addf1eb43d486a6addb07e41f256eb889a1efab74c18928aa12e4394837aadcf0d541f353d18d8614649e856e187fa5b822fdc3fd0b8217eab72c41d2b8e1e1424256e3830600a2b70c44f0b515b7e24284870f0a075c28556dd8e3a15122c6c485090e1e042c6545583125152b6dc55d0a795b6639087250b515b5e32392f8adab032c24548618f5219ba2fdc5fb0b51211e430884690bf217c42856d38f5a1b0c37f461990861862225c84f08955b462c1889080db01b43e98864ad9f040c0144c0587f2103460256818ac65a02b66c7ab07cd112e2f7844a9aa3013c6a841ff8a3a5a6204dc1ff013542860f690a0ad970f543628790ad931924b3d5099815219c27bed09904e609847be52a7a54e08a284fd09f06120bcc80056c78d96142284fcfe305ea427ab5ac64925b25ad415356c5a9120b6ab61d6c314221a7451856c38d3e1a6450756c1854e4bec0688226ad7f0064066822725b15af634486850f215aee36387910d12142ab5cc4c921b95ade26690fead6b033412d56b390c220eab58c67f0cfa1e42b57c1e3075202b40cc56ad8e3e0dfab55c7110a9e1cd2653c7990aaa1a7c3898ca70ae92c8e1d08b228c671b0435f85a88c47188c31956a98f5a4fec35f86a30e015a9e1a7943ead4b1b1498e47198e3a1c643bf8519166a1a9475d84230e355a7e3d1969ead471e9c3ad56a1883a5362b4fc1eb092a15f2b4ecf3305ea3d42b4dc6a316695a66361850880e712cc2a2407180e600040385693ad262d8c52e82b517192b1eb078ac6ad2f17ec22b568b8bae1e42b06d60d2d155a569bc81aead275a4c16082b714995a4e5ac82b914a55a462b0871d19ca1d6ab47c11f023a0f5c9fa81e102f6519ab46d52b00524fd402c82aaad172e7c34f8bb2ad132e3c52f82c1175d0ab610182acad0f0d2c9614c49871e0e6c62456858262057a134c5c104d218e2ae7d6852b9e0b0415d8becad0b5a145524bff95a20aec5ff568595820af453555cf97ae573c63347f38fe6498263acbdf2b9a31d2b41c58f0b3218e2b40c3bd0c6e1d8a768c1e3075202b476854f38bf218e2191c82f1056206440f94f3064559fe3c087750cdd59f60988338822b045404c567b8f5a19c2120c0510cc216b4120567995be2e441ca8b789ef70a7c7bd4ae58aae2b92716c02f1c5959be2d88ec090e7152443945d58c021752b31c5bf2cdd559e30495669d2f00cc74b420b8b72082a8afc6cf22bd56ae2ed95aa9cf304dc73c4e6f8e4a39baa65c3b529954ee63cf8578a75709e49d54283942e287c24d8a0c84f309e41418f5504da3dc2141c281050504f609e930ea527237489884db0982419a58dcb1b0a9a31927bdc0592cd51fce94984cf20ed17d62fa96631fe5)))) (q (q (ReplayFast.packedGroup 6 0x441c36e910a9ba352d494c4695a38a47e485e96630d2933ce044842d0cda016c1fd8cf30006004c00f80252a2607dc59992db267a058c3bb87ab28ce50fc3558dd107561dcc7088b7314ba2ebc5d88b9d03c60cfcac84e1190ce50cc52f4dd18cda12a44338a5f15d22ecc5c08d3f892a02aa679ccf30eee4fc2679d3f100b6176c40895ab07a20fec3bc87ab19e6004400f80cd0226544c0fb95db2b760782679c42d010631d25ffc04127ae2ffcadf4c7580b6176c40892d72b56080c1fd8029026a07dc9ab816297ff0bf4aab486798c656fc37194ed0dbe198c943486383de5a3c0b1485798ea2ffcae694ac907752c441d902509b240d241dc4db09ba484a308d06b175e2b9c5d595771739162615592fd0f0a4dfc9944573a0d62e945c68a5d15ce2dfc5d58b9d03d24f8a29dc2c1170d14861d38c4e897734fc58983a12cf112ae958922089532ec45bf8baf1aee2dca225cb5f05722962164cb650572297a111c5150a1e2e9a108d1c30986473207ac0f520da136483c40f589b6139494e40c3915e3f242668fd28123000c215842d018603d404884bb1d81024607a8091080e00f40008f61098208440818f328423420c7f485cf02021784852889f25c2084418a8151217503d607a90e521b6437c83f85cf0bc2227c45388a310ce1f6c3dd8f5701c609ec05a8d851d26185c2b6850f031a162486c872d21c21594290853b09564372061c003003e03d4215842d0826112c11180e30c22439486f907f04f6173c2f0889f114e22a445188670fb6218c40787bb016a125c16482c51b0a3a4c30b85590ae611b41d080c30bd217b486c90e110ae115c45d85210a761ce425490dc8c23100c25dce7f10724224974932c8897436c84084030b9e385a111c42b085a02442018f56812320e441d92e90f7617842f385830b9e1b4c84290890db61844845872d0d55000e04882230b6233cc3328e110d2a39fc7b684030122088c7088e7f0b621a546e884d31ec6088c6e884d909b613046798e11012216c433286951cfe3db49ae80031e9a3da47af8f330b9e12eca9f85e11eb61484225889e9edb20e497485e10b9e3d32708c09119e6199411185b11c2242242e785e1114e20fc7608f669c2302446798665044616c4686884110721ff497484750bc2173c7b74cf39ba2024411185b11eda43e489f803f0b9e33cc2f08e112b7e3dcc42087fd08ea45727b9c5b10812136c0a8905a99e7229c41f8cf29edb16c433087ff2102173c2f088a7107e3b047ae4dd18122088c2d8842d18c63db493f90f32e1609d401f8dd09edb10b404882231eda44248a285cf16c63f427b6c5b1085a1a547b08e7f8cc216c413d97091d8138ee2eb86c3084d33ce2d88ec11f89088e048842b044644d492485cf1f7643945b1c8910c2b520c23a4243913e22a497087fd25ee4ada111c223048609ec2158f568487088c04886610b5a10ac30a85cf0bc2228c3dd8243040a436c5b18e9321b1090e0488661044618542d685cf0bc2227c97992e1048610ac8474243852617c4107800904852d8e215805b07f633cc84780a50f97020c0144615885641fa111c3fb00b610ac04882750b5a088c23a92b71eda3ecc01585cf1122227c45192e10f764bdc74982931f625c8c7b942238cc216b404ac7f92e0e1fda048c42b08260254b368ea32bde491c8998e3b24be3ee40718663012200dc10595e70ff61fe46ca8863101a1eec24b82c50592185c06182232bd50256215842d0c2a55a4a8b910101322d8c631908708ca029405187cb012a491c73f84db262a555a04ac66301c6497c8b382650129421e7ea86631f852d8e3368465014a421c0468b62a10f42541499086aa2f18542159517220155a630a9727019a4406336842b085a016c1fd90e3220e4f5c75184c109b613648808fef22261a040208e9d040a165c4c5956905115c9e30a842b085a016c1fd82ab054a081487191071d46130426d80b922023fbc1248e9cae4b0ee4a3c5705ae0a49f230ac66d0856016c1fd90e327ae4444b31840310761eec751861519e65c942f7909500fe5c8c8775725a1ee016c1fd861519e617bc84a90ef040a02940148f65010a038c52e5723840a02940145721884e166422b571f8d86141a049c3fb054e505c15280930f0a4ca4b8a93f4ae3b1eb4b7b571b86aa516a96cc2ab25b25c6605494ee8b0317f42c05717850a533a855cfef05da42aa049c59f01255c561fd8423026e141c25885a8ae2700e42d885cf26615c463d48670ae1f430436d90c48bf71a042fd570d94a60d04527570ba4fa4cb489d5709907220ecb83d2e90f76172ab82c0e31f9d5c0e3bb87850ce15c0631682888fab016c1fd81ef1025160633a8257013a0aaa04ac039012a02cc3ea87dd25e621041218581080d5bfead592d7282e4c849f956f5a3ca19948fb56e78c8e4ca2b6bc02903de519ca7256cf81920aaab53c0cb2dad59a609986c30a3a141ab30c1e70a9a15eab29c62b0f52162aaedc1312b4154261c08271264d523605c866a87bb1b3caed40e58eea0f8c3a780e486333374873431783ee5a1214cc24f0e4e0dfa049c24b2611024610587f9101a1fec3ed87f525c216e401b827b01c6198caf380b3058a0b243db80090122024c14c81e507ba160c2f68211062e0c649ec546f8b9e3842411c82327e5) (q (ReplayFast.packedGroup 6 0x170492c4611a0de3fac1799006826b0bfc17b922881cb000c96b95ab040610ac21680830c224d341a38151069e039409a8247050a1f5431786370d5614e67758538826b03941fd805b026a080c04180290bb656ac001842d282e208c9f984b18962204631a86250b51039696b8611069e055c0a88347269a0fec02d81350406020c01485db2bb62044ad5808928da000ca2d805f0ce2209ca0c81d101ca204c2158135011210b4ad5800328da016c2ed88112bb60fec1018083005218440ab8827282e208c9f984af25ae0d3c02f834728b619c43d4856519ed209e14e94990ce918462ed95db25ae0224101800307f61844b7f83350bfa3dec3bb86c90b5219c431a93f128b518461fd805b085a080c2ed95ab2bb604d4041802925ae000c08082d5021a0b440b188230392289431a85728a7341ac41d8b9c8a0355ac87944898eee4cf209ac5db00b6576cad580cd003e204496b946d085a04d497d8251014a028441382df091207840ab9320826b0fec00182032b56176c21687850bee04d4280863527111406ad5865327e610b441183fb0406176c3c2864900b64b5c00895db019a2044a3686810d1a58b4256944d0a7205440ab850103c206147758610904f1b240668251014a028474581e102ae51322b9d3890b5217f497d453980b6176c40892d72b56080c21683fb07a2020c0fb95db068e058c431933d0eee31d40668e0489530aec5c742998eea1a3a121c5f70bfa509209ac7790c92017c05494ef1ee61bfa058c7990ab2450a04ad0cf04e63e9a048d2ff1045000e044842b000610b4438813502a221e2001c13502a2000c3368135012208ac4388b4f0ae610ac232866d0456297421e95e1083a194c06a941728622e94a24823917562dfc0bb8717012a220c29c849b173902565bf882706d20e041474091800621c42b9829108563ec404a809122223fbc871803d26ba210440782c501c63d9204ac2912bde025481f803b256e1fe440682c501c63ee204ad5ef0162025495b800100763fd42e795a3041d02c689a80b12081000e43881350856000c1158f6d048502c62e780b0848721c42b9829108563ec414c95ef225e491c2e782430bc10a662158fb1012243da001c871026a10ac2168151000621e42544003945204d402d8003002605140ab857307ae3f44336842b07f608342ed934d1a8622f4197834728b60a3c1458299053a3dec0f0949b078611ac3a387510f2112a65148bcf10e215cc09a833b0cda10ac2098b1714ba2d3c5ca828f051602fc1c0824709522e340f494b71062217423b843d08c912a61a384a8979f04d40a888710cda10ac2168879175d28a609a815110e20cec336842b085a2ccca2d828f070221e45c695bd214122fe87b919f05e24162001c0030bb604d46a185731fa219b402d83fb01060d1c0148e1b28b50a661fd8181048e309414c944b2a7216a2254c4a92e4a0d6243ccfb127ae318c70b955709b654b2438d4b3011202342b981350cda51941a392d7162e21c415f95c090e315cc3368b172b6515ce3368573103b023404495868ae715cc9eb842b1cfd15ce09a833b08563ec4336842d0826023404481512d26561c52e834716662dcc5d7879f0d6e226c2b98bcf172a10745d2812b09f621e4438881d117e55fc5144bcf892231c244dc5151739219e1fd841d01ae4d2a34aca45056a2c222b9cfeb2bde40ea1eec3dd021a4c3a09ac08d085a15cc20e869510464b5c990810d2b5604d46798fd10cda016c1fd936b10ce01fc0148e1b04a2017ca124867a8b6091c14546958ae604d4679866d085610b48af80892d12219c5e78b9d0a2a1a52433cb752b7d15ce09a8cf30cda016c2b993290ca6226c40b4573811215cc5ff8003003e004c117813519e63f44336842d00b60feca2d96892d262c5c15582a725b6109cb9081d10392091c2c7859b0bae058ca2b8e9d0d5a219c254855d1dc915ce5ff8003003e004c117813519e63f44336842d00b60fec84184270b1e166c2eb945701124b6ca2d96892d260aac15381d10392077c123816310c63a74356886709525b742b95083962e4be4065969297ff4fcc5ff92ff011a56aa5ffc13519e619b4215842d011a2ffc6318695175e0d0c5c64bffa7e60234ad59417014a12045ff507f8eae11aa5ffc05b0bb62044a3681351fa219b41fd907f27ae56fc5ff802905fa555c0a580fca0ff2ebc5d28511173904d6046842d0e0a41fc10681151f924b5cad585db19e63f44336805b07f6022404195db27da516c43181130202058c0e48134a0ff3f4421683fb0006004c00f907f25b607bc08e8162a0ff41fc0e481df03ae000c00f822f085a4e0c3828cf31fa219b402d83fb0112058cb498e9d162e59a4213858f0b36175c84196faa0ff04d47e8c203004a000a09ac42d1f9202347e8907f210e176c09a5087885a3f240468cf30cda0aac40bc0892d2504de09b971e826b016c408842d1f9233cc33683fb2b564b5c97d8605026a51242168fc927065b2c3d383c3051d04d6a2d825b00fe400c09a8816a10b1c1c841c7a70d5d41fe21584649fa310ac1fd8011003e000c2ed95ab11c6553497d4fc98f0a1de43834fb1acda598c87285ad21c53dce35186a50b5133ce0468cf29edf0edc9c74f6da7ae39feb3695ef1c2f385c332957c9c2f491c331925e9c23) (ReplayFast.packedGroup 6 0x10fc484848d13ca0fe41fe849110aa11840f586090c5e18ac4bf89f90f322ffc44488bb01ca24dc52a89ed0a96199a072c55901c92ffe466950717fd215624689e5121210fc24881eb0a8e23ac304862f0c5625fc4fc87990af6222445d80e5126e157c4f68667874a2a4a072c1eb0f3215ec444934507fa0ffc1d496af1da203940b589ed0e1615120cbc1170d3e065a21fc9f11212257424689e50c7a124c0f587a3087e24dc42a89f9119a221c4449345117623ac30483a70cce3adc4f648eb87f20ff4232485593e20afc4bf83f907fa1a4e31b84648ccf0a441f783fd07fe51544e889e90e261ae4b2e89bd2d4a27d221fc48d13ca27c415f897f0f4607ac31e8493017e23ac1f783f907fa119423186090c6e151c2af89f90af6368433389ed13d2221c44485cd0e22215445d8735286e1a4c34b85af087e534a674c3fb07fe04cc28d850498eb0fe41fd843498e30ff41ff871d2db531762af8a54891b194c2464c2593a21c44a2a89ec97ff27b452a8936891b0fec1fe80d509192f3e1fc83ff2516495c2669296963f191c2424a5582fe2c7a3b2c3fb07fa02f405f876494534ae4a01498d8c12118245ec3f907fa118a44dc9c11af228223b2c9fd0eca26a2441c305214d21e63888e850f2a1a5c43e92ee90e31a2425a48678a325b4a41dc34f294d205e96b8b168fab07bca7047cb83ee1ec436bc3472679188e0f7961a8bf30e24b2e45f7a3da43ec17b92228b13198c10d4539a1ce473417e90428a0340cc86a8309246912ee25d8305201912ee25d8ff305de3f7225dc2ed060e42ba254d6b3092d112e1d88ff886330d1c9ed42d7a62a06ba121c18529e107a656e8aeb1aee2b6a085c1e70a9a4f92072c55903ce3172049d09f0631016e5998cfa8007000c16b842d01261eb433887850dfe17042fb83fb0c56016cb73864501ca58b42d440e58b4a1aba049c00301260394254887881cb0b5c5998003012610b416b805b01ca2c5c71d8b350e7e1704b4d87a707f60224a2d81e90c464e2467496fa81270b5c07284a90a02090c04992651761024e07284a905ae140412181e928b6000c216805b07f6020c049828504925b5c0854093962e38ec15385f9012507a651489668217039416b8501048612a49ad808300b62c5c71d945b000610ac21683fb040a092496d8029021607240ef81e902a24d5c6de870482170f5c02d85890556042c3c58fc902ae07820f4d45b048e0a1411c82051c760f5c1fd81c903be0a840b1833b097607a4213844b2cd21be498b853883d3163c2cd82db0d5e3bac52e8b8d0f3607a441d83df1056207ca3882c114ad090e001842d0192090c96c82ab117a1e142fcc7790b821bfa280c81709532ccc16b444b8dfe112c3c885c12d625b64395444b8bee17e43c842d78112020c07282d7089610ac21684a914ba2ebc44d97051f7e49142d88039271a5c2a254c0e505ae112c52e8baf085610b424880e3172a107458b8ba52b0e144c7db8a8b0a01112e00180e50896182421683fb0c5e57dc315861f00be19c4a35877719f62c5ca958be72e2a12a45298a4b14c229641cf81ed0a261f8a258ce33146512a62548b53168a2d2c289964889530aec5c28b890922144c9ff85008897297c317805f16a251ac25443dd92b623cc15a895085af02241ee865701ca000c30484b1059251f43ce87cb05ae0e041d583b7089629345308a51146618fc34c8713024a15643de80b1288e293ca42866505261b5c1a3912688970ae45b38b571bfe2b6216bc7cb0cae12c4a3e82c907ba0f44001860900b61f541f583e50676020c1a382d7057225445b38b5503d6125434c8d772b2e1ef45ab844b15b24aec43342d78006195c258947d07ba0f4416487d507d61dec1f28145068e020c3ba87cb00b60fec4798a61149e35dc52892bb005206040f0837b01ae0b5c20f88108fab07dc1ee47cb8cae12c4a3e8637000512c61ee80e5000612c43d5972500be0aac15381c91bc61602258c0e507ba195c02d87cb0a5e2d4c3ea84b08f97039458b865708261f2c52f8ab9172e18f405f81eb2b1615545cf47cb87ba039402d87cb0fab0d1c43847cb81ca2c5c21686570006104c258805f25b20a9c05d85fd0c7217043e582bf018e295428a8697091e4a023e5ca4b168e2d240f584950c7a593a258c05b07f610b400180e507ba1f2c211808303ee04cc258815107ca4cf41428779054d12c62588285054e1e1428393171dd61a04a3a44b187d61ddc3bc85072a5612c408947cb81ca2c5c1ee86570006016c994842705560a9c2cd96830392091c14283e502a20d1ca3a95de87bb195c0728003085a016c1fd8bcf17fe2c5c4418c252d124994514898d10e21f2c1248247050a020c0a880290faa0f7434c84bb084e166ca3a92230cca48ca3e5c05b162e10b41fd82a5054e033499483dd0f9526361ac8657184a03945ff888304be10ac4c6866516ea472454590c0984b039432b8bff1106000c121863511792ffe32b8816979f195c40b865701ca000c31b88829453256c16088f2931b195cb448003085610b45ba96f5217247048f485b32a5a134c36d91e72a9647b245ecb17085a016c1fd807f2b264f840648249055600a43c297152651220ea2d805f2d9d21e631b898c827b108c367813c90e32c5c8af9329084e0aac2eb94c09047))) (q (ReplayFast.packedGroup 6 0xffc37485270d6e1f924cdc3fb07fe266c6bc89aa94270fec1ff86b50d6e38ea502cc07111127e69b3801c93eb1eac78749f1898a493a4f6c4bf207127ae11382aa8423084426c84c123e527a60f781ad13cb073c0b149d186ae503a3b2c0bb0ec9272e147828b075609724d8c2c1057203944d549a3891a26a24cbc50d129d25fe50b935f122525ee4eb945514251e6e388879b0e7125a613082731eed25760618fb692b303944d4495582fa0dda4a1c3811285254e182830320dd253e1fc83fb0861250e1ed95130039201e01885b9100d24de3d783e692674c7c2044927858203922e8c5d12ca1242683784cf251d23ae3bf875c8fcb27346bc8a1a837331c401183f90ac633da00ec01d03720c7c1fc859d011214a218fc3fb07fa45220dcc31f037227e43e3c3f907fa18ac232443f8a1a4a4a18fc90901ca268c15c89f0837306e430488ea837327a418f8937126629544f6854b0f8e1f943cc843f01ca268c1e78927113a22644478829119e15ec2ba87350372130c29a4927863e24dc4998a5513da152c3e38799087e1acc4938575111222ec4a149338f3210fc2a389e91266250e34f8734926727a42a387c70fca1e6421f80e513460f3c46b88cf111e22642ba86b3124f1434287963513d51f1e3e389f110fe279424889092886257243fc3fb07fa2c7a3e3c6570f8e0394a2189528f8f039432b89b0887f0ff41ff871318490c7e3f2831f13ea1e5421f80e513460f3c1fe83ff03ce15643e38579110e223c44e953318491f9607289a307f60ff431d8641090a27923e3c51319d227aa18fc1e70f320ff41ff89e9063e51544e8866782de0e543898196863f27a44f680f10cce27aa078c55903ce1e642878e8510fe15e2072c0e5063e03c4992893707fe0ff43e3945513da05c44fc87110f320e9c0f3819713d11f1e072831f01e24c944e889f9126e12344f280230b420fe41fe80ab091e27c4a10825b0c5e119235cc933129635dc497460d868e12241b583e48b4f2ffc6ff894a83172ccc02f40f1863e03942d38c7126ca0ebc01185a119a6096ca12878b0192517c3d594db03f20f5c013859d03160784196822b01e1169e47580e507f20fec31b862b12fe2f2c0458434863f0d94072c0e5117a1ae43e38eb70fca169c2a383fd07fe249ca5c83b71ede4d9c6f3833b0eea1de43d78db9063e4bac4b7431f863e35dc9758958863f28ac4ef860d26c20e3c18f492783e6168c189802705ba249c4a7936729f2265c4c98d7712f624ae1d68a28924f158c0f985a70abe0afc5178969143e28341d294f903d61c44b2e8a2a92373ffc80647e5924e0d442d38eb71286123449c84930b460c4c01382dd0a8e008c2d087e5129633ccb668e390eb2096c968892a8fcb0ffc0fb933d29f20f943bb894907020cfcb03850d0a264dfc49e47c78d72039445e85a70f8e1f944aa891a92ef0cbc1134955868e0d444aa491b83e616542d082191ede18e42d18027004616849c783ad04b60b7c968848912ed1f962d18027125e07dc1a382190fca52e440dc2df09111f964a182bf12551f1e3d59367125e07dc36b46b981ca22f435c891b2972169c24687c7017e281c4e98b330fca35dc50247c7923652e42d385470f8e1f960f185a3004e2ccc16f87e50912272c4e689b90f2a1c4c1ca8197138112260fb83470262122419a47e5804e0ff41ff816b02e205bc4ec89b90a8a0d1c09893108f8f1234a5c801d0b3a0ff41ff8313079a1f1c0b5817102de27644f089d30a8a2ccc38587750f02277ca299401074e1e5435b9393044e233c1538899050a18f42c589dc8f8f52e40f1848d1432224c4648b330f8e048c09587e51d162ccc1ca81251ca628123f2c3fb07fe27844ef89d7067e1adcab9850d0a091f1e1e687c703861f9440d88251cea27841d3936d13a939d673a8a31067e55ea50cc3cd2972078c3f7812b14323a2a7bdc785054d28665998ce913ae35dc50c4e8b99d2286a48dceb70b2a168431c88ea8d73039445e86b911f2246c6f183470f56168c013801d004616842ce82dd044e33cca2f825b03924b443ac83ea92371eaca29894e91f31eac9f846b9ae4a03922d3c6b912363a2c35c891b0f62169c01185a111f23dec12d941903920fac968875907893dee35c891b0f6250042d383ff07fa51541d7856492470ebca3c46b98d722ccc48f4901875e4b4a47ac9011af2244a35ccf7b120a0f2c3d185470b4e23c40f3848d121a123c2bd888911764d1444788870c7a0a441f788f50c16240435c86b7124622742ae8717122d3dee2d388f1297223e41ff83fd28aa245c0b883a31f1224422d3c48d121a151c1fe83ff1f7224041e685a7123e1e7c35b8f7b123618f42478fd1110e22643858db9122e1c442b189229fa31e7c2ba851319d2244a7bdc7b126ce4b54a018f7b1245169e7dc81f30b421ebca7c85a71fa2419496a96b49fa31ebc2b18595004616846f392d511f218e412d92d09f73182c47a4fa78f6250027bdc381120204944824eeb8f3e1e8c5154ed183e60eec9d14eb78c9251aa745c7b1277539fe1c092ea9ceb0b3473a4e3b925e35e449e40b1872a02c26ffc54d1445378e3d5945299e71eac1d79625274d2ffe2ac854b127d26f62ac85551275215609985048ccf14643619634887f0fec1ff86b70d6a26f46bc89ea81cb) (q (ReplayFast.packedGroup 6 0x51543ca8a0b0e2211c44fe831f0aca118a238c48d0c7e0f3c4d4431f87fe0ff4a2a8a0b0a96265c1fc8491091e244450684650c1218bc4c18809003a0eb49af4283863e153c267852d08e20a0c2ba85a30b2a1a9c0dc899707f20fec1fe83ff0aca515443989d308de196435c904a8a9f14b423882830aea168c2ca86a703720fec1fe83ff24ce11bc2b2945513a621fc8a487ee8a5b0a0c011869707fe0ff40dc89e128aa1594238d6c30506168c2ca86a70a5a0ffc23892908a5b06e41fe83ff0b4e26f44d54471863e168c2ca86a7098e0fe41ff93cf132e2f3c0a98c74850722f4b61831f0aea168c2ca86a7050611c401e811107fe265c947818d07f214b4795815d1a2a0bf4881452d87f60ffc93380511f96025c07087d888e30c7c1fd85a30b2a1a9c1ff828324ce265c947818d0aea419c7e580970072054c79580e100a21f62141c55f063e15d42d185950d4e008c26782830a8e0fe41fd83fd08de397482581ab08ca48543048471144612442478917143e4d7c317801d073e261a238c4710a5a126c745899707f60ffc3ca96ab11ae233c44788990d6e124424793df11ea00749af897f1af2272218fc54f117a157cb6185a30b2a1a9c1fc83ff24aa0ff41fd923d0507163424d828310fe0c7a141c283063f33a44ff428387f60ff41ff831f2dbe0a0c489458d87f60ff41ff8a01063e21fcb6f891705071254141454f8aea168c2ca86a700460fe41fd83fd07fe1f1c2c6854f10ee1a5c4a595010aa2493c91d849b08de286cb6f8a0690ef0fe41ff925d24aa148c49f855b2a01153e2d185950d4e06e401183f913c2276434b854f24b916362d185950d4e06e401183f907f60ff41ff94550b1a27844e9869724791f1e2d185950d4e06e41fc83fb07fa0ffc3e3923d0aca51544e98873863e21fc3f7c905092a27723e3c1b900460ff41ff869713c251542b245758b46165435383f907fa15d4b6192408aeb168c2ca86a707fa5b0c3e383ff24de131c2ba84cf20a206ac90c899724e605544a191e08f8f168c2ca86a70f8e21cc26f87ee90e71f1c2d185950d4e0ff41ff926f098e1fbe2b285748f8f168c2ca86a70372008c4cb83f907f60ff41ff945513c21a5c9379273099e414435cc153086915d61fc83fd07fe48fc93684cd24e90da63cf85748373226c3e381b906b6008c2d1802706d224ec2fc801d05be122435c4369917a151c2af8ce906d117e638981ed0bf10da644d802306d21fbc4398d7713851fbe011889b0f2a1c4c1e589970a16282c50489c10c7e05dc4fe88771062227432089a901ca0e243f743698046226c3ca87130796265c1fd83ff1af223542858a0b141205dc31f89fd10ee2094418889d0c8226a40728389106a0da419d89610472532243bc88f10ee20a42bc8575286a06ec23784fa8c7f265c246831f10fe26a44888a0d2d3e18fc9fc48d587f60ffc6bc887311361c4c011838f2cba07ac0f68913003a022499d48739136008c1c788730d6a1a5c3ca87132cba1ce40f581ed119e245c0729533063e26b43208a00913706e43e3894b18ba06e45118023142221cc74547ef868220d23e3c1b90046265c3e38a110aae1e7c0f387ee8f8f06344de839500461e5438981b906b6265c2d180270f8e142cb6182df0e72049446a89c111861ba41a1848900391f1e3898023072a1a5c4cb9446837331c40dc450b80460fec1ff889a83731f1c01181b9141a287c4398ce9142d06e677581b91416265c285893f03ce155c3f7d3d30aef22249a2961c8a17158c4fc82bd14ca261a0dcceeb0046265c2858577063e06e431e863f13fa2694439854901ca26fc1a093df111619745e441b99dd6008c1fd83ff03721fbc44dc6b50d6e226a3f7c3cb132e300c49d85a18ac622f20dcceeb0a1615dc2d0848f063e1c5c1e58023132e15242ba8887111222649a281b91426079cb0e45a1863e0f2c011899713fa21cc4df86b7180606e449c45778e2e0f2c01183fb07fa0ffc48888730a92244c47a86b70aee22644438fd1091e5b7c48645778c7a18fc486848d11f9142e0bb87170796008c4cb81eb092a5a7c443850b0d6a15dc2d0450b8a16008a2d0c8990c7a18fc4d189fc8a1726c44cb969f1126221c0f583fb07fe168449388990d66142c09187ef017a02fc48f49278c7a18fc48fc9bf091a266a2d0c9972d3e221c35b88990c7a18fc49383fb07fa0ffcb6f89a48047008c5158949136a168415c891e9293008c51580e50582247c2d0d44312d5008e50783fd07fe008ca2a8c7113be28c438987990b42157c4a481e7072a05bc0cb45a1804631c4518879907fe0ff4a2a89df132e0fe452a894903ce0e544c6910c80471f1c5108a310b4616543538a0f0a92265c01185a107f20ff423286090c5e264c40480e504b25b0c7be48098f320e7c9ef88091525301e1fd83fd07fe4134829846f208d29961fc83fd14c92ffe0f683432b2d2f2e3cf8d2894cb18dc23444bd8f3e34a4444934503ce15340b884bd05f20652517c3ad12a928a61a3898e94330e6c1a18834931f168c013898e933f451ca73498f89125054a89497387fa0ffc44c95330e22267ca2a89ac8b3b168c2ca85a10b3a58bc4b9898e937f0fec1ff89bf1af227fa47ac3fb07fe23d24b9c973079e18fc44e86b50d6e29924d5d45513c11f963cf899707f6) (ReplayFast.packedGroup 6 0x514c3d18907055a0af447b42ad920e07b448188ff055a0c741b18921067a42842aa890e86c70ef4477833d2142155c487431d879a081c101820522f6455418e912a855b0e04b2b4125897a080c1028479024a0e04156952b275e0a943bc81c907d627bc4e784f705120e3c31b89f6824b11e425e820704060814a9593af054a1de43c081d103920dfc092896712ae256c1f584f71bce0ee449280ab12d9049625e84792a561e144268779024a514c4dd4125897a54ac1018205275e11e427c89ef040e1e0415281d106fe273c3d1847b1c620b3427b917b223e453c19d83cd017618ec0f5835713e657f4092836313ee52fc1de9497126a36842ab89e689f35744a95447baa561de427c89e328a6257a23cc4bd0c820b041ad83d9040a0d7c31f896708f20e041c4859509ce28b223cc0bf03d6080c102952b054a1e1431d878103a2075c42689c708f20cecaa144798f4a0f2441a90a1290220c42a3850d10ba11ec23c8413087a14242a18a15143a1af4095852a8c8312f4160820704060814a9593af054a1e04aac89da86bf13e41018205275e280a18ec35f06c20c6c18e93d88c7f080c10293ae8be71454a0e45a7ad5a0efa2d1c4bd09f20e7624a839c8b43428c85c82e71fcd0e76247890a870f0e244bc4385870a24a41c38978870b0e141ce89308b3b25f44fb8393139d16564c589ef070a276a156c207040a0ddc1bc81d10f020ab227cc0d50ca60ab227bc2bf017112f627b8971097a268415d84f911f51636102854f0aeb3d54132908c8a9f09841398f7089ef514427b453b8c5e59ca29ad22f21a20bcc8bf452d840e08141d993c689ef12f44d089af09ee13e6a21895089ef0b0447d44e987720814b8044e78c6e0a2225ec207040612f418c8998897b2ccc27b84e9097a26742d28207040a26cc27382cd1aee0cfc8bb91692296426c4db9375077245d4136897089ef12f44ce838d071e26dc9b3892c89d313a44db87ab03ee139c99e44e996661a644d944bd840e081425e837706f207143ba83e909cf0d444a844bd875625c41d789b7040e0814517892d0b4a00942cb8015134e1abc09081170d3e3ba20ddc189037511c6168837e887f297c2898a58882b005c3d693ee8807005cb8f87ad10ce19c4340866d0b824f721ffc6f10dee1e421fec51519810fee2e785b30bc50fbe01e83ee87f31e143bc86fe87df4dc42044369a262237421f8908863f07240e881ae8507599c77f867b1e5506ee10382050e520dfa0dccb9d0a76295a072c7ad0dfd02b62ab961c802f005c28f894e804f1eb438040238f021d7a00ec7990af1005e00b83f907f6022421a401781ca16840728c71002e0074505854d127500762a48557127d005e0728c710046005c00e89970f3e234c9e981eb11e10076011899714162f2c49d401781ca31c40118997002e06ec0568027063e282c488893b0eca39f44e081952c8a00720cac1f7068e0652013c0ad002e06ec0728c710046126c49f869d0046039444588c3132e149c19d9645004e00720cac7ab075e0fa2056c1b919d20a0c5048ce9122624f40b8811703d622249a280e507f20ff40ca80ad0d2626120ddc0e518e206e44ea89d9093633a44eb4027875e5b3200bc023002e222c6748a09127a1a740138a08802f008c0728c71002e282c49f869d01ca31c4505888b004f21b44cb9610802f0da41f7888b132e21d401186b509f206fc20a84e50d361e7c09481bb024622249a288c307f20fec4a78017261a1ae4201401780461b741ff801702a6418a00bc33b004e005c0908470891b00cc6f0447187f60ff41ff9053180e3b340af88e703920384243819512711056011899710da0fe41ff924d09d2044492884038d220fe41fd83ff0dba10d40ae8d1487df221c43e8997111621d401186b509f206fc29a87150a6617cc27b88c307f20ffc488893b07de490c24a8491141a21fc4fe43ef91da008c3cf86b5132e0fbc2dd8403106e213c44a85cd082a1bb4224809709790da6443887d132e222c43a80230d6a13e40df85350e2a14cc2f9879f09ee230c1f786e50b9a0da4476848d0b6211c2246c5a30b2a0fe41ff86ad24a90da64cb80230d6a222c461879f10ea13dc37285cd110e21f427c81bf0a6a1c5429985f310da0fbc27584e7007a16c42038837112a045c474428387fa0ffc4bd40e5932e008c141848d0a5a15541b488931066222c46196c30372168c01383fd07fe286400e80e505ba153c4dc9455138a5464495892e8a9f1adc19f8bc681cb265c0118283091a14b42aa8369112620cc50c801d0b46009c1fe83ff01ca515440d40e5932e008c141848d0a5a15541b488931066286400e80e5111222ec44788872d861e7c2a7876b0eda1dbc388897312ca0d1ca93898f143e0acc4c3454f868e07dc39c8381074a0fa43d88a290b3914b6b61848d0506168c2ca86a70372008c4cb83fb07fa0ffc4f09455144615241b4888b11861f9419f8343139a00744b78d7925d6286c1d6849b0aca4a42285c49b09f206fca09448d8372008c1fe83ff0a16275450894550f2a282c388831f091a18fc4fe448d863e28441ff83fd03722754a2a8a0b0e22008c3ca850b0506265c2a58369110e224c41988990c8226a450c80e488e32254399431f87920f3c4ac42838372008c1fc83fd07fe0a0c28589d51422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c05d89190af2250414b82b1076e262a2bcc919010e02ec14b82b113160ee41d58a2d0156276a1eec0bb05220f7223ec5a302c1018e031847c8ac3147c70f40238aae1554571802317510c363f281ae83a7029430282588047074c52c81f10ac6008c0d781d12721074e9b38b8903a60aec5a541d38ac6008c2f240e583de4f0c0d64023861a4d9c5c48b990ac21e9c01185470a922e8cb4896810c562d2c15e8ba480474d9c5c4856103da1e943d3811d023e07bc186856307e603942bc88931066238c19d833d16de0f54098935b0d8a4fb49fe87030d360784a7090190046074a072d367171207b43d287a70a1a03942bd88931066238c19d833d0e061b145b740e591ba2e94072862b2799237624a848f14b2509c5c945618ac62e645d3869d023a047c0f7830d26ce258c46e835902aa05041ea83fd252e3a642a48ba302fe158438e94bd11b6078425c802900ba0ce246ed36717120d0c5cc869d061a47fc46e85610a922e8a46ed36717120d0c5cc869d061a4ea425c8685299651348bb8b7d059a2dba186c8dd0f4e4d9c5c481ef023e0474186833d16de0f54098935b27da0834ac4871f02fa23b434d811503c123b6106811527610c360f78ce50ac22e8c46e936717121a44088856311c620bc40a830d072e0e0c5a58b1116f90c3618682cb29964fb45be88ed16dd23769b38b8919ca15845d18ba717320ff42a488dd06864cd45be8381072e532c5a594c70b820a3a476d4c518b523a686b82f52139239e069802891c720d41c0839707062d2c5be8e7102fa2d7ca8a82b514b123769ef8887103e0e0c99a8343067a2e9c5b793ed09720b2c2b09307174523560f5965c919f0d04a5b48018b6600c4380c05101ce4e740ee45e78f0a1de438045e5877a06d22e8c8010ba115fe2f3857f0bc922f6017806e913b174cb45489b874a4e4a43fc3431a0254d200bc0172e39218e00b88628ae7005c2b94877802e3dca408c017102121ce00b8be6909b005c74e481b802e5b620c3c017030d204e00b88129013005cb7b47ef802e5a323f2c01729351c6600b87188fb3005cb544633802e18ca3e3c0172d1d1d9600b94568ebf005cb10473b802e3702325c0170c951cce00b8d988227005c089471b802e44e238ac01728cd1bde00b93888ddb005c80146b9802e4fda34dc01711c51a4e00b93fa8cb3005c9ee4641802e4c8a170c01705c118fe00b93088c1b005c9ac41b7802e06da2d4c0170e35168e00b92da8277005c09d4029802e00a22cec0170b51165ea6e95ca8b2b16541308f748b2b42441328f5c8a5714ac966458dad3a3da229dc29f051650ea29bc27304ea3eea295c27304ea3f6227cc69f0aaa1ce2273c6c30a32387a18dc1e7063502b60f380ac897b0ecca3f44bb870212ea23dc1f70c1911e6057873a88e3394404343cd830211c21cfc7a52bf50e4638e9614862f1ec42c54183868e0c5a039c18300e50e1635f969a86c3005c14880bb27e90d7e0f393e486371e6488642958f3253ea149c3cd297d09f62a5853684f31374b3a423b87065932091d4172ba5021e102812301760a54043823b211a09f41af82750a55021e13e853b010e09e447b427dacae0a4c13e898a852f02ec14b82b5057227ba14bd4d701750a56103820506be4f1c14984e712f10a4e2c681238246021e043835f0ac63994a8a427d810e0d7c05d9367056e25f2116c0cb25f1048e043835f26ce048c1c18123040e08141af93c701760ad44814123840e08141af93c7139e0e2c25e4087810e0d7c31b9673010f048c043826304c20a4a043c0bb02460a54103820506be4f1c101897904f223dc9b2897d1cae0e143d284f906c2021c116834b06ae25d4afe899084f302ec06c82b51cb24bac4be412386be51e423c965704f209f41c88207040a0d7c9e380bb079e080c4be8929070a07b43d2816f222e453414b8123038620c41ef833b2c65048e103820302460c6c4ba834b06610e4605d965712fa0ad447b427d84f2081c102835f278e595c4bc4279840e08141af93c704f209f41cf89ce84fb081c102835f278e02ec23d82b1120509e61af827926ca081413e8391211a0d7c05d82af056609d44f7852b8c56456223dd36506bd09f613c80bb04fa0acc4a0427d81764d7c157893484f308141af80bb04f211ec47782b9128214ac315820504fa425a295c35f040a18ac9d5447b872216321cfc2af01750e1e05d82af0562241a1afc47b0a560e1c12f835f040e08141cf83a90b3a255449a452b870e02ec1af82af13ed13de1c1833d1d410e1e1af8207040a13dcb2b899508f60e1c1d0837702fa24a223dc47b0b460d5c2d285970d52165429545a39c6211ea149c0bb04060814149452b8176080c102852a8b2b13e405d8203040a0bcc149d08d052641f2295d12d0526456a27cc0bb040e080c102914d0526446227bc35f097b595c4be4387870e25f223dc35f08f3595c72b80ba86bf595c975894d08f24bac1af935f12cd11e615980ba86bf0d7c1a883630b4a081c2cb963a86c70d4c49b435f863a14ec05d88f30572259a18ece5901750c661038203063107fe09981fe855b1de40e4933c824b3fc417390ac817712f405d95930b460d7c248863f123102ee25e8125040e080c10295932a564ebc15288f30f0a18ec3bc8781123202ec0e8884d06fe) (ReplayFast.packedGroup 6 0x15c67478e5b0adf13c48f7426d84da2a2a293c5fd0eaa0a1431c44058ace15a4122915311da34ea146c6770cf20a346b742bd8bde17c46b3958d1a9d0a36ab28d52800f0af4146811528c2001a15ec08d000f0af40038567080913562b483fd173d12de595851316611016570854d17350af61468405057a12fc265800710fe001445880450242007c6898115041a1e1c0ed85c5063a0ce42b3856b085e0554214851f04661ab42cf8457096e134c18a8df91bf611bc6fb44d39baa37642378dd2896f15a42b38b6f09362dc2202c2bd098e12fc265828d03b61e1c6988e3702aa37d408a820d1abe0cdc96382e51b9d0af614692e5057a38d427084d31a763a240a98cd9013204546a88e3e857b0a349728007057a34ec0228121020237742b78d3b02aa37f41728d6e857b0a3400392e51a8210bc66c8e771a22077c0e6856703220384075854914850a3614685470f061dec2b485670ad61d6c15e969708b6007c25b840509aa3a442638e4489ab132429344058ef61e0c2a3828d0eb618dc31581df039a159c2028beb192a0afc0778abe880b001c3bd87830a8e0a343ad862b0c6e15340ef81cd165e2bdc15f80ef14810a3600384050ae20a32202c5490ace155c2aa8b38857b001c15e882b09aa101443fc8f10aa221fa26ace730992135243fc5670ad6155c593440588de101426484bf098e398474c84291c891356733935510fd101620284d509be21fc9aa8e891c9e10a471a44059d22101473048f18ace15ac2a48b26905720ac73b93551d0e21fe27188b09057132474342bd800e1dec2b38571051a18dc315882b165e2bdc15e8b1b28a62b82415c77b000e15c4146862b0c6e159c2a68beb192a0af458d9453173515c600385670ab2391a003c54703aa073400381ae856f01e40144007856e4d54088800519da20ac478887f0ae2001a43fc87f19b6344a478c54711e211a455b8d1a90ff159c2b58c7b03be07342178d0f01d6124455f482ba6aa04440028d1119da12fc26484c71a26347468181150b8a05541068cfd063a0b9467c4717990e344a2b8c00511ee151c00288f108b6342a293c4df1c690eee0028d128647001467e42b7856e15c42b385550a92149c19183bb17fa0edc63943bb877a0eec5ed45278ad2159c65083bd17e50c8e15b850f0f4a15242b883810ace0c8c1de852717f61a741a1899e8a4f159c2b58be30f16149ca40848f17f218aca9245278ace076c3c3833b067a2f145a6931d17720ad4046851f273629ba191c2b70a1e15242aa85710702077c2b3832329020cec5d6944f04de149c19e8c428a4f159c3c5878729860ad4614432383be4e4419142b78ae2151c3bd8569039a07543c38567056e2fac6478b11076e0ef40d78c5118ca32640f6952f186e149c64b834f27da5624aa0452783da144c35a887e856f15c41c0854703be076c2b481cd03aa1e1c2a582b717e2324c58883b7035e315c635871703da1e940c98c3d0a4e0cec1a18335193e2e84ac4931d289e009c563452798d615a464987a50e2e07b40c98c3d03b61e1c41a882b103e4c1c165833511ea0ce215bc547039a07540d78571077a0e041dd8bd70ad22fa43d283b5179a1c5c0f681931786151c3c5878303b61dec3c381110a4e0cd4ac4875b0c562fb415b8bb729862d22293c56917d21e9438b81ed03262f0c19d8835105e20ac461881f260e0d3c5f785130a4e0bcc47948fb9bba13c46e948f5822208341938115000a33b435ecd1d05e633e22b8c547039a07540d9452397e2152c5f543df8aaa15245fe43238ad60c8c2a4854b1902124456243238ace15ac1378491191109be55f8555159d064e35e833d059a0c8c1ef40078a46001cac681931afe09bc6a74007800e0a0447a45239a3633b4688826d0a4615c247bc5231a2123d66b385231add23ce6b98ce11a4123c60e681d5035e32ac088800491df0bcc6ab48ed9d220c246b74245848a337c6a34245848a370a026c04f00a20132471c5af0b66360a46ec51527a51a6e34f855b0e7117968b283091e2d15e630f86290b3914b631086310c650f7605081572b390c76a63935b258d0a5e98b945482170a5c085864707ba19bc296862f06390f7629682970f620f72296c2032c0513a67a98f9d05e63dfa1cec3091ff90c6638e95b483773a0401881bb0ff50ace24a9596852f0c6447984e906320e7448e8919010e02ec14b82b3068a23dc47f83b9075624846bb890289d30c6471888f2863313a405d829705720c644e344e9873a021c05d829705720ac4513898b07720eac5168d7713b50e765998296870f41a4951903c8217042c1c3849102160e1c1ce84e901760ac4a28898089d312445014387870e0e7448c9527070e13a449080870a5a240c1d5831c8a5b14b418c88fe8a5b35dc599891c89d30e7448c82050c560e1c274852c870f0e7448c838728a223da296d2d111ed0e761ce810b817615e415c810a83771f44037410b821615e404380bb124214b448383b9037514b605d82b70af1042e2bc80bb0a5a0adc05d89070bca23bc15988f7021602ac48145e5810e02ec1db81ba8a5b15e415c80ba83770acc47b410b837624542a68171010e0e041d5852d120e24843d290a12a320c0408545798bca51442bc45e58af20c742f288f72a4e0e1a2f2c0bb05620ad4a93897c8af3)) (q (ReplayFast.packedGroup 6 0x39820e5c0dd19ce0c2465c418f81ba39141848d3081ef063c69c400580de001c1f981db039a07540b081ab0222072c13680dd0ace1594396826b01ee2cb400284d905c63462002c0051a390b8e171867719b254446c642e38b7a343441e88b50d421b6c04c40f780de001c1f981ab022203dc02281210202001467c426b80de001c1f981db039a07540b081ab039609b406e80f70ad215ac209826b08b2011409081011bda377447d84d3098631e2135c413086d072e0e583ba83ab08040a881d51161063e06e818e83ab023406e877b0f0e1bfc26a81cb81ba3a641848d72831f3a1c1848d6a822b01bc100878f03be110a06ec06f0402001c1f992e51ac21d5c0c781cb04d60b8c04c8115009635bc6b98d5f099e00f42d88409106e210441c88430fa64ba42b78d6305da03742c781d485db32f402688bc85c703dc0e58d5284d7072c037800707e61d5c07b85c50d5e1a0c6a941cb84d6072c037800707e61d5c36c82011ac203dc2e286af0d060b8c6ef426b8396045404c818f007607ec037800707e61b641008d6125ca09ac22e8cab05da332c71a8e2f009a0fdc07c80970f720c8a176c18f00de080400383f31ac24b9417684db0d790bb600383f325ca01bc1008d610db2063c04c8115039609ac65582731a9909ae2d9826b05da32d46898e2d26a60c8a176c2cb19c611cca8842cb85022a2a135cccb1a06390410587c50645072e08a806f0402001c1f98d6125ca072c1358d031c6a38dc165858f0b8203747208e2b041635142b742cb839603dc1358dcf1a0601bc00383f3013216cc0258757195e1b4c30a85e284d701bc100800707e6358404c81150b66012c3ab86d925ca03dc9b985c508561b4c35785e30d06227c6ee8ddf0be2210c2b741cb831e01bc00383f30402358497281cb1d12133c38b8d4c8397100408a80990b66012c0c7803b00de001c1f9875725ca11142048d4d106e210441c88430ffa4ba41fd85e10da6195c0e58c15195e163c06e8571050234442b78d06839701bc07b8cf9041609ac6f48db10b82149a0c7c06f000e0fcc36c88b080df0804037818f03960c0c25241cb839602640c7820100de05741368e1d1056388471384c50596383c13a8d4c859710ac67f8e13114238620e5c2cb000e0fcc3a981cb09421a0c69641d5995e1b4c2f1418f84020b2c037815d1ae603dc6a986831a3209b46b781150132001c1f98d3705da04446ad878b0ef615a40e681d50ad606b46928ced09e235ac334818f16490bb66bf85ad1ade05746b984c50096357c176803d0812037441c858f25d2531c6b586d30cbe1772176cd6f1ac635fc6af856f0b6e00f4499406f80de332465e830313f501be17682cb022a0264100806f066e001445881551a250cde165826d040203dc1818e1d1c421bec1ae85c506460cdc707406f81320b2c026826d040203dc6a98d6f1a3235cc01786fb298e17140378d5f066f1f4c267884107e10bb61768d1902220b8a176c0990596045402580f70b660b8c088882b03960bb42f1889f11524b843fe8da71d020c4c13f8ab285db013410080f70ad20ff41a592c7037609fc6f442e38a1a1612165c20101ee001c1f982cb05c6360c6f68e290606351c08082ed1d3209c468e815119ce1f3c090818d066e391422f8ea71d0e16e407095e68f9f0114722833789823532176cd4702aa0802171c2e305d90c8e0188d7a85db356c184882a85c70c141838d18859709b46b78e91060a3872136c49925ca4d54202420185c608047058d5706120c8a100c2e301ee371c00383f303b61e1c3418115041a0cdc96382db112e355c3ab836b1b6a558c2e285c11bea09b470340f781ee0bb41758d1881ef0b2c10084a104020bc417180f71aad046e26287c081ef080417880f702220b2c00383f30ace02641228d6125ca1d5c08a8ccf1ade13143e0887f197a00bc02788bd0f9e1f8408d818d0ac921fe6b1800707e64b946b784c50eae012c69280dd1abe163c2cd803d0b62102435488390da64ba42f146bd899e3a22100c82b1162001c1f986d905c608044778e0a8403001400383f30db20b2c35e9355040235bc33d88ed000e0fcc36c8d830132238c43f8151197923b617188f290ff001c1f993551ade0fdc02586db0bc6227c4538895107e0af474b8dcd1afd20ae0028cfe89ab15a411184d486bb001c1f993730d5a1a0c6e542e3800e0fcc171835d11e24d54415810110fe35bc6c184a305f6356c0d588ed02a6048465e802b008a01446af806f099a543a476c35d11e221fc6c182e309464d546b7833b03b61dec2b481cd0f0e23b438184f10dbe54ec5d3487f86ba23c4415810105fe0bdc714800707e606ac56581211d4e3474022828115163912415c82b10fe37b21aec11505c70b8c19d878703b6083419b833b112e001c1f988f10eae4b942b385651162063417e82e719da35bc6a980350d061abc69682db0b8a35fc1b58d5f1a9e133c1ae48f191e2360c1808d2091e30bf417f8d4685c70cec3c381db041a0cdc1718111000a23c417f8d1c91e3044468c42e38676001c1f992c70db233146a982e31ab523b674c82ff1ae5225e44b88ed1a560bdc69748ed85fa0c0c6f848979aae225c690487f85fe354a415c2e905ca360a3e0c4f10ade1f046d1478384ea201a33cc355078517c669982f11ba5) (q (ReplayFast.packedGroup 6 0xabc17a82311b56415c6f542f5845610ac83e9713218d0abe0ac90cd21964324243846f15460abc53e42b184be05647aa8265211a533c050809d003e356403a8a832b0e0d1415885930b820b7486b909d01ee0bd47f042b184be17f412b94cf003e561c2798353068a017c1e887ab0c8233ca0edccb10bc20ac49ce415983b601d41ee834504e609c412f854f1f4a3eac0e98fa302b208c47598dab10023e820acc22b1ed6173c0ac889087bb076c1ee807488073e9cac343dd87a209cc13a8271010e097c2a78fad1f4a3eaca678019013a03bc1ee95871d66521ca358801038e017c32386451f42100c21340ef83f203ba0f8c3271b55076e139827504e201d412f854f1f5a3e947d594cf0bfa0064050825703b603b47598cfb1cd2200411885971f4219c46d587751bd5076e138827304be153c0e98fa30b6619943e28cfb04563dac2e785e102b3227c4538843107e11047d0842b1a1a3e7a0a3c14702b2023a03ac07501da07c203ac25f00ea074c0ed87c9219607c4b76808b2b5e000cb5390c9219a11bc35347c983b601d40f896ed01da1f16139825f03a6022cad780032d4e1a9c7d18fa108de3e92353cb5b1709099e18090d683e31a9c11b808d0d4d01d6b0c81f103b642340ed90d304ce1a9cb7695af00ea1eb433887850ac107c613081db22ae09d435396ed2b5e07c4043825f00ea1eb484c86711012179c34182e5229901d635396ed2b5e076c0f8825f00be57fc03a86710dc61b743e287a9288a1564b3b87de83b7098c13881db07cf09dc7a743a98b6211bc976840683b7021c12f9509299e35242fe8019013a028412b81db2dda0f9c3e787d50f920ea23eac7ad0e3e189c31980990c8a1f623e7c25f03b60f9cb769509299e02745f2825f00be5c441d4c25f288a0ea49c887c487cf076cb7683dba88656ba0edc25f2a1217f412b94cf0142352404386a707ce1f3c02f83db0f521c7c313822f03b6063c2ce47cf80321f2611785972cf51f0e70f87050b8218ca2cbc0870f0202a432c962903790f6e1f38e6b04ee07c41ed82711b123d9436e86ab1ed10f9ea8485fd04ee09c40f8825f15060f9cb6687af0c72165c2e08f650dba3da2353c25f19f639acac341f18f8609c413b8f5280eb5bb45ba86a700e90256a02809480ff1f94047407583e2021caa380ed1cca03bc198807500fe06b406287c7820200a2353c1f12dda57fc12f805f2b5e4dec2c785990b365c449c894452c02588c35386971ef91f1656f82af15b11f0e85882731f191ee628788d329423fea0bac1710e2205d23dac5c524b11e463c88f670b5a3d923c8c5b30b723f523c7cf5d1ec615b47b0478b8b3e0b6a3c3c1870a811dee23380a50515093e12786068e7b206c29e471785fa0c0487d46d99b2a082a35ec27301c600dcac780371b7d028e051809f041d1ae6879928105e6466a350c309205519ce18492288c8307ec16e40f989e203e433b95550add1856308830905e2469a306c60d05fa0b94802460da02e0bc48b64181830a0604014457fa5d215fa2f8c02d19d517a634f85150aaa4a5a201c519080516de0e494588b0b0f54098808e8ae339241bc456b869e1b142b4c51f1b3d159e0fa80c9011d149e48d88e91fc113569de85fd08c9134e128818528e64bea267c6970ab61cf2030c06100ba023a252c10d0d1a35f2251c5af25bd128619e883488e7191c97c92ff2c011116050808e88871b14aea44098e260e54a2341f383e605f41d681ac880b0a7c59f40638d8614643834005800a018a1ffc00511390f7600283dc87e700141ff43f1800a5b121ddc005104d0b5e00282d686bb00143ea4337800a218a191c0051b750bb60028dc485c70014b7d42bd800a1f0a083c005020d0aa600296ba851b001469e426d800a1f1a135c0052d79091600296b0847f0014953423d800a5b2a111c0051c09083e0029314840300146ae41fb800a52220f0c00529c1077e00286b883b70014a4541d5800a4d5a0e6c00526a1072e0028640831f00149d84115800a3a6a07ec0050c1903de002930481d7001433940dd800a03f204cc0050f21023e00281e080df088c5cf406d82de1c4c0ba405383de365c0b1404d88de0144036849680970e84850402f8fee00369748cd0800f166c3564005840200140aa80dd080a003469080f91b061344146804d07ee091400285670ad6001c21781150132357c6b58d4b0096238c01e8e9503fa014c41b87b5112a210c04785e90882115c6b34007801a348406e84051b061344026800707e632f4028802f00de1f243e98843108238946af8459013235ac6778d6680df01ac0738d6a801b003418488b0801b037400383f3001a001422c8e731a3a013420281df039a15ac21781cb01ee03ac3f6400d81ba063c04c804d1a8e09b49e48e95106e21043e9883925d201bc67392e1108600ec20280f903f60fdc1228d4d022a03dc006844100a63824154823d0f6901be421804d0b7e03746a3803b1a0a03da026c00504da03742b4856b009a07549f9842d001a026445881cb0096238c184803b0852063c9e48d1707e1013606e840507ee00140378d83051a358c2518d21085a134407c8099197a238c026802f03b620dc1f884291abd076e0fe87b5011e012c0fe92e1112a1ed410782bd047e0a446bf97171a9d075606e8d330612) (ReplayFast.packedGroup 6 0x20ae5c882bb14c11a4e4048b86872742e485a846f216d002e005864928d6002c336800b04be0e4c026862b0781098607180e71d560984756439380160e4c9d7821728320744324829101760f5c41587a92d5a162c0fd86929057002c336800b0c920e4c41593af042e50640668291017602143f7944b0af120ae005839328324ebc02e80cd052202ec026825f078e1c540e4821703a2110422f81ae8d97097c82b85708037003c00d46bb8d761b2c2ce48278d6e203e19f8e228c2b463417890408c23184430a95d922150e4e0468392901307ac46a876b1bb520064008aa48fdb1fb4552480195860d04546439380161924a3583928a9f2b145618a8d1aee2a621c9c00b2ca6097c0268231042a08dc10b83c707820e4c207854e8fdb4cd4137c26f0a92152c562464da84a1de4a6d45e7852202ec02f864d10ee179a3f1c1f704451f861eb83ff269d1f662478ab080e3037c03847d5a9da37423e7d5830aba11aa3e4c75101311f167ca86db1f311b2636484e109c64732364d1c709ca47fa346c4df2039186e36686c90b390dc614880bb07ae09441b885a3011d002eb0c83510015165e9b3852b8d561a342954575903614de0c38542801702340054411848a1ab2005c23706ae510c12f8857046215d4968829d1d46085411b804d0b2e1f140f7800b08224b3cb4a86db26e614aa208c25f10ae4b4414880bb07ae052419195cf06ba02843f2869d04b61044a51852a8017063413d861b052202ec1eb8fb1008e14dc3f2800b06464b3a3e2d2d107ae013412f83bf06e20c8c96785152b9d14de29b95b88f1f0bc48ba427ba8223ccc13d8ff08e031bcc37c809885af07bc16b4393852202ec14e825107251bb62c082a68aeb02342ba426592d23d8413290928bc31d641e345758bc208dc1ab825f288608c410b8237009a017c37687450e9e1d542ba8f7d06a2097c42b869d2b9d15d62e1829101760f5c2fe829d0b3a116c97f86bb27e615d421c46ed8b86097c27986a08d4f043c1b046a184be09a47be868d8d421a3456182bf19351a8634f869d15aa0afc654468daaf20afc65b45e18462085410b8237009a097c2a74597852202ec1eb8141029a09b40478371077d15d61eb92fb0646159e1b880a10ce9153e1eb843b0a5211040ad814901aa28941b8808e89531d143a780988883505c29444038dea1bf404c43ef87ae168c2b343eb813a035a1f3c1ef03590ea60a1814f011d0b867d280e301be3c32163d2d708690abe2ec897684ef147c38242638f4e1d7200dc01b0fdd076e21f82bb171e144c5c440c58a3e1b4204ad2ff2b35002e26d8e2d10821f4c45e800b07dd01d67ef830721890136026940700e9013604a804d04ee3d740628eab01ce3d943329327058e0abc1318f5703b63d32163ceab1eba3d947ac843508b63d6c2378db7108e125a131c095009a09dc7ae80c51d56039c7b28665264e0abc7ab826308da12a471f42af84ee10a422f878e84c7176c03282ae818b0254026827706fa3d647b28f5d264e01d414882631eae16c40628f4d1c124bd40ee42639eba10bc7b0845f0ada3d8a062c059012a098c03a829f009a09dc7b2837d1eb21734a6c8f5d0cca4c9c12f85b107ce0b1c338877503ba227c4538843107e0ea47ad80a52d2e4e5422e81892a1a03141bd802b0dda1a3408682e087cf16c4043808503ba227c4538843107e0ea47ad80a52d2e4e5422e802903121ca4a86837b095e12e2163c6652b65013604a8f55264e0b1c76d83e7218e00b406f90d3219a199422f845b21a2432c02690c9085215b486743e79db6434c2d880df11710b1e04a9327058e431c21790cf219a117c2b690d0858f02548698f55219a16c43328ec110724ba4668837d2191025604a95e484e707bc4344271a37a0c248074095812a03b4045827104e63eac2d98fa5012a0f9c0764095858e18ac04a42758202190204ac27104e63eac7d28275011a3acc13982710b6600c43808fa101ce22e47cf845f0852025213ac27104e63eac03a82c70c9219c47d2946b0f5a0fac75980e714c2294c52f81ed04ea09c4ad387e287d709c41398fa50b660f9e0018fa103ba229c41f827104e63e946868f9f08be10bc04ac0951f510b1e03a9407058d0f7635092228727168c1ae42c784e209cc7d5807504be3e941638f9f08be3ea41c98eb3085e02521c9c27104e63e944008fa1085202562b68094858f3eac1c983d9007e199414880c51a1a17344208fa1101e0b1c073837d1d650e4ea2d8fab0b66023475980e711710df60468002855f10042944159848a167203ac15900ea4c9a12bc0650bb614a2062c5b1266101d60ac825700ea031407642638aea098c1f340c584be022c00183dd03f24d7c9b283eb0eea1de40778e652daa0314a67859506fa19945bf8b9517620e4c15743dd8116000c0ac825f2b5e369435382af04c609dc7a78f5d1eb2074c2378f5a855f056412f90cd1eaa4324132846f211a074c8654257a1a609dc7b241db809e173c01985b103b501d603a92eb080501d612f8cfb1cd20abc13b826302b201d41ee82311e9e533c2fe8019003e028412b85970ce21dd4706837a87bb097c17ac08d19f50ac61a58daa855f0ac47d382b104be05647aa8265211a17f412b94cf0142027412f8cfb0cae0564132908d03a6434c03a90cd01c6)))) (q (q (ReplayFast.packedGroup 6 0x18fe042863e858b002c16246a18d161a82431c1e72781134e06684d28e431e7c46e4579811615e2249c4932835159e142856680e71c84039408babd2042a042d593021501ee042807b0116042c014418f841a063a3b8c79d0ee1065e1d381968f6f05f474f45518aa221e209ec13d1c010fd614087b681370fd404d485f871e329a42dc1ef2d2902e600580b8908f0c0c1829022907f3fd4178911a89ab167c26a483d907a2e1a1a2c3452a4120f652b82b516b920e618282ef21510976145952904b91d96a75876490570ecc12e481d8212023a400cdbf29224caa3f7c2e5233502de00f8185016d1fb62e68b628a43000c218423b847614823e4c13b0a0d0286050825c8f1f0094b8a4761963259e2394c34316a11c5e19e8b408e071b0c6cf46d7846e4b5a35dc6bb013119363268eed17c10c6e1ca831a8d97216c16c46a98c66016c39f80988d430dbc16d43dd87ba4332190c6b71032230c19082ef0dd11a4e3c087608c9b0e6c1cc8b0089cb139426892088c4f189c326850f17ed189e3138bee8b4f169c1e3418f815e063a326c5150c4f144c5f4461d810e06cc0da80410fc9108e21184250ae916eea7e8ae08b2f155c2aa8aea85530aa4b63859c8b2b00f4799457187a6023a295c549167111ce2d1802901ba058a228c46f1b66217c24b4443a3f24c6485e43ed872e0e8c1d28b2087b7187431385a903e90d4e1ab823686935b1c1144345ab8a1c5c17f905c843307dc10c42f58c365132176c0a12a090b1eacf80e71b150aee70a97151cf109962dd85bf2ace4452064c2450d51017e3c287790e05016e31986fe809b1ca4ad8400b84be017c064800b00b60234026405f84ca097c02f80c9009a002ca3582f484cb0134005881c80c71ebc03140c981120136064866d009a002c076825f19f62ccc064800b01da097c026826519f50136064804d04be1ec4338805f06a608da132c05f28d5095e13593a0809b08dc064800b009a097c31583c7078205f412b845f04ca10e40ad8155035d099611b823100160ac212bd0570c3e18ac11b8231086a07c42b8825703a611ca12ac45125f1072e7e786dd1fa5032600580ed2b0e072c06441f9868a08da0edcbaf15ce58245d841cb86a208da0c5c01f01ad045612286ad0b1e1b42037c3fd00dd03be1188dab0869032600583db1505031eab682dc8177072c1e640a98e8e1f2200bc2550392005a03ed1610969005eb008599047d002e005801700fa01340548649275e031c064946b017503263d482c70e8a0452063c66d015102ee00580a90c9201f4a109419019a075c00b8003009a097c05d83c12cf6020c3f783cd0efe072c192815d03b6099205dc07d01521924a10800b0ce21eb415d882a8153097c07780a90316002c03e92d10886031a054c25f01de062c03e92d100fa4bec0e480170016097c07780a901760bb2054d42527c207e4326805f0ca20fb46a1401781523adc054801704be14ac2ca805f069203222cac017015214ac3d5807d25f6072436b44438f5601f41eb804d04be1d143aa844300be0a9c97d809903920cbc99e452b80fa4b44054801700fa097cb8c92e325f6072405dc3ed0d4102a6054866d00fa02a4a0c81d70392005c9d7864929760a4405d804d04be0b1c1e083c704da4eb419386ca858f192414880bb07ae098630e87a90c4e1d140fac61b0131072e3bf836f066902a600b807d00160a4405d804d04be516ca1287810152017c37b856b07820b4c2b8401784be005c599805f28d6097c005807d002e2ccc02f92d1018f013412f82ed0f561d141f74017801601f40e58291017651949d7941900ba089c2c7859b002e0134005807d03965194a0c93af00ba089c2c785d90b360f5c96880c70016013403e81cb105651949d7941900ba089c9e2864903b6166c2c781d107020b1c22f845b0b2a19c4b7782610eea3df452f85430d2e20043f641cb87ae07d40e543ef87ae0a9c97d805d106d0bb6b4197192d8109ee02e822683974e7c17640c78e8a072a03ec27b04be0fbc599805f00fa56a4044859704be09ec04483ef1666017c005807d2b521dcc0fb804d0a560f143d5933d02a2031a295c089166601341d7852a8037006400d45e7a1d6431213dc3ef00fa097c599805f2b524b8c2cb825f07de01f4599805f2b52002c97187730dde07dc2f387ab267a09ec967800b118109ee0aa80c7818e045c13d45e796664b8c29545818a365bca297c66501ce29721f7c0ef00fa19b21b2d0c30f1e4082077c25f001658aa074c7a70479032632885e680fb013407787450e9e097c2fe800b0c6201f41d78675003203340c5829101760f5c04c82ab0c361764113407d81de18ac12f800b28b603249c8800b01de18ac12f945b019201342b3829101760efc12881f507de01f407440ef81de3adc1b240ef86ca097c026856700160f5cb4184f3015207dc07783ad0cea160406695db011d03be00580ef0a5e097c1b28b330dde18243b98699009a0e040f3855911821f7a077c0c901de0d962fe804d04be0f041b9800b0ace0f1c41c8629107a0d94324836b052202ec1eb882b0d26026430d82ba8d2707bc3bb82bb0b0a04c414e8338857701341c08b750d260aec0f68a5714be5644527469394a61a4c5c7483d8c920a4405d83d70f5a18cc04c483986ca516a41bc18f044d) (q (ReplayFast.packedGroup 6 0x1a2e62a86b10d16537a438c71d10e126466358c9d05822b124c7d0d71516484a263c98f098e5ae4873498fa21e5adc870498d989231ac1c18c568a6b07bc29a4983acd24c3c1ac470d8266141c344c77713050de67218c3506f20ddc344870c93174834817498782fe14fa4c2c71f07e1260e3bf87850d7526060d9817b0e2925fe35882dd025a058229ac1b5272e32ca1eec3dd0a6925f6175830509bf2a2c8c744c789be131c8814933986a36a49b548ff8c6e1aaa441c0391eb920e647f945c87bb20e488782eb23550bbe1ee893305de220a499d1a705d6442a1eed22922fa0bcc867410982120b72183c3dd126643ec1838fe692f71c549d649798b1e16642cd8cb305e925ce42f8b488fe71fcc9f49063099a40fa10cc66d0c5e086428f896d846603a24b0c81b0a890cf61e883d719f508d611a8343067a30ea11acc33067e31a210cd4512bd2042c33686290c3e25b44b08235043225ca2a8ca5f14c228cc52c8a570aa2296a4bbca5f067e293a4bac6df0dc63f5a4b9c00b225125c67378d930b391b963cf940b0f3e1b92394c729168925be620833d18dd0b8617080e301ce3aca4b6c61b287d111604e844488e311ac238846492d74c6c7ca495196da2da442f8b76911b25444468b44803b1e64502801c92d32984529838914a1259e51a849115e925960f5801c92c728cc530831b14a1258611a95e91292257e0058a4a92b7520452944b194a612c453046c9aaa6595451e468d8d924044346902292af12445a34951874a0e5c5c8494d9e160c24761493f84d612d249dc6491171216642c82ff05d23b5a42cceff05ca3b9a417d16b21660bcc8e646a9905e2064a9144cf971e0ad45b24471889a1592221c4710922110c28a850f190911c628a850f1591110e64584910a2631e2139d1b3151642c20ecd1df0db6478209ac0450e7503a69bb816503b204d4267827308e2021c0058859010e1c142e093831f921aa407485fd258e4e642214471a7061c143aa847110b31c141a0cd2d24d21f0c31c4273899e002c5a28b5104e603649cd813102662d045a583410a263c148fb88b7217909ce0058b51099e2d14525827310b22b5a139c00b16a2133c5a281d9129e4ddc961827316ea01bc5a58b491e0a1a740738bfe90b3591c5a447219a9a46ca2f4c93f22d9133e09a81652a26002c599860902222d445a484cf15ae3b440d58b530d5617a2267c3810e424f9c444816f11762d0c26794f4901f011411141358cda04d44ad44f78a1e2e94a348a5888872d145a084f7168504d64078ed102ca253c0ec937704e604d40d58b330d5601bc221894d16a1110e2218957173e15545d94135901e3b444a781d926ee09cc96986ab00de04d449d480f929e45c44078b3310b1250e5b6833d170d203e4a8880f10b319b4a2d480f92be19b44a79333268645c40058b51169e2b5c5a08b4b1496144cb4f8495111620644078b53075e2d0c19f8858901f1adc0f3880e857f0afc52f44438886250c3ea495faa2619b44adc95128b525660fb875e92af4a5488282811f992556a0c8cfa92a345c44a7c1c9281125365a985e91691252eb868a5e92934e14b2c49439c220a040e54091812210e23e2c7c51f39250618291b4927b1b0449e493fa3da0bcc85c4505a61e4b5c28185050bb2568249ec6bf0af104d609a90cf05f6442a138c271216124ee85e91b9060a47ea49cc64b090914ae2ab85550a550e1e951838709ae27b21c3d2a313e20e1a49bd03b20be131c83446398b3e18e22e8c4f10ba124d67a382f11f0d24ce18296388beb17d4b1e49139226123c24a8aba92633e041798fbc925f498c179918c8487090c0144669a4960bcc8c3436dadce19a2194c32906da023a495c92b21cd24b62618fb49257437c26190dc8a4f12ec2934927912e434a492d213061240923e7c7cf08c924863299328923f107cb70491d89222f520e3c1cf038d246e97f93f2834706a40d1808e830f061c2a249199036150248bc7890efa1bfa048c0912b55245616f96430519244e5698491191920765458cdc820b041440e4911876e06d2487d01f21820bc48b9416d8b6605b247dc28b11f60a3a486c00b1ca9242e3a186ae8ae345443418109821204142b882da9213002c545490785e6467a482c8770ac90ce65ce849514ad0b5616a8338855b121c15684849207040495548ff85de0c1485143fb90a60fea196c2e3065a073247ec74311e120de11e883691f7091c1e148f7a5360bcc8d248f3a5fe2302301d52905bd180630186010e010aa6a1582a8902f00fc47941f587aa07d22c8c81729b113562cc859109a923d6366943c8b2b00e42ca48f3806e00ec79e48f18efe1dd437f48ef91de52045c348ef96f62e1c1c48ba091db09e483090348d531e9c35446398b2618e2474c2b916a9238e5948491148923765738bb106362dfa10dcae91766086c5c042c985922eba460d5c32bc21254ae148bd8c96122a45cd4bb022522c6914902d09c6489a44ed5ab0bb6048a44bc89706060bac8044897a3020bc48184895a95e00d47b0487fa1de465c178904e831306242b241c7838e06b22adc55b2c251a6e1d3869a89f31e6427c4573810a15ca409c087102509b60f7826c8c9b0e5cb1f43ed87da193200bc29d002d21cea95887290f3002ca4648698016361238dc0850e35) (ReplayFast.packedGroup 6 0x116c12180912d264bfc2b9c8c1060d090e121960285470c7c1e14243841a08ac1a580910216025419d85bd050a116c22f86370c4a103c48d85730872143428d815b122a18dc1428217042a204418683c31336512c15182428ae708ac2e184290562176c9f9944126f215cc36380a70575246e115834b25fe0ac448d45bd850e08ac1a58091012a116c22f8637036a062417083070b7a09bc293942d189906ee97f95ab0375265e32592f88b7b43447d4922f242e16f435e491b890a121c02e81bc922b26ac56392a5154e29dc3ca86971776540a477c8ef006a00ec7ae48ef9fce00dc7a04873ad1206e434e92871e4e3f1c87d85b31cd9195682e927909964a0a09ed069252e13449454091812a170c22f8155029a054402286250c6e246c21c8091023a2c4409e834f07f24b5c43996928ca30284143413daa7a0474022815102aa10e40a0814d02161ecc1ac861b027a067c0478361019e56ac48a8996827b05440aa8439029a0cec32a89c100ca1084460813d0ca223ba048c095008a170c0a881550872189431b845b1236117c08589c3050a0f0c090944b020203fc081881106fe02442eb88f1132d270e0228155138623c44e081210a7a04042dd83dc938705540a8804502160d644e081210c36024408089968963363c2584999853a088248dc91b050a189404a845b0216170c0a882310282055402284390562019413692dd25fe266411582170872167448b84269237025422f891b138301140818151029a05540908439036619540bf8425258126fe1fc84849237189404a845b0b86042c0a8815506961c341188439123636aa3b0c2150ec1245e363937e8ca349ec94084c924ed1106220835888070f5448b8358831308ec123818886fb19443c08785054636bc2014095812a05741be49bd87ae5a4a1bec37d086126ee195836f0131122e067848a8cd319a486d49b987a60b62425c2491095095601480cf04a90df61be8094936f437c8c482eb24150af681f82f1231506b615e81ac936b0f8c3d945bb95ca16ea4d9cb6717620ae453049b1a54a1a644d549af949e29446bb8a60935b149c0aa82ee935731dc63649a99e320bcc77849a781ce038c7558a8b1d69217e28681db10bd0a5e14b82da934b0a9cb4949819e5a13347944951a54a145456346cb95163fca0f4c1e915d10c6eab783f105461b2a04ac0ed012a0d4418d83b707560ee430489510876143446e849512c5254604a8351068e0d5418d83b9076e0eac304833b11ce10ec42fc50d10be258a18dc0ed012a50043bc92eb063610ec286815512a254c40da845d12fb4be44604951812a0c6c4be863728021e4c975834725a60cec37e885f92a22ecc5cf885f170125460f5857d1116230cb0686e90d6e25424becd7503e50c6e04a92eb25a618dc19d831b087614340edc97d092a076a4beca3314be5824530431b812a0d1c19d831b0a1a10ea18dd4010f264bac96986370c1225f40f589810636269459d82950d3e326a4d2d6091c461adc587431b83d60ae44d28ae916ca0c6ca5c8b80934b582471186b715b5260631b81eb0afa222c4618bb316ee1adcb0686e892fb298451987bd29aa0a52474cadd15c2217c57545978b2e16ea425c36105491d8614f81128dfb294452b885f14c11b265d9855915d11956043898110b513864748b72898f3f0406f8f2088ff1e7c3744403a7161a3a0c5d3630446062c090434da54a2a9c2888ac684d74d3c155418990961b22050c1b3272e0282068c91b086900ce019803d1d7d0256076809504d610ec31b80d10bfa0a1421a85d30caa1084241847f08c61e340a4815502b60c8c02394e910260622135c43b0a3e10ec0688095053e08c432988c10f0a0a1431a89a4812b0254135843481930324118426b85625a4a064c34d1b55025621d863701a20a1404a863508ba09ac28f824707ae1ecc0648155036a08ec270426b848e0f5c21d820504be08c41098217277a269c37e840304d607ec40d86fb034e0f74263897d04de26349df409581a218dc04a84630c6a4bfc12383d70876143421a85fd050a081419d959b055626a428c8403269e4dbc2af876105c212c24d4c8c106b2186c4d24095812a08c24c7c6ab2c1a263a263c97d098d04f609e8358934f1ecc35583f102aa149a4d2c99702aa531c18349a3864e55ba44ec89d0246587a158c2b1046123fe1c18adc8883186c4cb40d181da034421d86fb11fd06ee243848501a659aa068c43b04be57d40688231086a0ac421a80650bb61102068c1b92d26505c21a89a303760a9415384fd01a24ca24d1c435282e56624d0c0df1ed1262e44e863f0b36048a270c1b92d12262c34e903509c2484a4cfc21304612676114834d04491a9e15281d103ae1a9a16acf7b05a91c2638482289337085c10a88112896044a4ccc2a70c7e0a943c2878106c20404540499193222c6c137855905822cba09ec13d00dd1e261b092fa8e1b4dfc3c4870c85ab18fc15281d705aa0d824c9c3a7132508ee5898b190475264e1c78adc91cf1e7c3cc87a31951033e06788e692fb25f45458992891f123c51f4997acfa0d624cad3b7220920e687e84cd221501ce03982d8834f20e4a0641a1834e068404747f386060c1482141bb9fee1fccb3285f5009e06ea09dc0a7027505ce2e781729327431c8bc82f32425))) (q (ReplayFast.packedGroup 6 0x29e31b809500460a1408580bb0a3e05949bb894f0e0a3f244119669087210ec22d8045014e4be46de875f084e06949b140bb81ca0254011862f050a042c09a81650876011422d873b02ce06941e1826f0176048209ad2f110e62304a0b969281cb0254011862f050a182408583b71c720eac59981f719e20614072816502ce10ec22d813481cb2ccc28692f111ba583424a80e484df2dd44a4827683b70f3449d4185887e258a04ac02303b60a140858185076e18bc04a80910b861ed4137815502a2260c21c898b2d2509be0f786ab08be103c28f885b00f20c320edc62d04dd06160118285021618bc04a81db081e578c27a86ab0786147c9be944b038a06140908029055301e423e41db8c5e02542e1845b00460a141c08609021602441e883ab06aa0d1c0fb83e30c4a117c207873b03b605540a8812101fe040c386853f00de363c2a841db8676042c170815d08560aa4171806f03b50b8e6c58cd7189a16ea170c16111ce217a143c13b2d3109be1dc87550121039679380df1f8d034e3178094804718dc011407590ee18cc171402380465864011862f00ea1704085826f2a26039422d87b501a6117c3558d2d1b7a0a1c39e851f0d06091c410823b037214ac4c840d380ea03943da826f0046042c069804300f210bc3558d2d050e3f2434182490226168c08781c502c5039613783d7004601d408580e50d56147c170811d023e0a1c41083610492168c0d042e180ea18bc011826f01ca34b433f8683119649a42e0810b05ea208c355851f1b7a544c1eb93630476089c58b82e1132607444ca92ad1322123c2ab842085c3042c9bb89950a8216ec4c840e58046544c137862f00ea170412f810b01a601e4041926910461aac6968dbd0a3e1a0c07282f5276a1a9c0dc824907aa168c014830b120909be011862f2a265a4a069d2f102c9008e03a86ab06ae18bc04a80750216117c35586fb08b617046de87b50e7a34b4341840f24d206dc23c830726fe05440a684b112661edc06988c1098e008c170826f2439008e0118998898f363c37e430780ea18bc04a845f0d561be4696868308b60a1c18384790cfe06d4b4988cb162e08ec460879489630cec25881b9130613da23cd2d30d550c1e10681bb0baa11e203ac6370c5e01d213bca4f14ae294c5308a5f12961adc0f68dda843f211c2634189824603ba03ac27712d2117c22d8075043e50040fb87790312054421580790c3a1214183418984ee01d410f94010ef207dc1a387d912d223cc22f840f0c6a1894a54865112060624a8d806e9207042c090810302021c3403789ac8ca34afc155865080eb25a4479845f081e042c03a882112060482479c96904ee117c22d87d911e6087c0aa891128021de44a0830691e7544cb4988f30bed25a63ec809512d210ec0418079050e01d4a899693255609242a94969812a01d41438277012a544c3ec815304be5a4c2fb898f048e269c4b447d9a5d60244b0c42778c5e09dc9698090860f1f64183499b853a0faa011c98d0a1e008a4ccd19d243a0bac87a43d5870e0f524cac45d12c215924c9c0830296088a4c8d0d122fe0b948dd482183de047c962893300f2059a3e3c41f11791e5681590cd05e245ea1eac995151626da0ded363289a06f21c1c3d507050e1e2868386874b0e945e940d381a652aa397c05d1331005e0e880168aa7081c3e343db8f2a1cba08ac77702290aee2c982ba8777007c1dd4321867e0c821c1c7a907b505d62a9817483270e0c0c947e387a21f8a3eac33b0fa91f66210848f1042244a24ec52b1c95108624e84950fb10956210825492df2f849898c00891710d42ed8230884310842454953ab92518a4a0c46308521212471d4b9059104ee0e781d70275123e4718495091e238a49fc38d168524ce3f281b283a7074c23143a5872e0e2c1d28c4e83a74e5405281d32a1a5a5c014842129b124560058aed05722bf2476c1b50016215cae787650d3a045c2ab90729163366c5ee484781ce038c75c4811a57a47323b2caf315fa0b0451a472181721bb473444d989b259c2339c22b087515ce06a832285f70d2cb4242f98dee4bea138d4bb043a1e143b2426785722a5a03ac0750ae609c41338fe084e30bec17c8ff280eb09c4423807481cb07bc07293cb29ca0ade04182b68c9f143c4b745f78c9e17dc17d82ff219919564c98b83071a2baa31fd6050c7e582a327c5f7128242e231fc6df0dc64a1a1bcc24706f1186e39090b08b7b07acb0b457385fa0bdc17f903483b307648ed437d820a0b620c4c18912a6589c7f54243883e193c2424189a05a19cc86740918c6e0254048821f0312116c22f837d03120a1410f8243282e100e1ab88c086fb335c1be83b11b164dac201865509c61324829440386ae06e21bec3c3285a335c295899085ab16cc35e424386ae5a4a0c4c21f0a3e18dc143809105aa06d40c4837d2d26090c499852686fb0d5c10f42d588be0252151c2c12b29090e0dc88ed1161087e151815d0486025421583591c02170c312810b0c36100c31b845f02ae1ecc021845b01225a4c97f8573050a0b541938059043e0c34408857507861c8c347837d127d14be90d921f0db6488a151c637012a117c12180910b8616f414283592d2614bc193863f05460a92297d59f1ae214bc6c5463f864e0b4c31f45bd812a) (q (ReplayFast.packedGroup 6 0x2034ad591a3052219941624023801657a42d58a4b004619b22d5d5e9235e002c2d58eff085e08ac33691a70e0a45dc09a86e314e516ae85791af001622da017c5b3005e3bea2d0c5b309ff014427f459581da04d22bec665234514c6af4813489f7082c1fa87f70b06331a27bc00b1c7913663d587a928b512365a181eb0e2659745a443f381320fcca5281b6885b529435681b70d021f221f6d15f2b564a3211ec48525f210ac2149440845b1ddc47541c1826a0a3a0ccc7f309b1057e02784fe81b7070406d81988187030c4ae4129ae1e1b8c36f911281a308dc074402795ee57a451a80270252125457e4027abd228d40f580270a1a14542878aff15f21b0c0ff813327a2104c57a80bf01a22c0418587992b1615ec3b6863d11122bf445d88671c3e1a441aa83ed0e710346b3486c3017224a43d38719047a026498b8aef07a20f4c5798af10c9a0efc1668dc8804f57a451a822d15fa009c5768ad72a4e0ad45794027891a2bbc2168b012bd228d40f5802715e62ccc4138afe804f57a451a81eb085a2c0406888931066222445d822d15fa0f5c580802714322bfa013c4f716021e6405c95250c1224f41ab87ad160202e404c80270e161a440af8734891b57a451a80b9091a2bcc27d8aff069e1b1427b82b529862bb227dc48d15e657a451a81eb085a2c0406884ed912620cc50c448d845a1f2c57e442d845a2bf43d480b92ab508b6af486570eca10b46f1822c885b57a4aeb422d845a2bfcaf48a3503d63de444988330cae2c042168aef14322bcc246860b0ee51236af48a350cae2452216cb01045a2bfcaf48a3503d6209a116cb332bd228d41608af282bf0c2c57b4129abd202e44b3857d025104563558743022904a60af822d02522bf424a95e9146908b62268afb08b2116c57b822d08525b5451a849515fa5494b88930b15fe2c043d8871107da2352116caf72bd228d424a8afd2a4a2bfc28a80e31f99057e1168485146a125457e841d02522be4214842b15ee143c6c84129abd2259c323859515ee04a42a3854906162bec315967f2dd504a628f8aff0a362be435a879f15ee143432395e9146a07ac49493b91116221c43a887d2e222c0434b8ddb067614c497c8b1f048607440e481d7082610b40af87b909f6044424c812909da118c23286ab091a2652298c43d089a2bec38885308b2b10ec0468ad68afb151c32389290afa113423187bf0486103440d457d95f6152457b45738f4653fa2b3c8170b29154685e8909238914f696591c723e213048fa452b8ef21a4a195c09906560fc2290c037256d13fe018954489fb08142d184fe891b10042d5815309fa00e420388410ffa002c95b848c89ff096c12c836106b91236873848d1dcd13f675e848d1f79035e2b181b480ab015406b44f780162b5a087c1d1021d0cbeb5f8674818722bc0618fbc860f0cbc18344798ac61d8a14cc7770531098e3d38479130a098a27ad059250e0c2487b44d9924a431a063c58f0b26031a263c5d3267d12c627f85d70d0a1b42245c19f01d508d611a85150c9d11e63bc87810eb90e8e1d1883912550f563b586e6879b0cc447a944c80b7171c02d40c3818624b21ddd0850e0905662e286f90c0205621d1c4d912550e2e2618f1284ef16e413b432d8ea226d2185c5570aaa2c02132c5e523624454178907882d309940b44185830a24fc56b4115822a0262003c58f000d0c1e2ea809885c718342d042e1912e42ac493427784d244442da911284d316cc2d785ad2229063e0c78ede83a754349ca825b0e4a14f20c7cef305e63c6a0c4d5290f1609720a4c6b7151d043e0eb810f019d03be5bf8b5705722942068c7990af903260c7808d031e0d5c0c78351026a032406882690e921cfc2e086ad0cfa041a072c213162d034621d851b031e0d2c0688435091608c4072946d0ace09da068c0ef0a360554064818f069604d4068845d11d9041e05c8e6907ae0262077c351031d034607780d1046103260c78107086a5b240644107831e08c421a843b2bee18ac08581070d560622083c2e1031e10d42ed843b00ca51b409a810b0ce2566c20e87e704ee35d40ad8149056222740e883bb020e074a170c18f0876117428d8435055f246c9f941898c9207c40328188855b26e43204277846201942138573056109be0059640831f063c28f8521087509aea0c827b054d063e0c7815d0a41063e09a80b904de10ec0ad851b04d604d421a82770e9e1d140c7947d0fc20aaa0c7c18f2b56019444e82af0ace0cb213bc26f04d604d4a3c945a84d704d405c813504de10ecb4184350a3651f4a2d95ad04d5074e02381d284df18ac13b852104dd09de0ae826f826a10ec286851b04de02e4a35426f80162d2c5258b4516a659245a841898e6613f4b73418587460e2c56e41358c6e008cb0c802306ae008cb0c862f00461aac1a8809081cb122c0c48434814f3cb477c82f31dc5025694090f305fe4792011c6370046029c3178095050a039428f8b330e0a3f246de84f50d064fb49da89a481cb0394053862f012a008c14281350856116c22f81851182505c1569692830b1aac31f8bb3173e1554b069282826b039429080a681cb008c053862f012a0a14304850d02a64bc40729693068a505c46040e5876e0eac4b188dd068a583407186651fad02eea1e89792a6d) (ReplayFast.packedGroup 6 0xfc2191c0af06450a36057828c848b02bc122423f815e08fa111c0af0445083e057820e83f702bc0fd40fd815e03f207bc0af01ed03ae05780ea81bb02bc06e4099815e0262047c0af011d127624e854d0aae156464c46dd822e1a741e846cb85ca0bf480446c585ca0bf480046bd85fe0f422b4c56901a30d54af480d0893f004424f4561869e1b142b086cb25a61af2368c04108151b2e59986cb00ae15ac1e346cb8ad60f0235ed5e928b65a9473446a780221a9a0b9c5b302e51aee123828880ff02bc0f7807e8d4f007c425404b8ab2012a349c91f132d07860f0948e8d1307bc40946859aee2cea29ac535081500e6818902b1fc21a14762803900163a0201cc685007240cc7628fe10cbe1fdc9748cc30d0f160c3c143eb87d6520c1054685a0561a14812842b204e00e48198fe111423cea01cd02b0d0e002c22e845f1e7640a4812803901c6025c05987dd108259bc8184687abd21a1c817902b0d123b142159027026a02e4005845b1e7640a4345c48501c620b2344c1350016039c0da80270aae29aa343d0250d0b24247f04651abd20322327c089085603220f9c5cf03e50fee01883fa838357a40e0447f8d3a1adc23f45b1826a0a2a272c0d3051d101e68684070b624302271c4bf0f81133603887cd0be1132e3368a5c87af144c9dc431181ce29c213cc4e5244901ae266827909c6132c94740498b5a0f5a016c0e1005a1f4c3ee806b00120122187c311061e0cec40243d58ece0f522dec5cd1b0205b444f80012a150aee2cf82ba84eb200c13a45678802159a02ec05d13350be6113859b0406163c17c82208b4b07b4af485bc8823171420842bb8b4a0aea043c087126519369d28980863755c418d4387870e24da323d5e9149519067a98a8b1f1d18c6318866c8c6b011496e4631a8d618bc05c45a98c6216a435d430b804e0c2c2ac8bf08c4b07bc186461d80162d22309c08d2de10db63d6836c8c1b0c249304595851e20ac14544e1962e176ca6c44cd84f204f2223c2811a990f4612083d120850f5e32f846f1d26105c456424184820f5c76a42419e9641dc06f824120f2002c033844720ba03b4266866514e1133603385948483090482586610b5a037c016800b1002414482e8459085241cc2b6906e80a301442d7444787a23d2c82190771fe616cc82e866d0d7a116c82844178b9a21149748447082d0fae2d9865f26060fd21ebd07707a2410c215904b0b9a41747f98b631e950f4600586ca86ef0b94011429781c22392039c56508b24c5c14b945500e506467c98191202d09ee0eb833504f50d266d5834886e30dc440891fe86e30dc48f884cd238d0dc695e84c923850d362708a4e867b2c741518a3c856f1ddc3bf878507e50a96af4834c815f57a4057833d0f1a1df41eb83d12d2604d433542018a3e2dd2057d5f3015d07ce9808da6828b06b40f7851f10762744af486f903e60adc1de8201028a5104b78812f025a0dc408582a5049210ec207802886e327440d695e906aa5a4a0a2c1ad06aa2744af489bd2bd2042c041807903de0c340d6814503e60adc1de813500ae0dc41bb870114da0f4e150828a86ef19fc934855f0e5508061008dbd2769080610680af25ae07bc9bc8437040219fc8c2437183de57a4085808300f205140d1830c856f07bc28f93cb04a707bcaf4810b07ce539415b937883e706b44e895e92e3506b64e8851f02ca57a408581ef02c6020c2d18b3328b65a4c09a8e1a81230354b4940578a3e02440d68165010607bc048851f035a058c41d87052706075c1bb80b71f92015c3d695e90216168c12987c30cd5015e0f7851f012220ec0d687052706058c0eb837702ca015c7e495e903e627a41da92691b7a0f4c1b88e6887a7004404089eb04b10dde0be860c835b06b41d882d786ae57a41aa8255817259eca2d41df88b208f20d6c1ef01223fe2068c35728b502de0f7844a812357a408e811f016e0d5c1aa814106ba0d8467d851f016e05f41d8809129960dec39188f11a5a0a3a048c34f06aa05440f795e912fe4b1c34386ff0f5a024414740b7823e047428f817d07a607bc0d681df04aa028c05b93ed0d8a0b4c1dd87050b8a170423440b787a605f40f7851f023a047c0ef80d1016d095606881ef07a605f428f811d023e077c96180b78e0a4e0c9be80b681a307bc1e9817d0a3e047408f81df035a027412682d701a1077eaf4810b03be1d7a0d6c11f023a147c0be95e9021606ac1f5837727060dec963805f035a095430941ad8356047c08e817d07a607bcaf4810b06c209440d6875e8c2706ac1bb811f02fa0f4c0f795e90216184c0f081ad0b4609340684613abd2253c04e805486ef05f4345837687d7047c08e851f02fa0f4c0f795e902164d6c2c2806106c2033c1f5938329bd18362b8837e89a3494c93184d12081182e78582f31ddd18068da921f0dba488a2f2d0ff098a3fb22ebd3831f9220da281c6890a0517560e481d702c516ee2dc815e8b5f002c47245ab88ea15f636d9548804742bc01180371f15008e0119121235e173c85791a309bf002c42988908047008c8d180e31f15008e857800b09be42bc8d7800b004622dc77f40238afa008c8d78089085e08ac8d191a722ee1c1433286e315a115f601191af0b563bfc044857d14b916ae85791af00163a0430987f9232a))))) (q (q (q (ReplayFast.packedGroup 6 0x26e36880590082054c0a881f72bd2042c14880cd109a11cc28281d1053a03542448b33267a0f949da87750f5616642e48dbd06fe15041e2849d08ae097c09a806f252e4a2c9389163252a19dc2da809a819b1b4409f805903ee1114066848905f108a602087e2839b166c33f81cd04510b7e2a08ee51b7a206a16ec0450d06102c2b19184822751f41d5834c820b0b74082859105cd041616e8113020a0b9a16ec1f7267a1eaca898381166618c4af482ed1ede0eac16f813102c6143416489b301de1a6416e871308120ce446a8a3285bf18c416f82ec869b0d3416489b31aee03ba176d5e928f90b7ea898f6f07560b7a173c6312bd2230417642d187a2008c173839c822707dc99e8777289a1de4168847b01061e22082c1f7267a1ddca2680d5144a041408942df83ee4cf43d58b330d5618c4af4960d03d20f4408b8ba106720b7a176c1f7267a1eac59986ab06890b7e0558b7a822707dc99e87790eee0b7c16c859b287e50f402c808302250b7609881f702c6143447486ab2c1a02ac1e8811716f50ace15981f7267a1eaca89838116663dbc1d6800b16a612345a842b383ee4cf43d58b332a2657a452f8a61056629440558a331ede257a159c3ab075a292c3078a32855b2ecc19f8b76824f14ec09342a7adfa1a0475d428d82e2070a136c0312b6d098615686fd0519094617e86bc841f08541364207854656920bdc17b15be0e345bc417b873223fa02ac64b00a9051eaf4817a808f0ea40a3804682f71d5483f868302f60b6c2e2856b0d5906462b78f4282f705ec34185c5040e19643a6866e82f71a0c3ab817b02020ecc1d7836b0b8a1d343a18077040e083c0d286ad07e606dc3798607089e4b44013895303221f5c32341918322479a107c6831bde1d5c0bd810d1dca007c2e282070c9617fc3ab846682f70ecc0bd41b1822e0e1a0bdc68305ba17142b086ac81af2f645ef8a6705662f7204ed5e90216196203bc09d00ee0fba04ec1ef013a1d543a98077299a57a49b392bf03664e5c0bd86750bb101deaf4810b013a035c3a987490e7e1d542e092c5257e06c43c2867d03de01dc1f985870d5906c604e80d70e7e1d24a6680b9013106be0a0826c834b1d343a1809883471b945ef411582aa054c11b40d781ae158c0da809d035e0d5c38b815d0e9a0d2c0d185810229068ea6680b881af158c0f7809d023a047cb0c834b06ae054400380d70a56122c0cf8361047e08c206bd4cd023a047cb0c8141013a0d5ca5280d702aa05441a595e926ce1e24392800708221c2411840d783de111427e409dad020274af4936708f239a204ed4cd0346158c06b82612bd2042c04e8c830362069415341b18ac6068c04e8728834707bc2b195e9021605f4a4a83b504a2068c0d88e8d0e29027604e80b9041d06be0f781af1b2e074403b93c2841f035c13095e902161bb40d2d2fb042a075c066808d12f502760f7856301ae09842fe809d29c60bb40d7820f046d068e38f84a681af158c39080d7076a0ef40d181a5190607bc0d781d125f61ca69ca84668e4311e406b83bd2bd24d9c73447179b2e07bc0b081af03a201da0d1c1a501ae1d646cb87450e9e11e41da83bd2bd24d9c3908e6903de06bc0d181d1027911e631592a910c1035e06b81a58e2e11e40d2856319065a04af49367023a047c245836110c239a2392c7a91cd11c5e3288717299a117c31586210e4a12a40f794e28e4b5334af4936702791c5e32894cd2bd24d9c3158045023a0d8473446478e52158438b8b448bb32554a2d409d813a19d2254c1a509150fbea6695e926ce1c92197c54914dd068e1da8445053a19d40d1875a844f018411342618c8e0ed4a6695e902164d9ca2d8cfb0172136443c874504c212a437683ef0bb20cba392d45b09b221e2323d4cd08f257a49b3862b28b5190600586470016155caf4835706a229cc53385152c8917c67e186611f8914d600585f087cf5624341840b0a6a0ed402b86aa8553002c95b40518c820aa406f8051216642d465690c280a32a2c8e591bf0b720142154cf0115163b62129d41f2de1006600780190551023eaf4810b06c20924047408187ce05ec129407fabd2042c08f813f00fd01deaf4810b010201dc03f408f8b46023a0dcd5e9037109be1378c130c621c92137c3d92bd209bca2887248e57023421c47258e4a304c60f95e9058229fa392c725183d028e051884c8e4b57a453f800b176e2d74b92835125d6308c7b783ab160a34fc6054029805212bc3c3439787320e5c01345e7996e326a2f2c91d14cd0c96192862689af0dac19544bf8bca12fc26b8fe8827b02e497d8e6880d704f4035906107a10e762f3839d07a21c361788022873b0bcc1ce44c9804e07940f18a66827b01ac09e83d10992417a2d4c3270d4102be05785a8856f02bc15b40a3815e028a222c0af08890456057811487e702bc1f94503815e140a2ebc0af0bad098e0578262865702bc1954329815e0ca2183c0af060d122e057848a8e0302bc4074159815e05621bec0af06f91bf605789ba84c302bc13041a1815e06820c5c0af03151046057841084af02bc12b4105815e04120d1c0af03451b9e0578836895302bc2544473815e11ca054c0af01510ea605783a8828f02bc0a346df815e1c02030c0af00c10016057800487ff02bc1ff43f1815e) (ReplayFast.packedGroup 6 0x189c34e804522164a747e982cb24b5030e05c88612bd2215c0058077004e1b74ae74097803a02e4430822b0426085c12a95e90eee1dfc11680c309ae09d40fd813d012e5102061d3cd0a8e08b41c0801d06ae57a412a80b910c208ac109821500ee0cec0428185029a005c02295cf1f62055400584370962030c1d18a8b1cda26a200bc3bf030203ac00b85a6830b002cacf82651ae2061433090a117b906c60058077004e02e43a681a5048a025c21b84b10362573a1b3c7a10f3a2f7219cc00b12dd0cde38982cd071e0d9a069c45f01a50cbe9d9949c862316e427d42d585aa09ae044826a861b15fc45642dd85ba0f9a16ac08d05a9043e49c84870d021a0c08742af811a230209dc683028e1aba098c5c50ed1048e03b808681db04c49a44087810e03260a88d1e810f57a4064864f026a170c07684f32d06021c09182b10039021eaf481350192170c07694ef0c7213cc214804508b6042c211813b26d2141c987877704ea09540a680c90b8604d4279842529e63934043821e84ab0d4400e40ed8c3e57a406484290c9e01142e1845b016a08c4157810b0462176c2ce97030f1e0aec0a0814d056211141b09418816b57a4076405582161bdc02a4021804247940718f9480430c4418691c5004247dc8f280b5001602e43328a7128d619c482b87a908b6095453a802708be02d48fa94390a9629ba188c02123ee479405a91f90cbe19b40058a70861b42f47ca803f080e21043fe847523ed008601080891e0902d6186862f062202d48e24311a17a097c545430da17a47e418691c50ffe47da186c66d016b57a47ca91e501c647dc332800b14e2479407191f70cca002c0108f050a6210ac8fc91d3199a114445388a323b61f6c3dd8459016a185c2ac91f480cb02240764021a3ee00848fc91e5217a0fac7ca4021861a449403391e50a623e5407095e9087610e422d80650bb6080c010800b081e117c53591f50aea0cba186d0bd00ce013c2d9896b0b5d01469c3805086170bb4b2f80df1efe0bcc7a942ed8c163b62173c44d2dc900ce01f8032807b00f401d8edc85ab0a3c00e40f989ba03e2169c303060a0f42159c2ff06ed087e09a800b0192117c185813500160acc535826b043d0ace09a800b004e09ac10f864084d704d412dc08d00390956b1b8a6683a70f7c29141858016198c188407f80fe1a220abc80b11bd03b609a801c818b1d341224049818a012480840c580162a2c7ef40978a360312024c0971d86405c80f800b085610bc044901320360124810845b026a3ce480a80b90d1501260058049202a11642b6901c812f025c80f901701ce019c33280ed046e132a076c06701d9025e005845b1e72405404b84cc803b007459981570cae002caf486ef030a14545a44185803a002c0c28b4303a6002caf48a4b03d6055c32b86ef092a209c5a0869904aa00741a3951305660e04a23802684ab002c0c28b4302ae195caf48a4b092a07ac377801d0ed609544918b531c461ef419d82b3004d09563b7876d0ed6002c0c28b4302ae57a4525969f1116230c44386570dde007427b83db03a7248c5a9418582ae57a40058a4b2d3e22249a281850e262d4c03b8027015a2d220c2c1d3030a0f2c0ab95e90016292cb4f8887103e195c24a81eb0dde1e74a3e88990cb6197431e86e50ee22d1c1749239282d074e0c281572bd2002c525969f110e207c32b849528fa02e43b5942904aa05bc013807712e62d4a0c2c35b001606141c781d284ab002c0ab86572bd21bbc35b8b410ed61acc525969f111222ec44588c3110e07ac3ce801d04aa01dc5a98699071e1cdc4a284f706761baa12ac35b110e07ac0c283471289074e03b8b5282af002c00e8631169d0076af4945b0cda007467d84e102ae002c1358a4a803b182412a815728b633ec04580b90016074ca5d838304b6116c82b92ff0bca103c22f861d0a6e07b41ef826b14ea29cc53786970a2a1c4400e426b8016255a12dc08b0172516c0e983830016032417687770af2191ca2682d3074a0f0413941d383a633eca2d80b904d617f4b5f825b04aa002c89481572ca6116c22f861d285a0f7c1ac91fd217e477416a8f9683a7516c0ab8cfb0016164431480b904d617f42f282552252594c06481d30c3a151c064954b05ce58c41ce92ab03561782173c211111a4cd20e9c4630016516c176815719f609543bb84d90af2191c18685e50c52187c04580b908b6117419b96bf04d633dc0e9861d0bf612b425984430d1a0b9c013811f09f90cde22e845b0016191ca268caf2c620b4c1d283c106e2186a186c5790b222894169944c85db516c05c867085cf002c7198b5282af516c3368cfb2ca602e4b3d970320ae022c00582e70192103c22f845b0c3a0bb400d815702a214dc186849d00060574192927a85db002c5258b530aaa087a173d45b19f6594c05c967b00162d145a98b510d56547a114c6f3034a1a8c35286f6827f04fc128894c827f3b646ce8ebe81ab1d043a5809880c70d5403140cd838a279205dcd351d25026e08281f72bd20544020809b017608a40e880cd053a4cf41f2840b0eea1eac1bf85b10789033602c809b0176054409f82210da20f3205dc1510356544a04dc0590082054c0a8813f03ee57a4085809b066e1f9405d83ad0365026e0a8813f00b21b4404d83cd0441)) (q (ReplayFast.packedGroup 6 0x2ba41d08247282e2e5c3648491214223345ba888911762e7cb0686ab09f2045c1e8870b0022076a08dcbaf171e0b04af48a5e823307bcb43823e8197475436d91d8812f0f0403b83be8113008426d804880b70c0417f8ff080a3117c04340479e2a0e2c78c401594a22de41608b7e8023016c04485310112011c0088e3901120a3c022846b0356010400784710a510046044828b001e0044022804100a2032c02384d5012e0a3c23581ab002a23ec3e787570e8e1d4432985c703e9011e044805100820114009859b0d9a180c19983350bb6073c0eb8047086d043e9a280ac812f08944e5825d04320cc4556969280a3016c02840758566216406f89a100bf0ba47a84051819601d4007804100a2016c087805f0026022414783ab05b20a2c11c83811c723dbc08885972bd22ccc1a685730d562c5c460821b012e07a44d7816f06160cfc5b44075801e0114020805100b6043c02f808905160a3c1d583811c723dbc08892d704421cbc9718075267a1e4c3d78437008e165c0b580970b22230204bc35f03d101d60fb805080bf0864110853b2b51016e0228d7480a302240228015021e0a3c145811900a20d64af4811f02aa5a4c123824b078608a43d3805a80a3046409e8041012e0224087828b051e0114123824b00be01445ba811b0e09017e044810f0516092c123809702320a3c02292d700be046c2a880752bd25a2428a81b880eb005403a411b802a2dd403ac11f07861e9c3a186a500e9017e0098089021e0a2c12382d9012e010408d8b7500be253c155411b808a043c0b4804100160bb4185882f15163a0c83d409782320224087828b00820114009820102364b5caf496930522091c58b82d9012e0c2c52e8a51149e349c166866122e5025e044828b051e011400781810de2025c2e981a51b7906063e786aa827b57a4b49411b808a010421a41198cda043e298808881fb08dcb494085810a39a2044c08902aa010400e82310112011433940cb808208da044c041046e007203ec2b30bd100d601a803f006e3eca01ac88321b500ae06584830216091407e86ae804b163c2cd86c107750006754856701d60004217811a800314340128ea90ace03ac382802b006a117c04481350b8a3f249c1800108560604477810b08b61214087807d033a12fc278954e80fb1a0403e410f89ce1c0c2798286806b159c075850d004a3aa438285c50002061421581810b9a23bc044810b0da6068c0d885ad0cbe1a042ee8415113e210c976846d13a22302000c0250076012401b856701d63aa400086d308563cfc7a385cd0b66178c44f8843083613bc2788f4309720b9479b40258ace03ac75480010da6009408c810f085623bc08d8035036200dc7a18f471e7e3d243c884f1027906c60008185033a068c0c084f10b5a04f632f85cd0c32106a01ac11902360094754856701d610acb7e88ef021e00d401d8185033a068c0c084f1098a2ad208dd4af00762252087c56701d63aa4477803508b6170c08c80250056022421581350216043c22f811a821f043c4df411b92a6108410484bf112904662b380eb085e3aa2012cea9004a159c21780ea804b3aa42b380eb0856009204ec3c705a900960128ea90ace03ac04e811b069e4c5c01a80010da623bc044811908da121422d8d871ae209942e6841904d2197c30c41198842244c08c869f04810096754856701d6027408d8b350d860e143d38257096a00943d3852d0631046e36f86f30f6a10ac38e82a710e102762b380eb1d520fe42e28681011223bc085864b080600d62b380eb1d5257a4085813d2cf6190c01a842f07f221dc3da4035acf61e143d6856701d63aa401a809d085e1bfa04ec5c50d06027201acea90ace03ac215834f027a350c32b86d3006a00ec01b8f351e863d1c79f85cf0b66177c44f88430ace03ac754842f0ade52ba01acea90ace03ac2158181033a159c0758ea9030a0d3c09e8d430cae1b4c2e680351fba3f6c21788950f8215bc25f884308be227c0d185ad0bb900d6754834f027a350c01a8f511e9a046c7b086fb0b19068e7b380351fe106767f480351ebd06167f780351ec906067ac80351fc904f6322967a81d7205c7ab80351fc5035e1308d8a812f14642134085abd20074042835710ad0216af48097010a0ce204bd5e90676025c1cd883503da20c444785f32b9d030eb508952812f57a40058a6703d60cec00e834b17825644ae74085810a580c00e4085803a57a4042821304aa18ac106800b00ee132401395cf05ae215c0618367012d030e08b833b0016030c42b4085803a084c106800b2bd201dc12a84c9004e0cec05c886106ae215c1b380850222573c04b80c38aae14549dc93e7266a222c0df8bc1103253da04bc02707322f042ab851527720c844454085812e1a4412a801d01722184af4835710ae08ac1098217001601dc26480270676573c08b808500720e644588bc114ce035c24a85150d6e146c836866103450216a5295e9010a02e40d28757036e17140d84097abd2095400e80b910c208ac0058077004e0cec061809704ca35c425d8661033a061204bc0c3012e095400e83570456084c10b8215001601dc042815501d6011421d40eb829a055400b812105de075419240c3812e00741ab80b910c2084c12a80772bd24c5c29280c302aa215c00595cf0816) (q (ReplayFast.packedGroup 6 0x15640c08425193a114c05740b5abd20e7c2108135016a32542268466816b57a456081e5179602d464e41cf8686326a0d2c79f2bd21084b3080b4815f15746f284ad278a0e440e7871d0a121ddc3c280af0eb6524c234417380ee327205ac077165d025e0d283c280a319440ed807702e6117c05a8051036a365c18f835106ba025a0b9c62f02e5076e0ed95e9043d076e3158173816a57a409a83510109013e8668f0d2256487c018804f02e5071e02e863483371b0cae34195811a04cc0d0416b80ba216a03fc079010601fa087c05d0b010426298846681e31ebc0844005800a120c21340cf96665a4a04cc05d2dc5018e0318ae703b6033c1c080f11756018c5738b9d2bd22974388809911aa2e340b580d8819f2e740788bab2bd229740678b8d021e2ec4388819501b20e6c46a4195821e2ec40678b8d01e22eac0318ae7173a05ae0d6833b0d3e39ea087c06303c1033e5ce80f117561524af48a5d03d64b4c06c88d30a2a222c46180cf17625b3419d834708fe2dca067cb9d00c62b9c0788bab0a9257a452e81eb25a6036446988891176027c067802681e3018c573817f01e2157ca3b40f1973a018c57395e900ba07bc03b8bb10aaa29740f5838101322e3400e96931b5a2dfc38985f90d3e13e406c933911b21434419883b09422dca04cc381173a018c57395e914ba0eb45bf871311aa03641aa81ac80c72e74af48a5d03c6026406c806316fe155c469810f1111018e04c80d9173a1a7408b8063174a1444af48a5d03c615cc2ab88d32c8a02844458889171a0cfc43688bb16e613ac0ca849909362ec45d5819b0d35026604c8b9d00c62e9428795e914ba05ac5d88799074e03c434f81fb1756511c24c819ba8aa1db421e844d1d4a2e520b5c099173a018c5d2850f0aae57a452e81e312022e349ef800b073222245a793452d264db40b5886e81332e740318ba50a1e155c5bf8117038e2ccc5c64063abd229740f18b9d0aae066c5d8809900c603642b988d30d3a59144458889171a230c9a287ab03ee58745bf83af032a0fa45b9833b1311018eaf48a5d03c62e742ab819b17620264b348063173a045c2ab95e9171a002c0e38b4f16fe5a4c1d98378813304cc5ce95e914ba022c28a80d927a2018c38c87a70d8607fc5ca88c1171a026420980bf0f4a18ec6d0419b8f322e742ab81332bd229740f183a7033603640ff841327a22e5446080bf1b4223343b68889117613e20fdc86310d6156a0cdcb9d0d3e045c1d385572bd229740f1880911a6597428a833f1116222438787df16e620549a286cf061e0fd40cd41e58a962592029c05d00a506b602e81ac83c301dc57341db80ee2ec20ebc1e50a9a35920eacf2501be17c20e9c6bf0d1d071e9f5934727bd06f619e82070d2906ce95a8c0d056a2a720d7c0110245020602e808083430174b78419f8a2a143c59b414580ba05120c2c66102bb002c01340f5a22a0614902815107a200ec94f80f524c610ac935819f251103d694f8185240a05440ae80f512190616128833b011a054c0c2419f8b9a137a0c2c1d70e0a03620c0c40f037a30120bec18118fd048e080805d0241030e34988bc804f2fb4013801d023e0cec061932e804f155c2aa8123004d047eb0c801c8187047c0618bf50a1e2fb2061d5e90185047e99a811f2845030e1ec8e69018642841cb839b024701dc600411fa66a01dc1cb411d8516007203ec5e900fa554208cc39d05a20bfc0c240b9826a116c05c8484821318cc38340d383aa1672067c711113500ae0158426808f193402340a18a26539c9ea83d6803357a40858018813f0edc0e0408780ba07bc0e3816080bb0174043808fabd216c202ec087023a047c0f7805d011e067c0e0405d813e0284043828500ba557423340a183de021c04f828f0bfa028204fc0872bd204d467a808680bb05f402e8087076207bc0d980d3051d017604f80871ede017204fc087076205f408e811f03de0d8465d88d10b0a1c8c084405d810e57a409a805d2bd219b4b49408780ba0072030cacd287d017608e811f2c32050402e81a106c205440aa819d08710176b0c805d00c218ac04340618cda017602e8061051e58641a895e91cd258640a0811d023e07bcaf4810b06c206bc0ed81e080c3048cb0c405dabd2042c08e811f2c3212a40678361033e06ac0a0815102aa0d5c0f780770462067408c806100ba166cb6387152752027c4c380870d560a2c968862703a60cbc94b41dbabd2042c10741d7a9da1f5401041818b2606020eac727049d06fe0078270832f163c0cb41bb923606ea0dec6c7057503ae2b380ea836f00c415441b1828e32ba01fc03f04d9068e3c281bc815f1884057419d856208da06dc1e301b505661028158832f166c3e3418585d20c047ee41818b3e1a0c17a405f89d20acc02f8f6881b300740c28bb301b22e04389818115d205bc3cc81e7032e2e7a06cc0d9033a57a42678a5e833b03645b295e914be0ae43188bae81b30604a5c95e901b2297a0c2c1852bd206740d18b5111c65a220d1c185175e57a415f419d83022ba40f38b9f0aae2e040c28baf2bd2297c2bb9360830b0074318862d2bd2297c3d4858b099d060600e9451023657a41649451175e01dc5d994b917021c4c1c795e914be2ecc5cf960d2701036600e80d92d12192425e8bb3171e) (ReplayFast.packedGroup 6 0x80c02881730e0a05de11b80d882e701443aa853106821aaa02cc05902a2143404680d90e0a175c02e814b0b8a04ec3bb8701004a09ea05ac7f725d2360421591d0800b05840b9850d000a05dc05a913d00a244fc0a8866d0462064a05ac19f000a069413485cf03fa071c05a86db035243c487c83f7098619dc25194d3114a17bc45a90ed0e62116487a41a98016067c05a86db000a069428683fb02ee054433682311e4a018a05ac1a5033e0014944866d0cc202d403141a5800a14340288176833f001494390f7035e241a0bbc7050c7e08bc06c40b5845e054411840058a1a02d40028438816b171418e81c7016a05dc0a890b8800b01142e2831d038e02d40bb850d21720144af4805d029a042c09093630e02007c07f800506ae59a41b693d700c505de286833b21ee420485190f10dc60c542e890e9085625b4770853103e616b487c40b5838e171418e819f016a05dc21581a90b6651bc44f82e5108646642b7919082ef0cec286896d04be06a42d9815f035502d60cf81c70b8a143402295e900ba042c0909363003e03fc05a805102a2053407b8439000a1b4c1ab966906da018c00e825f02ee3c8c2dd928482ef01441fd8f24816b067c28691e90b6605dc215896d016a3c0a0bbd1e90b66071c8f185c5063a14340bb91d108be4dcc27891eb1f261b4c14085bc833f14340d2912300a244fc89e81c70b8a0114af4815100ba0534085843902424d8c380801f01fe00141ab966906da064e3308062800b1aac00386ad085a1d34002824482e705840c9819f02e6448c8a09081034b171418e82e5223d05ce0d2819f085e08cc0b990b921f643dc77085c5063a173c85183151f5e4b8444f8cd5003a14c487c4173833e05cc94391e90b8a0c740d4c2e5233d05ce0d2842f0b6606a40b98f2683530694217819f0b8a0c740d48f0303570b9477a41a9834a173c0cf8429006206a40d5800b02d906ae2d9833f23a2002c27f41a98b9e16cc7d792e10fea06da0d2c19f004243cc94085c5063a1fba0cfc05102aa49f489d90f324fe173c66a88a90ffa082c7df419382c2064c0aa819b0d221ae20cdc0450245064e0b0804502461a4403e4177a24600848f191e722da138c8e8410d80ba19e207cc0f921e204349b5931706c20ca207cc0f90ade13c426290fb109217140d8887b0da6145a0bac0110aa505ce005815e82c30584a28816102ea3ecc0b9924700c6436c14884750ff2203416280df02ed05ce0b08173051e436c0b9819302c211ac232828b098e5574a948373230e0b9433491c10dbe4dca0c9c161032605cca288e1700c5064e04681732492436c2dc800b1e2200c495b87fb0fa255d491b4177811a3c420bac5311c2d05ce2988161803a0584924817180a258620b0c609248e19b40c2413989262f449b0413587860b52092c1b31812099c0d98c4a81cb049486140db85fa0b94805404d848e013205fc051051d02d612f815e815f1ab4a5286810a05020e0cf84b681030024059403d807a3f8a01bc0370db100a6031815d0052319c0409725193902060148c6701ca020459792eb075602ac629402980520cecb0c4029805232440418c9b026a20c444795e91582020459781e30a260f5c2a380b481070d5c1ec95e9158202bc3d3808d110a147c382894f048a1a9438d960e805300a404180af993a020459780db0095020e1ab851d0e0500a6af48ac101022cbc0f18c9b0f4204d4418888f10ba04e40e2851b017e3254041804b0af632742a3871d0a8602bc01440bf911e57a45608081165e078c0eb854d02e202fc2104139993604d441887e901022cbc09c811102c232740258b23010632520b0cc9b0f42223c28d885d2bd22b040408b2f03c6058464a80830af6151c31b80af005211820b0c88f2bd22b040408b2f03c615340b880bf034904e6099851b011a058209ac7a1010204e4597408182e605d4af48ac103d604d42a380810f3215ec449883300ba07bc1ec81771936147c4e8883b128654d20bbd5e9158207ac09a854701021e64276857a810357a40c9842101ca319c03b8c9d03de017409a855f1ff2020464a8c530a3e05da0c9c1350abe3254af48ac10842158c0d481ab193a002c5f683b70896319c629827d087a4bfcb074135826a05d6633809f02b904d602e81ef00ee04d40ba8623192904d603b8c9d0f4a0f64af48ac103d607bc2108181026a32540bb8c531622573a0bbc54b193657a456081eb071205dc05f8831039e23120c0c05d0c4505d664e83d92bd22b040f595070a96221c4448893103e22ec419800b17da2c444c68c532a6a251c3cd40e59666326caf48ac102ba5c9404f84210f3e32742f38b2f03d60e9c2ac80e502ea01b464a8c53010611341d596e881cb57a40718ac081b732742ac818d2bd22b04210819b1922036c2b29431056a09ba06dd5e90842036c61c83d92bd22b0415a826f01ca06e206dc3a1079257a4560842103d61284a97812b1062314c3f4942f01b60a3464a4135993a147c0f7805d00ae06b441d8c5306aa30e43898c670326365c9e88c90817f223c41493df07ae1434648841d2dca215421e84990a65020eaf482e7084100a6af48ac105ce31f405f843d08ee104c0148083086500a609985090efe1154045802900f210ca057d3c50266022c207840d12e2206c59788db0052)))) (q (q (ReplayFast.packedGroup 6 0x686af488c0833f57a421f4197811630120c9d5e914ed062eaf48ac6831357a4abc4187abd24a920bec08b0c9505e6af48ab882e7022c2d14171abd229e20b6d5e91499058eaf48a32829757a45294145abd229d20a1d5e9153904eeaf48a88826f57a454f4121abd22a82086d5e91535042eaf48a50821357a451b4103abd2298a07fd5e9150d03f6af48a7a81f357a456240f7abd22b0a078d5e9155503b6af48a8481cb57a453040dbabd22a5206ad5e915a9034eaf48a3a81a357a451c40cfabd2291a066d5e915a1030eaf48a90817357a456940a9abd22922052d5e9155d01f61e5807c81470d9406d80e48133040c04c402780161994298802680730bf401c409d80d2018a040c2f1007100c601880e101020a5a014c069005102561a180d88123596ca3d404f80f257a40274059abd201a490f80912462013c02c920e81231824034800b09560a3c01340599212434a01ac0591eba16fc0058401006a3552034c0790cd901660348f4100b23f1c1848f5c80b33d740348f4100b2014417e8f92810b171409d40599eba01647d985c500d23d0409d808480b33f1402c8fc280d33ecc0028fa5012201a47c282eb1eb902467e380051f4a0c147ae408585e23e1203cc1710c5e0072039c051046d013e02780b90852013c05c842b0a6201440748051009e534405c404f855e014411b88c08057147c2184025803e052c0a7814d008a07bc0fb81c9038a004caf4810b0056171420581c72cd20b7c012938306f60dfc0b984672b0618140cb8877078e091c07e4025a6c617140858fc90872009421392f90186116c351849d078608ec868921d245a48ac1f58fa88057007c0a7814d0e09007e02a8073038e59a40aa815100ba01141ab8355003e4fb4af4843925ae01e42e286f30df2088c9b181d10056107c1ff8dbd031615a443788fd0522097c460804e80f301541ab801f00e605440aa8439038e01741aa805100261004af4810b11e20fe4b5181d301fe01e408683c71182103448f824301a501e62cb83dc809f05ec027407380f20b5428f801900f2010caf4810b0026189402a807306ae0d54206805108ce042c14586050c665a4c02888fb04522cd203cc0550a3e01cc02880132bd2042c207877b08f901ce068805480af57a4042405580aa274400e80570026042202bc51f00aa059402180192bd2042c2ea847308b6029414589d1003901560d6851f002657a4085804500aa1c149c185c500ae01e4215808d01461e1c048807304b5024608586052b0603c4a6c969280e7015422d828a80af253c111405580aa01140d6822280ab147c4a7842b1f921214046801f080257a446080cc803f066c28f95e9107601cc2e28683012201441aa91510ae2348c4bf801f00ae015436f871f06de0dd4144809c812301cc34180ed02c501ce382883b00260d5c1aa931700d606e2009c0cf012a02440cd834f06ae0d54af486d300e607bc02b82d905b6348c1be8013025a05e42cd822700ee02a41e0800104be116428f81a107f210ac11e95f91182415427a8e6302da3f9c87480f9210102a60488095069e01cc02b81ef06fa066ca984073812202541ab834f00a202a4039838505b654a400e4073812a02441a780728153033c0488095069e01cc37a86fb069e0144131856901522aa41d9832305b20b6c1e9801f0b3e1652048d5e90216025407b80d501221eb4028866a81ab1bcc37c85c501aa09149348dbd0b39024620080911b1603fe00281a6812303dc04a83572bd202440ef88c0812302541ab95e9118202541ab804500ba57a41aa814d0122088a07bc0f70a3e0fe207bc0cf0f0202541aa95e902161bec2e28459081e051407b87b51b7a1594a2a818712c204d49b1937881ef1e143ab81c10ad1033e04a80510cd902c60c4828b049a2daa04ad6190a3e1c1404a8069080202c4066c005255902c628f8fc908be549422c80b12bd2253c4be40b18a3e0254382804508b201749c195e9021601e421581ff19ca061cac082d4812b147c38280950aba11649c180cd0f6a151204ac51f1f92059422f9525035a17543eb8079270657a42b287a70dce0aac06740838b1202c203ec16f038501be13c803880d3011416e40598cda0a3c0c2401780d2002429a400582c2001400b805900a205440aa90f31e3e49fc93e85ad0016318c0db88070fee160c9748cd480b305840028059008a048c03e851f0b8a080c15b80450d5605f4a49874d00ba053c0a1812126c603fc0e6405982c2001400b80590b8a04ec8cd801700420b94879405982c2001404a801780b21b4c286806f002e524c0e38916802f04cc022805d0816143410181c702424d8c282930f01fe0d2431f8051029a03dc1a8819f002d01be022805d08160164369850d024203fc03793f3010604dc31f80f7090206ea09bc6ab0e9a1042041d3f300ba4d8c490848301ee068a037c50d00b21b4c395806e80b3143402280590326020c0e3805d029a04849b18701034a04dc21c41a580ba01140a6870126c6048caf4820301b20d2c1a8866d002e4a940cfc29d051504de2ed8137269e2672041c059033e011402e840b040601f428680450b8a04ec9b986ad000e071c33e8917289a01744a7937701061f8c48c823523ce155c55e419f8a1a067c2e2843902764fb436b419f8a1a1c120c9c0590a1a) (q (ReplayFast.packedGroup 6 0x2920bed4d9085211aa08cc1190b6e0df202dc05b2186056c902406f8bea0b4c037407b889a107470196df090a12b4257817d00f60b0a0dac6b50a22142a04cc09f013105fe1d592ea8133000c244404f8abe05fc0da853f038e11a2013c04f004301cc01095bf005100860338009080201940108027038a026410841c580ce019401380410012008426084010246026429e90bb011a45bc17591b700364dca032c08d085e0274032800b1ed906fe306903e827f0c24aab407581be01d4358813e837b1a9c12482f883770ee4978406980d2075a092c06902490616034818482bb01a40ae41b980d2073a00ac069002906c60348306835301a4196410780d2041a0d3c0690389069603481b8834301a40d040ef80d203ba0c9c0690325067e03482a4830f01a40c3419780d21eca0a1c0690285062e0348c5e831301a460b417980d230720b6c06918b105160348c3e81e301a4078413380d230aa066c0690199030e03480c2817301a405c412980d230c2093c069181904860348ca2823b01a4584411780d23112089c069194903e60348c46819701a463040c980d230b2062c0691951007e0348c26800f01a402e815500a2127c0a8814d018a171400f80450e0207343558007294a03249a7819d0b2a096408e40c582a2014402b81212abe0a3a05dc28f00ad02d603480ef03721a741e88117011f01a407c408b80d206f40c586dd030d022609380c480f30bac011402580d2009202dc25100b64452013c0890013002402791c9004e472c330806380d2018a029c7f90fee1eec97496d110d1009e03c91c9004e0582004c04f028a10bc05a8009011a01a4029802107fa04cc21585090d8e065c22781a080a7008421580530b8a10ac369808b07f9014e0108113019604a404781d908de0a046b680ba80130514027800902da10ac02990b723be473c3f68f9080a701a40c4845900a605e40d4802503a6045c024418988565364015416d811a013a004c02100e617bc0b6951d218216b4215843d072642d42e684170bba214444f8449108600244404173826a524a0b6c00b02d9018e046806282db05b42dc817314d100de2dc803682e716e445588b3109e1ff495b92e7085611bc8ea416d8cbe0c3474940b5885e00848f490b90b5a02d400291b5085609fc8e8816d0b7a13bc27885f719ca478a0b6c6d30c7e1714a6392ac816b05b485c804923d216b405a800b1df505b6369863f0b8a05b205ac0b523d105b617181b105a902ee9018281017610ac8ec415b861201220a2c04f00e647ac90090c30856475c2e68b631f3504f6148802a809f3c0c09e8f01009e3c24783865f046e0272009c01326e504f609e80731e1104f62008eb11db20b2c7804135823e04861a9801a823f023400d40a18f3e028205bc05d016d046e02e8612815b146c05641138c1209da077c01b0235039607a8f3080db0e5403640e186ae006a06dc28b01b602c202bc11f00a219b400e811f06a2015a047c7c512ea072a039c53104d601cc00e40838cfe242a030c011037e154a001c01d0056000c03c831711f5000e0478063010600ac00e806101c2198c33280e7000614c47974061811e020c00e802b048e03bc00d80d90caa01840288285182a1802030c01d0056091c0ea84ab078601840fb81130209020e00e802b048e08e40b180e50106042a089c3e3068e036a030c02b0022154c0808c5502e608741a38060811f023c00e40ef803a14c40158e1b003900ae034802b027a006c0d2811300a203bc00e809f2e4a06ec03182b902c60e9c02c92b10cc21ef2089c0ef02260ae404e4113822600aca89814a82270f6405240ef8056006c00e80d902da02943188063092a544c04f972506762b640dd88cd074e1ef42ac888f0cc21a6446388d707aa4e4a015c01d01de044c09e8063076e00aa089c0ef0036036400e8631026a01dc1d88121022605140a585f9034d051631880ef026a01dc090801d0762044c389801b01b20e0446a81a6826b2b6456f82b502c503be03480ee82432e445b382b501c9044e5bc8b57056a042a077c01b003a04f41dc83ab022606ec1a3801b01b21a64077806307da34fc0cf8408803701a400d8b33027900ae56c82b902c5006e28f801b0876006c001802a81ab01a40ad801e80372ccc034802500d2018c00d80512aae007c0f780d5022e06e207cc0d500c501562af81b48037147c034801b00060594012843a80373f245998069003a00ac012805502ca17540f7801b055651242eb87a702690386a6c81a081b70df415083f081ab058c1608ade815301dc08440a580d204f2016c0e1005a219424b403f814a232406d803f01aa078405440ad83ee0d44046934081531e7c35b81890dd1029606d803f070220cc0548835014902a63f58145076e0eac0548121015a03e20a2c00b0289078628a80f8807f0cfc06a403d853a1c6a019c033007e00f20efc3b704a5076e70689a283af2c3c59e8685162902beb2595848117022c0574125abd204920e9d5e9084107460458958839f57a44d84015abd20052089d5e9022506f6af481bc839b022c21640efabd203ba083d5e9020d0526af48148839357a44d741c5abd225420e1c08b088106eeaf489b2836757a44bb41adabd2256a0d5c08b03e906a6af4848e834f57a441e41a5abd20b220d1d5e90a9d) (ReplayFast.packedGroup 6 0x129419380c7008201bc0808123001e076a020c135298d00ce01c803300be000411881f1086d00ee6a6819880670004019800b0072014401382311f6207c495b87f71a9a4ba401d8303206e410472f903e807701649088e5f240d00e60158001046d00de01c8049060609ca013c1af004e00be000843a804f009c0a392f0804f009c0058a8b00a205a40df802f094a2a2c000803302d24adc7b681610052014c2684035853a0c8a017c02f0016057c89b83091fe900be0008ec706123c62013c90904a2056c29c400980a202ea000c0730176019c013840100e600040178005006a001c00482e5255e018a01ac027000200bc03382b300d900be0218122801b04d40984001804e010403e8085085e01cc005842b005e555c04e822b00022d847a39075117e00dc827856d08b241c2000c0732aae16cc01d800108ea0fac3fb800d208900062d980732aae10bc00580351e6a3d1479f932d1bae227c00088430262064201dcf4920b61fb4824402f80e6002c178802f16c23e1c45f91ad006e21fc2b68459235100be178803b001616cc3f887f725d20244330809d005e4cb4115911c812346840ee919280ff0c24386407d80e6018c032c13f015d010601380730802019c00482e505fa010403d80a305c60fac79b4041804e019c2008009010a0942013c04102a2002c5458065004e01cc048404180e601040138fb1001603ac95b87f725d22a2c7d88615057a198404e932d045620fa020c027121201fa013c04100162a2c013807d028e01cc355834f16661be43798d230d4254a4083407d80ca01cc04a809902b9009e03280730016019c01382fd20823cf42dc85210fee4ba481f807d197d010602081228133002ca94936b06d200a46a68095837e1984820830901e90246033800905ca46348c48f8123161b8c330831080ff019c362800880fb40fc371903a80730bdc01c407b8d96243a036c151004d012ea5c801e807f007c015808d03f207dc4fa80ad02fe2ccc04f804b03ce00fc03480bd00da0314065811301f205bc166833f052501b60f3806d0316048408b816f066e04ac03e882480db15640f3869900da05b4094833f014101b634c8d770812144c0a24069819a030c05c8d77028500fe04f8b3302fe07dc4fa804b03ce02340fc94530f264bac05682b9007e01a4332806d026e199c07b406d83ee27d4599808d03f24bac01f80ad02fe1a640a488e1034501a60f380ab026e043409d833f2bd9012e04681f925d601a415c803f019e03446bb80d2803f012c03f838100da01ec09a8c19003e0ef41d98b03012a0242036cb3300d901fe03f804b038201ea03fc02b06c601b603f806d003d012e04c81350582012a04cc26f01320474b2381350265026604c8077019102663968135003f026400f4091824e0244607817100fe0b0460440919666049200fc01f185d01b6025813300da024204cc07f0096007c60d82c1019101fe00f806d00fe027c586802b02fe30441a8951307020256aee826e80ff01b400f800b177d01b63d594530055012e00f80ed01fe09bc02580fd2c8e02a2025c02b0016040c1dc92ea803f007c025800b0205012e00f80ed00fe03f40258a191062223c036407f80961e64015809f021205fc0a581708097079c0f68109013e03f200fc01f0096025404f807e812b012c09980918582306203fc00b177901ee0058bb48097007c03d815d013e01ec00f872d0056062403f80950686012ca40407f8056039c071808d037201fa03dc01f03d600ac24a809900f607bc02e808d05f6209c0c9407b803e027c02b406d8be609ba025c50d032a067a00fc01f161607ac025826f00561a5c2aa807b266e1ad4036407b8aaa1a5c28a811d0056198473f87de80db02b4583404b8546047200fc55903d61e64015801f00960574099869925d60eac09380ab01c601b2025c01f0ab212549b08d3f111222ec61083a70ab21e6414a87390cc21dac005802b00962ef40bf8c0e80972384137401f874e15640f58187003e062424a93610f7a024444588870cb619843b5876f1186069c1ed401f8e5a06e40c3855900560b041a196451cf6012c0cf801f00f612542488178829f149c98b806e8297199c13740998a2a09ba04ac0c90736062203ac4ff24d5017e02b80952e4a2ccc35581552a260eac0a7933d0022017496e8153022a05dc00180990392017c14c8075061502560aa809500ca08da04ac1550036013404a850d00ba023c1cc809d009a04e403992c9035904e6160809c814b017496e407f8d563af202ac0950099013e1788ef8809b01342a3804f172215642a58adf03022e2a027c04d03964acca668ade809b05ec56f807702f62b7c02e814b013a013c21e8139170a2e440bd8adf26c2221c43e888b10ea01341c081c500aa02945c5841d036a2e1a027cb9102f62b7c04e814b26c2221c43e888b10ea01341c081c5009e2e2c0c6953100fe2e1c08781b5836a2e220c6c17b00ba2b7a027c17b15be01341c08073009d05ee026818d02f601341c0807303960734144404d839601340e041cd8396052c04e824705722d620e5c00b1689013604e814b092a07140e583b107662b7c5c886992a322e2c01580030099072e5bc809d029607140e5807717221c4c34c9381170d072e5bc81c515be05bc7c48b86838b006c06c40a5a9b2))) (q (ReplayFast.packedGroup 6 0xe0018005000202340824005800600040029513000600040dd8164800b000c00095130002000c1d581f72d0a0462001c001013e000400183510279000e000835100020014b9295e30006149a002c00100960d1c00083b900361aac1f183e10a62036c13280391ae100060008005023e08dc00d400581c20006000833b2c320152000c531001200040f7805d00ee065c005808d04620d2c00292f10026112c18d82c700d10016046810f069608c403b819700ba07bc298825f0e56006408d8087016e510400e93f3002e05ac096803726e611b400280152b3e00b406b400b8a62004c04e4009804200340078237007100062988029011a08c41a58009022a004c0058435003a0002005c0bf0002009c0114009869602341188531087200740098001841a02fc14583810012169400080c301e203340a186a9119d000600080e701c6002a014c04d01de023cb2381a4804b0a4401f401f837a007a011c291011500060009560803b0a440ce40179242007a00ac0010b19004e00093d6801f0004860400d8002430a005c0011d550026123801e800301cc000400584ca35c432f8d8a80030004005805f0012001402e80110222006c06c802b003a0a3c1458381048e09240e8808f002a05bc9f381a480170014004800f013a01ec33080a2800b002400e800500120274005800700be00a400d80d9256214ba005c023001a198400b4005800a002c00980070062002404e800b0cc200d2009c009001e004cb928b3309120eac06c81c92bc6003c000807f1be6037caf84013851600141c080090002013401980130056006c0778139048e077c0b1810b2bba0692009cd6108d500161458401001202740078013004a0364017824700765c9424481c9092a001201dc28b002600240178247029a0504222802500220d6401d8405053a037445c403b8012100458b81a10009004e000802f0076004c2e2803d02d60104b9292a080830a2c1258249048e002400788fb026a1d0c3a68359038610140d5403d8b8a004c145824b0012003c06a8d09037605f40e180830e9a06c4021403b801e014c6b8402f805600260008009046d005e00782e100b2001c014400980a2002401780070016005c01aca8b001e24ba00bc02f0012017c0038011001e000400b89a92df2111c0528046802f002c0288009005e001c0b48a8b000235a495b87fb0fb61f4401a80df002d00d6007893080632a2c007918b05e64982004c35100ae0024017805f000e00c40e38045000208c401a8357033a21540cf4031801e23da017c051001200ec0058031005d00ee007949e8063010400785b904161fec3ed8031117d00be0078934804f014402d400986a20022011c2eb0101003600791830606402a004c00900c200bc00681c7008a001c00082310b660144005800f00460bcc01396f90506039479584750cc2061407d87f50ff21fdc145803501e61eec974932b1e3a55741ad82cf062636ac668818e804f015c006800b00460bcc0228007000208c401a8027000216cc028800b033a01d2013ce810fee4ba43fc87bb0b6619842e5402380ae0144030800d000e008c0228001046200d40134023801e008c00096f9014e16ac77e403580a20a2c14e8761029a0372013c00b00ce3a02006c05700c2018c2e2800104620144145800d042e0a7c123803d02b219f49b9816b012d003600580011d521fc43fb92e90ff21eec3fa80f304720184031800d046216cc028802705e200ec024804f0cc24cac33d80fb1d9655741ad82cf062636ac66880348077002c0008ea90fe21fdc974803b0002067201dc5b309fe01440329048804f007c1e7800b00023aa43f887f90f761fec3ed8231041a003c035804900763abc43480272a9217ac2f6829b0dc21b540ab406b8016000475487f100cf1fec3e8800b001e00040ce85a100e23e0a032c6610d0e3352031c5b300a2003c000807f04ca1844acf83d10afa06da030c0610016017c0318d6100a211aa031c00f1039018602f800104620144029805b8df63424044817280a7002c0008ea90fe21fe43dd800f00fe09941e8866105e63cdc18886990c2d013e00780011d9a0bc477b4049801e00047694041801e00043cb403b801e00040278ece806b003c0008ec905e23bca019c00f00fe09941e8809305e60b2c79b4029801e0c1403c400f805200cc00788f9003a3dbc001400f801e0104007819b005200d400e803307c20f8c02880010756060c06d40338052003c0198041006b01cc007819b007500ce0078085005200d400e802b00e60a2ca9482490066018462a4035801e066c01a80290002007400d81df016900d6028802900be019404e4029800208dc02880bb001e00d40428028806b066c007402980ae000411b8231094a0c9c0289529006a16a4058828b053e0cac1ab81a900d601940144035800208dc1188057064e2aa402880b1006a0a2a020c5c50081010e06a8358806f0f0c0f7837c8067016c1288049068a0c247ce83eb2405009e05e80c10165003e0218027001e00dc02880330002267c69186bb00ad00ce0198043803a009c272803680770b4c02c85010073198404e40338016003c0138001133e08c410a803318aa134c0ba40378016009c0008237006e017c039828f01d100ce0a7803a801f00ac01c80270066003c0008230801f) (q (ReplayFast.packedGroup 2 0x45998005000e008400081f71c720234a89933d07561ddc04d943f013a036415681b303d20cfc24a80ab16d1001e0018151000b00040028355046e00140008355000d00160028237000a001e001805f000207dc4a7933302ce04bc00881d1004a007a002c00106a2000c298800700025c9404e960d015d) (ReplayFast.packedGroup 0 0x2b800300ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37387 : (runProg 6 (evenMask 217) (s37387,get4 s37387 0) p37387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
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
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h26 h48 h70 h76 h82 h88 h90 h100 h102 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37387 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z7097,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4632,(R Z7685 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,Z5416,Z1712,Z1712⟩,⟨(R u113 Z2739 113),Z6480,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3739,(R (R Z7181 u82 82) u104 104),(R u76 Z181 76)⟩,⟨Z1095,Z4807,(R Z7826 u104 104),Z1095⟩,⟨Z2016,(R Z5822 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4000,(R (R Z7280 u82 82) u116 116),(R u65 Z440 65)⟩,⟨(R u26 Z1304 26),Z5087,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2230,(R Z6062 u70 70),Z2230,Z2230⟩,⟨(R Z3119 u116 116),Z6819,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z656 79),Z4282,(R Z7585 u116 116),(R u79 Z656 79)⟩,⟨Z1500,(R Z5256 u20 20),Z1500,Z1500⟩,⟨(R u49 Z2510 49),(R Z6230 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),(R Z6961 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,Z7116,(R u65 Z29 65)⟩,⟨Z964,Z4704,(R Z7716 u104 104),Z964⟩,⟨(R u100 Z1798 100),(R Z5492 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u102 Z2787 102),Z6516,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R Z7218 u82 82),(R u65 Z237 65)⟩,⟨Z1171,Z4848,Z1171,Z1171⟩,⟨Z2095,Z5856,Z2095,Z2095⟩,⟨Z2986,(R Z6702 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4046,Z7331,(R (R Z510 u90 90) u106 106)⟩,⟨Z1363,Z5147,Z1363,Z1363⟩,⟨Z2295,(R Z6104 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z6865 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,Z4326,(R Z7616 u104 104),Z704⟩,⟨Z1516,(R (R Z5297 u20 20) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z6280,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R Z6983 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z7135,(R u65 Z63 65)⟩,⟨Z1045,(R Z4761 u106 106),Z7747,Z1045⟩,⟨Z1886,Z5641,Z1886,Z1886⟩,⟨(R u63 Z2826 63),Z6564,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3859,(R (R Z7235 u82 82) u116 116),(R u15 Z314 15)⟩,⟨(R u24 Z1202 24),(R Z4886 u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2138,Z5968,Z2138,Z2138⟩,⟨(R u127 Z3049 127),Z6735,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4178,(R Z7382 u104 104),(R u76 Z594 76)⟩,⟨Z1401,(R Z5195 u20 20),Z1401,Z1401⟩,⟨Z2344,(R Z6160 u116 116),Z2344,Z2344⟩,⟨Z3209,(R (R Z6894 u70 70) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z732 15),(R Z4444 u106 106),(R Z7645 u104 104),(R u15 Z732 15)⟩,⟨(R Z1548 u90 90),Z5341,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2572 113),(R Z6340 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,(R (R Z7018 u70 70) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,Z7159,(R u65 Z128 65)⟩,⟨(R u24 Z1077 24),(R Z4783 u20 20),(R Z7767 u116 116),(R u24 Z1077 24)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5706,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u24 Z2872 24),Z6600,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z366,Z3883,(R Z7253 u82 82),Z366⟩,⟨Z1287,(R (R Z5066 u20 20) u106 106),Z1287,Z1287⟩,⟨Z2154,(R Z6020 u116 116),Z2154,Z2154⟩,⟨Z3088,(R (R Z6757 u82 82) u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4228 u20 20) u106 106),(R (R Z7471 u104 104) u116 116),(R u76 Z613 76)⟩,⟨Z1465,(R Z5217 u20 20),Z1465,Z1465⟩,⟨Z2384,(R Z6198 u82 82),Z2384,Z2384⟩,⟨Z3227,(R (R Z6912 u70 70) u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z757 79),Z4512,Z7666,(R u79 Z757 79)⟩,⟨Z1644,Z5372,Z1644,Z1644⟩,⟨(R (R Z2670 u20 20) u36 36),Z6434,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3417,(R Z7042 u82 82),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3525,(R Z7104 u116 116),(R u1 Z8 1)⟩,⟨(R u26 Z881 26),(R Z4652 u106 106),Z7691,(R u26 Z881 26)⟩,⟨(R Z1736 u36 36),Z5443,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2753,Z6490,Z2753,Z2753⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3759,(R Z7186 u82 82),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4826,(R Z7832 u104 104),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2027 u104 104),Z5831,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),Z6656,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4008,(R Z7285 u82 82),(R u65 Z449 65)⟩,⟨(R u26 Z1308 26),Z5099,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2240,(R Z6070 u70 70),Z2240,Z2240⟩,⟨(R Z3123 u116 116),Z6827,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z660 79),Z4301,Z7592,(R u79 Z660 79)⟩,⟨Z1504,(R Z5262 u20 20),Z1504,Z1504⟩,⟨(R u49 Z2518 49),Z6246,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),(R Z6969 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7120,(R u65 Z34 65)⟩,⟨Z969,Z4723,Z7726,Z969⟩,⟨(R u100 Z1846 100),Z5502,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u102 Z2791 102),Z6532,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z249,Z3800,(R Z7223 u82 82),Z249⟩,⟨(R Z1179 u88 88),Z4854,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2108,Z5872,Z2108,Z2108⟩,⟨(R Z3013 u90 90),(R Z6713 u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z530 15),Z4126,Z7341,(R u15 Z530 15)⟩,⟨Z1370,Z5169,Z1370,Z1370⟩,⟨Z2303,Z6120,Z2303,Z2303⟩,⟨(R u127 Z3166 127),Z6869,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z713,(R Z4344 u106 106),(R Z7627 u116 116),Z713⟩,⟨Z1520,(R Z5302 u20 20),Z1520,Z1520⟩,⟨(R u113 Z2540 113),Z6288,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),(R Z6988 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7143,Z88⟩,⟨Z1052,Z4767,(R Z7752 u104 104),Z1052⟩,⟨(R Z1894 u38 38),(R Z5656 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),Z6572,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3864,(R Z7239 u82 82),(R u79 Z334 79)⟩,⟨(R u24 (R Z1208 u20 20) 24),Z4892,(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2142,Z5988,Z2142,Z2142⟩,⟨(R u127 Z3057 127),Z6739,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4184,(R Z7395 u116 116),(R u76 Z601 76)⟩,⟨Z1427,(R (R Z5201 u20 20) u106 106),Z1427,Z1427⟩,⟨(R u48 Z2349 48),(R Z6170 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3214,(R Z6899 u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z744 79),Z4460,(R Z7649 u116 116),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5351,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,Z6406,Z2594,Z2594⟩,⟨Z3351,(R Z7022 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3703,Z7163,(R (R Z162 u12 12) u20 20)⟩,⟨Z1081,Z4791,Z7790,Z1081⟩,⟨(R u102 (R Z1975 u70 70) 102),(R Z5736 u106 106),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6612,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3902,(R (R Z7258 u82 82) u104 104),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1292 26),(R Z5071 u20 20),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2158,(R Z6032 u70 70),Z2158,Z2158⟩,⟨Z3094,Z6777,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z617 76),(R Z4244 u20 20),Z7567,(R u76 Z617 76)⟩,⟨Z1471,(R Z5235 u20 20),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6206 u82 82) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z6916 u70 70) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4528 u106 106),(R (R Z7670 u104 104) u116 116),(R u15 Z766 15)⟩,⟨Z1655,(R Z5397 u106 106),Z1655,Z1655⟩,⟨Z2700,Z6444,Z2700,Z2700⟩,⟨Z3456,(R Z7047 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z7108,(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R Z4672 u106 106),Z7695,(R Z941 u20 20)⟩,⟨(R u100 Z1754 100),Z5453,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2774 u38 38),Z6498,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R (R Z7195 u82 82) u104 104),(R u1 Z195 1)⟩,⟨Z1129,Z4835,Z7839,Z1129⟩,⟨(R u48 Z2039 48),(R Z5840 u106 106),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2965,Z6672,Z2965,Z2965⟩⟩,⟨⟨Z459,(R Z4024 u106 106),(R (R Z7290 u82 82) u116 116),Z459⟩,⟨(R u26 Z1314 26),Z5125,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2245,(R Z6080 u70 70),Z2245,Z2245⟩,⟨(R u63 Z3127 63),(R Z6841 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,Z4306,(R Z7598 u104 104),Z689⟩,⟨Z1508,(R Z5267 u20 20),Z1508,Z1508⟩,⟨(R u113 Z2526 113),Z6260,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R Z6974 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R Z7125 u116 116),(R u1 Z38 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4732,(R Z7730 u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5595,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u102 Z2796 102),(R Z6542 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3816,(R Z7227 u82 82),(R Z269 u38 38)⟩,⟨(R u24 Z1185 24),(R Z4876 u106 106),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2125,Z5922,Z2125,Z2125⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6719 u70 70),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4142,Z7356,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1388,(R Z5176 u106 106),Z1388,Z1388⟩,⟨(R Z2316 u47 47),Z6132,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3194,Z6883,Z3194,Z3194⟩⟩,⟨⟨Z720,Z4360,Z7632,Z720⟩,⟨Z1534,(R Z5311 u20 20),Z1534,Z1534⟩,⟨(R u49 Z2544 49),Z6300,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),(R Z6993 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,Z7151,(R u1 Z92 1)⟩,⟨Z1063,(R Z4772 u20 20),(R Z7756 u116 116),Z1063⟩,⟨(R u102 Z1901 102),(R Z5688 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2850 127),Z6584,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,(R Z7244 u82 82),(R u79 Z343 79)⟩,⟨Z1273,Z4901,Z1273,Z1273⟩,⟨Z2146,Z5998,Z2146,Z2146⟩,⟨Z3068,(R Z6745 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z605 76),(R Z4194 u20 20),Z7422,(R u76 Z605 76)⟩,⟨(R u76 Z1437 76),(R Z5206 u20 20),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2355,(R Z6182 u82 82),Z2355,Z2355⟩,⟨Z3219,(R (R Z6904 u70 70) u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z748 79),Z4472,(R Z7653 u104 104),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5361,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6414,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,(R Z7029 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3716,(R Z7167 u116 116),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u24 Z1087 24),Z4796,Z7808,(R u24 Z1087 24)⟩,⟨Z1980,Z5745,Z1980,Z1980⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6624,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3980,(R (R Z7272 u82 82) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1296 26),Z5076,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2191,(R Z6040 u70 70),Z2191,Z2191⟩,⟨Z3100,Z6808,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z622 15),Z4254,Z7573,(R u15 Z622 15)⟩,⟨Z1481,(R Z5242 u20 20),Z1481,Z1481⟩,⟨(R u48 Z2469 48),(R Z6214 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u63 Z3241 63),(R Z6935 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4544,Z7674,(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5402 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6452,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3465,(R Z7051 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7112,(R u65 Z24 65)⟩,⟨Z951,Z4688,Z7711,Z951⟩,⟨(R Z1788 u36 36),Z5462,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2778 u38 38),(R Z6508 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3769,(R Z7201 u82 82),(R u1 Z212 1)⟩,⟨(R u24 Z1136 24),(R Z4842 u106 106),(R Z7846 u116 116),(R u24 Z1136 24)⟩,⟨Z2083,(R Z5846 u106 106),Z2083,Z2083⟩,⟨(R u26 Z2978 26),Z6688,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u26 Z479 26),Z4038,Z7321,(R u26 Z479 26)⟩,⟨Z1350,Z5137,Z1350,Z1350⟩,⟨(R u100 Z2276 100),(R (R Z6092 u70 70) u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3151 127),Z6847,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z695,Z4318,(R Z7612 u104 104),Z695⟩,⟨(R u26 Z1512 26),(R (R Z5292 u20 20) u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2530 113),Z6272,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z6979 u70 70) u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7131,(R u1 Z42 1)⟩,⟨Z1023,Z4755,Z7736,Z1023⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5635 u106 106),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2801,Z6556,Z2801,Z2801⟩⟩,⟨⟨(R Z273 u38 38),Z3830,(R (R Z7231 u82 82) u104 104),(R Z273 u38 38)⟩,⟨(R u24 Z1192 24),Z4881,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2133 u106 106),Z5960,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3031 63),(R Z6727 u70 70),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4160,(R Z7363 u104 104),(R u79 Z555 79)⟩,⟨Z1393,Z5186,Z1393,Z1393⟩,⟨(R Z2321 u47 47),(R Z6144 u104 104),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3200,(R Z6889 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z726 15),Z4424,Z7638,(R u15 Z726 15)⟩,⟨Z1541,Z5322,Z1541,Z1541⟩,⟨(R u49 Z2548 49),Z6314,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3319,(R (R Z6998 u70 70) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R (R Z7155 u104 104) u116 116),(R u65 Z117 65)⟩,⟨Z1072,(R Z4778 u20 20),Z7761,Z1072⟩,⟨(R u102 Z1955 102),Z5695,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2860,Z6594,Z2860,Z2860⟩⟩,⟨⟨Z353,Z3879,(R Z7249 u82 82),Z353⟩,⟨(R Z1282 u90 90),(R Z5058 u20 20),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2150,Z6008,Z2150,Z2150⟩,⟨Z3082,(R Z6752 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u76 Z609 76),(R Z4208 u20 20),Z7442,(R u76 Z609 76)⟩,⟨(R Z1442 u90 90),(R Z5211 u20 20),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u48 Z2364 48),(R Z6190 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3223,(R (R Z6908 u70 70) u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z752 79),Z4496,Z7659,(R u79 Z752 79)⟩,⟨Z1606,Z5367,Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R Z6424 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,(R Z7036 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3724,Z7172,(R u100 (R u76 Z176 76) 100)⟩,⟨(R u24 Z1091 24),Z4801,(R Z7822 u104 104),(R u24 Z1091 24)⟩,⟨(R Z2001 u47 47),(R Z5817 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u49 Z2921 49),(R Z6636 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3988,(R (R Z7276 u82 82) u104 104),(R u1 Z415 1)⟩,⟨(R u26 Z1300 26),Z5082,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2212 u47 47),(R Z6052 u70 70),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3110,Z6813,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z645 79),Z4266,Z7578,(R u79 Z645 79)⟩,⟨Z1495,(R Z5247 u20 20),Z1495,Z1495⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6222 u82 82) u116 116),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3250 127),(R (R Z6943 u70 70) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4552,Z7680,(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5409,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6464,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3491,Z7067,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,Z7098,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4638,(R Z7686 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5417,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),(R Z6482 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3741,(R Z7182 u82 82),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1096,Z4810,(R Z7829 u104 104),Z1096⟩,⟨Z2022,Z5825,Z2022,Z2022⟩,⟨(R u113 Z2947 113),(R Z6646 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4002,(R Z7282 u82 82),(R u65 Z441 65)⟩,⟨(R u26 Z1305 26),Z5091,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2236,(R Z6064 u70 70),Z2236,Z2236⟩,⟨Z3120,(R Z6822 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z657 79),(R Z4288 u106 106),Z7586,(R u79 Z657 79)⟩,⟨(R u26 Z1501 26),(R Z5257 u20 20),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2514 49),(R Z6232 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),(R Z6962 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,Z7117,(R u65 Z30 65)⟩,⟨Z965,Z4708,(R Z7717 u104 104),Z965⟩,⟨(R u100 Z1799 100),(R Z5493 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2788,Z6518,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z238 65),Z3795,(R (R Z7220 u82 82) u104 104),(R u65 Z238 65)⟩,⟨Z1174,Z4851,Z1174,Z1174⟩,⟨Z2096,Z5860,Z2096,Z2096⟩,⟨Z2992,(R Z6704 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z512,Z4048,(R Z7336 u104 104),Z512⟩,⟨Z1364,(R Z5165 u106 106),Z1364,Z1364⟩,⟨Z2300,Z6106,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R Z6866 u104 104) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z707,Z4328,(R Z7617 u104 104),Z707⟩,⟨(R u26 Z1517 26),(R Z5298 u20 20),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2537 113),(R Z6282 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6984 u70 70),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,Z7136,(R u65 Z65 65)⟩,⟨Z1046,Z4763,(R Z7748 u104 104),Z1046⟩,⟨Z1887,Z5646,Z1887,Z1887⟩,⟨(R u127 Z2834 127),Z6566,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3860,(R Z7236 u82 82),(R u15 Z320 15)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R Z4887 u106 106),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2139,Z5970,Z2139,Z2139⟩,⟨(R u127 Z3050 127),Z6736,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4180,Z7387,(R u76 Z595 76)⟩,⟨(R u26 Z1407 26),(R Z5196 u20 20),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2345,Z6164,Z2345,Z2345⟩,⟨Z3210,(R Z6895 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4448,Z7646,(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1549 u90 90),(R Z5345 u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2573 113),Z6344,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3325,(R (R (R Z7019 u70 70) u104 104) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3694,(R Z7160 u116 116),(R u65 Z129 65)⟩,⟨(R u24 Z1078 24),Z4784,Z7768,(R u24 Z1078 24)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),Z5729,(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u24 Z2875 24),(R Z6602 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u24 Z369 24),Z3884,(R (R Z7254 u82 82) u116 116),(R u24 Z369 24)⟩,⟨(R u26 Z1289 26),(R Z5067 u20 20),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2155,Z6024,Z2155,Z2155⟩,⟨Z3091,(R Z6759 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z614 76),(R Z4230 u20 20),Z7479,(R u76 Z614 76)⟩,⟨Z1467,(R Z5219 u20 20),Z1467,Z1467⟩,⟨(R u102 Z2394 102),(R Z6200 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3228,(R (R Z6913 u70 70) u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z760 15),Z4522,(R Z7667 u104 104),(R u15 Z760 15)⟩,⟨Z1645,Z5392,Z1645,Z1645⟩,⟨(R (R Z2671 u20 20) u36 36),Z6436,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3420,(R Z7043 u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3543,Z7105,(R u1 Z9 1)⟩,⟨(R Z887 u20 20),(R Z4656 u106 106),Z7692,(R Z887 u20 20)⟩,⟨(R Z1737 u38 38),(R Z5447 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2755,Z6492,Z2755,Z2755⟩⟩,⟨⟨(R u100 Z186 100),Z3760,(R Z7187 u82 82),(R u100 Z186 100)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z4827,Z7833,(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R Z2028 u104 104),Z5835,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),Z6660,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4018,(R Z7286 u82 82),(R u65 Z450 65)⟩,⟨(R u26 Z1310 26),Z5100,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2241,(R Z6072 u70 70),Z2241,Z2241⟩,⟨Z3124,Z6828,Z3124,Z3124⟩⟩,⟨⟨Z669,Z4302,(R Z7594 u116 116),Z669⟩,⟨(R u26 Z1505 26),(R Z5263 u20 20),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2521 49),Z6248,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3260 127),(R Z6970 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z7121 u104 104),Z35⟩,⟨Z1004,Z4724,(R Z7727 u116 116),Z1004⟩,⟨(R u100 Z1848 100),Z5506,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 Z2793 102),Z6536,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z258,Z3810,(R (R Z7224 u82 82) u116 116),Z258⟩,⟨(R Z1180 u88 88),Z4856,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2109,Z5882,Z2109,Z2109⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6714 u70 70) u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4128,(R Z7346 u104 104),(R u15 Z531 15)⟩,⟨Z1371,(R Z5172 u106 106),Z1371,Z1371⟩,⟨Z2304,Z6124,Z2304,Z2304⟩,⟨Z3175,Z6873,Z3175,Z3175⟩⟩,⟨⟨Z716,Z4348,Z7629,Z716⟩,⟨Z1528,(R Z5304 u20 20),Z1528,Z1528⟩,⟨Z2541,Z6290,Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R (R Z6989 u70 70) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,Z7144,(R u1 Z89 1)⟩,⟨Z1053,(R Z4768 u20 20),(R Z7753 u104 104),Z1053⟩,⟨(R Z1896 u38 38),Z5660,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6574 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3866,(R Z7240 u82 82),(R u79 Z335 79)⟩,⟨Z1235,Z4895,Z1235,Z1235⟩,⟨Z2143,Z5992,Z2143,Z2143⟩,⟨(R u127 Z3061 127),Z6740,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4188,Z7411,(R u76 Z602 76)⟩,⟨(R u76 Z1428 76),(R Z5202 u20 20),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u48 Z2351 48),(R Z6172 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3215,(R Z6900 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z745 79),Z4464,Z7650,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5352,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z6408,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,(R Z7026 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3708,(R Z7164 u116 116),(R (R Z163 u12 12) u36 36)⟩,⟨Z1082,(R Z4792 u106 106),Z7796,Z1082⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),(R Z5737 u106 106),(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6616,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3930,(R Z7264 u82 82),(R (R Z401 u70 70) u104 104)⟩,⟨(R u26 Z1293 26),(R Z5072 u20 20),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2159,(R (R Z6034 u70 70) u82 82),Z2159,Z2159⟩,⟨Z3095,(R Z6790 u116 116),Z3095,Z3095⟩⟩,⟨⟨Z618,(R Z4248 u20 20),Z7568,Z618⟩,⟨Z1478,(R Z5236 u20 20),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6208 u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6921 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4532,(R Z7671 u104 104),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1656 u88 88),(R Z5398 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2701 49),Z6446,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3458,(R Z7048 u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z7109,(R u65 Z21 65)⟩,⟨Z948,Z4676,Z7696,Z948⟩,⟨Z1765,(R Z5457 u106 106),Z1765,Z1765⟩,⟨Z2775,Z6500,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z199 1),Z3764,(R Z7197 u82 82),(R u1 Z199 1)⟩,⟨(R u24 Z1130 24),Z4836,(R Z7841 u116 116),(R u24 Z1130 24)⟩,⟨Z2040,(R Z5842 u106 106),Z2040,Z2040⟩,⟨Z2971,Z6676,Z2971,Z2971⟩⟩,⟨⟨(R u26 Z465 26),Z4028,(R (R Z7291 u82 82) u116 116),(R u26 Z465 26)⟩,⟨Z1341,Z5127,Z1341,Z1341⟩,⟨(R u48 Z2248 48),(R Z6084 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3128 63),Z6842,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,Z4308,Z7603,Z691⟩,⟨Z1509,(R Z5286 u20 20),Z1509,Z1509⟩,⟨(R u113 Z2527 113),Z6264,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R (R Z6975 u70 70) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z7126,(R u1 Z39 1)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z4751 u20 20),(R Z7731 u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5601 u106 106),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2797,(R Z6544 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R Z270 u38 38),Z3817,(R Z7228 u82 82),(R Z270 u38 38)⟩,⟨(R u24 Z1186 24),Z4877,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2128,(R Z5942 u116 116),Z2128,Z2128⟩,⟨Z3018,(R Z6720 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4144,(R Z7359 u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1389,(R Z5177 u106 106),Z1389,Z1389⟩,⟨(R Z2317 u47 47),Z6136,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3197,(R (R Z6884 u70 70) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R Z721 u70 70),Z4362,Z7633,(R Z721 u70 70)⟩,⟨Z1535,(R Z5312 u20 20),Z1535,Z1535⟩,⟨(R u49 Z2545 49),Z6302,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R Z3316 u112 112),(R (R Z6994 u70 70) u104 104),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R Z7152 u104 104),(R u1 Z104 1)⟩,⟨Z1069,(R Z4773 u20 20),Z7757,Z1069⟩,⟨(R u102 Z1905 102),(R Z5690 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2852 127),Z6588,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,(R (R Z7245 u82 82) u116 116),(R u79 Z344 79)⟩,⟨Z1274,Z4902,Z1274,Z1274⟩,⟨Z2147,Z6000,Z2147,Z2147⟩,⟨Z3071,Z6746,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z606 76),(R Z4196 u20 20),Z7429,(R u76 Z606 76)⟩,⟨Z1438,(R Z5207 u20 20),Z1438,Z1438⟩,⟨Z2358,(R Z6184 u82 82),Z2358,Z2358⟩,⟨Z3220,(R (R Z6905 u70 70) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z749 79),Z4484,Z7655,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5362,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6416,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3359,(R Z7030 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3718,Z7169,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u24 Z1088 24),Z4797,Z7811,(R u24 Z1088 24)⟩,⟨Z1983,Z5746,Z1983,Z1983⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6628,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R Z3982 u20 20),(R (R Z7273 u82 82) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u26 Z1297 26),Z5077,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2203,(R Z6042 u70 70),Z2203,Z2203⟩,⟨Z3101,Z6809,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z630 15),Z4256,(R Z7575 u116 116),(R u15 Z630 15)⟩,⟨Z1482,(R Z5244 u20 20),Z1482,Z1482⟩,⟨(R u48 Z2471 48),(R Z6216 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6936 u70 70),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4546,Z7677,(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5403,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2717 49),Z6454,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3467,(R Z7052 u82 82),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,Z7113,(R u65 Z25 65)⟩,⟨Z952,Z4692,(R Z7713 u104 104),Z952⟩,⟨(R Z1789 u36 36),Z5463,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2779 u38 38),Z6510,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3773,(R Z7215 u82 82),(R u1 Z213 1)⟩,⟨Z1155,Z4843,(R Z7847 u116 116),Z1155⟩,⟨Z2084,(R Z5850 u106 106),Z2084,Z2084⟩,⟨Z2979,(R Z6692 u116 116),Z2979,Z2979⟩⟩,⟨⟨(R Z481 u12 12),Z4040,Z7322,(R Z481 u12 12)⟩,⟨Z1355,(R Z5141 u106 106),Z1355,Z1355⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6096 u70 70),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u127 Z3152 127),Z6855,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z696,Z4320,(R Z7613 u104 104),Z696⟩,⟨(R u26 Z1513 26),(R (R Z5293 u20 20) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2531 113),Z6274,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),(R Z6980 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,Z7132,(R u1 Z43 1)⟩,⟨Z1025,Z4756,Z7737,Z1025⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5636 u106 106),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2806,(R Z6557 u116 116),Z2806,Z2806⟩⟩,⟨⟨Z300,Z3847,(R Z7232 u82 82),Z300⟩,⟨(R u24 Z1196 24),Z4882,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2134 u106 106),(R Z5962 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3036 63),(R Z6729 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4164 u106 106),(R Z7378 u104 104),(R u79 Z556 79)⟩,⟨Z1394,Z5190,Z1394,Z1394⟩,⟨Z2326,Z6148,Z2326,Z2326⟩,⟨Z3201,(R Z6890 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z727 15),Z4426,Z7639,(R u15 Z727 15)⟩,⟨Z1542,Z5324,Z1542,Z1542⟩,⟨(R u49 Z2549 49),(R Z6322 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,(R Z6999 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R Z7156 u104 104),(R u65 Z118 65)⟩,⟨Z1074,(R Z4779 u20 20),Z7762,Z1074⟩,⟨(R u102 Z1956 102),Z5696,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u24 Z2863 24),Z6596,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z357,Z3880,(R (R Z7250 u82 82) u104 104),Z357⟩,⟨(R Z1283 u90 90),(R Z5060 u20 20),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2151,Z6012,Z2151,Z2151⟩,⟨Z3085,(R Z6753 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z610 76),(R Z4210 u20 20),Z7443,(R u76 Z610 76)⟩,⟨Z1447,(R Z5214 u20 20),Z1447,Z1447⟩,⟨Z2367,(R Z6192 u82 82),Z2367,Z2367⟩,⟨Z3224,(R (R Z6909 u70 70) u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z753 79),Z4502,Z7662,(R u79 Z753 79)⟩,⟨(R u24 Z1617 24),Z5368,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2636 113),Z6426,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,(R Z7037 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3729,(R Z7176 u82 82),(R u100 Z177 100)⟩,⟨(R u24 Z1092 24),Z4802,(R Z7823 u104 104),(R u24 Z1092 24)⟩,⟨(R Z2002 u47 47),(R Z5818 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u49 Z2932 49),(R Z6638 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3990,(R (R Z7277 u82 82) u104 104),(R u1 Z426 1)⟩,⟨(R u26 Z1301 26),Z5083,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2214 u47 47),(R Z6054 u70 70),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3113,(R Z6815 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z646 79),Z4268,(R Z7581 u104 104),(R u79 Z646 79)⟩,⟨Z1496,(R (R Z5251 u20 20) u106 106),Z1496,Z1496⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6224 u82 82) u116 116),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3251 127),(R Z6944 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4621 u106 106),Z7681,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5410,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6468 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3495,Z7081,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R Z7100 u104 104),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4644,Z7687,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5432,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),(R Z6484 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3756,(R Z7183 u82 82),(R u100 Z183 100)⟩,⟨Z1111,Z4811,(R (R Z7830 u104 104) u116 116),Z1111⟩,⟨(R Z2024 u104 104),Z5826,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6648 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4004,(R Z7283 u82 82),(R u65 Z446 65)⟩,⟨(R u26 Z1306 26),(R Z5095 u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2237,(R Z6066 u70 70),Z2237,Z2237⟩,⟨(R Z3121 u116 116),Z6824,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z658 79),Z4292,Z7587,(R u79 Z658 79)⟩,⟨Z1502,(R Z5260 u20 20),Z1502,Z1502⟩,⟨(R u49 Z2515 49),Z6242,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R (R Z6964 u70 70) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,Z7118,(R u65 Z31 65)⟩,⟨Z966,Z4721,Z7722,Z966⟩,⟨(R u100 Z1800 100),Z5496,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2789 102),(R Z6524 u116 116),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3797,(R Z7221 u82 82),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R Z4852 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2102,Z5861,Z2102,Z2102⟩,⟨Z3002,(R Z6708 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z524 15),(R Z4122 u20 20),Z7338,(R u15 Z524 15)⟩,⟨Z1366,Z5166,Z1366,Z1366⟩,⟨Z2301,Z6108,Z2301,Z2301⟩,⟨(R u127 Z3164 127),(R Z6867 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z709,Z4340,(R Z7624 u116 116),Z709⟩,⟨(R u26 Z1518 26),(R Z5300 u20 20),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2538 113),(R Z6284 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z6985 u70 70) u104 104),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R Z7138 u104 104),(R u65 Z70 65)⟩,⟨Z1048,Z4765,(R Z7749 u104 104),Z1048⟩,⟨Z1891,Z5650,Z1891,Z1891⟩,⟨(R u127 Z2837 127),Z6568,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3861,(R Z7237 u82 82),(R u79 Z328 79)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R Z4888 u106 106),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2140,Z5982,Z2140,Z2140⟩,⟨(R u127 Z3051 127),Z6737,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4181,Z7390,(R u76 Z599 76)⟩,⟨Z1425,(R Z5197 u20 20),Z1425,Z1425⟩,⟨Z2347,Z6166,Z2347,Z2347⟩,⟨Z3212,(R Z6896 u70 70),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z742 79),Z4452,Z7647,(R u79 Z742 79)⟩,⟨(R Z1551 u90 90),Z5347,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2575 113),Z6348,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,(R (R Z7020 u70 70) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3696,Z7161,(R u65 Z130 65)⟩,⟨(R u24 Z1079 24),Z4786,Z7782,(R u24 Z1079 24)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z5733 u106 106),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u24 Z2878 24),(R Z6604 u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z371,Z3885,(R Z7255 u82 82),Z371⟩,⟨(R u26 Z1290 26),(R Z5068 u20 20),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2156,Z6026,Z2156,Z2156⟩,⟨Z3092,(R Z6762 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z615 76),(R Z4236 u20 20),Z7482,(R u76 Z615 76)⟩,⟨Z1469,(R Z5220 u20 20),Z1469,Z1469⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6202 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3229,(R (R (R Z6914 u70 70) u82 82) u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z761 15),Z4524,(R Z7668 u104 104),(R u15 Z761 15)⟩,⟨(R Z1653 u88 88),Z5394,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6438 u116 116),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3451,(R Z7044 u82 82),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7106,(R u1 Z18 1)⟩,⟨Z917,(R Z4664 u106 106),Z7693,Z917⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5451,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2764,Z6494,Z2764,Z2764⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3761,(R Z7191 u82 82),(R u100 (R u76 Z187 76) 100)⟩,⟨(R (R Z1127 u70 70) u82 82),(R Z4831 u106 106),Z7835,(R (R Z1127 u70 70) u82 82)⟩,⟨Z2029,Z5836,Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z6664 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4020,(R (R Z7287 u82 82) u116 116),(R u65 Z452 65)⟩,⟨(R u26 Z1311 26),Z5101,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2242,(R (R Z6074 u70 70) u104 104),Z2242,Z2242⟩,⟨(R u63 Z3125 63),(R Z6832 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z671,Z4303,Z7595,Z671⟩,⟨(R u26 Z1506 26),(R Z5265 u20 20),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2524 49),Z6250,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R Z6971 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z7123,(R u1 Z36 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4726,Z7728,(R (R Z1017 u82 82) u88 88)⟩,⟨(R u100 Z1853 100),Z5507,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2794,Z6538,Z2794,Z2794⟩⟩,⟨⟨Z261,Z3811,(R Z7225 u82 82),Z261⟩,⟨Z1181,Z4857,Z1181,Z1181⟩,⟨Z2121,Z5890,Z2121,Z2121⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6716 u70 70),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4130,Z7352,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1375,(R Z5173 u106 106),Z1375,Z1375⟩,⟨Z2312,Z6126,Z2312,Z2312⟩,⟨Z3177,Z6877,Z3177,Z3177⟩⟩,⟨⟨(R Z718 u70 70),Z4352,(R Z7630 u116 116),(R Z718 u70 70)⟩,⟨Z1529,(R Z5306 u20 20),Z1529,Z1529⟩,⟨(R u49 Z2542 49),Z6292,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),(R Z6990 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,Z7146,(R u1 Z90 1)⟩,⟨Z1057,(R Z4769 u20 20),Z7754,Z1057⟩,⟨(R u102 Z1899 102),Z5661,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2847 127),(R Z6576 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R (R Z7241 u82 82) u104 104),(R u79 Z340 79)⟩,⟨(R u26 Z1236 26),Z4896,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2144,Z5994,Z2144,Z2144⟩,⟨(R u127 Z3062 127),Z6742,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4190 u20 20),Z7412,(R u76 Z603 76)⟩,⟨Z1429,(R Z5203 u20 20),Z1429,Z1429⟩,⟨(R u48 Z2352 48),(R Z6174 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3216,(R (R Z6901 u70 70) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z746 79),Z4468,Z7651,(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5356 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6410,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,(R Z7027 u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3710,Z7165,(R (R Z164 u20 20) u36 36)⟩,⟨Z1083,Z4793,Z7804,Z1083⟩,⟨Z1977,Z5740,Z1977,Z1977⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6618 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R Z3946 u106 106),(R (R Z7265 u82 82) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u26 Z1294 26),Z5073,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2162,(R (R Z6036 u70 70) u82 82),Z2162,Z2162⟩,⟨Z3096,Z6791,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z619 15),(R Z4250 u20 20),(R Z7571 u104 104),(R u15 Z619 15)⟩,⟨Z1479,(R (R Z5240 u20 20) u106 106),Z1479,Z1479⟩,⟨(R u48 Z2465 48),(R Z6210 u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u63 Z3238 63),(R Z6922 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4536,(R Z7672 u104 104),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1657 u88 88),(R Z5400 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2705 49),Z6448,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3460,(R Z7049 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7110,(R u65 Z22 65)⟩,⟨Z949,Z4682,Z7704,Z949⟩,⟨Z1782,Z5458,Z1782,Z1782⟩,⟨(R Z2776 u38 38),Z6504,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R (R Z7199 u82 82) u116 116),(R u1 Z200 1)⟩,⟨(R u24 Z1133 24),Z4837,Z7844,(R u24 Z1133 24)⟩,⟨(R u48 Z2050 48),(R Z5844 u106 106),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u26 Z2972 26),(R Z6680 u116 116),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u26 Z469 26),Z4030,(R Z7292 u82 82),(R u26 Z469 26)⟩,⟨Z1343,Z5135,Z1343,Z1343⟩,⟨(R u48 Z2254 48),(R Z6088 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3136 63),Z6843,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z693,Z4310,Z7604,Z693⟩,⟨Z1510,(R Z5289 u20 20),Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R Z6266 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R Z6977 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7127,(R u1 Z40 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4752,Z7732,(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5605,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u102 Z2798 102),Z6548,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3823,(R Z7229 u82 82),(R Z271 u38 38)⟩,⟨(R u24 Z1190 24),Z4878,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2130 u106 106),(R Z5956 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6721 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4146,Z7360,(R u79 Z550 79)⟩,⟨Z1390,Z5180,Z1390,Z1390⟩,⟨(R Z2318 u47 47),Z6140,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3198,(R Z6885 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R Z722 u70 70),Z4364,(R Z7636 u104 104),(R Z722 u70 70)⟩,⟨Z1536,Z5316,Z1536,Z1536⟩,⟨(R u49 Z2546 49),Z6304,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,(R Z6995 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R Z7153 u104 104),(R u65 Z115 65)⟩,⟨Z1070,(R Z4776 u20 20),Z7758,Z1070⟩,⟨(R u102 Z1906 102),(R Z5691 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2855,(R Z6590 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3876,(R Z7246 u82 82),(R u79 Z346 79)⟩,⟨Z1277,Z4903,Z1277,Z1277⟩,⟨Z2148,(R Z6002 u104 104),Z2148,Z2148⟩,⟨Z3079,Z6747,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z607 76),(R Z4204 u20 20),(R Z7437 u104 104),(R u76 Z607 76)⟩,⟨(R u76 Z1439 76),(R Z5209 u20 20),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2360 48),(R Z6186 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3221,(R (R Z6906 u70 70) u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z750 79),(R Z4488 u106 106),(R Z7657 u116 116),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5365,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6420,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,(R (R Z7034 u70 70) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3719,(R Z7170 u116 116),(R u100 Z174 100)⟩,⟨(R u24 Z1089 24),Z4798,Z7814,(R u24 Z1089 24)⟩,⟨Z1984,Z5750,Z1984,Z1984⟩,⟨Z2912,(R Z6630 u104 104),Z2912,Z2912⟩⟩,⟨⟨Z406,(R Z3984 u20 20),(R (R Z7274 u82 82) u104 104),Z406⟩,⟨(R u26 Z1298 26),Z5080,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2204,(R Z6044 u70 70),Z2204,Z2204⟩,⟨Z3107,(R Z6811 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z632 15),Z4262,Z7576,(R u15 Z632 15)⟩,⟨Z1491,(R Z5245 u20 20),Z1491,Z1491⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6218 u82 82),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u127 Z3248 127),(R (R Z6939 u70 70) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4548,Z7678,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5405,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6456,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,Z7058,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,Z7114,(R u65 Z27 65)⟩,⟨Z960,Z4698,(R Z7714 u104 104),Z960⟩,⟨(R u100 Z1796 100),Z5485,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2781,Z6512,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R Z7216 u82 82),(R u65 Z232 65)⟩,⟨Z1167,Z4846,Z7848,Z1167⟩,⟨Z2086,(R Z5851 u106 106),Z2086,Z2086⟩,⟨(R u26 Z2981 26),Z6696,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u76 Z486 76),Z4042,Z7323,(R u76 Z486 76)⟩,⟨Z1356,Z5145,Z1356,Z1356⟩,⟨(R u76 Z2278 76),(R Z6100 u70 70),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3153 127),Z6862,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z697,Z4322,(R Z7614 u104 104),Z697⟩,⟨Z1514,(R (R Z5295 u20 20) u106 106),Z1514,Z1514⟩,⟨(R u113 Z2532 113),Z6276,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),(R Z6981 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,Z7133,(R u1 Z44 1)⟩,⟨Z1026,Z4757,Z7740,Z1026⟩,⟨Z1871,(R Z5637 u106 106),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6558 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R Z7233 u82 82),(R u15 Z308 15)⟩,⟨(R u24 Z1197 24),(R Z4883 u106 106),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2135,(R Z5964 u82 82),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z6730 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4168,(R (R Z7380 u104 104) u116 116),(R u79 Z557 79)⟩,⟨(R u26 Z1395 26),Z5191,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2342,Z6152,Z2342,Z2342⟩,⟨Z3203,(R Z6891 u70 70),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z728 15),Z4428,Z7642,(R u15 Z728 15)⟩,⟨Z1546,Z5325,Z1546,Z1546⟩,⟨(R u49 Z2550 49),Z6336,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3322,(R Z7000 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R Z7157 u104 104),(R u65 Z126 65)⟩,⟨Z1075,(R Z4781 u20 20),Z7765,Z1075⟩,⟨(R u102 Z1958 102),Z5700,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u24 Z2866 24),Z6597,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z360,Z3881,(R Z7251 u82 82),Z360⟩,⟨(R Z1285 u90 90),(R Z5061 u20 20),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2152,Z6016,Z2152,Z2152⟩,⟨Z3086,(R Z6754 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z611 76),(R Z4212 u20 20),(R Z7450 u116 116),(R u76 Z611 76)⟩,⟨Z1452,(R (R Z5215 u20 20) u106 106),Z1452,Z1452⟩,⟨(R u102 Z2382 102),(R Z6194 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3225,(R (R (R Z6910 u70 70) u82 82) u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z754 79),Z4504,Z7663,(R u79 Z754 79)⟩,⟨(R u24 Z1624 24),Z5370,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R Z2668 u36 36),Z6428,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3380,(R Z7040 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3733,(R Z7177 u82 82),(R u76 Z178 76)⟩,⟨Z1093,Z4805,(R (R Z7824 u104 104) u116 116),Z1093⟩,⟨(R Z2003 u47 47),(R Z5820 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u113 Z2940 113),(R Z6640 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3992,(R Z7278 u82 82),(R u65 Z434 65)⟩,⟨(R u26 Z1302 26),Z5085,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2217,(R Z6056 u70 70),Z2217,Z2217⟩,⟨Z3116,Z6816,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z647 79),Z4270,Z7583,(R u79 Z647 79)⟩,⟨Z1497,(R Z5252 u20 20),Z1497,Z1497⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6226 u82 82),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u127 Z3252 127),(R Z6945 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4624 u106 106),(R Z7682 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5411,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),Z6472,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3496,Z7095,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,Z7102,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4648,Z7688,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5440,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2750,Z6488,Z2750,Z2750⟩⟩,⟨⟨(R u76 Z184 76),Z3758,(R (R Z7185 u82 82) u116 116),(R u76 Z184 76)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z4812,(R (R Z7831 u104 104) u116 116),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R Z2025 u104 104),Z5829,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6652 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4006,(R (R Z7284 u82 82) u116 116),(R u65 Z447 65)⟩,⟨(R u26 Z1307 26),Z5096,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2238,(R Z6068 u70 70),Z2238,Z2238⟩,⟨(R Z3122 u116 116),(R Z6826 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z659 79),Z4296,(R Z7590 u104 104),(R u79 Z659 79)⟩,⟨Z1503,(R (R Z5261 u20 20) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2517 49),Z6244,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3258 127),(R (R Z6968 u70 70) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,Z7119,(R u65 Z32 65)⟩,⟨Z967,Z4722,Z7723,Z967⟩,⟨Z1817,Z5500,Z1817,Z1817⟩,⟨Z2790,Z6528,Z2790,Z2790⟩⟩,⟨⟨(R Z244 u70 70),Z3799,(R Z7222 u82 82),(R Z244 u70 70)⟩,⟨(R Z1177 u88 88),Z4853,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2107,Z5866,Z2107,Z2107⟩,⟨(R Z3012 u106 106),Z6712,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4124 u20 20),(R Z7340 u116 116),(R u15 Z529 15)⟩,⟨Z1369,Z5167,Z1369,Z1369⟩,⟨Z2302,Z6112,Z2302,Z2302⟩,⟨(R u127 Z3165 127),(R Z6868 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z710,(R Z4342 u106 106),Z7626,Z710⟩,⟨(R u26 Z1519 26),(R Z5301 u20 20),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2539 113),Z6286,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3291 127),(R Z6987 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3645,Z7139,(R (R Z87 u70 70) u82 82)⟩,⟨Z1051,Z4766,(R (R Z7751 u104 104) u116 116),Z1051⟩,⟨(R Z1893 u38 38),Z5651,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),Z6570,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3863,(R Z7238 u82 82),(R u79 Z331 79)⟩,⟨(R u24 (R Z1207 u20 20) 24),Z4891,(R u24 (R Z1207 u20 20) 24),(R u24 (R Z1207 u20 20) 24)⟩,⟨Z2141,Z5986,Z2141,Z2141⟩,⟨(R u127 Z3056 127),Z6738,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4183,Z7391,(R u76 Z600 76)⟩,⟨(R u76 Z1426 76),(R Z5200 u20 20),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2348,Z6168,Z2348,Z2348⟩,⟨Z3213,(R (R Z6898 u70 70) u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z743 79),Z4458,Z7648,(R u79 Z743 79)⟩,⟨(R Z1552 u90 90),Z5349,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6404,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3327,(R (R Z7021 u70 70) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3697,Z7162,Z141⟩,⟨(R u24 Z1080 24),Z4788,Z7786,(R u24 Z1080 24)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),(R Z5735 u106 106),(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨Z2880,Z6608,Z2880,Z2880⟩⟩,⟨⟨(R u24 Z372 24),Z3886,(R Z7256 u82 82),(R u24 Z372 24)⟩,⟨(R u26 Z1291 26),(R Z5070 u20 20),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2157,Z6028,Z2157,Z2157⟩,⟨Z3093,(R Z6763 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z616 76),(R Z4242 u20 20),(R Z7486 u116 116),(R u76 Z616 76)⟩,⟨Z1470,(R Z5221 u20 20),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6204 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z6915 u70 70) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4526 u106 106),(R Z7669 u104 104),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1654 u88 88),Z5395,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6440 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3452,(R (R Z7046 u82 82) u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,Z7107,(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R Z4668 u106 106),(R Z7694 u116 116),(R Z940 u20 20)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5452,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2768,Z6496,Z2768,Z2768⟩⟩,⟨⟨Z194,Z3762,(R Z7192 u82 82),Z194⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z4832,Z7836,(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨(R u48 Z2038 48),(R Z5838 u106 106),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2961,Z6668,Z2961,Z2961⟩⟩,⟨⟨Z455,(R Z4022 u106 106),(R Z7289 u82 82),Z455⟩,⟨(R u26 Z1313 26),Z5124,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u48 Z2243 48),(R (R Z6076 u70 70) u104 104),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3126 63),Z6838,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z688,Z4304,Z7596,Z688⟩,⟨(R u26 Z1507 26),(R Z5266 u20 20),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2525 113),Z6256,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3262 127),(R Z6972 u70 70),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7124,(R u1 Z37 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4728,Z7729,(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u100 Z1859 100),Z5508,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u102 Z2795 102),Z6540,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z268,Z3813,(R Z7226 u82 82),Z268⟩,⟨(R u24 Z1184 24),Z4858,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2122,Z5918,Z2122,Z2122⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6718 u70 70),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4140,(R Z7355 u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1376,(R Z5175 u106 106),Z1376,Z1376⟩,⟨Z2315,Z6128,Z2315,Z2315⟩,⟨Z3182,(R Z6881 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R Z719 u70 70),Z4358,(R Z7631 u116 116),(R Z719 u70 70)⟩,⟨Z1530,(R Z5310 u20 20),Z1530,Z1530⟩,⟨(R u49 Z2543 49),Z6298,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),(R Z6991 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R Z7149 u116 116),(R u1 Z91 1)⟩,⟨Z1058,(R Z4771 u20 20),Z7755,Z1058⟩,⟨(R u102 Z1900 102),Z5662,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2849 127),Z6580,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,(R Z7243 u82 82),(R u79 Z341 79)⟩,⟨Z1261,Z4897,Z1261,Z1261⟩,⟨Z2145,Z5996,Z2145,Z2145⟩,⟨(R u127 Z3063 127),Z6743,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4192 u20 20),(R Z7416 u104 104),(R u76 Z604 76)⟩,⟨(R u76 Z1430 76),(R Z5205 u20 20),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2354,(R Z6176 u82 82),Z2354,Z2354⟩,⟨Z3218,(R (R Z6902 u70 70) u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z747 79),Z4470,Z7652,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5360,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6412,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3355,(R (R Z7028 u70 70) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3713,Z7166,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1086,Z4794,Z7807,Z1086⟩,⟨Z1978,Z5741,Z1978,Z1978⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6620 u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z3978,(R (R Z7269 u82 82) u116 116),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u26 Z1295 26),Z5075,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2189,(R Z6038 u70 70),Z2189,Z2189⟩,⟨Z3097,Z6806,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z621 15),(R Z4252 u20 20),Z7572,(R u15 Z621 15)⟩,⟨Z1480,(R Z5241 u20 20),Z1480,Z1480⟩,⟨(R u48 Z2468 48),(R Z6212 u82 82),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u63 Z3240 63),(R Z6930 u70 70),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4542,Z7673,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1659,(R Z5401 u106 106),Z1659,Z1659⟩,⟨(R u49 Z2706 49),Z6450,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,(R (R Z7050 u82 82) u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7111 u104 104),(R u65 Z23 65)⟩,⟨Z950,Z4684,Z7708,Z950⟩,⟨(R Z1786 u36 36),Z5461,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2777 u38 38),(R Z6506 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3767,(R Z7200 u82 82),(R u1 Z201 1)⟩,⟨(R u24 Z1135 24),Z4838,Z7845,(R u24 Z1135 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5845 u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2977,Z6684,Z2977,Z2977⟩⟩,⟨⟨(R u26 Z478 26),Z4032,Z7296,(R u26 Z478 26)⟩,⟨Z1349,Z5136,Z1349,Z1349⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z6090 u70 70) u116 116),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3140 63),Z6846,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z694,Z4312,(R Z7609 u116 116),Z694⟩,⟨(R u26 Z1511 26),(R Z5290 u20 20),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2529 113),(R Z6268 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),(R Z6978 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z7128,(R u1 Z41 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4753,(R Z7734 u104 104),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5633 u106 106),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u102 Z2799 102),Z6552,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3829,(R Z7230 u82 82),(R Z272 u38 38)⟩,⟨(R u24 Z1191 24),Z4880,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2131 u106 106),Z5958,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6726 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4148,Z7361,(R u79 Z551 79)⟩,⟨Z1392,Z5181,Z1392,Z1392⟩,⟨(R Z2319 u47 47),(R Z6142 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3199,(R Z6888 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R Z723 u70 70),Z4366,Z7637,(R Z723 u70 70)⟩,⟨Z1540,(R Z5320 u106 106),Z1540,Z1540⟩,⟨(R u49 Z2547 49),Z6310,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R Z6996 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R Z7154 u104 104),(R u65 Z116 65)⟩,⟨Z1071,(R (R Z4777 u20 20) u106 106),Z7759,Z1071⟩,⟨Z1923,(R Z5692 u106 106),Z1923,Z1923⟩,⟨Z2859,(R Z6592 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z349,Z3878,(R Z7247 u82 82),Z349⟩,⟨Z1280,(R Z5057 u20 20),Z1280,Z1280⟩,⟨Z2149,(R Z6004 u104 104),Z2149,Z2149⟩,⟨Z3081,(R Z6751 u82 82),Z3081,Z3081⟩⟩,⟨⟨(R u76 Z608 76),(R Z4206 u20 20),(R Z7441 u116 116),(R u76 Z608 76)⟩,⟨(R u76 Z1440 76),(R Z5210 u20 20),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u48 Z2361 48),(R Z6188 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3222,(R (R Z6907 u70 70) u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z751 79),Z4492,Z7658,(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5366 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6422 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3373,(R (R Z7035 u70 70) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3722,(R Z7171 u116 116),(R u76 Z175 76)⟩,⟨(R u24 Z1090 24),Z4800,(R Z7818 u104 104),(R u24 Z1090 24)⟩,⟨(R Z1999 u47 47),Z5751,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u49 Z2920 49),(R Z6632 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3986,(R (R (R Z7275 u82 82) u104 104) u116 116),(R u1 Z414 1)⟩,⟨(R u26 Z1299 26),(R Z5081 u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2210 u47 47),(R Z6050 u70 70),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3109,Z6812,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z634 15),Z4264,Z7577,(R u15 Z634 15)⟩,⟨Z1494,(R Z5246 u20 20),Z1494,Z1494⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6220 u82 82),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u127 Z3249 127),(R Z6941 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4550,(R Z7679 u116 116),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5406,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6460,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3489,Z7062,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7115 u116 116),(R u65 Z28 65)⟩,⟨Z961,Z4700,(R (R Z7715 u104 104) u116 116),Z961⟩,⟨(R u100 Z1797 100),(R Z5491 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u102 Z2782 102),Z6514,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R Z7217 u82 82),(R u65 Z233 65)⟩,⟨Z1168,Z4847,(R Z7852 u116 116),Z1168⟩,⟨Z2089,(R Z5852 u106 106),Z2089,Z2089⟩,⟨(R u26 Z2984 26),Z6700,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u76 Z496 76),Z4044,(R Z7325 u104 104),(R u76 Z496 76)⟩,⟨Z1362,Z5146,Z1362,Z1362⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6102 u82 82),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u127 Z3154 127),(R Z6864 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z703,Z4324,(R (R Z7615 u104 104) u116 116),Z703⟩,⟨Z1515,(R (R Z5296 u20 20) u106 106),Z1515,Z1515⟩,⟨(R u113 Z2534 113),Z6278,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6982 u70 70),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R Z7134 u116 116),(R u1 Z45 1)⟩,⟨Z1039,Z4760,Z7744,Z1039⟩,⟨Z1885,Z5640,Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R Z6560 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R Z7234 u82 82),(R u15 Z309 15)⟩,⟨(R u24 Z1198 24),(R Z4884 u106 106),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2137,Z5966,Z2137,Z2137⟩,⟨(R u127 Z3045 127),(R Z6731 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4172,(R Z7381 u104 104),(R u76 Z593 76)⟩,⟨(R u26 Z1398 26),(R Z5193 u20 20),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2343,Z6156,Z2343,Z2343⟩,⟨Z3208,(R Z6892 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z731 15),Z4440,Z7643,(R u15 Z731 15)⟩,⟨(R Z1547 u90 90),Z5326,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2551 49),(R Z6338 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3323,(R (R Z7017 u70 70) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,Z7158,(R u65 Z127 65)⟩,⟨Z1076,(R Z4782 u20 20),(R Z7766 u116 116),Z1076⟩,⟨(R u102 Z1967 102),Z5705,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2871,Z6598,Z2871,Z2871⟩⟩,⟨⟨(R u24 Z365 24),Z3882,(R Z7252 u82 82),(R u24 Z365 24)⟩,⟨(R Z1286 u90 90),(R Z5062 u20 20),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2153,(R Z6018 u116 116),Z2153,Z2153⟩,⟨Z3087,(R Z6755 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z612 76),(R Z4222 u20 20),Z7451,(R u76 Z612 76)⟩,⟨Z1464,(R Z5216 u20 20),Z1464,Z1464⟩,⟨(R u102 Z2383 102),(R Z6196 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3226,(R (R Z6911 u70 70) u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z755 79),Z4508,(R Z7664 u116 116),(R u79 Z755 79)⟩,⟨Z1629,Z5371,Z1629,Z1629⟩,⟨(R Z2669 u20 20),Z6432,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3415,(R Z7041 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3735,(R Z7178 u82 82),(R u100 Z180 100)⟩,⟨Z1094,(R Z4806 u106 106),(R Z7825 u104 104),Z1094⟩,⟨Z2015,(R Z5821 u106 106),Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3998,(R Z7279 u82 82),(R u65 Z437 65)⟩,⟨(R u26 Z1303 26),Z5086,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2229,(R Z6060 u70 70),Z2229,Z2229⟩,⟨(R Z3118 u116 116),Z6817,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z648 79),Z4272,Z7584,(R u79 Z648 79)⟩,⟨Z1499,(R Z5255 u20 20),Z1499,Z1499⟩,⟨(R u49 Z2509 49),(R Z6228 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),(R Z6959 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4628,Z7684,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5415,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z6476,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3498,Z7096,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37387 ok37387)
