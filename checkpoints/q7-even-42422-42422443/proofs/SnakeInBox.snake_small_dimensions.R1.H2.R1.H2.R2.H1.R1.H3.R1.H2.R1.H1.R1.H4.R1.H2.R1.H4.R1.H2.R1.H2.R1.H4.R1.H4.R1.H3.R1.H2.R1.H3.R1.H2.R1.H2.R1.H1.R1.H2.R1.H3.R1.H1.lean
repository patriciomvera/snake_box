import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s33412 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 990893079266000952) (lf 57349)) (node (lf 1035927981061849222) (lf 6715389541134645952528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 43435743043599) (lf 8043681236124437119030) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 7748434226463977652232) (lf 16040943823) (lf 16040943823))) (node (node (lf 13490004103) (lf 3482023) (lf 13490004103) (lf 13490004103)) (node (lf 16174669969) (lf 6863008536317934354460) (lf 16174669969) (lf 16174669969)) (node (lf 104576584825608357357961242) (lf 119860189937736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130791) (lf 108862791794726) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 102265520603176) (lf 10537312389) (lf 10537312389)) (node (lf 1405189058732695592) (lf 900819985864507432) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 106994141370981130044981282) (lf 12819152934) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527069) (lf 127556905664586) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221199) (lf 119857706909760) (lf 221199) (lf 221199)) (node (lf 125357547602052) (lf 9297996777246626889772) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807751488355205487820872) (lf 105015708975160) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490065) (lf 8707908128071660404772) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335431) (lf 3391821) (lf 1098987168514752572) (lf 1335431)) (node (lf 32438747504683) (lf 9297996761853464100880) (lf 32438747504683) (lf 32438747504683)) (node (lf 16175079625) (lf 9298059835337991585850) (lf 16175079625) (lf 16175079625)) (node (lf 16175194349) (lf 7748515291257270468616) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973575) (lf 3219847) (lf 1140973575) (lf 1140973575)) (node (lf 16308953267) (lf 10469507100) (lf 16308953267) (lf 16308953267)) (node (lf 1810525) (lf 136353267253326) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950812216) (lf 129753781469226) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10134659209) (lf 136352529055784) (lf 10134659209) (lf 10134659209)) (node (lf 138001260044443) (lf 123151745286184) (lf 138001260044443) (lf 138001260044443)) (node (lf 8929278100447367282850) (lf 13289119814) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105591) (lf 7231862348601457147924) (lf 2105591) (lf 2105591))) (node (node (lf 1826967) (lf 1080977171206242382) (lf 1826967) (lf 1826967)) (node (lf 8486466157489772093634) (lf 9298059827641410191404) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621449416) (lf 1044942878508122180) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3195173) (lf 1044926379994873894) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3293529) (lf 1044942872669519940) (lf 11074183301)) (node (lf 8633913991695816810658) (lf 119856431841296) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020456222074355730) (lf 1080973869248479296) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7718199347) (lf 8707908112678497615880) (lf 7718199347) (lf 7718199347))) (node (node (lf 149535729000462) (lf 878297594512916496) (lf 149535729000462) (lf 149535729000462)) (node (lf 134152768077972) (lf 119857237147676) (lf 134152768077972) (lf 134152768077972)) (node (lf 123160135155868) (lf 138555109113976) (lf 123160135155868) (lf 123160135155868)) (node (lf 1153058410180968632) (lf 115461069619256) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3959644179) (lf 1080958479508570156) (lf 3959644179) (lf 3959644179)) (node (lf 11658900736126696767532) (lf 14630469672) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16443613413) (lf 15570821224) (lf 16443613413) (lf 16443613413)) (node (lf 8658067553) (lf 747687704002871332) (lf 8658067553) (lf 8658067553))) (node (node (lf 319523) (lf 16644595832) (lf 319523) (lf 319523)) (node (lf 12101532535098123534344) (lf 9298276000423524368428) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9224444023324234301610) (lf 107761266884616) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260715) (lf 9003056034351061729318) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 8707908146763358076998) (lf 11208417415)) (node (lf 1433647) (lf 1080949679992406044) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 1008923970718318656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1675407238955417700) (lf 101166076067876) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12013707411) (lf 819744752848519196) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 900814488306286632) (lf 135802102669463) (lf 135802102669463)) (node (lf 70925010313249) (lf 882810539452432392) (lf 70925010313249) (lf 70925010313249)) (node (lf 2072701) (lf 111063828348996) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875818004) (lf 1080971125167358006) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1597507) (lf 7379481350381815316524) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 909832139095752740) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 990882084149493796) (lf 3187075) (lf 3187075))) (node (node (lf 15369347237) (lf 85771570872336) (lf 15369347237) (lf 15369347237)) (node (lf 129206509461643) (lf 117659421818926) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399416036) (lf 7305649318299359805448) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424567) (lf 1044932977064869938) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548869) (lf 3195205) (lf 8707908139066776682552) (lf 548869)) (node (lf 57727112241189) (lf 8264916043329066860560) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198023) (lf 136351656640566) (lf 13893198023) (lf 13893198023)) (node (lf 16040714415) (lf 828737104132898824) (lf 16040714415) (lf 16040714415))) (node (node (lf 900799099506311300) (lf 3195253) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131953073684624) (lf 8264961085922410414108) (lf 131953073684624) (lf 131953073684624)) (node (lf 121510733439131) (lf 138551887888456) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577880247) (lf 127554489745446) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 109964249595944) (lf 1237015) (lf 1237015)) (node (lf 2039993) (lf 1080963973643681832) (lf 2039993) (lf 2039993)) (node (lf 1876163) (lf 11409285162) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703836) (lf 127557442535506) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664369572614215221262) (lf 131952334995520) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768226848834) (lf 963864884029161516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205353373736) (lf 909832140437930040) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3277077) (lf 7231889380094826070054) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3457359) (lf 1044956066809086012) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 963849490866372624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429406408) (lf 136351925076026) (lf 131956429406408) (lf 131956429406408)) (node (lf 16175177961) (lf 8707745983091911983112) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956875) (lf 3539325) (lf 9731956875) (lf 9731956875)) (node (lf 12416606373) (lf 1080949679992602652) (lf 12416606373) (lf 12416606373)) (node (lf 8389369947) (lf 131955757547606) (lf 8389369947) (lf 8389369947)) (node (lf 136905775554793) (lf 107764085456946) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416458901) (lf 837764099630121004) (lf 12416458901) (lf 12416458901)) (node (lf 1126004372998013082) (lf 927851479636181032) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258181) (lf 13556768842) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 8560036929110215540756) (lf 2056439) (lf 2056439))) (node (node (lf 4362346525) (lf 1135020368882270286) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 123156845821996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 1044946177043005514) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 8560172046994641551398) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3473755) (lf 8707908145663846449220) (lf 1105927)) (node (lf 1417261) (lf 138548129792016) (lf 1417261) (lf 1417261)) (node (lf 981902380672499858) (lf 963883575726948416) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662515) (lf 93468420816916) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956873) (lf 79169334018064) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 138548935098396) (lf 1499191) (lf 1499191)) (node (lf 138553499295900) (lf 9150666047623862812768) (lf 138553499295900) (lf 138553499295900)) (node (lf 8255332411) (lf 129754720993336) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550643867) (lf 1135014320024813612) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 16912449576) (lf 516155) (lf 516155)) (node (lf 16443547813) (lf 15838576735) (lf 16443547813) (lf 16443547813)) (node (lf 8658034753) (lf 9002758795676143108132) (lf 8658034753) (lf 8658034753))) (node (node (lf 1368227) (lf 1080983768276009050) (lf 1368227) (lf 1368227)) (node (lf 13490512009) (lf 900815587818078254) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930661) (lf 9127526408) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457325) (lf 8707746001783609655338) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3178857) (lf 1044950569250914386) (lf 1122313)) (node (lf 11142328850567594852366) (lf 7379472334386467536924) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 1117012562409111616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549875) (lf 111061680865316) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 927831143905607708) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 1008900880973791272) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 945860934235734024) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366109) (lf 127556503011396) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 13087752250) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 819749694476828716) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 860288695306485802) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 882795692824231972) (lf 3318163) (lf 3318163))) (node (node (lf 56628540153895) (lf 9297861653864642740240) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053955576127045770) (lf 136351119769646) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135037413930598572) (lf 8707601867903835865096) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3309881) (lf 101160975827000) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 107758045659196) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 819734301314039824) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893165199) (lf 12482773050) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186217) (lf 9002839845076273135624) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 7379535384781250838556) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 8855446071655795523656) (lf 120410684874907) (lf 120410684874907)) (node (lf 9150697582724241866934) (lf 101166478721066) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237127) (lf 117658683621416) (lf 1237127) (lf 1237127)) (node (lf 67624059232299) (lf 12482723880) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892547) (lf 12819300408) (lf 1892547) (lf 1892547)) (node (lf 1056879) (lf 15838576728) (lf 1056879) (lf 1056879))) (node (node (lf 1564833) (lf 13423370312) (lf 1564833) (lf 1564833)) (node (lf 118211393167559) (lf 1135001672419377196) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803301) (lf 107764957872188) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 828753594928267302) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 8117459212916736180292) (lf 2483101701)) (node (lf 96218878664843) (lf 1116971880478670864) (lf 96218878664843) (lf 96218878664843)) (node (lf 1080987069697294480) (lf 9150593969139103825978) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1974505) (lf 8707754990291166740488) (lf 1974505) (lf 1974505))) (node (node (lf 11745222795) (lf 3441023) (lf 11745222795) (lf 11745222795)) (node (lf 16443138213) (lf 109961632350236) (lf 16443138213) (lf 16443138213)) (node (lf 6510321693) (lf 131956025983066) (lf 6510321693) (lf 6510321693)) (node (lf 141303956283577) (lf 11946098738) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 87970997764232) (lf 927836092177694764) (lf 87970997764232) (lf 87970997764232)) (node (lf 68723839311931) (lf 1008916274136809512) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 14966997074) (lf 7315693605) (lf 7315693605)) (node (lf 2023647) (lf 891794095985967124) (lf 2023647) (lf 2023647))) (node (node (lf 6510092321) (lf 14631329882) (lf 6510092321) (lf 6510092321)) (node (lf 40136939708425) (lf 8265105209906579554348) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 1099005865245966440) (lf 16846266603) (lf 16846266603)) (node (lf 3375401) (lf 8117459196424061763622) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 945864779305205830) (lf 4764803079)) (node (lf 59927477723173) (lf 819740897712603164) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 1135020364117164096) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 107762072190996) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 963877532305375248) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 9298167905236374257692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778319) (lf 9127583752) (lf 778319) (lf 778319)) (node (lf 16980599003) (lf 13556596796) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 1135024762163740712) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 16376389748) (lf 7986815079) (lf 7986815079)) (node (lf 17249050873) (lf 828752495416639524) (lf 17249050873) (lf 17249050873))) (node (node (lf 24741763391493) (lf 1080987066810892384) (lf 24741763391493) (lf 24741763391493)) (node (lf 128106595131529) (lf 1116988373153087534) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389500973) (lf 134149546344456) (lf 8389500973) (lf 8389500973)) (node (lf 3522863) (lf 891810587452342322) (lf 3522863) (lf 3522863)))) (node (node (node (lf 40133315338245) (lf 3342697) (lf 1044956066809086040) (lf 40133315338245)) (node (lf 16040452267) (lf 8264916049926136627228) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769417) (lf 1135030259721961536) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980549861) (lf 127554355527716) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243008891726479364) (lf 981891931620196380) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651826838) (lf 95661806960680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821409) (lf 1062954524547579912) (lf 17248821409) (lf 17248821409)) (node (lf 114852675792889672658419804) (lf 13288276038) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489084564) (lf 1116994973108994106) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1728707) (lf 9150404810258172526636) (lf 1728707) (lf 1728707)) (node (lf 62129454243881) (lf 97862910705714) (lf 62129454243881) (lf 62129454243881)) (node (lf 3383707) (lf 891802892078989348) (lf 3383707) (lf 3383707))) (node (node (lf 88859811084653856798556166) (lf 79169132494864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315480645) (lf 8264979114614571089974) (lf 7315480645) (lf 7315480645)) (node (lf 7584211023) (lf 7231871349203642138632) (lf 7584211023) (lf 7584211023)) (node (lf 3506491) (lf 1098979471933276216) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1098986069003108412) (lf 1335429)) (node (lf 10920940896786378440740) (lf 837748699823554576) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 13893181585) (lf 1135009369000771642) (lf 13893181585) (lf 13893181585)) (node (lf 1657395039200723052) (lf 990866690986704904) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624500363) (lf 3473785) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 9150422815860589019164) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191345281055680184474) (lf 9298276015816687157320) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528305946681) (lf 111062083518506) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642899) (lf 123158389325864) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 109955995140136) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925283) (lf 1826876) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 134155183489116) (lf 974959) (lf 974959))) (node (node (lf 1564827) (lf 13826023502) (lf 1564827) (lf 1564827)) (node (lf 127007083520135) (lf 8043681230626878980140) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117024664621465828) (lf 909834889686761540) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359007) (lf 9002839861568947552294) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 8707773037675025088580) (lf 4630814725)) (node (lf 102816082649227) (lf 9150485859658302554128) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972421186) (lf 9298276008120105762874) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7852679251) (lf 1044909887320686600) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 89619861667856) (lf 13892968591) (lf 13892968591)) (node (lf 16443187349) (lf 9150485866255372320796) (lf 16443187349) (lf 16443187349)) (node (lf 123709890977949) (lf 136354475212896) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445854497302812360888) (lf 12348522552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101165808386184) (lf 963864889196724268) (lf 101165808386184) (lf 101165808386184)) (node (lf 35738221912093) (lf 13825065000) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906709733) (lf 14765514844) (lf 15906709733) (lf 15906709733)) (node (lf 9445859000902036996286) (lf 6272640672762163413028) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319057) (lf 15033983072) (lf 1319057) (lf 1319057)) (node (lf 57730333745221) (lf 8855446056262632734764) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 93467615510536) (lf 16040943787) (lf 16040943787)) (node (lf 3522857) (lf 8707809049979369701414) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 1044943972181147718) (lf 11208302727)) (node (lf 15906218155) (lf 927827290380107804) (lf 15906218155) (lf 15906218155)) (node (lf 103367511432038939215052822) (lf 16107044928) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867109) (lf 129752305074196) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570207763) (lf 1135014318145765392) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 783720896249823272) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 860280996443275272) (lf 1827023) (lf 1827023)) (node (lf 16846250203) (lf 15570108476) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 13087719478) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 1135030259721961512) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 860285396368900132) (lf 6912794663) (lf 6912794663)) (node (lf 17249018081) (lf 8560118002699601379364) (lf 17249018081) (lf 17249018081))) (node (node (lf 88255274378863047984037892) (lf 1135039058432458864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 8265042160611307880494) (lf 6107553867) (lf 6107553867)) (node (lf 139104127639725) (lf 6125057697579801018376) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277107) (lf 1062947375842558002) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740205152082650513412) (lf 3375473) (lf 1099008059235991640) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 783712101364776988) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549304248956297288) (lf 113263120072776) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 8121147479) (lf 97867675353126) (lf 8121147479) (lf 8121147479))) (node (node (lf 151734483853316) (lf 1134996726765027356) (lf 151734483853316) (lf 151734483853316)) (node (lf 66524816023607) (lf 1008901980485435432) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 14966489108) (lf 942181) (lf 942181)) (node (lf 139105067180253) (lf 134153707094086) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270359) (lf 1335360) (lf 270359) (lf 270359)) (node (lf 125357748953282) (lf 102266124582956) (lf 125357748953282) (lf 125357748953282)) (node (lf 66528037642313) (lf 909832140035276850) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326217) (lf 1044925280483475492) (lf 3326217) (lf 3326217))) (node (node (lf 127005338427527) (lf 1008885487810969616) (lf 127005338427527) (lf 127005338427527)) (node (lf 182526178574404) (lf 1008906378532094006) (lf 182526178574404) (lf 182526178574404)) (node (lf 16175194347) (lf 8707610875103090622472) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 8560172056890246201400) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 1044936275599753272) (lf 90117)) (node (lf 8486322024707295297670) (lf 774698305040252944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339946054) (lf 9150485880549023481910) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943791) (lf 828737102253850632) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731907717) (lf 3506545) (lf 9731907717) (lf 9731907717)) (node (lf 16174653585) (lf 819740898383806492) (lf 16174653585) (lf 16174653585)) (node (lf 104576584825608357357895706) (lf 123158724870216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130775) (lf 111061815083046) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286293) (lf 10939269160) (lf 1286293) (lf 1286293)) (node (lf 1515703) (lf 12214255656) (lf 1515703) (lf 1515703)) (node (lf 1892581) (lf 11140849702) (lf 1892581) (lf 1892581)) (node (lf 1153060609606975724) (lf 129755928952906) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 188431) (lf 123151745286179) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 900814488306450476) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 882810542673657912) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522833) (lf 9003056033251550101540) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597575) (lf 3490125) (lf 990902974870536252) (lf 1597575)) (node (lf 58827831877675) (lf 900799095143661584) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101141137) (lf 117660227125306) (lf 15101141137) (lf 15101141137)) (node (lf 16175194345) (lf 882780299661443080) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154255887) (lf 3391869) (lf 3154255887) (lf 3154255887)) (node (lf 12550824083) (lf 963856087936139292) (lf 12550824083) (lf 12550824083)) (node (lf 6510321755) (lf 138552290541646) (lf 6510321755) (lf 6510321755)) (node (lf 113643491687329514818043960) (lf 134151828045866) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416376981) (lf 138549404860456) (lf 12416376981) (lf 12416376981)) (node (lf 855786745484361882) (lf 131948912050216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 13288333382) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 738671708655091732) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 1080977173353726030) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7896134315035445444742) (lf 113261241024556) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 1098986074036666436) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 7305793449980110340134) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3342681) (lf 1062957271447437380) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 123154966773776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361377491) (lf 1117002666804314176) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 9003056017858387312648) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971784712) (lf 878301992559493136) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1098979476094877844) (lf 123155772080156) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1135030266232520860) (lf 8855446079352376918102) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056315) (lf 12348751928) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 1080971124496269356) (lf 6107389979) (lf 6107389979)) (node (lf 11658900734477227884572) (lf 15033172008) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15906676933) (lf 15570108511) (lf 15906676933) (lf 15906676933)) (node (lf 8658067521) (lf 8117315080136474017828) (lf 8658067521) (lf 8658067521))) (node (node (lf 352291) (lf 16913031292) (lf 352291) (lf 352291)) (node (lf 12101532535098123517960) (lf 100067235512366) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1941613) (lf 108860778528776) (lf 1941613) (lf 1941613)) (node (lf 3326251) (lf 882798990016872490) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355901063) (lf 3260771) (lf 9003056051943247773766) (lf 13355901063)) (node (lf 25841409253391) (lf 1116978477548240924) (lf 25841409253391) (lf 25841409253391)) (node (lf 999917328870719638) (lf 1080981565829988416) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1675407239156768868) (lf 11006345252) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 14161191059) (lf 837759151358033948) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 927836086473162792) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695256) (lf 1004410478170505224) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727732084845) (lf 115461874925636) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280084) (lf 1135007172595253302) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 95669054717996) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1044940127917113380) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 1044925280483246116) (lf 3219847) (lf 3219847))) (node (node (lf 1026915284114751620) (lf 7895909104260166680592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768011) (lf 119858445107246) (lf 129207314768011) (lf 129207314768011)) (node (lf 9298240007368016167084) (lf 738665111585325064) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3178809) (lf 8707908135768241799218) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 9003074058645175894072) (lf 155655)) (node (lf 31338833174537) (lf 9150359758868735950864) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040714443) (lf 138550679928886) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 8117396129536604045320) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (node (lf 131953073684624) (lf 9150404801462079504412) (lf 131953073684624) (lf 131953073684624)) (node (lf 138003542139083) (lf 8855401035659521736776) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781975) (lf 129753513033766) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 113262784528424) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 1135007169977434152) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 12819251250) (lf 1876131) (lf 1876131)) (node (lf 1153060609204256988) (lf 129756465823826) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1319067) (lf 131954482479168) (lf 1319067) (lf 1319067)) (node (lf 98530627489893313900199942) (lf 1008900880973955116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 1044940129259290680) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293461) (lf 8560054953404329705510) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 1062977062656868412) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 981863889644290064) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 123159128375440) (lf 138550948364346) (lf 123159128375440) (lf 123159128375440)) (node (lf 16175177961) (lf 9002893888271801679880) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956871) (lf 3359103) (lf 9731956871) (lf 9731956871)) (node (lf 12416606357) (lf 1116978477548437532) (lf 12416606357) (lf 12416606357)) (node (lf 6241869853) (lf 136353804124246) (lf 6241869853) (lf 6241869853)) (node (lf 136905775554745) (lf 108863597101106) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416360585) (lf 94568939257900) (lf 12416360585) (lf 12416360585)) (node (lf 9224227823600260169882) (lf 13422362664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 14966931530) (lf 7047258149) (lf 7047258149)) (node (lf 2056431) (lf 882786895388966932) (lf 2056431) (lf 2056431))) (node (node (lf 6509830173) (lf 14362632278) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 131952938975276) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 1044950575089516626) (lf 7449960491) (lf 7449960491)) (node (lf 3162407) (lf 8707745999584586399782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 9003056050843736145988) (lf 1006706695)) (node (lf 33538124898341) (lf 9298122862643030704144) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089988771729391762) (lf 981897974504865856) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 97866467393556) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187983) (lf 927831143100301328) (lf 1187983) (lf 1187983)) (node (lf 31339772796967) (lf 8855419025868775440412) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 9298276037806919712880) (lf 794719) (lf 794719)) (node (lf 8255135803) (lf 134152767569976) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 927848737299611694) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 1008923970718318632) (lf 516151) (lf 516151)) (node (lf 15369543845) (lf 15839518828) (lf 15369543845) (lf 15369543845)) (node (lf 8657969249) (lf 765702100633337892) (lf 8657969249) (lf 8657969249))) (node (node (lf 1400995) (lf 1080983770423492698) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 11677466670) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194661) (lf 120955406614536) (lf 7584194661) (lf 7584194661)) (node (lf 3359023) (lf 9003074050948594499626) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541129293831) (lf 3211625) (lf 1062964968028831826) (lf 22541129293831)) (node (lf 11142328850567594819598) (lf 94568469331996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332287348809) (lf 1135026961187029056) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028069) (lf 115459727441956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 927848736091652124) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1080958476085461032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450662432) (lf 105012487979016) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 68727329366077) (lf 129755526299716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682645) (lf 981886984287633466) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 7379517379178834346028) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 882810541734133802) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 8560172045895129923620) (lf 3350935) (lf 3350935))) (node (node (lf 30239724199943) (lf 774698303698042896) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173196812426) (lf 138550143057966) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399366828) (lf 9002749773083725561864) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3326265) (lf 990893079265771576) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 990899676335603772) (lf 1106053)) (node (lf 57728185999397) (lf 100065222246416) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 1008908577555349562) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 882780298319200264) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 32439284424723) (lf 102265050841116) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407855771) (lf 9150593976835685220424) (lf 138003407855771) (lf 138003407855771)) (node (lf 2039929) (lf 11408998442) (lf 2039929) (lf 2039929))) (node (node (lf 1499287) (lf 117660831105064) (lf 1499287) (lf 1499287)) (node (lf 67623924949035) (lf 981886979388424232) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 14966784056) (lf 1892515) (lf 1892515)) (node (lf 1056863) (lf 16375513176) (lf 1056863) (lf 1056863))) (node (node (lf 1826977) (lf 963880284506996808) (lf 1826977) (lf 1826977)) (node (lf 113812943986823) (lf 7600959372857044434988) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506789388489) (lf 127556167467068) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473693) (lf 828753596807315494) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 8560181070686570725444) (lf 4630585349)) (node (lf 129204361732267) (lf 1134986279256588304) (lf 129204361732267) (lf 129204361732267)) (node (lf 131956429357200) (lf 9298167921729048674362) (lf 131956429357200) (lf 131956429357200)) (node (lf 2105585) (lf 945830694444744712) (lf 2105585) (lf 2105585))) (node (node (lf 13892706443) (lf 3506559) (lf 13892706443) (lf 13892706443)) (node (lf 16443138197) (lf 8043681221830785957916) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057693) (lf 136354072559706) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905641238713) (lf 127555295051826) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101165808402580) (lf 927848737165393964) (lf 101165808402580) (lf 101165808402580)) (node (lf 33539064438813) (lf 1080973869248479272) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 1564760) (lf 7852564549) (lf 7852564549)) (node (lf 2023615) (lf 8560181044298291658772) (lf 2023615) (lf 2023615))) (node (node (lf 1319069) (lf 15033172003) (lf 1319069) (lf 1319069)) (node (lf 57730333745223) (lf 9150548925446248644652) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 81372987424776) (lf 15906726091) (lf 15906726091)) (node (lf 3424553) (lf 8560181054193896308774) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 8560235114981610897478) (lf 4765048839)) (node (lf 1351139265865949226) (lf 837755296490520604) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 48934106587207) (lf 14362001472) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 111060607123476) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 981891930814890000) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 9150666010240467468316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 14966390792) (lf 1843423) (lf 1843423)) (node (lf 16980598971) (lf 14093533244) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 100066497396790) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 1008926169741606952) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 882810540257738772) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 7231952429390097743908) (lf 17249050865) (lf 17249050865))) (node (node (lf 55528357437477) (lf 1080987068958376032) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638012041) (lf 1135002771931004974) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623630630956) (lf 6124985639985762959368) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162419) (lf 97862440943666) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 1098999263142838360) (lf 40134926016521)) (node (lf 11745419407) (lf 8855211860285916020764) (lf 11745419407) (lf 11745419407)) (node (lf 12691900407449987498056) (lf 1117024657037197376) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1135043461982863588) (lf 129753378816036) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 151734483853330) (lf 1008895937198424092) (lf 151734483853330) (lf 151734483853330)) (node (lf 9076653868811560468630) (lf 900815587817930792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564941984) (lf 1098983321566609416) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792889672121417788) (lf 120959567364166) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120957017759898) (lf 1135009371618508858) (lf 120957017759898) (lf 120957017759898)) (node (lf 1613893) (lf 9297978762848117375020) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 882810542271004722) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178761) (lf 8560181053094384680996) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120682653817520134) (lf 900799095143464976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315628107) (lf 9297996782744185028662) (lf 7315628107) (lf 7315628107)) (node (lf 7584210991) (lf 747672310840082440) (lf 7584210991) (lf 7584210991)) (node (lf 3277117) (lf 7305793459875714990136) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 108857557303356) (lf 1597573)) (node (lf 10920940896786378440712) (lf 102264245534736) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16175079631) (lf 109963645616186) (lf 16175079631) (lf 16175079631)) (node (lf 1657395039200723048) (lf 1044909887320457224) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 909820593553129611) (lf 3506553) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11289920815357025861650) (lf 9297996768450533867548) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675162) (lf 119860592590926) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621024345) (lf 11409227818) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12282159239) (lf 131952334995496) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 113254932676648) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 13154902084) (lf 1990851) (lf 1990851)) (node (lf 909407) (lf 129757942218856) (lf 909407) (lf 909407))) (node (node (lf 1826971) (lf 963883583041880142) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 8265042159511796252716) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461640) (lf 945863686705791044) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473695) (lf 882796790993616934) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 945863679793578052) (lf 10000343173)) (node (lf 129205167055019) (lf 9298059812248247402512) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470404365078690807826) (lf 13422362688) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7852679219) (lf 1062924286098604040) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 107212047712272) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443023509) (lf 9298059818845317169180) (lf 16443023509) (lf 16443023509)) (node (lf 139103053766813) (lf 138553498501216) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410315284664) (lf 107764488110136) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 981879287706239020) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 1008919572671741992) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443580645) (lf 14764728412) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 6567788577942053109796) (lf 2105473) (lf 2105473))) (node (node (lf 1843361) (lf 16107462768) (lf 1843361) (lf 1843361)) (node (lf 48933166948361) (lf 9150593961442522431532) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250187) (lf 97865662087176) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 1044926379995103270) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 1062958370959065158) (lf 13355786375)) (node (lf 130303739125925) (lf 10469310492) (lf 130303739125925) (lf 130303739125925)) (node (lf 135804116164807) (lf 16643981376) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250681444) (lf 134150351650836) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570453523) (lf 89620666974236) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 819749693805658152) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 860285394489851912) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 15838576700) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477269) (lf 981884785264377910) (lf 33537319477269) (lf 33537319477269)) (node (lf 96718788228421268288241696) (lf 1117024657037197352) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 860288694903832612) (lf 16040927463) (lf 16040927463)) (node (lf 17248952545) (lf 8707691955289546227748) (lf 17248952545) (lf 17248952545))) (node (node (lf 10773348921001831055364) (lf 702640709391581200) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 9298059828740921819182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091621) (lf 6789140484234552836104) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309875) (lf 7305793456577180106802) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740205152083120300038) (lf 3408241) (lf 9003056064037875679324) (lf 9740205152083120300038)) (node (lf 8781505959233624260750) (lf 95667980976156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 8265069196502723313736) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 101166210285606) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 94568939094056) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136297) (lf 1135002771930857512) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 12819136548) (lf 876647) (lf 876647)) (node (lf 141304224719085) (lf 115462277578826) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270351) (lf 548928) (lf 270351) (lf 270351)) (node (lf 109964384813188) (lf 8264979109117012951084) (lf 109964384813188) (lf 109964384813188)) (node (lf 66528037642281) (lf 945860937054306354) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375377) (lf 1062939679261392932) (lf 3375377) (lf 3375377))) (node (node (lf 819750800901554310) (lf 1116971880478474256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 182526178721866) (lf 1080963973643763766) (lf 182526178721866) (lf 182526178721866)) (node (lf 16175194343) (lf 9002758780282980319240) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 891813887195267128) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 8560280143281303289912) (lf 155653)) (node (lf 31338833174565) (lf 7379472327789397770256) (lf 31338833174565) (lf 31338833174565)) (node (lf 12322920488879339945998) (lf 9298059833138968330294) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 7231952413996934955016) (lf 16040911055) (lf 16040911055))) (node (node (lf 13490004101) (lf 3539313) (lf 13490004101) (lf 13490004101)) (node (lf 11678351504) (lf 7379517370382741323804) (lf 11678351504) (lf 11678351504)) (node (lf 121510733439179) (lf 131954818023496) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130743) (lf 115459861659686) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220741) (lf 13086752808) (lf 1220741) (lf 1220741)) (node (lf 16711622839) (lf 963870381587218472) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 14966636582) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975708) (lf 134153975529546) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 516111) (lf 123156241842240) (lf 516111) (lf 516111)) (node (lf 47834058006599) (lf 927836086473326636) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 1004410481391730744) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178773) (lf 9003074047650059616292) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3359055) (lf 120952453791804) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 927820693310537744) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174882961) (lf 123157785346106) (lf 16174882961) (lf 16174882961)) (node (lf 16175194345) (lf 8117450172732132589576) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301739535) (lf 3416479) (lf 5301739535) (lf 5301739535)) (node (lf 16308986035) (lf 981870486714056732) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057755) (lf 119861129461846) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445145505848) (lf 101167015591986) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416376969) (lf 878297596391964716) (lf 12416376969) (lf 12416376969)) (node (lf 1126004372998078634) (lf 136347495432232) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315726437) (lf 14966898758) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 8560027921910960783380) (lf 2105567) (lf 2105567))) (node (node (lf 1318945) (lf 1117005968225271886) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 8265069181109560524844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 1099000917779185732) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 7748515307749944885286) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 1098986069003272260) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 131951059927056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953375891) (lf 1135017065582231616) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 90169885884436) (lf 16846332147) (lf 16846332147))) (node (node (lf 149535729000456) (lf 837759150552727568) (lf 149535729000456) (lf 149535729000456)) (node (lf 134152365310100) (lf 131951865233436) (lf 134152365310100) (lf 134152365310100)) (node (lf 1135030266232520860) (lf 9150666042126304673878) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389615707) (lf 120958627840056) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 1116987276527599660) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 16107044904) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 15571083368) (lf 15906676901) (lf 15906676901)) (node (lf 8658034801) (lf 8560036937906308562980) (lf 8658034801) (lf 8658034801))) (node (node (lf 417827) (lf 1008923977362178134) (lf 417827) (lf 417827)) (node (lf 13490512069) (lf 102266258800686) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930667) (lf 111059801817096) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375405) (lf 1044928579018129450) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 9003074066341757288518) (lf 13356032135)) (node (lf 61026049810471) (lf 1134992876326158364) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553951382) (lf 1135024762163740736) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028083) (lf 107763145932836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 878304192388087836) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 11543085096) (lf 135801968418983) (lf 135801968418983)) (node (lf 12986944728738600517664) (lf 891817738707189768) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 70926889558125) (lf 13154058308) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10478164998020239958042) (lf 102265520652346) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 581699) (lf 8264925065921484406828) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 1062954526426628132) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 1098968476816998436) (lf 3252619) (lf 3252619))) (node (node (lf 1368103) (lf 8264843985735028801552) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 123156980039726) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1080994218402152620) (lf 8117306057544056471560) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3211577) (lf 882806686598266936) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 891820483057057852) (lf 155659)) (node (lf 57728185999399) (lf 783705504295010320) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197967) (lf 900822184887844922) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 8560117987306438590472) (lf 1974385) (lf 1974385))) (node (node (lf 2885902347) (lf 3309941) (lf 2885902347) (lf 2885902347)) (node (lf 16107552912) (lf 9297978754052024352796) (lf 16107552912) (lf 16107552912)) (node (lf 121510733373595) (lf 8265123239698251857992) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781943) (lf 134151559610406) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 1335336) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 102258876825640) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 11946156082) (lf 1925351) (lf 1925351)) (node (lf 1056891) (lf 14764703832) (lf 1056891) (lf 1056891))) (node (node (lf 1319063) (lf 136350381572160) (lf 1319063) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 1080958476085624876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 1062954527768805432) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326229) (lf 8560090982201348735014) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3162451) (lf 1099008059235991612) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 1008885487811166224) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131955221397648) (lf 8265123232001670463546) (lf 131955221397648) (lf 131955221397648)) (node (lf 17248952557) (lf 891787498916200456) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745239183) (lf 3383707) (lf 11745239183) (lf 11745239183)) (node (lf 16443187379) (lf 1134992876326354972) (lf 16443187379) (lf 16443187379)) (node (lf 68725718605853) (lf 138552827412566) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775456441) (lf 111062620389426) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416458889) (lf 900814494413422636) (lf 12416458889) (lf 12416458889)) (node (lf 35738222026797) (lf 963880277192015912) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 14094426194) (lf 7852630117) (lf 7852630117)) (node (lf 2056383) (lf 882786896731209748) (lf 2056383) (lf 2056383))) (node (node (lf 4362346513) (lf 14362894422) (lf 4362346513) (lf 4362346513)) (node (lf 48933166964805) (lf 136350985551916) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 1044956072647655516) (lf 7181262891) (lf 7181262891)) (node (lf 3211559) (lf 9002893904764476096550) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 9003074065242245660740) (lf 1543577607)) (node (lf 59926403964965) (lf 9150593946049359642640) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970752647314) (lf 1080977167783411776) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 101165002326036) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187977) (lf 927848735286345744) (lf 1187977) (lf 1187977)) (node (lf 31339772796951) (lf 8855446047466539712540) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 1564767) (lf 778331) (lf 778331)) (node (lf 16980599027) (lf 13153894460) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 11678277678) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 1080981565829988392) (lf 516143) (lf 516143)) (node (lf 9003074085041038983332) (lf 16376127604) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8657969217) (lf 8560054952304818077732) (lf 8657969217) (lf 8657969217))) (node (node (lf 1466531) (lf 1135026963804553306) (lf 1466531) (lf 1466531)) (node (lf 15638012101) (lf 963865983540789294) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 127552476479496) (lf 8389533805) (lf 8389533805)) (node (lf 3457327) (lf 828760191998033970) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133315338247) (lf 3260777) (lf 8707908153360427843666) (lf 40133315338247)) (node (lf 11745452199) (lf 7895981168451274506268) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 1080987063388209216) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980582645) (lf 11006574628) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161436819) (lf 10940022812) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 1116987273641295912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821469) (lf 990896930509520904) (lf 17248821469) (lf 17248821469)) (node (lf 68727329235005) (lf 134153572876356) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 87971467575444) (lf 1008908582051905594) (lf 87971467575444) (lf 87971467575444)) (node (lf 1630403) (lf 100067101294636) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 1044940128319766570) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3416479) (lf 8707745998485074772004) (lf 3416479) (lf 3416479))) (node (node (lf 56628540203047) (lf 819734300642836496) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 837769590544482358) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 6789149491433807593480) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 1044936275599523896) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1044942872669356092) (lf 1138821)) (node (lf 57727112224777) (lf 8264961079325340647440) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101190345) (lf 1080966172667019322) (lf 15101190345) (lf 15101190345)) (node (lf 13577380161132323242088) (lf 945830694041911304) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476885643) (lf 3424633) (lf 11476885643) (lf 11476885643)) (node (lf 63225878470707) (lf 8264979100320919928860) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407790235) (lf 9298167929425630068808) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528306077785) (lf 107763548586026) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1761431) (lf 119857706909736) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 1008908577555300392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 1564732) (lf 1990891) (lf 1990891)) (node (lf 1007735) (lf 127558113624156) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 1008916280780783688) (lf 1269911) (lf 1269911)) (node (lf 127008023060679) (lf 109962706092076) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 891820491177246788) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490077) (lf 8560118003799113007142) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 8707755023276515573828) (lf 2483200005)) (node (lf 102815948431499) (lf 109960827043856) (lf 102815948431499) (lf 102815948431499)) (node (lf 1728595) (lf 9150666026733141884986) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 8560235080896750436360) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 3539327) (lf 11745222791) (lf 11745222791)) (node (lf 12416491669) (lf 8265042150715703230492) (lf 12416491669) (lf 12416491669)) (node (lf 8389369885) (lf 138553095848026) (lf 8389369885) (lf 8389369885)) (node (lf 141303956185273) (lf 129754318340146) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165137297544) (lf 11544059948) (lf 101165137297544) (lf 101165137297544)) (node (lf 68723570860077) (lf 1117002666804314152) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 778328) (lf 7852564517) (lf 7852564517)) (node (lf 1958111) (lf 1044916484390453268) (lf 1958111) (lf 1958111))) (node (node (lf 10805813393) (lf 15033720928) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 9298122878036193493036) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 90169080578056) (lf 15906726059) (lf 15906726059)) (node (lf 3457321) (lf 8707755006783841157158) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 8707809067571555745862) (lf 9597689991)) (node (lf 1351139265865949220) (lf 85766202261532) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 48934106488855) (lf 14630469696) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 9932832788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1812111379) (lf 1008895936393117712) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 9298239962830412316700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 860268901815189512) (lf 1827035) (lf 1827035)) (node (lf 16846315739) (lf 720956) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 927841589735833654) (lf 14698373275) (lf 14698373275)) (node (lf 70922862567457) (lf 1080987063388209192) (lf 70922862567457) (lf 70922862567457)) (node (lf 7047274535) (lf 1044940126843371540) (lf 7047274535) (lf 7047274535)) (node (lf 17249050849) (lf 828752497295687716) (lf 17249050849) (lf 17249050849))) (node (node (lf 10773096719422698307588) (lf 1117015865977405536) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1044945627757707400) (lf 109962840309806) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104396091627) (lf 7231790284410349322248) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195187) (lf 990889780730888242) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740205138888510980100) (lf 3342701) (lf 1062977062656868440) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 9150359765465805717532) (lf 16040452263) (lf 16040452263)) (node (lf 1549291054346977352) (lf 1135039055815114816) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2023543) (lf 134151425392676) (lf 2023543) (lf 2023543))) (node (node (lf 151734014066692) (lf 1080953531236483100) (lf 151734014066692) (lf 151734014066692)) (node (lf 1515577) (lf 927837185984806952) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 12819005460) (lf 843877) (lf 843877)) (node (lf 139105067245805) (lf 127556637229126) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 120956816408724) (lf 113260637044800) (lf 120956816408724) (lf 120956816408724)) (node (lf 11953940559313576148996) (lf 837764092986343468) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500754985) (lf 1004410480989077554) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211529) (lf 945846087607533604) (lf 3211529) (lf 3211529))) (node (node (lf 100617059360903) (lf 927820693310341136) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315628101) (lf 900819985864589366) (lf 7315628101) (lf 7315628101)) (node (lf 7449927759) (lf 8117315064743311228936) (lf 7449927759) (lf 7449927759)) (node (lf 3326269) (lf 882806687940509752) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1138823) (lf 3490121) (lf 990900775847247932) (lf 1138823)) (node (lf 10920940896786378424328) (lf 8264979093723850162192) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15101190289) (lf 8265042167208377647162) (lf 15101190289) (lf 15101190289)) (node (lf 1657395039200706664) (lf 1062924286098374664) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 12550856883) (lf 900805692213428252) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029609626) (lf 123159127523406) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66527500640313) (lf 120957688315946) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642887) (lf 131954482479144) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 524328) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 13154115652) (lf 1990819) (lf 1990819)) (node (lf 115457138689183988937637950) (lf 134155988795496) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 981897979403911246) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 8855337969871575646252) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425608) (lf 1004418178778546244) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490079) (lf 891803990382575654) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3211609) (lf 8560235113882099269700) (lf 11074084997)) (node (lf 129204361715851) (lf 9298086833846011674640) (lf 129204361715851) (lf 129204361715851)) (node (lf 12470512451469747699730) (lf 963880277192015936) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896947) (lf 1098953083654438920) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187857) (lf 774708755769425936) (lf 1187857) (lf 1187857)) (node (lf 101167016476820) (lf 113260167282716) (lf 101167016476820) (lf 101167016476820)) (node (lf 139103322218653) (lf 136355548954736) (lf 139103322218653) (lf 139103322218653)) (node (lf 1121531563521933496) (lf 108863999754296) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3959660571) (lf 1008900885470511148) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 1135020364117164072) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 14967079004) (lf 15638241477) (lf 15638241477)) (node (lf 8658067577) (lf 6789149506826970382372) (lf 8658067577) (lf 8658067577))) (node (node (lf 15100813457) (lf 16107724912) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 9298167914032467279916) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 101164197019656) (lf 16846250155) (lf 16846250155)) (node (lf 3195179) (lf 8560280133385698639910) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 1098987168514900038) (lf 11208351879)) (node (lf 15906218149) (lf 963856087935942684) (lf 15906218149) (lf 15906218149)) (node (lf 118211661586583) (lf 16912449600) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936103172250681444) (lf 91270471270436) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 107212853018652) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 837764092583575592) (lf 101717107859607) (lf 101717107859607)) (node (lf 70925010313305) (lf 860288693024784392) (lf 70925010313305) (lf 70925010313305)) (node (lf 16846119099) (lf 16375513148) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 1008906383028650038) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601568) (lf 1135039055815114792) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577798375) (lf 105014366797860) (lf 16577798375) (lf 16577798375)) (node (lf 1157563659344281824) (lf 9002839860469435924516) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10773348923200854310916) (lf 6862891436130552741904) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 113261375242286) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091565) (lf 738665109706276872) (lf 139104396091565) (lf 139104396091565)) (node (lf 3326259) (lf 882803389405626418) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205152083120300036) (lf 3441009) (lf 9003074085033454960744) (lf 9740205152083120300036)) (node (lf 11745468561) (lf 8264925057125391384604) (lf 11745468561) (lf 11745468561)) (node (lf 51133398278219) (lf 9298086864632337252424) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986667575) (lf 11140562982) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220755) (lf 100066497314856) (lf 1220755) (lf 1220755)) (node (lf 66524816023593) (lf 837769590141796392) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 11006631972) (lf 942183) (lf 942183)) (node (lf 141304224719069) (lf 13556711498) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 516129) (lf 1597504) (lf 516129) (lf 516129)) (node (lf 1026930679425286276) (lf 8855274919476792344620) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129453998121) (lf 1044940128856637490) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408145) (lf 1098968476817227812) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981531652258) (lf 1134986279256391696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 182526178721860) (lf 1135007169977516086) (lf 182526178721860) (lf 182526178721860)) (node (lf 16175194319) (lf 7231889363602151653384) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 8117459206319666413624) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 9003002001051137835064) (lf 286725)) (node (lf 22542605918217) (lf 7600833256674315042832) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322920488879339913230) (lf 123157516910646) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911023) (lf 7305739390291907379208) (lf 16040911023) (lf 16040911023))) (node (node (lf 13490069641) (lf 3178869) (lf 13490069641) (lf 13490069641)) (node (lf 16107552940) (lf 100066027552796) (lf 16107552940) (lf 16107552940)) (node (lf 138003542139091) (lf 136352864600136) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880279) (lf 11140792358) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312389) (lf 109962102112296) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 1008906378532012072) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 12819185706) (lf 1990885) (lf 1990885)) (node (lf 1153060609606910172) (lf 120960372670546) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 778255) (lf 123151745310784) (lf 778255) (lf 778255)) (node (lf 56630687948871) (lf 11543248940) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 891817741928415288) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195157) (lf 765703200144965670) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3408207) (lf 127550328864828) (lf 1335435)) (node (lf 90068884532267570048622626) (lf 9664200720) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16175079569) (lf 131953878499386) (lf 16175079569) (lf 16175079569)) (node (lf 1974511) (lf 8560172030501967134728) (lf 1974511) (lf 1974511))) (node (node (lf 5301985295) (lf 3506557) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 1008892084880932892) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555816989) (lf 123159664394326) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955257345633878072) (lf 11945869362) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10805747849) (lf 819749701120606252) (lf 10805747849) (lf 10805747849)) (node (lf 1126004372998078618) (lf 138546787123240) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852597349) (lf 13557555274) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 7231871355800711905300) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 1135020366734786638) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 117659287601196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 1044943978019749958) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 882796792335859750) (lf 3309861) (lf 3309861)))) (node (node (node (lf 882795696851320965) (lf 3391835) (lf 8560280149878373056580) (lf 882795696851320965)) (node (lf 8633913991695749628042) (lf 136349106503696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 13825065024) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443662547) (lf 91269397528596) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956873) (lf 878304191582781456) (lf 9731956873) (lf 9731956873)) (node (lf 134152767963284) (lf 136349911810076) (lf 134152767963284) (lf 134152767963284)) (node (lf 138553297944732) (lf 9298167939321234718810) (lf 138553297944732) (lf 138553297944732)) (node (lf 8389615675) (lf 127555697705016) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 1135001675037114412) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 16643981352) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 15839256684) (lf 16443547845) (lf 16443547845)) (node (lf 8658034785) (lf 8707610890496253411364) (lf 8658034785) (lf 8658034785))) (node (node (lf 1351843) (lf 1117010368419266646) (lf 1351843) (lf 1351843)) (node (lf 15638012103) (lf 9297996778346138517550) (lf 15638012103) (lf 15638012103)) (node (lf 68726792478765) (lf 115457848393736) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391789) (lf 8560172049193664806954) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 8707809069770579001418) (lf 7305658333200028598407)) (node (lf 11142328850567594852390) (lf 6715389547731715719196) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553853078) (lf 1080983764853276736) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114419) (lf 108862657576996) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 89620667170844) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 963864884028997672) (lf 135801968418967) (lf 135801968418967)) (node (lf 106390194929471084095537184) (lf 909832137216704520) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70926889558077) (lf 120959433146436) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10478164998020239958036) (lf 927843788759089210) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 614467) (lf 6863008545114027376684) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 860285396771553322) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 7305793448880598712356) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 9150287701274697891856) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982089117834) (lf 131953073193006) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399415980) (lf 8560027915313891016712) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3277113) (lf 891813885987225656) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286739) (lf 3293509) (lf 909834881834975292) (lf 286739)) (node (lf 57727112241161) (lf 95667175669776) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 927843783054721082) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946281) (lf 8707691939896383438856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 3342709) (lf 5033517067) (lf 5033517067)) (node (lf 16107536528) (lf 837755296893321244) (lf 16107536528) (lf 16107536528)) (node (lf 138003542139035) (lf 9298140907827865796680) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577650871) (lf 97867943788586) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237139) (lf 1597480) (lf 1237139) (lf 1237139)) (node (lf 67624059232307) (lf 900822184887795752) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990887) (lf 14966734898) (lf 1990887) (lf 1990887)) (node (lf 1056887) (lf 15570108504) (lf 1056887) (lf 1056887))) (node (node (lf 1319055) (lf 138549404860480) (lf 1319055) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 1116987273641459756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 1098983324787834936) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375389) (lf 8707664934791293583398) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 891820484265033796) (lf 1409359877)) (node (lf 102816082665643) (lf 1080943082922835984) (lf 102816082665643) (lf 102816082665643)) (node (lf 131956429406352) (lf 8855446063959214129210) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974509) (lf 8117459179931387346952) (lf 1974509) (lf 1974509))) (node (node (lf 13892722831) (lf 3408255) (lf 13892722831) (lf 13892722831)) (node (lf 12013838485) (lf 7600959364060951412764) (lf 12013838485) (lf 12013838485)) (node (lf 8389402717) (lf 123159932829786) (lf 8389402717) (lf 8389402717)) (node (lf 141303956283625) (lf 115460666966066) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 828750302433935496) (lf 900827139401121836) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738222026781) (lf 981894675969933352) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 14093639762) (lf 7315693637) (lf 7315693637)) (node (lf 2023663) (lf 8560172037099036901396) (lf 2023663) (lf 2023663))) (node (node (lf 6509830161) (lf 14631067738) (lf 6509830161) (lf 6509830161)) (node (lf 57729259987013) (lf 138550008840236) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1062977068226936936) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 891803991590617126) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 8707773038774536716358) (lf 2617319431)) (node (lf 59927477723179) (lf 774704900767809564) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206034056095482002) (lf 1117005965339246656) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 9932603412) (lf 16846315731) (lf 16846315731))) (node (node (lf 1319057) (lf 13087408144) (lf 1319057) (lf 1319057)) (node (lf 30239992635415) (lf 9150593952646429409308) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 12818907144) (lf 778327) (lf 778327)) (node (lf 16980599019) (lf 13288128572) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 13087653934) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 1117010363385823272) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 16375513183) (lf 1892455) (lf 1892455)) (node (lf 8657838145) (lf 801730897652367396) (lf 8657838145) (lf 8657838145))) (node (node (lf 1351717) (lf 1135026965952036954) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 1080959575597252654) (lf 13490495625) (lf 13490495625)) (node (lf 7584194605) (lf 129751499767816) (lf 7584194605) (lf 7584194605)) (node (lf 3506479) (lf 882803388063383602) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541129293829) (lf 3309929) (lf 9003074072938827055186) (lf 22541129293829)) (node (lf 11745452175) (lf 8043555121041219354652) (lf 11745452175) (lf 11745452175)) (node (lf 66526426882121) (lf 1117015860944044096) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114405) (lf 120957285662756) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1135001672419213352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304993) (lf 1044940126038065160) (lf 15101304993) (lf 15101304993)) (node (lf 68726792364093) (lf 111063962566726) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084564) (lf 1080966176089964602) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663171) (lf 8264961094718503436332) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 97860763222066) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 9002893903664964468772) (lf 3482023) (lf 3482023))) (node (node (lf 88858040197222780681601030) (lf 837748699420753936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6241738821) (lf 102266795671606) (lf 6241738821) (lf 6241738821)) (node (lf 7584211051) (lf 747672308961034248) (lf 7584211051) (lf 7584211051)) (node (lf 3391803) (lf 1062950674377441336) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1062957271447273532) (lf 1204357)) (node (lf 57728185999369) (lf 9150404794865009737744) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174932169) (lf 1116994970222854202) (lf 16174932169) (lf 16174932169)) (node (lf 1657386792662171752) (lf 74772696760328) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624369291) (lf 3449251) (lf 13624369291) (lf 13624369291)) (node (lf 11289668611578869858322) (lf 8855274910680699322396) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956933029675210) (lf 9150666034429723279432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528306077753) (lf 108863060230186) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 123156241842216) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1135009369000722472) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 778300) (lf 1925315) (lf 1925315)) (node (lf 1007727) (lf 129757136912476) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 1117002671837872200) (lf 1269903) (lf 1269903)) (node (lf 118210990497927) (lf 7896107278036934131756) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803273) (lf 1004411581708681284) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522845) (lf 8707691956389057855526) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 8560199085085080240196) (lf 4630683653)) (node (lf 129205167038635) (lf 8265042144118633463824) (lf 129205167038635) (lf 129205167038635)) (node (lf 63227757748243) (lf 9298239979323086733370) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986913395) (lf 990866690986934280) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892706439) (lf 113262784528419) (lf 13892706439) (lf 13892706439)) (node (lf 16443187365) (lf 8855337961075482624028) (lf 16443187365) (lf 16443187365)) (node (lf 139103322218715) (lf 131956428636256) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315284712) (lf 134152364916786) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101165808402568) (lf 13087637548) (lf 101165808402568) (lf 101165808402568)) (node (lf 68723570860061) (lf 1135017065582231592) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 1826904) (lf 6778560549) (lf 6778560549)) (node (lf 1958079) (lf 8707908119275567382548) (lf 1958079) (lf 1958079))) (node (node (lf 15100813469) (lf 15033172035) (lf 15100813469) (lf 15100813469)) (node (lf 57729259986953) (lf 9298140892434703007788) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 91268592222216) (lf 16040943819) (lf 16040943819)) (node (lf 3506473) (lf 8560235097389424853030) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 990900775847395398) (lf 10134560903)) (node (lf 11611234469) (lf 900805692213231644) (lf 11611234469) (lf 11611234469)) (node (lf 103367511432038939215151126) (lf 15033172032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 127553281785876) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 1080971122617221136) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730988573316399126) (lf 9298275991627431346204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827031) (lf 860277697908342792) (lf 1827031) (lf 1827031)) (node (lf 16846315707) (lf 14764703804) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 927848737836482614) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 1117015860944044072) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798663) (lf 860280998322323492) (lf 7986798663) (lf 7986798663)) (node (lf 17249018097) (lf 8117396144929766834212) (lf 17249018097) (lf 17249018097))) (node (node (lf 10773348923201055662114) (lf 1135030262339436640) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1663051) (lf 8043681231726390607918) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 8559955857719852957704) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227955) (lf 1044932977064640562) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 1099005860212703320) (lf 79791760605864921497911300)) (node (lf 16040452239) (lf 9297933718055750565916) (lf 16040452239) (lf 16040452239)) (node (lf 1549304248486510664) (lf 1135043453861691456) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8121147507) (lf 93469628776486) (lf 8121147507) (lf 8121147507))) (node (node (lf 1243008891726479364) (lf 1116982328255512604) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35737953558569) (lf 11677319208) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 9932890132) (lf 876645) (lf 876645)) (node (lf 139105067245789) (lf 129755660517446) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120957017759892) (lf 524323) (lf 120957017759892) (lf 120957017759892)) (node (lf 125907571875973) (lf 7379535393577343860780) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738601) (lf 891817741525762098) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293449) (lf 990882084149723172) (lf 3293449) (lf 3293449))) (node (node (lf 127005875364007) (lf 9664004112) (lf 127005875364007) (lf 127005875364007)) (node (lf 182525104832580) (lf 12214337590) (lf 182525104832580) (lf 182525104832580)) (node (lf 7449731119) (lf 8560036922513145774088) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 8117450199120411656248) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1044943972181000252) (lf 1204359)) (node (lf 1400875) (lf 9150422809263519252496) (lf 1400875) (lf 1400875)) (node (lf 16174932113) (lf 9150485882748046737466) (lf 16174932113) (lf 16174932113)) (node (lf 132507192107241) (lf 1098953083654209544) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140973579) (lf 3187075) (lf 1140973579) (lf 1140973579)) (node (lf 12282388627) (lf 927827290380304412) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956382669815962) (lf 131955220676686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950943288) (lf 127554758180906) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905047) (lf 136350381572136) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 117653516058664) (lf 138001260109979) (lf 138001260109979)) (node (lf 1597603) (lf 14966882372) (lf 1597603) (lf 1597603)) (node (lf 2105595) (lf 134156257230956) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 1008919577168183374) (lf 1564823) (lf 1564823)) (node (lf 127008023044231) (lf 9150485875051465343020) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664621465800) (lf 122608700555332) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178789) (lf 990883183661121574) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 990899676335767620) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 117657408552976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12470512453668770955282) (lf 1008916274136809536) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255332403) (lf 8560280116893024223240) (lf 8255332403) (lf 8255332403))) (node (node (lf 149534722342920) (lf 878296495001272336) (lf 149534722342920) (lf 149534722342920)) (node (lf 134152768077988) (lf 117658213859356) (lf 134152768077988) (lf 134152768077988)) (node (lf 138553499295962) (lf 138554572243056) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153058410315186360) (lf 111063023042616) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6107144219) (lf 1008913530458210348) (lf 6107144219) (lf 6107144219)) (node (lf 68723570745373) (lf 14362001448) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241445) (lf 15570108479) (lf 15638241445) (lf 15638241445)) (node (lf 8658067569) (lf 747687702123823140) (lf 8658067569) (lf 8658067569))) (node (node (lf 303139) (lf 16644333688) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 9150666019036560490540) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 9127297032) (lf 15772246187) (lf 15772246187)) (node (lf 3244331) (lf 8707908129171172032550) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 8560280150977884684358) (lf 13355835527)) (node (lf 129753983303844) (lf 1008892084880736284) (lf 129753983303844) (lf 129753983303844)) (node (lf 135804116066455) (lf 981902372551442496) (lf 135804116066455) (lf 135804116066455)) (node (lf 1675405039932162148) (lf 93469494558756) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10403094675) (lf 774708756574732316) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 94562295316520) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555800609) (lf 105012487749640) (lf 53332555800609) (lf 53332555800609)) (node (lf 9298289549712696230074) (lf 108864805060676) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478020867438799962132) (lf 1080963977066709046) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11806492703664705568800) (lf 1135043453861691432) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 882810541331480612) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 90165859549220) (lf 3162371) (lf 3162371))) (node (node (lf 11611185285) (lf 702640711002193936) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439435) (lf 9150512897748741242926) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127590573) (lf 7231862342004387381256) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359031) (lf 891810588660383794) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9731907719) (lf 3457393) (lf 9731907719) (lf 9731907719)) (node (lf 16174669997) (lf 9150368772665060474908) (lf 16174669997) (lf 16174669997)) (node (lf 104575551798932480008470554) (lf 117661166649416) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130803) (lf 107763280150566) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312403) (lf 107214597963816) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058262908968) (lf 100059853537320) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 942187) (lf 14966620196) (lf 942187) (lf 942187)) (node (lf 141304224653533) (lf 120959835799626) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778273) (lf 117658683621440) (lf 778273) (lf 778273)) (node (lf 1026930679425286276) (lf 9150422824656682041388) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500509225) (lf 1062954527366152242) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457297) (lf 8560280132286187012132) (lf 3457297) (lf 3457297))) (node (node (lf 1035923583015338118) (lf 6420241635954756255760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 109963377180726) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 801715504489578504) (lf 16175194287) (lf 16175194287)) (node (lf 3473729) (lf 8117513249515194957880) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p33412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13da3d5c56105ba018410047698252048c0d144f78b7e02641f440dd8db60c92038c5210c16191439c4007800e00143d6400981be03740d14003814a01bc03880030011078e41887aa801300cc018802d03c613dc7328e7306d6150c1be878f078a39d47368e670a4e1a542a987690011078e016886b038e00cc0168eeb215e15140f1470b89b21824209437b86d60dea384c7090e3e1c2a3d6c63b05311dc60898303025d06164278818800701c403780a5006600c401680031cca0dac0c287711ce9061627b8525006200cc3d68e648007061405180a500051eee38e861b11561db645688788ecb227c40f4003805a000c4358033005e394415d8eec800701c4037802d0f7621ac00147618ec2204a001c249006600bc3de8ecd00061efc3b287d70eda19de00380050ced1eee01687bb10d70dac2a583809063227c43447bb806600bc7288103149e296452b84170b9e2982111c89f0f7506161118033006200b4732836b030a39cc40ac54307011da640c85870ed221ba0c2c031044600cc732836b005a0e041118031006639942a38e75030a1494038806f014a1eb601688150ec21eb44184815806200cc732836b005a204c0048814906321a41b585870aa620561bd83c51ccd000e00380030b5208a23f5c11503451dae3b587ea8fb31d9c4184009801200043eac5530719088e0c280a30446152c1b5802d07011d8e2c382258ec621aa111c033005e001c00280031ca2088c12487bd1d9a42bc2d482290f7e1d943eb876d05760c341128eec8cbb161c27e865a844700bc0198e51038e01bc0168007000a0ad40f18ebb0a4615242a2876d1dda3bac31d8ecd0d2e1bac32e888711121d843b187d30fca0a6c1978300830b06140518071014a088c27b4677861a089631d829a8447071c0198031005a42840f18223044a19da308c7670fb108960168031006642840e381e3049200bc00480070006000411683cd0faa184476c830d044a42943e1838d0ed6206a3eac3cd078a3bd233bc03100664284017800900023ba473f86310ac2166c766876d078e0c3476f90a50faa0e340f7c76310290616051807100de029400480070002061433b855503e21eac3d787610ed221a440c838d03de00cc018802d1cca399c1b583c506fe148c2a385871cea1eb634a8e6c83df19dc2aa80090002001c0f887af0ed220641c68033005a07bc3de854b06d6095c3d68e968f7b095c74a41ef838e00b40f7854b03c51eb61e2837e83df00cc0178e51056a3aec3b682bb03de1a5c77646778cee13da3c9c53f215119de0198031005a428433b82238446095c3c98e94845b0dac1bf422384ae3a7a0c2c0a300e201bc0198007000600040c282230aaa07c43d587ad0ec21d8c43487bd045a08a2111c22309ed42b61e3859a8d930dac1c044f7806600c401690a11cca1e4c7384223814a01bc0518185044619dc0388033006200bc00480070006000485090ad045213ec2d481f10f5e1da440c838d0d92097427b855f1ded42be12e8eeaa15b00c401990a1005e001c00087bd0ec61eb40f8854f0d9213de27b876d9ca20abc75446c9805e18422d5c73f0c35088e0c280a300e201bc0c0817b005e001c0018001044607c43d687630f7a08a411285a90b560c340af87910eda21ec30b86c8a14f14f43c946c9861a1b2401980a300e201bc7668ed9079a2bcc13f8b328d9300cc018802d214d088e003800309f613f42a782290f7e1d943eb86c904451e4e1b583cd06f91e3e1b587718a8e0e023b7c6310b351b260198031000e0014364830d05351b268508ed91d9a13de1e6859b04fe2bca111c033006200b40038005214e0a6a0c2c0a300e201bc01980070002088c856855503e21eac3d687610ec621a43de8861030a08b627b85a90b5616b42c285870e8a186443d876d10420fe20c2c0a3030a06040bd8031005e00240038003045a0ccc0af878f0f261dc43b787ed0f920c5412a86c90a4a1402856c0a300e201bc0528009000e000485781f10f5e1da440c838d216200cc018802d215942c61248676a15f09240198031005a156433b90ada14239947388e6706d60f1c1be4677806600c401690a12151184675982af1cad088e12480a300e201bc0c38185030205ec018802f0012001c00090ad0aaa07c43d587ad0ec21d8c43488610faa0c34189822302be1e3c3c987710ede22ac3e482550a4a14042c285870cee183c308871ca15b028c0378033006200b40038001215a07c43d68763214e1f52856c0a3006600c401690a5214f0c3485347d58faa1ef4003800500060a6c27f822ca153071c0f150a1a142399429e8e7083df001c00082cb05fe42a40f750ab913e1eaa854c7ab113e1f8a853ce63038e42840f150a589fa13ec003800500060a6c11690a38fae22443df50a18a7e152c774509f818a427642b877f91021dfa2f5c119023a00aa2f3c5eb0a0a179a84dc11b022e00aa84cc111021e00aa84bc6d10296126a84ac06504010d761a3835ca127215c3b7877f018128fe5238a4308da28fa848c1b3022604da847c14702960faa846c16902d6068a845c18f032e05ca844cedb07ea3b5a843c3af077a0ee471641d9837e0762842c7270e3e08d4194508380ba01840d14db3a10636cc0188e449b6736cc841c02f006a36d2840cf1107ea3c3283fc1b106b5) (ReplayFast.packedGroup 6 0xd2418a431786920c5a240c4cd0901115e267845688b3133c22c440389a2100a203c4d1080d10fe1b4843e89cf132c27344e38996138a272c4cb09c946760e5919c902b0dac40a519589aa46528c2c1b1230945ee1a7917a86ff0dac1bf47ad89aa1eb28aec4d322b945460e4915087030dac1c0512d89ae44b28a3c1cb228d45061a79140a2b30dc48ac51018ad644028c8c1af2221434e3a790d2a24f16b489341f9816a07e2882c653220943461a490d0a1930d94864417786d605da06ec34f01b9425e25d909684f70d4c13d441389b2104a11fc1cb047d090e0e582428483072c120449789aa125a1bcc36b06f10fb61b783ec87cf0dbc1f343e586de0f92176c35105d90bc61a882f085e70d44179444786e2111a195c34f06550c961a7832486470d3c1914201839208020fec1c903f9080e0e48202848b072c122444f86e2113a224c371089107ee0e481fa874f0db41d3446989ae11a2233c4d708cd119626b846485d70d4417542ef86a20bba153c1cd054d091e0e5824687530db41d443a586da0e921d0c36d07410e8e1b683a287d30dbc1f443eb86de0faa226c3710899118626b846088c7135c23144f389a613ca24fc4d5093d126e26a849a8933135424c449d89aa1272847c36f211d461e1b69190a2c70c1c8c3514f86e2453a89ac1cb2269147e28f91629027135c40950b186a242c23d5c1c90f5546c6021878ea35f4254100856107a907fe2b581fea35b00dc1ba51ab81ee447e88f83748f67225c3d947e1912e1f828d4c22f0645469e0a4816ca34b197c8d1c3752343203c446519f81ae45ba8cec26f0122090a8cdc78b111946660dd8136a32f17542ed8520a32b054c3d6519380b201941ea519180ca15ac1d4518f839a1b4c36682a6a31b02d4058802a86eb0d8c1ba518b8036142485451898a22008c876518786a21a1408982eea30b132c3a784e6a10b0544842444b86e2112a8c1c11522d146060e3803d22a2140c854416383520cbc09e8162a2ff14e42ce517d835621740b18797900a1e5a8b2c1b122c945ee369832489d7132c275437f807e0dfa2fcc5fb0bf214828bcc35102260baa8bbc855112b225c44a51758ac216628b9c54504ba42a28b8c3f11e0944762a5911ca2df0d8c01b80f5223e0dd2225c65308952dfe5bf8aab15320cb453a516d828e05b28b5c7530bba1c0a8b4c4d70d160e542335167837604ca225c0ed08954596265874f09ce43641ae514786de16fc2904b7fa28e2e3c1978b7ea2c714440118200a2c3134c0dd875509e50c9e1a78326a2bf062c0ca812ea2bb06ec27947c38fee1f0a1c0c0450701456e0d9819502e14566071844ca2af45348a85155854e00ac11c915382a20ca28a8c0590401453e26a84d7088d45362b485650e71452e11783248533071414c5149836604ba8a3c3330672305a8a2cac718520cbc62d514386e2038c22551418da60c9a89fc371089544f62a980510b0e01e44378777909e1dda846c7330e62423289dc11305e11f2e0e4856103f91db63b687caa273028c1354329869e0ca289bc34f0da60ca289ac5bf01320912899c4bd086540be29485869e2f181c30185209dff0f5420783a89dcf3b9c82083b7205d3b9e1de83b120b13b867708eff1dce0fc478b4eff9dc23bfc1f78eeaa2630ef429483749dff0fcc770cf031dfe0fd4770512f8e521c7c35f512d822a1192895c18b032a04c2894c34f0c8a192419251278386023c115480f909e203a892c18b032a04da891c0d9006a2064890c7d701e91e2e427878aa23f20443c6c7f70f19447602290a8a2370fd46e748598a1a143c36f47918e9e0cbc0d48143069221444298859115a229442d87ed0f222004868816320fe0a4407782f5058142562b59094a23314e42b090f083f31cb439581f904f5445e0d780a3212544562f9834d014609a2889c74306b54446265874b09d1443e111879ea21b1f4c3c2510ba1e21d4439c46b58d5a1ad439c510984f6024c05c83e8a20f023c11447d3913e1f4a09cc1390a6a14c482641399eda14b47b74135826a063409c510581da113a169c34b05a51dd63ba8808a1a70d1c869510386da017c05c83a883ff0724032827503fd440616c9094a1ff1fe487ec8ad0f9543ee26584e902c243e642990f7914a1e4287ac115026d43ce3b68824a1e31b3c3668520a1df16dc30550ed839207fa84ac1c9212943ae2dd83e907ca009c36a8520a1d314ec3598598a1cf060406050e58da212ec38350e3827e120a870c5f303ce09aa86fc4bb0e11437629c85b30bc9436e26581b121a613a486cc80121af216c42c50d586960bdc869c1b106bd434636581430629433e1a786db0bf21ce21bec4d5069e1b7439c417780860df20bac175031605da866c0d701ed432e29581daa1931564029838ea18f06e409b50c5840e0764861c07721831e843bac8a10ee942fe12881dca17b014403c50bb8c5e10b2360c6d30e711af636087210d7942e610a81d8a16f1d8440350b5837e092c0ee4891836604ca405c80b10e7224443950b38dd619823b3c76711161982858c68f023e0bba852c0cd0111428600e80150111207e40f889f0f3d21ae0938121034520c606c80f6903314d40ee48138d1e047c23247d78f4a1e2643b87888f7f1aa435787388f7b1f7c45688928f5b1b4424d44f786de)) (q (ReplayFast.packedGroup 6 0x514041807f00554aae8ec835ea55304f43638314a54f06dc27952a5835e495a951c1af09d54a8633e810d05a94a7e3d4879ca53b12cc5a4529b8a6e0dd23cbc3370f2d4a662f88618a01719ec16a4bb7976e402434c907c976f1a5434e900a94ef15e45aa4a6f94de2edc2538a7694df12942598a6ea38b15ec8e251af8d8a46ba94bc6790d414a560a2816ca52703ac07381a2a523173c2e68bc0a103104c214503fa10240fa947c3cf24d54a361e9859ea51712bc2588ac8a5130d3c0a481a2a4ef052419451d7821a49da3f7c7ef0ff51f262da82428f8b06c48eb425384420cb412987c50f9243f43ff82690e220d72924c1492281168643192488b3f167c28185a0a1cf069c3c0879521cd4a1e0529219834e424c90c5285845e0ca23ccc79901814a0e395849aa50306ac90c527f9052215a93ec11f08cd49ee08a846697bf02940518bdea35f1d048d7527986e20dbc24c52778cfa0b4a93ac069018549ce3ca87f08f2f04f4363879702c9446608a9118a4e31b6c937c237065148de1a79236a4db00ec8a5802aa4d700fc1bd52698ace0e9a133d0fd04cd499e0898132a4cb052c25c8172a4c70554193521da43a1012930c87f0c2d497e0d98172a4bb0d7492dc16524b31e544005257814a030292ac60d0519494e90783748c9b19343485251845e44da18bc13d062d43862f990e10eda1862927c145028e00aa18bc337062d49363239142a497068c171827a8f331dfc3cc4827908e209a924c8790c3146e62be80732371491e0a49136a48b1c843948706a487091c12f52418e860cec8fe523f904a101291ec6870e7148ee1ec92398bee101291bc6d7064e48d63268738a46717dc13452318b0e48be11287a0a45b200486b84eaa45743f488a52298b7a091a913c6db065148963948464a4471b4425b8706a4431e7c0ee521f814617cc89851ed867a47b290ed1bf0181475619b91d4a437028c060521989661d042745217867a481a18bc6c7062d48562da82408fd7135c3f552138e860d74379888b0ff547f60d691fc81f7040407d802aa2ab06c48aa51c9a39218628fcc74d23f148460c091fca41f1ea4408520d8d960f64241520b84661702904d09b05e1481e0d484b322a9481636e849ea40711ac1c2867d021a11628eac13d096606ac8ea5201a1ee05928ffc11305dd474e2f891d2a3fb0d748fdd1d9018147e68ee88a9a39618623cbc6f30f2e22a28fbc18f033a04c28fac05921d946be8d784e8a3e7158487651f18a860de28f7d1d906b947b63a1835ca3d7052c24e51e98302479e2f88404a3cb01cc06151e38ad60e9a8f0c6c50905229e40e88a6a3bf02942f880c3042a186a30ec72f08cd185e30e87110c2d47760d491db8e9a0d728ecc7811001475e3a7835ca3ab43e40b251558e9e45528e9c0a50809455e0529156a3a321fc30d51cf827a05928e6c16521f213a28e5c803110909562e78254a393470427551c7a29602228e2c5f10c35470e27491c1a1ae220a8dfc8250ef546f62fb826aa37715848a851b981861e0c30d51b78fb220328dac19d026d46be379888b10a546a68c89157a13a030a8aac35d1002435c27447c38f861e7284fd09f09d1452e02a8057034544f629c8598a1cf439c0b2513ba13e464289cc18910cd44c606086190f071e0c44251238a66469288cc39108cd444e362889ea21302940615107839a45523c8c4a70f211976293865ca1f707248d750eb86a244ea871c3b72279436e0e49156a1ab06ac87d50cd86de4422862c0312189432e01780f4a16b14d4859507f868e436a45ac34f235122ce019913091630d3489c48af86a6452a456c1c9223122961a39112914706fc89148a18b5a441a44fc4cd21c51f561b287d4903300d440c48978a6a42d2440c1bf2195216e3a790d4909f0dbc875484b806e433214bc1c5052d07560df81d486bf0d1c1af4269869a09a2113c1c3044d08ae0e1822a8453070c11443db86ce0f6a274c4cb09d10e261b28388871f0d941c742d586960b520f9c1c103e507c60e081f084d70d3413542d786960b5a168c34b05a1099e1a6826683b706fc0ed41d7837e075a0eec1bf03b90a6e0e2829a900b0d1c83f435b868e0d6a1acc34706b10d5e1a38356887b0da421e438b86ca0e2a1c6c365071910e61b4843888830da4220443b86d210ea23fc4cd08fd120e2668482880b13442024803900a200a3e8c8050fa11ee640287b88f0720143c1418990b606223cac85b0f29208e42d88229057216c415481d90b6212a3c0c85b0f011fde42d881c8feb1fdc3fa47a98fee1ea23bcc7f70ef11f763fb87dc9083213c420487f910221fa414c88110511f3644087cc8f9322043e447b591021ed241bc897106d222e45288a2908f22944234821914a20823f7c8a50fdd1f1e45287c690c722b4431475f915a1d7a422c8ad108920d64568834904b22b441247ed915a1fb23efc8ad0fbd21de43b888a907f21dc41f47f390ee1fca3f3c8770fcd20f6450883c8fcb22843f2485f913e217a008c89f002120b644f882c8e3b22d438e48ab915e1c72433c8b30e392196458871c90c722ac38e450190c61402430c8610a01217e42f85008f3b219c280479b90ca14020c4c79d03111e663cd81888ebf1e640c440118ebe004285fc1bf0a5a42fa8d9c0430d910c661a48318862b) (q (ReplayFast.packedGroup 6 0xc341118761224e0e346d483ff07d1080e680931b19f6339c101876c983714342f042039a024c6c6768693262e0d3c1a88353258a07ec0fe9321003a14342a78247040633ac10a8ce519b633641d783d519be0c3460d4ceb807233aa101c3531a020d440fe8503258a4c6c98b8d951b4633843368215076e080a676c693262e0d441a992c503fa153c6768d9519c208541db9231265933b698b80391a4233ae0ed8d570f42339411283bd205d1db66808cfb19da1db401c8d2103b61e9c3bb8ceb077a42f49a08d0099d733ec69092c5262e33946758d569a4300e41b181bf069e0d441a9821503f607f49629321268e00742868cdb048e18ec66c8d210f3e1d8442f85ad269134861a78353048e336444b8cde8edb4c6c680876d1a024c6c6908d7f03b534866809317263636542a987a1044a34849a185849a431e841128d01262e4c6c6ca85531a424d0c2c34d9b858e359415f4d218f4e1ddc68093171b2a15e49628ce1006242f2676cd0126364c5c99f8d208edb085467642039a024c5c98d8d950aa606fc2e1835106a6366c3cf87a70f42088c3bb82250b0e161430687450bc2179c28685b30b6a09241018d991ad6012402c88a119c217cc018876d00ed366e1a8835303b6075c018824919c217a402c933c9a43340498d8cfb19ce366c69088710f52076c0eb8039049248546b5824b1b21366e1098215258a4c8466e8cf319c2336c15c8cd5a33e3352690cd01263633ec98b8d211b2a154c2c292c119c200c46cd52c1a58a34026cdcd01263633ec6738da30a82183492a86690e0236446cd85e50492075c3d38777262e42f46ca4d9ba62e36541b281bf0e5a0d3c0cc835106a614342d985b50406366424e8d6b0092007c02c808f049611341538ce103ae366c6b980310f3e036c00852558a8219cc28a85e09aff00c46764d219a024c5c6908d0119f600e40ed87a70eee42f49628cce9acb0d3c1a88d6181c20a9a3b6d2c10eda22c26acc5410e0219ca6abc0391afe076a675c69519d533a601a82112565339e98b835319ce36546d08d5f0aa64b146708051076e085401881db0f4e1e843bb822500ee49542c24583a45e160a673cce71ab24d046a08d571aca35846744d7f8f4208949704d6180720ebc10a933b06e9355e6a083af0aa618ec0e28363069e0d441a98d7f258a335c02881fb03fa007428682471aae16a41f8879b1ac233c60c28cf107d135fe31d834f06a20d4c6bf821503f607f4962934b003a14342d4824719b135666ac93211af935666ac9321869e0d441a9932103f535fe01c83af1aab494c0ed4ce7869e0d441a98ce71aaa35646bf9321803e0a9c28781fc9aff0d441a981fa9ab34c5c1a883531ae635dc6ac8d7f03f64d142868039069e0d4c00e8059048e336c6b38215264209340ec534586a20d4c0fe533fa67e36549a1c3b719d94cfe98b83af077a4d126aac34f06a236846b18db11b5e35f401c8649054e0acc0688d551b2609449834ce799ce3502678c3ff0719339e99f8ce719db4b146704ce799ce33a69628cf099cf0fc4673933719d216a49a14ce987e2339c9a5864119d1339e9628ce699d30d441a981fb03fa4b1400e850d19d20fac24283f519d94d2e1f88363268e071443081ef26934c5c1a8835303f607f49628049003a14346728ce707d20ebc1ff87d4a68f4c5c1a883530a9e154c101805919c94d169628ce4a6874b1466c533fa67e085467d533fa67e4d0698b8d20a67f4ce467d533d8a1a080a990c03326414cee0188553076e01441a9881110121de43d4822500ee07642c280bd049218341455321876e0144990533980620edc028932111014cde1a78353266b16fc04c8246a6674ccc04c8d26a6670d3c1a982470b7e349a998d32103b14c6e680835106a64c6c997c50303f94cb60188880a65748bc2c253298a1a0fa298dd31b1a014c9e06b931d2336432a98ec52726394c963ec8816a64714ac9188880a643430403c531fa1820762871c5270d2a438a98ec63b260935ee89f8d7aa6370d441a986c92633004c0fd531786a20d4c2b5806504054c561a883530f954c4e286801d04054c4608184c0a61f102427b530d8a5600e41dc925303b94c2e2a98388a613016c1d34c2b865e0cf46155307a2420772982c6950cbd4c0e1e68378a603191c33952ff806a03d297ec53d06f14bee1a7835125f303b432982a6a5ef16cc2f052f58c560a1a979c8730ba54bc612c9214a5df152485452ed848208fc975c505002a42a290ac34f06a64852974c0f52336197a973c051071d0dfe2a3837ea5cb00d4971c0f50fae076a970c3af0aa640ba96fc64101b610f296ec1dd0cbe4b6e43b87a4a5b31f6c967c78b01e90f461e892cea5af151c96ac03f0d914b4e31d865ea5a314f48d95255817a4952967c53d06fd4b36318828ca597191c8ac52c9833e064409852c78e4e1ccc35b52c586a20d4c961c05903f54b062f9861886930d243638862a57f1f7c3fc52bd8e9a47f238ec8030e39483e90781d8a46b194491a46f38d8e1bca95dc03503a94ae60d38164a4eb06ec08a84f30e42119a91cc56f24ea0f5241cc0a7247120d608a81309053029441c883510522144203871125454ade1dc902ea56b00c41088535256701e486081daa563055436e849aa55f1d6435d40a9815202ac01552ad828e) (ReplayFast.packedGroup 6 0x40ba859c087051d40be0d3873f067a484492e4db1959212945604daf8dba05541944dad8a66221c44687d3101e001c1ba4dab80ca478a6d4c7570d7d1b063a986c09b4f035c31d80f5221a0a6a6d1c3b90a521a7410685869b434a4c89f4d998a4e4c126cac30b0489364602981f09b1f157c1d24d8d80160e3a6c3c6d1092d35fe2da85e48f9309b43e44d7b8c5e1792418c5b307d11f6632d85cd0b01171e34a85808aeb090c28690ec8a0316fc1f54377a45e07621b4c03f008a010c2a3854306ee14f41b444bf897e052c264447d836605b21b4c02d1af60da472c8e451cb618e423e87a510ee42d4727447da17e393a1b4c5050a46140c01680150026361c6bf8db50c7203641b481bf1b9e15d421e843f08a211ec1d383eb1b8637142a985a708fa14046e588770f12198441886e102b2131a2bac1bf10661f6441687a9110e220440c86610cbe15d42e385009aff148c6bf4d8381b24b3a6bfc0d91b0639cc6bf888f1aa6398a6bfc0d91afd361e291802d1b0e37426c4c553076e161a6c3c0d91cea360e10a92e29b0317346424d7b8a0600b40098e571e1e35ec1d384511e3a036431c843d106635fe3c680f49af73bd46bd8d7d876a37326bdc453086a31fc6bcc11508c5356639487211a7319c43814cf5812e02641944ce58a0a140c20483a5003a0fa2666c03903b92fbe0188dc090e708d40a88322859f036c14d82cf03b9212e01a830d01ae08ac3e082230c221e7c14d84f903b90d1668583451a291fce2429158868b080c1a78351068a0c345f782b9059634421a2cd0719b20fc49788d46868721dc14d884b066e1982167c7d30f3d07b61f88d4683d706a492e41c19a2a33ec67082031a36342c67a80390a6e035c1a281dd0f3e1e9c3d287a30f421ea43e9878b0fe621cc11282bd058a070414d84fd0c6a07ac6a381ed0d261acc6998d4104124ada0f6c5411ab219cc69c86e102ba0d0a0f5c7d30446333416783f119b1070606b80f7061a336468380d706c60d441a9815d066e0cbc69c83f11a8e1c045fe8bd3052a080c0e0834f06a607b40f5879d0022168c0458246868b092412582511a0e48546a342cf8fe6035c101830d0b520b3c14b822703ce3392167c0d704060d1418685a9044e08ac14d834106860a5c2e9826504c6023431e863f0e9a056c16791389aef003414d4ce5869e33940784d738f4e1e2c0784d6d900622726b5c7490d422274401835e9ad31d241af4b81867a2e02696c5050a2a19ca670cce11a5a33ea6b2c3371821355e00887849a5b35a46b282af1aae4bec68d8cf51a5a036401b8d151aa64b3c4464d69856235326b2c2b11a9a351c1578d65055234426b3d0ab03e135960c881991a2a05b412e82f50cae0d3c39387331aca350435c869716fd35961a992f49aaf355c2998d1a9aaf33846a682b119f5338667085371a3533c628785070b39339619e8b0c99c333c467a8ce51a36080c01c820519c2076a672cd1b19e2339467a820300724bec0e08d411a5a34446b282ad1a9a355c40c4d6586a60924143862b1a8e094468a4d5781b244826a9c639216533c66728cf11a353486141859a99e30aac101803919e2223c3d481db040a3442678c0390556359428386350a1e0acc1018d411a9a3444102865f03b61a4c3d3880f19e20dd2680c5cd226133c61d5859c99cb080c1048d1b007233941598d650c6a0aac44087a510ee35346888ceb8d2e197a672ccf51a3600e41018209110233863d3878b25f634b406c80f499bb1ea40eb4cd9a666341a66ac5530b09333e323913e8407340498a820290e300e40198cd68fb7145412344378eea0dd2101d31b1a02080c4388ceb19b24b1498b9321086e338466e8cdb19ca0ad466a4437869e0d4c1a881fd0a1a07ec00e82470a9e012499088711a4209246758cd9262e10dc6ca8d831ae635ac1b283b7056a0adc0e28d531b46364406b863b061a333c14d8d9919e21f6a21bc8711a4233ac66c8d57086d357e228913e8f3706143cd4d57838a4c5c9628ce506c60d3c1a9835103fa14340fd801d048e153c0248249033e06446ab8d871ad204bc15d8d8f1b0218ec1868ccf1b120fa41ff87d503de21842d4825d1b19355e962819f03220ad40984ccf8b5a1f0c893443780664c5c9628ceb19ca0d8c1a7835306a207f428681fb003a091c2a7850f003e01249908cd91aee359c0e18375100e1d841c6838f07fe11441f48d790b5a023c42f8011086e35ea438cceb258a4c5c1a883531a3607ec0fe80490a9e339417a819f0322333c019821700f21de4438902f0d2e04bc15d8d4c9a430d441a98d2099cb0ebc1de8ce499d70d441a98ceb1a434cbc1a8835303f633b600990a899d733ac12e8dae99d733646d08ceb1ada070c98b8da7258a33bc1d8805106c60d441a985a903f607f4990801d0a1a153c6be83f11b520fa41f583ff071a07bc430864107ea36ac2428dac99d7095c673c34f06a20d4c1209313047d336666c8da10a6636c415b8cd91b4214cc6d892c5033e064415d812e99b34b140cf81910a52149c6d182bb056e04ba101d31b04061db63b6852b0a52357a3b6cda10a6e358a101d31b1a02339c67d8203258a4c5c6d38da119de0ec4028803906a20d4c0fd81fd26420074286854f1afa1db431782868edb0d3c1a982471ada09240ee8d930f3e)))) (q (q (ReplayFast.packedGroup 6 0xadc38153d788ca118408e83a4a7ab07341b886530a4124fe49e893f0a414f4e15082eea7a30be49cb44358cfa0434395872f106e1f8421a53cf82260c1c8634bb3854247fa5d8cbb1177611ac5d94bb188e211bc5d8470f974e11bc5d646a78af215fc575443588ae475c21a82910ca91a8e353870f0d454f360a5844ca79706ac4ef411988ce046423053c9a41a209c91d51cf90a643dc8e753c79f663ea29e2c33d14e10f0e2bf83c2a78712ec8f553c18e8e13aa9dfc29d21614ef608f82f2a2fb45f4274538f8af24e3a9c6c3b307723b7a402c4b3067a2012798c7452719046608c844c9e5b3cb479883af1e694eee14e9140a773065417951cf83560ccc8e753b7893a125c0a7913ea71715e40d8938aa76b1d2c2714ee7896e12725b9ca67067a2dca203c183080d388e7738e22a71711c43a5938b09d54ece2578bae9a3300c468c53b181d2068a9d7cec91d760fc475f53ad8dc6218a9d5c155029a11329d4c03121720edc02890c29b2321a48558d90a5e7047c17850f99b723a5c1db8e9e9acf359c3cf47a3a5e61e8a6c8c5591b21410e3ef82d4914b06a419e88a49c774a4c2264e31a06a38ec71883ad1c5140d687c9035076a410a87cc3b10776416a69cc72b0e4634e20b3c4b3250243e40b34b0996460be458453a780c208029d2c74727314e8e0aa832a9bc30194876458580c237820f1c55503e2078c2c2539f86b6421e6b686a49c4738e48438e22a7372d549cd8b228f5f044c86341858f5e06148644de185ba08026efd39f2746377c1d68de0a7470ed41dd8f66a74306c49cd52a18ffa1f84950539f9bc63da41d88f70a73b2b8c9ce8ae0a71f1d149c7539d870a2b9a8c2c5cd172120168c290d910094e6e3a7922d10094e662389317a62e13aa9cbc67b0d494e56155816c9b1f0f2c02d8d8ea72745dc275539180c6441a432c8650d494e3e33d938d8c261a9444a887ca717215c43f86129da33b441f88ecc9cd339941f88e689aaf355c07b407780660ef402781f10ee601da9c4c1b502d92d7657585d116b94e1e31d9122a70b016c1d253838c76035c14d5381964e0cfc52a537f95de293c19e8adea6fb43b4962c01d04850b3e32082ce99d7149c675434599c20d126aac5291aa946be25291aea1b74b1486d50cd86a643329b3c55b26cd4d0e2959342a6f700d40ed534f8a524d3a360c34f0d81368e2aa8da2a477029c91d520d8286483290dc1ad24354de619c91dca17300c485c4bef80722fba954c337255147b60d491eca4cb06dc93248b3837643d21b1c363116522860e188a0903306fc40c48058e9e20129bbc03d0f25425e26a9096a6eb14cc9b9c3bb06e94dc624283eaa4fb1a3c93e536f8ab6157439c536d8cf60b4a9b5c22f1b5d49fe274927f080d4da603183a2a6cf16bc29c8520a6cb158c1d253638e6e1cbc26b811d08ce4d8602f81a29f670ef41d88fb29b17080c10482051b150d161a28d1aa10745348418200815f136405781a2a6a311b49a85023a6c20fd41f89022a6c3404c1f9900ea6bf16fc04c84bb07d54d763008520a0ff1d3c83f535b814a17c42035359812e12341f553578ea21ada9aac5f123a14d4e1848132a6a31d1c94b534f875e46b29a6c547236206840c992d502614d2e59f846d168536c66d88ac2a693114c63f534780020dd2887c1bf1032443c450533da656076a6b9cd7303b936561e4933c838b1f4c0e2885f0536168c6ca5345860645421c0c54b07014d0e10a81daa6834b6c0ed4d058aa615546824d5580720ee46aa4d0589ae13646824773a1561dca99fc0391aa936363b08d8ca67b135c26c9120a567013c959444f889e347a99dc3b3075e367a89dc1af22751ba63748cc08b8b17142c050c5809e431298fd31f101107c62aa804f041e07c285cc52b21714cce29581d8a65f0334215532d83621d3c1af90d923094c868e08618a63f08942c04ccd8a6e3332432c89510c910ee3b0882d087a10ec27e83d907114c6e029855907194c5e8bb86a4a627141412247678ece2032982c54323650fb604c85bf07d94bee26a84d907ce0f9400a85050d91441626b84d522094bd607a919b0cc148ce0539232a5e306ac8d284e8a5c711d4970c83d10114b060d0819302614ade3a685f1035a4976886835ea3a31d2c8c891a5a382186a89cc74d06b144368e887fe9a334c7c03e4cff8026140c116444f9a8a14a489c8d372582113c8d2910d0d3a344c68c837510221ea415a81db19fd4436960844f234a351489c8529221a21bc4078d1906e948c695b8d30a34b351491882bb1a2633fc10a812b19a5346601c82bb19fd113e9608d371a8a44e42948d510d2a113c8d2803919fe497468c444f89ae135431a86391a62038c227525da27214a492e82af1a26343c918863b221a197c967c87710d94b066a28cf9006e44e4294837510221e3407a84d709aa034406c80d71a62343c329844ea56f135c26a92a6a29f191c8a752a781c6112292ec2b5056e0aa467c8d511a1e00dc1a1c63b01ae0dd44038811101a1f4c3c68342a20b0dc488252318426085c67f8cd3242b00f48b94d059a4a461c682521189aa13648f1c5b307c944e626b84d907560ef41d78cd31a4a448602d83a2a21b14a426b84d925c234948c38d050aaa161c1d583bd0746016c66950bd8eaa12f4953502f896a) (ReplayFast.packedGroup 6 0x52e629585310a6e4122a5bc56521d937b61048deca94300cc891544b8e6e1cd400f806328953ed6a438fbf1f6a528203bc20f00ed380606b80d91c01521e1039486a96b18ec3304a73801645ba273ca7309cd52ce31c8660a96352c470d8ddd041237baa58d4b11ec6083c79f54b1840e08547d054af82aa4502a56c2b9026152aea4d94a996322ccc8fc8a56a94f156ca52c5390b35528e48b89032716246aa50c2151f91527e7048f55040e3e4aa4ec72b0e461c0c69c86690bf151d6197947496132c245ad4bb99642297c1978b14971b2e3483f8bb8969f310483f8c9096972d3c23784711695526e59985cf15c1312659a8af316322ca45878b01165e1d241a68c48a93345ec0ab54979f26400c1078e08a92b0b14a49c329288d52465838b57271e2d52a47c66d26ad4d8e1d0936527ae51fc24493629f1709d41434f399f16083c10a8f389f173d341038f8a9b7336e41268db4a91b093473b548b9ce614ac78d54899ce63a2ca43c04f1f9152161268e9aa90714942979040a90314c42928f78a1871c8c39794509f9300c486181da937f3db47e4824b202d26d684c8136935726fc4da846d135551fe9b293d7003e1132a3ec051009e3a027dac051009e3ed2a3dc037224550c615687028ca7194ca184dd5806a3752636c52f02712d9e5b38aa689cf31b455481ab09cd51e6338854c96ef2ddc54e8b83066630328e4c72b0e461c0c69c91c8a89b1cac3918706a39319a49ae510d88324f8a877c74d221a47725b3cc1306662e2a54ad0f5284250149f18137026a044408291b3138e48342ad90ee94cf299ca268339065e2d9c83f4a67952a06c483f91c905f2299a5b3c2f916cd51de082920c96ef51dc19c832f16ed51de534832d152151d609e81ea89cf139c6395473835250b2a2ec72b0982449424f484795521d1442351c98e964722551c5cf28c9139ea0b84e6908f17b4a2e8a79151e2a944238aa2a8e34a4c2244b7d8cf24e7a539cb7d14e60cb454b51c98b9e4722a37c5790c354f5e397856327ae502aa36cc730b9e2e3a71dc7370e6a38eaa35c72b0e460adc38254698e9a0d7a617cacd065e30baa33c66d057d0b4633d82d0a8cb1d3430c51c1a382185aa31d22d21a551861d88ef4982b07349ae44e7971a2aa4a2c84e71829517e3a591c8a8bb239c9ae8a9ea8b731b45fc938f187d51662588aa8a8af1c1415c8174a1b306c43a784eb21b21f12a2ad44d152b2a541968a708c2b1d3430a54538e461cbc33686b8a8a319b435d544fa396476a5bec339065e2df2a26c339065e2deaa25c15703454f968bd93e5228151267318ecd1aaa3b62619c36d06d60f52568cad106620cf454a4ad198660cbc56848a78952229a240c6c5027e12b42405447a7620a9aa22c2a705894e4e3038c390cd250da61cc72b0e461c0c69c86691e2d2a6661c8331067a2a6261ccad7065e30e29a8c74708da4e4c9a8544393ba28caa20c72309e612dc8f5542387623b92906c195033a026c84c51eb8b6e102c1f251d58e6e1cd42dc8247284602440d151cd835e4732453c7430662483445386f2a39b12c48e641f380a607ca5f6d1d517d9277e20283d723d527764ee89df066e2862a1fc5630c1550f633482c4a4c71cac39186690e0a498c26051eb897247aa39ec7490e7932d625a84ab19692776198833d13b950ee2d785e0a87306c427554378b5e50d62ef8520a867222c37853178e8e19e42369316a86303b4226514982064522a17c103058d50b633d82f9273d50ae0d793a480e316e4038439d873a019a82ec3b120b92f4e2e68bd2a8533bc41db8f0ea84f03fc0b641d7a45e075a638c3af19a91cf639e8c70a72b05249ca8326a84b19a415082bea7631cdc39a80e527614fa6395872327d1508e04a940ea843144c28c860aa83f2a9c609833718e150761988a90a837158c1d454198b9a46baa0bc7470e9231b2423c34d108d4e7e3a4939e815702ac033541580a2013c7d74acb8962128c5655413a8260ee41df8e12a82740541dd8e1aa823409c80883bd1c2d503e2dc8246a81b129c640540b8ac60e82a04c1bd09e550162819404a80f31d45548337182927567b88de3076e3de24cbc66922d5211e33c8846932b15547d74993932e2654a03846d1325265e4cb89d4a80f11c44ca4eff98a6316c2378c3a938f3bfc2b183d4932f271c2358996932b27142378994987b11c42368c3c82cf06ac0b354058a0a182a9f1c51127c5417e2db83e8a08f417c1d8904698bf1d24624c67b108d2f365e68c492476317aa01c013002a02eaa00c05f0749101e33c8385080e11625a7cb5708d62d3a21ac747035610d2662c0950345325e8e093b4991749ec6458cc508d6325a645c47108da322a9f6d09927da00aa9ffc3bd1b914ff600a8242a0e71a5c83953fb803a0e928e7c10905e5139e8e784e6a7f316e412053f7896243529fac92f125a14829f9c82b10014fc62ad859aa7df00841d253ed81fa04ba5d9c30317654fae6d784c0a7d312f438350978a1e1454305484789a2483436588468887110c84b5263854a498a9f3c2ef05da046c87653e582a2090a9f1c5170c154f860e481cd05d922ae39587230e05211e42388aaa7bf156c2cc53dd8b5e17929aec60526b910d6275843510a94f6e1528326a52f1c3c5ca4435912a10d432b9296a7b3)) (q (ReplayFast.packedGroup 6 0x472421449199696388a482c90520fe2462486c30900ee156c214941104b2177c17a8303121a24860818f7e921b17b42e18909121a45ec9318c14921b17b4484872b0e46299c25087050cd224349ae49099212248448e890527162462533c5ed0e5e41ac533927b1695299e5338c972921156e03b872b0e4638ec2ad90e90e0616bc13e84190c1538ee03b872b0e4638ec69c870304be19a40e585b904fa4434290856307aa1b2400a9447048d38ee03b827d04b2177c2d784190196033ca2a909707aa38ec9828f7fa2564e2271dc5c305ea1cac2f68f7f0e020ab415c86c922f6005482f8835276e2c7471d907f21a61ffc43f9465159538ee52f8e3b16a93dfe3959305058a0c0c89594929c772ee48fc4a6794ce2ee4a2f932d164537e652d82cf865e2c4203bc2cf1f6a01da5c6c55b0a7e166a496d165166101de167872b0e46415403b859f206a0b3ca26872f1f923e2c1438df9019e032c30186070c12438c9f484b7125a24bc61c8b8d06f20dec283836928fe046471d870f1ee92e36a3c8b8d1bbd30e686094c4925f36e4a3b8f7e925b01dc2cf82cf291a24b44978c38a1c70a1c3048077085141be5c1907f17353f2603b859f206a0b3c6fc949b1f922b946dc9449077e0eec7e3824d1ed541ae58c907f166140d6167872b0e4640d482ac66d0e0540d616780770b3e52141438df9019e032c30186070c12513421493e9096e373c2f6939b0b3e513481a837906f6141c338802d06d24d8c71d906f20da41ac8719054a06b40d4a3c8b8da7ae2e349ea917aa7374e44a554fc99a720de25c6d365003a512a584c52b076e01447e440778e5e2e3403b94311f164e6c8618e0f1612522ea458dcd041a36daa45c21704163a229cdcb8d1f160b3ca18944d094201dc21190c32736383ca44cdbd1cf6083c763543180ee2e34167872f0846430c7c59431161251f6a3e93e51b6951f610582111cb92c2658490eb0b9e51b656f8aed05f22b6aa18d0c32862376469c93dea8631cac391939b09421c1a9f2c2051b6d01de16780771f6b071c8c58c39050d383e29f93de9bf309c41434de99bf23d6c9f28de89bf3383c9f282051bf1383e70782071f2d01de5c682cf050e181c1308f8b017a373c7398ec927ca0eac03b83cd078e430ca3e86710b3101de1d58077078a3ed29f2c21104163d1a5c6c2cf27ca0b3c395872329120b3c9ec948b2862108ca2684a105ea0eac397948f291a52a47c58b8d298a379c2bd946d20fe2eeaa54c2cf27b2522c7c593f8a91b02f46dc8f8b2985522ea188423059e513425082f527374e6c2e78b2320fe2d52a18d431059e4f643958723291252129f2c27127c950c6167872b0e4650c4a44c55b21d21c0aa18c2cf27b23e2c14383ab017a09846e78077078a39cc7dad48b1f6901de03b94b929114f66395872327b14f96395872327c94fe67bf90c1840e43029f2c5b927f250c49f25485859e3e2c72040779f023d1c03b8f6ca8ef081ca465449a90a39b29cdcadf20fe2ba2720d39b1f7e3e041038e40a7374e6c6f482091bf14e6e10a94c0859f1c8c2d782cf273606f4a20940927ba107438085030a12142c2a2860b058e09c4a3b90c6a823103c21450f99c063e441078fec859f1cbc16794a7291e16bc391939b037a50249ee94c7083a512425b85030a0e182c9b18271023250447118ddf0e1e504c12590f8a8234e6c9ee82cf083a140c2d7860b04e23e2ca2490bd294e170c39585ed295250445bb54a9a96252a29cdc2cf2735515e395872328ad51562b1840f0c1551262d785450bc92d9ea2a8b66a88f0ab415c912b228150468bd8329055644aa9f5d41328214ec65908a5f06722ba29cdc2870c1210a29c8cb1915c20ce452b538f9f6e476a923ca5114c64e3c5304df596422c1c17c8b56992f06c464b4b09a1d62c2264bc1ab14a9299e6fa939a8a47370c1d78dcc89cf15fc2be8cbc859f1cac391842308324f7428385090ce250142a185390a8a02b40678f8b04e21c1416782bf248e0f5439782f125e64faa167c72b0e464f743388705083250141388f8b019e1cbc29c9357015a15142a1852308460eac2e187370e6a0bd49c882ab22f60c0c09181a30206128405e85ed098212242738a67192e0b3ca644c97977241fc58e4a67a9625122273ced516fe139c3a28a670c32325c5b353918e564f743388419280a033c2a1853907aa02b42a285090a0e011c16293b102620c0c9c853eb80c6271a7dbd1cb28c92de65c38a6b065e2de27c6c24b1ced0b3e79c94c31efe2fbca4382151f1a3edc18682cea32b46544184df59bea517c52f5247a88e491c9f54df5a8be47e45904de59bea37941048e3e9b431cdc39a8da0a99b39c41038e889f3308441038f98a997082c7a4547da8fa14dc29a8eeca99353146da54c78a864f72a61d4c31efd53166db82091b993dfe738820f1cb93d0e7bf820f1e8551f6a3e8fc8a987074ca4390c1842a3a220ead0c103a9494e66685370072494a71ac8a31c6953067a3820f1f0152fe17e82fb16d152f606c916ea70f00cc9c3543f87aa1064a1f4f45858e0b641624f3d806201d486081dc9bef14ac83e4dd99e7a37b46f38dd9041a376a6f6cded042608146fb4ded9bda383279ecf3d042e082c1088f449e7b3e5479e820f1eb13e5610a82071f2952ee29785291f01) (q (ReplayFast.packedGroup 6 0x164e2dd83e48b1b16342c990f09f1b1d240d890d308e248b2454c5910b1643c207cc82b0f9d03ce3a688a906b1001607c800501e53e2e2af83cb0b353dfe29c850d0b621ad42cc4f4384b235fa798c74b25e1184e1ec85f10e7e173425486c50c26220c40e882b09063c9e0c0840494a70cc45294b4f86da2d3a790cb0f14ae0cbc58c4b0d94aa2c9c19b8b0c95ab0cc456a4ad195a2507a773cc95187e0cf455a4e5f8afa185a6f0c1b902064ab40b64da7805e4dca6d0c23522a534e629b94ba98db170c636473d8e8e1cf2657c745282d265e3688ee68d9b1b344cb4ca98d124f4a645c03326e9318e018934297671a245d94c618da24f0a62fc68f25e531262b58de0987b0d348704c3386a6492a4e3cc33138d30d67638ebd075e3aea60aceff18130bdc17e8c0897f718242fe8286952b2a545fd82fb05fa2fd25a5cb4b1655300e8018f5504123e4a5fdcc0305ee310a5e6c40f26c92db630f94a696b72d6c109820d1e812d6e7bc82051f752d3e2b18520969b2abc76d4b139906321c2368c7e96072db40f38b6296033a541268e649597086c3d987fc955f2b2c5574acd8b6e0f92565c24f04a2397a557ce63049a3a4a548c30d1b4d2a2604a831b01d2055a53fc05b26c929f609281a294f31d3c5924815807e20524d5c059296d264e25584b1195d262e04b849102ad01c6066807091432f145e5832f14f51cde1258f8d04123a7a39ad04b04123eb2331cf211e4e0824797460b9d1a39d41048f1c8acb39fc73282091dd1137e29980372346198a167c545215101c6313807082fb51247884077925e3902038c7230bda1cbc03b817d037a09f420e9405212e50849f184df00e2108ca209409218642f49f88379094212dca3f811921d604d486381052132483411a82571bb20b3a270c2f9160501c62b2943700e1137e03b817d04fa107484b94050e561c8c2f6872f05ea108c184830327e20de47a194091242128425b947f24f6182c2e1870327b2511c16794b109be156c2708eff065e1cd42bf857d18691cd6642857b183d137e84b947f280a0de49f185ed09be1cdc7118735158d1cde1a38a85155e2ae45598c5f15210b3e6248e2328263bfc167873514c5182e30587371142388c77f8619197a24262378ca89143321430c8eff17ea310c33d88478af63cc239bcab11c463bfc39a8a8b14fe2b4c1a3874d121a05ec870473588de2afa305c60b0e6a388c77f81a9121a2d6c2378b4c8e6b2c64599861983522432305ca5714c62974237924714ad156e6e484e1041e3a1a270d4cd1b99137e4238aaa89bb04fc09e8b1282fb01dc39587230ab609f40be8d390e0619b49ef84dd026a1cbc15d82b31bb247fc71d44dd80ee05f439587230e061c1c33481b904fa4f6415c825f1242511c895883501964cd46d0849f098110d60aa84c082fb01dc13e855b0e6e1cac39a87230b5e05f421a8419221a182c84b942126ce09748a68dd8886b05f403b85df04fa156ca53825d085237648c48f7e82fb01dc2ef85c304fa156c39782f506120c0c9ef8f4309ba097412c94b1282210a493d840b02fa1284490843509be138461f8c6108de31ba270c5ed098236bc60a81a91585137e2f6872f20fe322c6178c3d03562aaa21ac0770ab609f42e185df06120c0c9ef8f4309ba0974a0884290e5e49ec205817d094252c417a85ed09c2388c11689090032498c21a84df151230540d48acc89c32d3c7c58a89187d05f639587230bda1c14a2b866906f24edc0be899313564d720becde51c4605f464144dfa8b631ba21ac5ed265a3e2c4c58c7317f6318c554843526b9137603b83031e86177c18493df05ea16bc2e181b904fa156c39587230bda10643059097230650fc484946b0e0a515c6f284e129620ae4a2380cb1b4244ac24d84dd18ae32dc1a38c1511421d340bd81a921c229f226ec4dd09be2b2c30c890d110620ac5e6846d18b524260dc872b0e024c148958131033a096412e949489c301dc2ef830927be16bc0dc827d0832182c8c1909706063d0c17a85c30ab61cac39185ed28d61c14a2b89090572032c8958da1093605f465b8a8918ad05f6580817b02fa13840d881ab28b22a1c8708a78951324343a68619035221f45678a89112a15ec9e84f8b8e964c849da4f4384fa38ea6f2cde51e8608541038fbc80e31cac39187030cd234e413e94b71c7601840384f7f8c121cbc0e494b71c764d7403093d29c7715940fe40718e6e1cd4391872f27c20bbc178935d05621594038825e97e33e4470182071ea12286544832f17e11f0e2d687c3114130be3a591c30c3130564868c2e9603517c56549099eee379410a90708ab7156c395872312121c0c9ec8a67857604d248cc2f9120924262ad825d00ed241657e832f14a1156e03b80bd0e561c8c397855b121234e4381870704be19b425085b904fa4f7c5338135056651541bc91ff24f6241448c8a9596322cd417c8b00920b41ac5a5890494cf01dc4848d390e561c8c381866d27be09f412f85b90ab604d48d9943e9213156c03b85ed0b8616bc2ef8a67294e514c48484290c0a102c54a86690a42241ca51891e952b1cac39182bf285e1c149ea945c94cf156c20c80770372096413e8a94921b3edca344905a0063d547048b091ff5156e03b872b0e460bd42ad890d0e0e097c25081cb120a) (ReplayFast.packedGroup 6 0x361e1b783711b0d227e47784b31371209e8f38827113d54b627488570efe4a92a95c8830f0202fa379c3370de5480e304952a90530e14901846b105154ae1b6836f0172104aa94c36d06e235e2a93c37129f554960a59278a0630edc818552386d60dbc770550b8a2e0dac1b7950a8e1702e43855521842a3d7aa8fc5cd185d4a260d99288aa3b39a4739551b96562d0ca8cc471168d545e2388c5aaa2b1bfc37c8738aa2719bc35e551188364e12a87c80514ad54362b3868f2611542e2f28ee0a08719ec821517d8356129c8be5509894612c456055078ace1a0c9845505895e2d22a03c5af0b621ce293fc0a70bee49fa907c537241d30de3a886be95ab501c54bcad5152e0cf461b4ad5865e2b52a81c0ed102552e6323844c9edb024404985c09a731cbc39186be8cd752e469c8f6d0a4a3daa332c6650cd61482907c039241e0dd27becf790d2e3df2a80c18f026502c61a980b1012e068aa7fc5670d060ea28d1d1a30cc153f67ac86951eb927b64f882f913d9034e06992fe9aef0c346bb822aa67f14dc99f436986f60da41bc54fb822a1a0c23254f9845e09eaa7bc1ab094e13a2a7ac4b1185d4f060d793c0a9e7044c9d3511fa23e00129dec68f277953c62428652a9df013c105807899cb10249b448698b76122c1f5486188125082417c59127c5205ea0b844c8283050440b465b812610341f345c58916164a21ec48d02d213020f7c6310b3d003e229855306ca1a5431c843d001e002c1c788170ec207bc43b886910c2171432d47d999ca10241168013002a4ca41d2443d8c72154c29684530d2a10f4417882d044a221c3ec54ed8c8e53ae242844ca7871a149e15055835a0ce482a51d9a3b202faa74c29d22c5487e0d3921ea3bb0cbc8ee4165827a0cdc0b253a9a826388a981c215275114f629e9302a9cf141c8d954e5817a0a3291ec4d724794d9691a82a6a5d3141c2f046f18c72036497440e388be0ea2062c03b01c502fe05f817b018919663a287fd0ffe225443f93650d49172632c85c90de1538e0ca8326a9c31d0c09f84ad03d5537e05292bc8e2b1c5418a53db8dae4f6a962c1fd03f6143496251c1a3824642a6ec19502d948ee31785e6a1e743cc91d4cc5847e024466254db8cda1af2a6cc6850d7d4e6e2f9874b234a4e6aa24c0db289126ae39789ab05e1535e2d983ea8bd3146428585e8a9ab072c0e3825ea597194c96582bea0fb14bc294853320f94a4629c94d30bc1332e9488bbf0ba2332aa69c50d0a0a1662a68c5110a121662a67c5130a161662a66c5190a161782a63c5170a1217829c4c103271147be0e591eea98749f46248c5e853f0a7c17554c1a49e05b24dfcb01137d363e2048d8ea7330c0c62f504388e21d1c2bf82fb03ce4e5c9cc889302f2410aa5dd3d90e05518e3369462a68301043c9522d808a48b2917c535268252ca2f1c5390c56178a21fc0d90c7210fa6c4c54325ed359e2958215217248bc6c441d99ace0762a5bc1b502e552ae25b87aca8df054ca3754a981260fa2a53c115294706cc098549b85620c9a1c4c761071152563ab87530ce5524e2a085e0a91b0554902844b291952460aa948d8dba0c9aa42cd6d0d3d51fe2a38378a8ef14ec339545986de1504a2c4d819b023222a37c14f005551ae1848134a8c71d4418486ba86b749641ad5363a6c61482a2ec197093d48160aa9204a8b71b5436c8520a36f14cc8db54598b661482a2bc25d19f918863108738a8ab1344266808f0b5a0f6aa29c50d0bc9207e40f83daa8970dd49708472a36f0dd48db8439899a133c31c8438a6171344267930a828320fc23a40e381c600aa046c223011a08ac0a08010a893190414c45898d3a0efc2c4444989121134224868724f5511e03f90c6a8831d648ae543f8dd614b42e940f9814e03e23e1c1c30f8550de01e8059011150d61a886850e714c863a693208a030264280542180ca5082a18cee51de20ebc78754218ad60e92a0fc68b08cd49ce28685050b390c5e09e831724e64ae296ec53525b9505e327864b0e7111a634387390c9e11a2a08c5610401191632286430e714796369832a820f06b48f240ff81fe041c8c65405835a0cb41ae51bd814e46f29f4c74f27d14fbe0dd87552162204c27984b70ca54fa60d89462a7c71a0433f8520a7b31764a1a53d7897245728cbc757232e19fc33286b8a55706b495553d5822606ec3429163060e04cc15992aea7a70c242cf53c3860e43aa9dbc4a120fd4ed62cb8da8a5574aac06153758b1e4dd29cdc74b25454e2e1ef8412a6eb1654878537387923ef29b2c7190c354d8e01383eaa6af19949ab534388ba018c1d3407d8d06119a03dc07d000201ea990c5f3014646e2979c53d04594bc65c182fd173d3ede7db8b2aa4c70e84a05924b8ace1ce2923d12b02dd41762a1822c9c7b411482e8e3ca45b152c116440788de101a8f7c1c904f5472689a827aa38706b49c7518980be0e8a8a9c1ad06b944360818174a1c71d14a3740f98bee20e407c826a880f17c43a285790c3621f44418837080d438695580c0880f20ac20350c18a264fba843c5f1271d41568f780c4a06b17c40794ffb8c920a9a7e4c5030a1a178a7a6cf4d049e3d8a0b8c19702e13ef602d80889f6f2d1c2bc8b449f6b421c1af40a9831e065c9c49427020e02a27c9c04306f5))))) (q (q (q (ReplayFast.packedGroup 6 0x23be22c828e91d717cc879946491cb36e46e747e58fca1e8246ec72b0e09236634282f091a717c487148d18e8e138a467c6d322d5233609f84ab03d70ce40f548c79e3e45c4776435d865e0d72461c74928e9116600d84589183389471783af1c7d129e2bf82fb2855125e14e82bc86e30be47c6436d905620741ec8f2723c10c3ea198852803754a400d836d28820c3a1b6c9ad119e006c1b7837111820c3c0dd84f322c2108c21084150e3e531c24b88cc861f26e44d6846d1382233c477801b061e23744be832f13861d444b4866d0da61c12187c30f094e0db40d589ad08d626444e188c7283226f21b6c9ad00360db41b8890f06120d84342897d12b20bdc7ff84531ff90c3e26d801b061e230a467c01b2219231e00d8425119e06bca9191ae9183264423789c0913f0cf4a704845836614460b6847f832a04ca00dc01b08fe23fc23689c088ff006ca93847f11a626b223fc01b09b6128423f8103118e23ba284c1b3234d11fea35830912fa006c26d84a107a6455435e88c10cda2112201c3d30d79006e00d88ff0806234423f889f2a721c044d88509082a244c4cc45098a1214444c8846f138225f419c8937061217742cd86bc913f05641b783711386131c19b889e8807239447f401b803654a44e2401b91a2100c00d917291a711ac4c848d186d60db41b888d911a2234c77148d986da0dc478584531ded234e2298ede91a30fc448548cd91a223ac4d188cd1351234647888d311ae23641ec85cd11a123c6478891387b2242e1b6836f06e23bbc2298efa91e323c44e7890b13952336466890ba05e25f2201d529080626b245dc1b31225100e20188bb08fe211647789c303662472201c8bb11ca242c1b788bb11ca23bc63084a106d60db44e089b9136211ac4c8897d03621d3c201859707aa109420b806909d2233c8ab8998880725f40d8846b132226f4888885110ae2094422877f124a24cc4cc91e9080524ce4be81b1137a444442b877f06d60db49018419129e233c2f980a324724742492c3d91332480c20c894f2436233a472c8e5217a23ba472c9c308fe0dbc1b88925098e48144be833111c9249623f81b7123b25f419889691227040c8d348d186da0dbc1b8906708a6413a45dc8ff08fe234447f846f1175242e23689b891ff54a44d648dd867a25f2468d529135a234423f88dd12fa0ce419e832f13821d644b4893713861b4c336870322d61af42e189bd0e9a22ec1d588ff119e10b490f9203129d23fe28485111a41237618489c091a31284463c8c1118726e48aa897c918305641b7837112fa0cbc4b49205098122fe09f917c91770dac1b888bf08a639ac45d8ee2917f0dac1b68edf1cce22ee929833912f911fe1b683711d9e114c7694403890611fc38b8453080522de1ec9112913f48144b447ef8fde4aa20cdc19b0e7121f6317828e8fbb14cc31d94490fba223c32f48378d0a0bb23ddc30d0536428c893479b82920c8a011c02323160dac1b7825d0a3d169680d83af204d145e0df85310b4e4a7c0ee430f86de0dc44d88d8724f2549424b89c303161c7c279889e8047145c1d5830f019a0c3c011801b0111147e788851f1dc9145e73692530a2d147e1f88efc8a370f4c2cd451786d63b9222cc0cd061f0c3c284836b0a220db422c876f1c45137614e82ed05d61ca4a714459861e264222bc7290e3e1aea1b0c75128a10c3e4be851f0a36108c20a836d06d60f542b786311cd2145ca94830f05ea466409a91250212044c1b088bb035a54cc3a6834706de0dc4146890b122623fc2f880a50cfa186c3dd888302061b0c0c488dd250a127c26e43618a2253cc6e4820b1d0d0c3e28d84152a6654a428f874d068e108c1b6836b07aa15bc3188e690a2e0eac46094d1051a22fc1b088cd11a2230c2f8867d0c361eec43e88850d861f8440191d722720a4418788af118d0d863a68361035a4adca3488b71336255c3fe87ff021a19f441b87e110fe116422b82d505a6186c30b931b03d219042d285cb0f35230648592b71175147e1b6836b07aa18c448e836d06d60f54318856f1cd2145c28d897d29a222fc4b082f70a3e0c241b5836f275e0974a4f48bf82260c1c8cc451b92fa0db41b583d50c62146c4e9874f2872217440190d305ea1f14a68891d10b6258434291ff2122518c14e8a968a3726e43a5851b287225f228dc74b06da0dac1ea856f0c6239a428b88570efe21fc30d85ed0be617c428d841904fa252a28dc36d06de10bc901841311820274a9f45179286146c28485170a222494901897d12661d342f8861b1106435c3c09439127e108c45f81ad24ad249628485170bca250c28d836b0a220dbc49285f31292108c49f8ee10e9612848d24949924a142428b85e51286146c1b5851106de22fc7708f112736173449f8949082a54c2734c36d06d60f5473482490a1218c4a8541f38ab207ca734c24906da0dac1ea801b0f2618c4a9b897d09420dbcaa284231e22173c73489d304a24592aa2c249051d550e3948702aa83128c9e4553f835e0302a91c5c32a4554f60d79093a12613a2a9dc10302d954e625b8d86aa6f142428b85e4aa5f54bc0b6553585be0802a99c36d06e2133c2688d79133554c628485170bca24dc4de84b70b9e0dbc78189b107b226628d2d1a509c51bbe7208de50dde52c2a97c149054d) (ReplayFast.packedGroup 6 0x1b0c4978913038e254c493895b095a23824aac1cd03960c8c0a483250d86244c0e38903122a236c256c1a9095a2714909494d839a072c191814911da244c4a684ad135d25360e48f9f122607340e583230292131a497c1cd0392072c19283230e524ee246ac9c5185d18f63cd88f88bdb18ac5a645e98bd22d322b8c62f16990b360e3850b0a32072c2f0825e8287050c2f68985152e050c2f681c9129a18f414088d5035a270c4cf80a5122e18c42b882cd0042071c0e58019125e01a404483cf22122c043bd83f1104a25548fe4a97828617b40e4894d0c7a0a0446a81ad122e18c431782cd1386267c01081c7004e146400c8e4100d202241e791090efe0fa43ff951d1e36084c1ab463d8ae20b340a1894d138617b44cf81cd039227442f889170c7a03cc17a89c985ee45e44ae463d8bda050c2e789d08ae30d1c1668143129a270c2f6899f09a224f413e88d5014a06b413f89d10e9a476c40087f90ffe1e04415887f0ae2245a166c5ed028625344e182cd12da2614196893d04fa09fc21745ed929a18f4056827d23de17b416689c900e223c24e4c9c9065a0cec0388972939324a41988071128d17b6793894d0c7a02b48f785ed019a09f414089c9128224ac3a587c50ffe21fc30d856f1c492726793863d129a07240e580cd04fa0a044e181cd038e142c01385190a2627244c48f3907560fa42f285cf152e39046f48599079a43a434989bf2a3a231c0198207224618ec7c74f39838e142c0e485130b3652c24e4c94d0c7a02b48f780cd04fa0a0428589c927ba2a5a4e4c94d0c7a1f143ff887f22aa1d3c79380ad23de17b4066827d0502270c79c861b004e14641f484a3096212bc4e488f518c2276279cc1c70a1607240e5856f041e085449793dd1e8d3c9e4a6863d015a47bc2f6827d0502246c47d8903059a06c4480832d1807173c9c74b5b96b6300a77dc20b1e813b8e1818dad839a07248bc463d929a18f40a189c30392072c21785ff04fe09ec6d68979832e063ca9d463d8c7a25e203ec11500f922e631781c716991f0e0e381cb169918f60a1894d138622e42174571818607340e381c9039617c49ad929923ce477c30d83650ade14942b8820f1e723cec3e1863d0c7e218a45cd1550e9e25340e481cb0bfe09fc317863104f602748fe894d0942270c01080270a32006445c88bd1dc62a5c04483cf07d23b82771c1c703924fe2734c8f3065e25b271fcf97201208247ad46158c2a472c89c4e2f9d3e09347384dad859a361c49588e7066625926c3cd8711be0cbc4944d87865a0ce44714a97838e072c47249a5814a266a4d0c1ad28d12676930889891e324ac4c7833512c9232e4a08989065a25ba442c2fd0af6235a166c1cd03960c8c19281970e5647ba0a1c94d138607240e588f1110a09fc2ff827b013a065c0a188cb1171050e28c802707d2050c0108019133a0b34481499d8a32009c1f481cd039606b446588fb24820304491877b0efe265c8f288250ffe245448083d9280a255638884049197008400c82cd884202243188e24828707340e481cb119624c44ba81ad01820d1c920877b0efe269c3f687ff132e47944ce8967099a050c3659405065a1e6418a874906ae0b344d282f5106e2552442c8f10a16146444285e1217a07340e5850b0a3217848bd85c31386361c46589a111d225d454b89669b0f36b46c34e25838e07246f0d3f9299136b617a85c3137623b44bc85f10c31361e28585190bc207340e391610e020afa646ce7b1cc2081c6de4a97865e2a5a442d4d51109274e0ce827a920f06b4843488591e214644e1802707d2142c2f288851376241c85e8c8d1b0e274c46f4d879386069c4e98931127617c405283d92439323645e89d38b9e274a54bc1ad152e4af2483c50b003212dc3648ee0910b071c0e58885128227642e889ce910b241c4e98884952f02749c785ed23dd274e0e381cb139f3a84739824b1db5221648389c3117a24c44a380a50e7e4a6444188851056200c8f383d91276244c494892b0662454a478c5191386009c1f48281015a09f447891ee920f173c2e6894691e3146428585e50042071c28981cb0032108c0668bcd045a166c28f88f1120e23ec48d89bf0b9e0eec6e748f1838e547428e850b0a32072428981cb1c8224bc4a093f50afa373410388f0939709fc21649c58b86097a4e1c0b90c1247ba413c3d9104d0a2e317828a9383072473e89bd84123b624dcc50b0a3235ea4d8c1c7039626b62ee825e93571b4438249a98962455238ac10305790b4e38a82d29227055448949a38c0609ea4cdc749255525862bd896093331d1c9cb4991803637824bec60920bd25a631d8dad0cbd25860d889598be2235a4abc26d050d253e64a8ab5095a32324a5d50d21d525262ff89aa9287155429582090b0d24fe340856c82e3063c0b84937807e0222499c4b320fd24962608ee0923b06ac0d481a71459244e0e681cb0dba0caa487c1c703960a14485c62f04bd23fe24f84990da21322477c01b033a02cc05b8137018a04ca402cb4314b62c744028b4891af1d3492e436b8a721782011cdef1f3a0ec47cd401b80360dac01144598a660dd21b5c24906d61834477436f9d8e0ebc75e436b86d60dbc22c88d686df02f41b5801b2a8a008a1b5c01b06d60dbc317851e91e34f1c7d983b71f45)) (q (ReplayFast.packedGroup 6 0x170c14181431236240c2f98221121a06c485e891684a742f44c2422185ea00a40e681c70e290626189814304c2243a014c8ed0286062414587c1005106260c480290506072c0a181c70442240c308891a8443062404781cd039645ec480832f12050626014826306920334712402984c600a421385ac805300a40e681cb011e45ec0a188bd095a2312014c267039a072c047917b038e17b43e080290ae224a2014c5ed0f8218f4132826704c6094c09f84cd0286069c05181cd0396023c8bd834d00521d7c0c482210ff21f3c3f8892722a60d5c8688711059622c2014c47b039a07240848029124e0c0c175402982121474014810d12721084226841b2182118a31ec5ed04ca098c3e0808f0f36094c31e893a84a7069c0a180a3038e072c55782528f37023c0e681cb22f625ac31ec62f0bd108860a180a3069a07340e4875f03121fe43e7915306ae1c443a482f504d220dc4b88221128917a63aa922284cb09940e681cb011e45ec4b28143125612b611085e884cf02f4133832f06662134495431382860a2e130828c84cf07340e5808f22f625946c38265817a2132131c26504c60a2c4c242658f360c4c132826304ce07340e5808f22f6050c1a681c71cd2132c31e874f04be170c25688e311ea0c442f985a10cea19eca3188f6895b050c19784ad12dd1e6e3e0826286270c4c4a983031b5a254a2f6c14304c25392189c5ed0396023c13281cd22f60cbc77189508517023c14585c30bba0c4a33bc7c521fe09aa31ec1b10356239a308c5f304be170c8fc42658c22098c4c288f3039a072c047917b12da099c0a181c7039239f412f82650bba274447c91dc8c23098c047814304c2071c0e58611135a0a32308c26302860a0c14585c3062606c48aa84b111ea17cc9c743138286239c4c481ab09590a2ea6a82638516098c0e681cb011e45ec6c3892a84c70a2c49e88df035607340e5808f22f624a409e82670c2207340e5808f22f624a40e38f4f0626050c0e48f3f04c6099431e89271256132c0a1834d039a07243a787c510021fe40c4889710c518f631e81428c230a2c49e88df0356251c0a18677039a07249de8939125623ec10282090c2225142368b7c8cef249c31ec1e711f5178e2f181428517099c0a18221051618f40e681cb011e45ec2d689010f8618ac4e0463d8516071c731428b839a072c047917b02860884471833912c9099e0a181c703960a2c13388e7130a06ac3e089890be612c446a42678516072c04781c7135a099c3cd832f11b60a2c0e381cb11ea27140a185f311e606c448682f70bdb3b8c470428b851607340e5808f22f6050c130892b127a0a141438d870e9e19dc3fc90fd122512b62f994f484cf0a2c0e681cb011e45ec494896d039a072c047917b11c621340e681cb011e45ec4b28143050625bc48085f3035612c48888f3120fe21441068266851707340e5808f22f6092414589651b0e072c0a181cd011e45ec1248261120212b4143428b8bd20a2a256c1cb038e3d2c0e48f87041217b47e2428b851623cc0a1863d049212b231ec249039a072c047917b0286239c6c387c50ff243f4919863c85170a2c2f488e691d3072c750479b83963a4a2f4c1cb06663a4a145c249039a072c047917b028609840e38d8705162d322f1c2610509023e04785e30492071c0e585e88c7b107c47445e38bc6023c12481cd03960cec19f88f10f36239a2f1c08f039a072c4c785e3065a0ce431e89728bc7023c0a18249038e14640e58923128e079c4b1892f12e608847a582091f8a178c5a64947839239f247cc7ff10fe071c0e589c528c921360e381cb109a097a166c9bd1cc5023e0a18261011e0b3414687c1838e072c48542cd85060b321a4c50b0a26108c690408f811e050c1308285084e0a1a047c08f028609843e0892b128e23ec494893d0e860cc43e287f921fa16b41428349237a23e21a4d0fd02860d24489d23311f3107c4984349839a07240a181e7124e24f42658265069219d408982f2912f19d48e747c1838e142c28c81cb04be1f04426c14304c2212e317828c8f830a0c2f04677839a07241ac87c505ea272448b4611828607240f393c3124d16b60a184ad84c20a1a047c143039a072c4898325064624bc361813b029212b44c7892312c6273447c82f70352079c04785ad090712ac24145ad8286212442687cd100646f48699469134e275c20d89d8811f12b4491892f12c6050c0f381c91cfa12b4491892f12c6072c0a181e7039239dc256898f039a248c49789630286079c17b81c90b5a023c30886771cf239ec746884b0572391a33bc1c703923972308c30b224e088c3cf87c10c2212b4491892f12c6050c0f381c7039239740e681c9112e19dc73c44ad803607340e58323029212b44a6892f12aa256c47382f70286244c0f3830b0a3a142c28c851326c607340e381c90396397473c8e771d06267c73d85ad011e1f04111884b0c221e7c72382b91d1a19dc44b495b828607340e58323029212b44a6892f12aa079c489830b038e072419e892b04be256c72e81cd0392072c73c8e771d06267c2d6808f0446212c3cf8e47199a4c1473f499f8392072c73b91271d05256e00d851d0a161464289936292ab254c19e88e0929b240c19e88da895b050c256894d03ce255447d44ad839a072c1918149064a) (q (ReplayFast.packedGroup 6 0x25ce9a68d1e92e30f4c4b649038c72240a4b7c7a1044a3352320c641053525b62278d3d09a6135498892c092d709b412f49678a0e16624b2c0312645258e26984d706122c4a4b0c031040e4aca4afc533233d257629983b1233d1dd60188775253525161d583b912891dd63ba895b8062013c103807892ab009412249538a660b2c4b4495188a624f499292de929b15842cd45c79a0a171a4a3c62b2279251699d84d709b2367c6cb83bf2242338a4a0c037223d24f622990c8927714d4a5a49398af215f45314915922a2aea49ac63122e924c655f846d158d19de26984d7162611c42fbc46f194d029e05385f70ced24ae2368cc09253145428385e4889f113c4948d2a889f24c426984d908520fbc68f83cd1256113c49884d309b224d421483cf19a524d64958935260a33e249ac0ef00d24b02494d211125124c6317892a925f18e431d8d9d220a35d2495c9291a960fcc6954929a5f6347c1fa8d4a924f0dec1bc80130a060e92491c4af20fd247e10982111b99181639787230c0a180448dc9110d75185617e857b0c290c466c58310922f080c6c982091ab92456a0e8a9c8c4318b43104913812a04b453e49118cde199c1aa490f8c7614b437585a90cc2221c11187d31aed240e29b8039234524066d782a691fb12bc8aa48fb8d061aea47cc069026905960d384b502c923de1d68ef491eb12b409848f380c64d82478c5950b1e0d52476c1550dba4ac4225832682df178c0b748e9813216fc12148e781821c4491f877a91c706cc8af816c91c3106c20e828e91bf17c460148db816e00aa46ac30324cd232e0a584bb24bd231619c9154917b06cca6e48b9a756450245bc1af23510006000800b01e922c689a827f266922b6055802a91531b4438147d18fa222721b6c4a90be20db20f9c4af2a3d06160c281f2912f15840e4853b0d5e1efc32285bd06a9146e2b0851a90f300bc03c46658ac6492a00dc01b0cc9218e00d93d8909b006c9c9482f803620ba062c01b0189211e00d94ba906f006ca2d47f1803651ba3ecc01b29811f3e00d924e8153006c05447c980364dd23e2c01b11511f0e00d91968f83006c9f140ff803603fa3cdc01b2411163600d858c8e6f006c4da471580365272365c01b241918f600d93ec8c23006c9ae45f980364d9a2f6c01b255903ee00d80fa8bd7006c78b45e3803649b22eec01b0bf116b600d91068ae3006c45645218036442a28ec01b21e1146600d909a895b006c84c44a7803617aa015c01b00550d5600d852085a71ff43fc87e10fda0b4a1a6c035260d0d2631d92dc8627142c289876e8623080c6b1820d1ab50bce2cb829f8d0636a2145ce7b04123b1a0cdc199033509a617e896084cf12a445b42658cf6129a131c1ad2641041e0528106811f023c6f642538e9e50e2071c56701c508860889446836b00f48544117822e0a7a0c4c2590f9105ee33f9356828b0f143ec40f3803609840a1918c811f08447ca4029842a2c22013c145284d00863a493d08033072c00c817b117203ca00cc02911f603cc013841f02f600840e381c9003218c420b8089296100a604789b101e5009e079808f038e072c4d6808f0052146401383e918c203cc0c48143126224ecaa0893d036e12f4317826281e70c4c0c48029011e050c1a681cd038e07240e580f30b5a094c12f8c610b860994481891b11fa24542f9874d277a088426686cb122206d448f426582f6072473e817b038e398c2d681c70396097c2e180f302f6081410482650442533c76c42658286254c4af85f30c2908860e493c281e7050c1308287028605ec0e480f303ce39f2079c1c70396097c2e1817b0286240c48d85f3044203ca0dac6790b4106260da81890bc506d60e681cb011e45ec0c488c502f6050c0e3825f0b8617744b785f3238625920c4c143039a072c047917b031225bc4b2817b0052142c0138519003206d44b684bd083a108c1f48967045a318481188eb12d506d60a181cd0396023c8bd818912de25942f98029036a05ec28c81b122aa4e3c25085c304c506260e681cb011e45ec0bd8029004e1464213841f12da0fa44b28c6112d6128c8aa417b82f624d40c4860d02f6071c28585190bca173c474824b1ce5062613282671236062401481cd0396023c8bd80270a32109c20f83e918c224040a1832d130a25d4aa0898084cf09940bd8189005207340e5808f22f6050c013851912522504213841f127a24c41f48c612a822452132c26502f607340e5808f22f6232a132c01b038e1474289850b0a32023c0148189036a05ec4dc826309764d8c00c86c92a3a07240e586310e6e24d2131c17502e6423c77091b10e1105ee0c4826302f6099414189ba84cb00a4066808f04a631840e381cb04be170c0a185f3044209941a48e2484cb24344c28981094630ba129c01b011e00a428e850b0a32144c8479363097652da0bdc14303120a0c13289890be6098c110817b038e072c12f85c3039a0724129874b187a254c9de811327860bcc4bf898d0cea11b442342538052094c0474265828606c413385f304c9099e01481890506023c85e89d084cb0d540bd82630052023c0e381cb04be170c0e6917b028630f485e817b0286519443c90fd04d20d540d8817f069a07340e4896d12ba0c4408982f30cea1682131c0290312023c0e381cb04be) (ReplayFast.packedGroup 6 0x462c1ad50f1883e109414080cd019618c43138633019e072c12490f1231a08b411f834f22fa1a443b4835b0a8e0c7415f517d819e033487a50f1849213dc8be9157069e43c4286866504860c8400e87eb074543c611083a4847f090411f850521e108b6281850d0459463628a85070459462e12089af0a2a0454348517d8a46462a188cdd9062245f28c5ca95275d45f649781fca2e3090c28283788abb15743484a9b865a0cec54d515b86720cfc1998c18a2af090411f850d27f545368a68c45066a30328a7c7530e05453619d832d1841452e3228973058944e632882bea24f1a248ff511f833a540282ec04320b9444e3d58130816b063c0ce80b5026e04cc01d8088845b4ff411651118b820d52885c09504891b6e36d86d711e1441e29c85e4a20b1d143524c6d8a6614dc6368f848c7b041431e50f39b92508c77850f1802a08b2874c72f0e461aea80dd50321611da61a7835b0ed2406a871c733033e119a868c72921a1436e3e086b6a1a3170434450cf8dba4e8a170c2e106b543060c983a8a147267c89f509b9e1e1a5c789509983260e9a84bd34b168d423e03081fa937b26f4770502d8d120d6a291d02d0a460ef4a3050878a1e44fa841cb4b16322cdca878b30a0cf0c0c8ff504f925e0802816cedf1dd20edc6e0502b88a639aa811cc550946315a80fc5b120371b5c1aa5017a47a1a2c1aa48f791ee3b7c1d98ee891ef0ee447b4f67a02e3d9c1d98f6aa02f0ee41d68f72a01b0e542b647738ee601e27ffd4291b913ff620b91869fe33c3434e8f149fdf3b2475f83f31d893fa64cf8fe792e244fa7e2cec30d2a3b1a729ce511cb20fc47294fb3997233042598ac69f2f19941d246898d1a1a241aa449d906e1fc424e4f95848a14541534f8f8b760d6a7b8cf791ed20ebc7b84f8b877e0ecc6e1412f831e0674601812e9f0f006428e8dec9eff26b41604f5b9c063f941d88fe688bf018c22f4f4f9c063f941dd8fe89e97024405d4e939b0e3a4a7a0cf41202a0ecc8064f41875a0ee480f4f3b99063ce6a068ab09e4f1d5c4888f178f821ae274bcf0f27fe3b92749cff11fda1a547f44e8d9bda1ca461b4e7789ee147a2c6c0190ea616343814e1d8ad254d26c3cd871db1275e70e89d7205539a60f2820312e60b944dc83549c4b23fc2604ded8cda36b63a887029b4b1ca438f86b89b2736946c98a9c9b4b0cec19c8aba9b3f4e0419c833b14c93676151802a9b2f06cc3f545218f8214826cac413085d364e19f8c449b1b04b409281a29b17425c2fc4d878d2e3b726c2cda90d7a15043e047cf8f9e068a6bac0e10055224625688909ac71fc424d4bb1a4f62ec26adc09b0055354629a937a9a974ac499a44a7894e118a6a2c83f08e534f639987270d7534de04b809310d534c618d825e9a5743ac9e1855d0b3934967338ef7049a3a5a690c62527e1124e249819a9a3f0c841224acb95960d7a689c8370939343e19082469a0b1b440ab4cf984a23c42671ccd503452ec65d88b9f172e11b45cd4ab3896612945594cd582a2334e0a6802a998b2b445bb847116fd117e22f92689957025c1f54ca7865a4362630c3510226068a619cdaf0ca5300e07e810501e52df60dc80ad03451b661ee86d928ba104a584c6290a723e2a580c755096e13ca54bd4ad026d29f69358f93026128fe079827a93b309b447449d79fde0aec8168697055e3f6431d911d202e0ef4a50406180c201740d149d1877a085499f49cd98be112a4e4c03d25dd1ef63a282fb0af6475c3de869e938702540d149c1814a17c48dc49bd87d20f9c2dd849a93771a0c35f48f38792119a0c9c19311e5225e0c988968ccb064c33249138326244a0b7c19302dd18860c986208163064c05849b98326501a40bc193102d26d60c992889363064ca8a49af832633124d6c19326c9269e0c9947088d3064c234499f8326505a322c1930c89263e0c99262931b064c8e3498983263dfa4c2c193286921ae0c9886a9303064c841497f83264dba360c1930d8125ce0c9923492e3064c94945e38326178a4b6c1931865258e0c99236928b064c8a5492f8326453245bc19321b51ad60c986b48a43064c29047bf83261efa3b4c193219d1ce60c987688013064c004435b83261ce20d1c1930345058e0d4832f06b6058a398c1b322b604ca2e3c7c10d7513660c988f307491356293865f259e161a227c2c92375064e69b844f09b213541d6819289af18c49e9419392da0f4c0c944d38c624a320c9c4d309ae064c589444f89aa113c22985c7246233e22e3c4d909aa113c2298d45269e203443b85c68e4b035c07a45c79a62453c8828d51263a343a26acd251b2a25b2227c193089e13641d684d309ae25c4589444f92da35142278cf90256344c34e84d71955113e26c85291a0a0eb49a7916f1b1a201a0d0c1e701f1064e2278d3d0342134c0c9873109aa518c18484c3020604ca26cc4d90b8d003e1d98527001d13664b684d309b20f3c99745c78b8e367a33bc50f0a0e166a2e3c9731b4a24bc4b68069089e1c9426984d70e62136433b8d450d6e149c34a89450cbe32e46508b131112021c1128a3f0b8e029445b467792e625b41e9896313020c2426984d70cee25fa4c0c9731b4a1c9426984d70e62361435d869912ff32e44bac46b1955258e39284d309ae1cc44b186bb1625)))) (q (q (ReplayFast.packedGroup 6 0x1afc3428b7291db2ed499683090d7e1a0c4764fa180ee0a0c0538bb50eae11ac536868306121afa03fc07f1c35031e08188e280ff06e4063807e9c37040ca354e178da6453a6f7d3e9177537760538281050601dc476841f16064efc5bc47c38f863a325dad3c5177929b6536833d176929be3a48743178129a65d0833d14d123b62508a6f11da2de2581cb6317462c0c8de40a7814e0a0c5d8c07715c9029e31880cd014e2ec403b82831bba1ebe3d78b709bbb0a0c5d880cd1aba447403b8e031fda3f941de84251729299e533821104163cfa533cddd040a37ba053c6310eae2ec4140828300ee10940668d5d223a109c20f86271c2e029c53389849c2f475c9d44d5d9aba385c7b182111c35385e10982171bb935767f68f51042a380a24ec49d1ea23cfc1068f62893b127410982051f412ec6140828300ee473c20f8425084e033406786311aba044c09882b52962312416f8bb1204e548470b51e58e920d628f0d27d235f2eb48d78ba8a3bf041407e802aa39f0a041418077083e109421380cd0c62473a8ebcc49296244749f551cf860e357605393eb223a2d34a584cdf8406337c1038d5c814f2e0c5b08b6b1736029c5c950ffa1fe46f25b8d4bf171e0bdc5b851c79eaa400c10a8e088f471e8c0ee4c37842208146f947c38f861a0461b51b983ca07f4497c203125d46be2368ba6a3532e545d6847117512e665d08b8314d2227c5cc451786ce145a8c5cf4d02610cce60883331541423659b8b310966295a24ecf9104123fb21cac395072e127274ecf611c320854814424b84963a7278bd29d14b514660ca809b0a3118b614e83228c431aac8c5431f863e03a415343458bb61754316862b0f823c5c37a862083830d140e045ed9daa3a6c1258e6c82e7150487840838fe232aa03fc01900fe020c2f687d902e604ac090908d0d7d4636a9782c48b07160c440518b937224428bec1e7237945c614e906696a72d4c8adc4b114b5455e5908b57162a230c52f4b5396a612ac52f514da1ea2d2a878c6450ce501de317807688d311a4a0f8354a19f00e47305083806e3912345c68b0ad94036345900c85170a2c73040a783ce029a7a7c01900361c0a531ca6314a20be452a494f929e2acca068aba9e9b018c08a83a89b73425c0be42dd832a0b746dc4e2f9b2605248a64db98372423a67cce6d19f23b52166c2cd1cf933fe748824f1d7133b6281850f0ce52a6e24784c2951f12b4015800902650cd68ad8a9b151e0cd45564cc5a1a635b44cc49af84a23ae20a8cb1921b22cc203bc63100ee26bc0a84c1596324fa45984a67860a36941589162935f1d5c4d749d791ca2abc78d83bf02f926be34283050d7d054603b830902a218c4066807714ce1af2188c1cb0246002402181a300ce025401542e1955e3c6a120c21704223d3478d41518c620334140815100ee1d5c2128309225e0c44595415180ee109420f80cd0c621d5c18486bf0d7a44bc399868328fe263c2914077884a107c140863100ee054412480cf019a0904170877104920ad415d8041055e42a428193e70e523564192914d13ae3a4c2e88c9885c31dc497682b5008213748548503135d0906124911d0482047c347852328420bc415493bc8483092488e8c150a45054603b80cf0c66189c31880cd084e109420f815104820ad415482e0982b0e841d1850319d90b86124911d225604c441a892106464da42918b77162630ec86c8c828483092406780cd223a071c09a813721ea01040cf93690d9642a417082410a06141c081869106b61b4460a8ec31c462a5260acb4b1626331460a8f4e89b300541f442e187ca4bac1f34241855e0c94867859282a3092403b911d019e032c0668281084e107c27b92ed04820aa415a91a722560c9c8a086dd02a1090612492ed09ee0d3c124911d026a449487a82af0012040c8a093db227e23fc0a8c4c51dc101de066841f084a109c14080cb0c62189c31980cf02a20904472817d00ee5084692927d076a2c4a03bc07727322d2a120c3510492136417a824105c2318404a83210292090c1ad898f0a0a0b7c8d291a319cf0de429149af8a0a4df2170c351023e1a3c0d1832106b509061a88241135e16f417044d9a24a318211fcf79042e378a0a8c0cf0c4e18c40668281084e109420f815119ce08fc5a6807709b12d360fe8cff03f513667c98e2e847f26fc11f834f09b201dca1081fd0ad2423c29186c10292364c5a644d985ea36e48d384d8847f26fc841823f003201dc02381fb003a23d211fc24902062abc5a6823f16ed420e4df8db91c5f20d45a5817c9b730bd408184d989b2468a673d17d19cd2d7e5858b2705f22d7a673c22d02fa30545a544d9847e36e41de8e2e847f373c1de8f1a845b3b24730824d1d21054606786330c4e18c406580cd0502109c212841f049243c426c918d045a08fc67381510d21339e1a781cb06b61da4190831d0a8e068c09182c482a308fc1a787eb02a245c226cc2f5049213640cc834f19ce455c8d285232712468a26cc2f50492462c26c850d048600740a881fb03461fac8d293691242148c8d144d98492462c17a81fd234a46a419086d309b21fac2918921210546a617a835b272a468c291845f27d62a5c3818d9ea34b52c4720825127f236d28d1cb191662295c8cbc4b120fd462e120850d0b7a) (ReplayFast.packedGroup 6 0x9ea98fc0e5054d4bce02192f286c30d843a8866d2a854c761478285019609ea988c3d5216242526a2c80d0d2a35124d7c9af1cc13f167e28ecaa60f084471c52fba30e0f526f1d4d3220d30de61b8de2a5df17cc7984f5d9f323d72120c24111c94bb603091f2a5d736ac230c813212a11842318569274d3e461038f909c0f0eec1d68e06a5d30d4c14252dfa98607ec62481fd023a507a6edcddb077e0eec7ac911d1ff1376e6ed8e0d223a0ee47024efb8be6517a6f1cefb1bc54b763ab828ea59f18c41474b5d8b9e2d72960c6310d794af64d682a70a0e50ea959c423255310841474ad594a62b54954857b050d3f0e5618c57065e309260bd46906be32bc66442879f86305c19b8c76850b0a1403b8286a3cf18bc30e91e7051948262809036a083147c7d3c4f704bd359633692091bd931067d38f6904124102615cc430af6310253bca7716ad2b4e6158ad31aca317230acc79190e2cac6428c3b0be21852958cb37067a295a956cc8320fe30ea480d4d712024bda954ca5315aa15ec54c4c2b98562b4a7b5c52b0412155499e4f2f9e5e3daa94fc0f313454a764dc836aa537264c561510f9686301c5f281a119392abe3f8841e939f2abc4e750378a1a45444d1500f81ca16b247ecb49163a23f45a14fc78af64512797d04b206e3f1c8878f2e9f872a645554f2ba4a640647958fc3221e403a949cb7503b94a2637d86f5205949e65fd941aa4db22c412f49018a0e2402934c5b326b1499e3f8849ea3572c749f48b42a1a31cbc868491b806e46aa072c0e51235498e03b921d0bcd498640b883706b549762fd856ca49f1ccc39386be9ee3070c9234f679ece3dc2925c75929b148f62438ee09d7f24bc8fa43ef9d8a3aec1f78ebea39f473c91e524795c24e7457686a720b12e765708b9f0af62e724cbc18b132d3e3e2db83e496074dc428a94ea8927124c58146b98ea21ae24a1c01b098516de2db8f8e86ef250c2958376884b2614827417b82f617ac2124c1b86a21a144dc461d8a06306a234c61d08d12dd601c8b74a48312c455d523fa41a0daa8e7c57f239e31ca91ed1cf1645484e38b9212a4731f041b04a6994d22e0a91bc40926524e1291ad0e30fa140b61a8902ca4670a74a5752318eb210ba911c0712875487e2ec8689243b01c44d8521b8b5e441a3edc31b0fb60a9a888c2332221484634691f4a41b1434282859a9ca324448744b75806a39420a4c14916e94826394871f0d6d0fb61f69334a4071404a48933487db52441f649678a1e259a8f7cb11163a0cc45a451e9963a2d2419e8a5a981b0cf460651e7803251648ebc70b085d10963a8842495a72a4c5648331154129860c8816c8c431ac4310493992722b4c2bf8a60a39f15f42bc8b24a38b140ca29511183ee0d5287fc51525d110ee21d87849b17494c73649658a524c7c1ba47bd8cfa1ef2477c21512c9213619c91fc8fb3063c47746d98842544236bc0190fb1187e30f8d8a8ca300644264317896a0c5a152c6d70549180630086d8863f00e494d40e38ca20c7a031c06301c5415e242850507d60094283844c8bb7176c2ea801906a924be0f2892e838703342ad408d83860232813c745238917263a285c89e6312c47984589842e1622224c0eb08910c5e19b8316931306cc92345af8b5e26220f1c20f03c51c5600c871497834a2c5e08ac2971329d45c74a6d94da2e2280bc7810f6d177600c85dc981330245fb82fb18b5244e04889129fe70c0c8754fed803a43b2405d143093d1e6e9f0879a8ba7202c2e94fa1876a3fca270cb4709c22c7269ec521003634f27bbc0830345246e07481a2854b0a94192482f8b161d5c417891a8bef17dc65c4ddd94ae2cdc19e8b189b8b2aac17d8a82984303f40994b0d822a49ec399846894a72c345294bf5835250b49cf867916092c36586833d065e2c5a529ca6514a629525e0c4b519752ef6151832282c72ad46498c3f183a1d240b14bb58e1222a42604bb1aa2e30ea5c0d0711eee415c9818e3696fb0cbc61045dd8bba44423e2c7c5229d2dee6e283f11b9d2dd604a824696e754645954b6589b62c4c4bac47112e92c0e4b8881694e32a1419e8bf494df12bc2588aac861f1d0418784e8932312bc62e48ed973e2e0c17c8b6a8fa3405c1ad47c38ea61b4c8a78707055a10d48a047afa9e606e40308b7d21d91dc63a98706884f2e6c9f48b82884b1f0486d86f506b5107e04b83e68507191c1624281a7662ea203bc2831762109c03b40a783520d7a03fc33716e901de1418077170e109453787c300fe029c141807700e20a0420f8b9b16ce29c45dd86c103520bf43a4857f0cea3ed220fca6f00fe0a0c03b80cd27d20bd43d74281884a29bc03f81b900ee0a0c00c8281083e040c4c8877116e223b49f48b6517762dbc5d2857f03ce00843e891bc94df01fc1418077084a46a23e1c07f014e0a0c03b87c316e62ed403b828314de029c53a82fd03620d7c3fc90fd265a0a046ee841f06062c0a5b9c07f0372029c03b828300322644081877116e24fa45de8331234e2dea3e1c07f014e0a0c03b87c3176a29d4238842514d129d653a833d17812d861978b808f8700640dc8991020622f4098407f8c62006403f83090f8523b65cd8b6116d62e4c86981e721fd01fe3ab80a700ee0a0c212807f14d23e8447682f505ee)) (q (ReplayFast.packedGroup 6 0x3bc892828504f60dc46ae8ae915da293c56f8ae108e243641978b6702cd3576a8d8e9a86e30dc484a89cf19fe44744f6c523152920a60f98135224a20a435e82b30d7a46c46d48683249a44bc1939135093e2492414c573050a09b413081f3011e04d4077882921d645e462f872916960abc67c8ae102ce453c8d88e969053023c1b881f3011e08b488e951b260d202e22f84128ae7105c0ec416795d2293c56f8aef067a059a0ecc07703e62e9c047813503b21af469c912f0eae36a415d89850d0615cc1208829131e202a120c1f31a720d1409a824113ab09ec142457383b207cc6d486830d0204d435e807713aa06cc09b81110ae610aa4eac1d900ee10ac09a81f30d7a36a4341924d0d0244bc892857309ee007424f86bd236236a4341924d098226f22b9d1b1253d076609a810303e60d140478135050a17fc0ec827b0ae6447415793112a36508474d86879c462b822b9c1d9011e01dc4e78ae915da27ac5718a4f192e36e20ecc28504c207cc047813504da1a1c0ec911d055e45e4a8d930706e10766343828504da09840f9808f102e317c9ab8b4b19f22bb4570939d13aa4164716905b1f5e14c40188573282a076240bc22d06e11a1e31982850bfe07cc5d3808f026a449427b8687223a0f5407e89ed1aba0d6c40b912c8d0f18cc142826d09ee17fc03b8345011e44943438c6118be06943128ae915da27ac5718a4f1b731d1c05284b121251a1e0f9808f15ca2e9c1a28135224a189408a810501fa1a1c1ad8467225a0f1440bd23d102d1a1e39486871aba019c1ea85ad23620afa6aec3c508b62b6e7128ee086e32ba45768adf15b60dc45704aeba7220542536c11524fa507c10041f383e618c45368539051e4f3c1109411068a35fc14241f3811e2b9409a81f32682273a405cb2b02fa23941da8d248473072c11c863c83e744945d392cf037235740f98ca70c6229b46468221026a0d140e5880b0826026431e480b8c6210a40f9c135020629b45d3858f0b2a449409a808f0c6235749678419079a0a1413885b908ae13dc0e5880b03e614845ae8ae883e7325c27b81cb101614845ae8aeb15c62bbc2f881f296bb367c5ae8eda9017145440589248b73072c2dc891088d72d0c2358b3e9abb18c408a90c7051d2e9e0c8819f026d20a65748adb15ce27ac570882915c52d9e9dd8adc94db04d49a0856f068a023c3188967299e0a141478221218e044c08a941114da09ec2fc8db915d22bb456f8adb15ce06c417c931694db18c414790c7022a167c0478419079a378c27b89eda12e147a312d09719f10d160c791b485e727b44fd422d99f226bc5b98df4816b0e5c033408f811e0bcc9748135224a0a1405a86bd1a7244bc15d8dd904da031c1168d5d06522ddc1a2828f04421ebc21287511f910d166ae8019068a0cd45d3422d850a02d409a808f0d7a0aec6ec826d238e44bc69c82f325d24494116828f0442431c1598425022a0cac3a88d5d066a2ddc5b3846b14d908b614280b5026a023c35e82bb1bb209b40f2912f1a720bcc89287571b52261434182b3065608b43128ba79b521a0c8e38d5d16ce11ac5d340b5a5d244949b780b48c4b2e0c5cd8b6b172e0bdc950885a816b023c1798ddb016a01dc646931c816b0a1414780b50c49376e97482f3050a0064892826f04e24b3c03b8221218e06e408a8ca7026a18f404c90808c4b189413d4ca78abe426245fc74b117d3236874853b27e1023e64682f3026a4494142808f04da376c88e82bb055e01040818323059e42a471c91ff216235646d58ca723523b0c71192f0994f0cd49f58e931626307c6218ca7192538e61798e3916e2406e8d48ec29c7304d46ed808f00820b3c142826d181233fa6edd12525d2023c6ed8e3900ee47143d74e3990fa376e64691c705e646a4142808f04da3234116408f991a0bcc09a91251c72376404782af020645e48d48c0921f2376c6c9914116ed32360f782f3826a323480d86bd05763764120828f279e08848d890fa84831af417991b10481406e9b892e9026a449480d8221218e1ebc0898503236643ea80dd371191a04d4147862f203644741579310a0370a149b8937503ee32348e3828f04ea09b4974822d0c66406c1e291e0a037072409a82412622406c347881324c20acc2a65375851e18bc6469371050a09b41168b7126cb4d946de5371991a4cf29b7c56126dd32366468561224a4ba49b7c7af259d4d9e1e380669b6f36dca8e4c8d826a4d04a3e8c8ca6cb3b1c10a8e60a6c751f44d7536195d24fa456f51c98c121c2c05c91c8a6bb30dca4f535798be0e849b4856705e135fe6bf93dd04f54c1e7888e97260d4d36176806305d54c1ea418f0f1d0e37242e781e29c73525c6f9ce39260e37ca881c60922054d2e34183a6a6234c441204e39841a082c71c5307842e082c7dd4e9b9d363c441278ed4a38f471c11fc23f04264c1a881c0b904f51a3662f819d22061a34178533fa44e0d5299ed48b29113ff6136828484833ff41ea422d848208b294fc3d5082e0ea211dc23b253d4b1613692c4a6770d6c3328690a65f1a241764fa384160ed41dd8fa2a6534f9c3e54db7840a08446db4075806601d2992c5290a5e40222dcc5b90b7a1efa4e6c9cd25f14c8e7638ecb1b7a3aec7528695270d33fe67f8ec8935f26bc7645321832e) (q (ReplayFast.packedGroup 6 0x1a1e394856c8ba72c749968b42847f36846ce8324837b368419282a3065200ac0ca819700cd04262e981090c6201dc00c808f04fe4b7c6248687105206f47118a950226424409a80fd176604dc89f81bb165608fc0f082af0576449c215850d0c020cac260894f102e38da470d3bb1e41205e10b9070837b20a43188109011e09fc34385d303ca080c8928345102e06f2414cec30c620424047827f189230d434392df0ba607941019125068a2c4c40bc1bb18c2423a387cff91c0a08547a946878eae34e489789852371174e0848631011e0f54272c27f1891078e2e990031c120ef47fa41098c6201dc047827f03c61d5c92786bd225e1afc341813505760acc6ec84e50842106c0dd898f026e04243438e23026a449408187570c621afc340912f0032023ca898f271aca49bc52994128d0f2c6457989f3165a0d1c0d680a3099e1a1a272c6310d7a1d5c35f8683026a49348928681225e493c272870f102e388c4c784092132127c0d98924902f05446b281031bb91c3e31886bd026a0aec047841720811a1e343810314ad1a1e3cc813f027a2cbca488b0e89cb0b3c92683d5082e4a7c00e8193036626f46b284c883c718c40f1842109ca44941a281bb18c2138660484e089cb3b0c2e9933d1655078e31880770d0e04d440b84e508561c3c8bc88291c460abc0f148298812147a387ce97152913963438631102e37cc04780c7026a09fc03b841709ca45e4157904089cb37d4179915b192e139484e870e902f205c84b8c5f09c1205e09a8dd9055e45e4604470faa7e4a940518af48d0f18c47619125068a2e9c99e90971b2e18f652d8b1d232e2d0a2e9c5d31ff20efc70245d387720eec706446b83c21532195c0190a3a45aa167c46b165508de11b8354850f0afc6b082c6847b381c7d08e04845b14bc2e9837483c730dc59541bdaa363024a618b651dfe0bf465c40ad95320a1a047c08f03c602b43ac823d0c7902b619586870b3e078c116808f25d20a3c14281bd015a22cc8928135026e318416785e70eaa2384a0493690df2260438742cf80820b3a195c62f03c71a1c0f182399f2604d20f1c239045a023c9749125026a0d140dd8c6103c61d6419541e3868a449404781bb18c208b40f1857796e251b20f1c1e3051e023c0dd8137116615dc11c822d083a4da461a8b9d1d8d1c3e6ec8f7115c22bb42378ae68bcb15f45df4577811e108c14781e3811e08e43ad822d25d2449409a8345037631840f1832b8d7a44bc15d89811bb22b920f1c08f045a08e421081bb068a44946308137083622cc9b481e3152a1c3c71141e3811e08b411c842103760d148928c61026e106c4599369050a098403b860d1b7a30d45708b9f140a2e0c5b58b970e9206b4763835f0aee078c95042398d0e4bf4047832b0eb208b43438631241a0a3c64681bd083a032ca048239275e449409a8c6104424d04a088db715c908e63ac92e909ee0fa41f2931d003a122c212422d8472023c11687590bca18f635e862f051e502438085e68bcb023c11c823d8a7218ac1478423241a179211cc239045a1af409a924f011e06ec3ac924b224a44bc4c0813702221afc34083451a720064142827b0c7a08f448847e586021f940ed42398d0e08b404786310cee32341a291250376318409b811128222e9c09a800926825104142931d26c6205c11c82a7057d205e3df86f71c362d72343d2b3011d15ce243835a86e316f436f422da24a2e9c04781bb068a068c0888c6111660a141b8828f045a179c494875509e61be48278d7f0a061a44931422d811e0dc41478345037644945d381a3256622cc20e93690656318409a822d152a3e4c291422d811e0dc4147841d04590dc604792b3026a3e4c047862f224a2e9c0dd834503464acc459841b26d20cac630813513da26bc61a82af05764c8c761432b811e4acc0f7422d99fe26bc27b911d275d059e6d584dc811f0a140b390c7021e044c0dc8221045a023c5d38345026a0cac1b885070a8a041415f918f201d0dc60b38077011e2e9c1a291251afe179428687ae8657059c8638113044201dc116808f174e0d1437d86f50a82413c6bf422d811e059c03b85e682cf059c14741f38d1207660fb90ea82cf18bc047c0c703e6076469c822d026a1af41598221057644bc0b38ba7011e4494193832b263a10943a88a53139e2ba45278adf240e2bba195d125026a07cc0ec86bd045a0acc8978327218e04549269135093e0cac3a884c10e0d0cae0479125026a07cc0ec86bd056644bc1938a5316862c744d48a5a845b059c14741d982ce07cc5d3808f026a449411681d9051e2fec86381b9263a044c3d790950a0610648a6832b02ee1a1a195c08f1ab90766116816703e6023c09a828f0442431c0dc8115065607648a68d5d248d07660ec89cf15c90cae8c39279263909067a683d4845b00640b38ba7068a023c09a9125045a0a3c5fd8221218e06e420c8113022a205c02090a90c7a140c04c9099082508b60b381f3011e09041478957050a431c0dc8261022604549b4914d248e08b488e93068483059c0f9808f026a0a3c863811503b2189457241d9a23a010485483d50a063d320b3c0c703e6023c09a91251052059c35e912f04820aec159832b2362273c5278adf15c22b7419793ea82cf15cc41481d90bfa07cc1a2808f026a) (ReplayFast.packedGroup 6 0x31545e58c112792311a0dbc90d0be617c45ee40a983fe09a439a825904ba2fdc146835305ba18742d783d5015206dc20a8103231502a61468353003215c42c2909501523d1216ecbf7051a0d4c0ff82690e6a006412c85df0bb21be437f90bd08d225fc4a386ad05b911a61ea84690ae12fde0ff8735124110065e58bf70342311a0ffc2690e6a096412e85c30802132426384ed084610546d7828d15a60d4c23385af1aba0f54a5881ff230d100613482f50df21bfc200828d06a630f44bf8309128d30f617a826908020a341a986ff0df217642ef84a10e6a006412c825d07aa05ec234866510c60a94305c60b2962230a305d1451186156c9fc94c50c15278651389e1065e286a200c4a1003209642e1827d0846106456784c10c7a36bc6db907f18b22a845e58bf7188e1d2c0d58c3d0342100493f4a49944e292419e89e085bb0b742b84acf86a2177c90f4981994a10b22b9c2071bf915c66c9828c897b30c4637832f159d02a626484bf02d602a216ec1e5040648744d88275051902be0f282030606425405784ef097a187410081fd00ba018413e827524d20b7225ec4ed09de42540f282030bb21be425e8c8d130209f413a827326b20b76209842c815f0794101843304fa07f416e8569015d02a605481a2815f10cc21480cf015e487425f4393872610442048d5a83ff425416f846103fe15ca234d09503fe40b2054c0a901fe0a32233cc5d197e328c4838a4884d34434134825908d2376c3aa87050ae213cca04872b08cd376e94887590d5a13cc0c8929c8c2b4fac30a446984d21cd400c825904ba11a4155804703760c0c47a84f30262009484287550d960a9c28392f688d309a439a825904ba09242e182c5064a06eca208303020a03f427987230eaa2b4c23493eb0c2a0a3451f909507aa376a30ac41d08461852233c18f08cd0c9619283230e3e37ce0c584f29bb7322425a8ab09abb2c745a28a5b205e27da652c41d1847440c1464abd947e0a32475caa1158a2af44758ac08c33321461d8ab10be618625e3ce9d1ec2483c8094b7d96fa31125b9cd5d0519119e13d828c84d3119c39a825905ea0c0c184910d04d20aac619912b178209642e191370f5a54245b94269a21a0c2423382f5178209642e1917b16e654248ad86d10e0a1c8461184b104d10e465e3946884d32a845628ac712623e34134927b15620e4455e4c2389624fa45504b7398ae32dc5a18cb91f8647942bd8bc6933b26748824abf9e2e2d0a495d509253512962528c808f2336ac71144678e6a096412e824906060c24886846908ce0aac61992c922561e445698ddb06523c34394912d125624c419e8b728f23443400c82590bbe176489b87ad228a3f0c6578f0d08da35846528abf18a6308c3c894f69ac3045423287211ac1119e124825d0e6a11a4886830904b20bd42338ad31bb6193c1928729225a3c3483f8b7398b611b4629446784ba0b14124873508d24434184801904b2177c2ec917b228a3f0c786846d08ce2afc629832f1845119e091830906060bd42338b7322d244f46f1cde50c792dce18493d31bca2dca6edcc5715860cf465d4469a04a38647b090130776494a233c1e5212a080c233872108d1193e6d78653064a0c8c32793aa9b8b15ec30b4db980320a9419185eb264136de62b8fc3196e40d464e4d9d851a35742174d97978237926c9d103085d362e7b78e2b040e3eb26b0c7290e5e1f4268fd19303f532b62fb8b12931703ac4c549019bd63e0c1078f488e6b1cd468f812d12021c0437d84f292031cd418492548e6b04ac68f825904ba1cd416280cd060604b4850828d06a610b405c8d5d01ca535c5808900978f472c30b4735825a04ac68f801904b2097412483ab010a020404386d706060c24162828d1866098420a8cad0dc21d5458091610df2478c25088b7047e4a345e388c30aca494c73191450c16494c39a86951e5d32b668f808702560964181825d051a0984096808501021b5c1d58125049218748a88cad1ac22b4c7958e629ac300649b5823f098e1c7c2794c41a3b22682305c60b0d2a39c25e3cd8b1ed24114620903b16ea48ba2d7c5af06d52c5e5e38b1703ce2fca655c7290e5e1ccc3e849758b6632aa2fbc9750bed347e68f80cd0865357688190950e15347e00c83c9019a0a340928085025a02041a9842f1a3e1c2a619cc3325f1347e2d9840d1eed32b62d990cd016225f2495ccad125632ea141c6530506113218ec099063a091a50fcdb5042e39c24f3ca1f065e279a682c29d22e21ca41924c8d83fa24bc36981e5040607f40fd908f125e007400f8d04986f446c6e04bfb812a347a4aac5bd063a25544d64a8b906e127a531ca631b8a0bf417b8a8a977f3c041f88ee8965b1a6434e8f1c821318bc084442b80ee10aa4b1c2850c4e09ea11bc963046e2cb25cfc53f058d2e5e2e8866096e30f742604b6b8a3a1c0a033c4ad00cd2d9e34490ea925b2c646ee908d12592d961a790a32409270e04889c296bb04bc13d4b2d92c64cfa461ca5b168e2c444618b1c95eb3a5c57a8dcd0772370257ac3bb077e3ba2534cd9314d1293e340934a93db10340d14371863a0dc21cec11d073926f689c8286931f1024770439d816e0e7228cc19d0a31253e04981a2925325cc32282c0924b3aec414cec907ea3b1240bd0891d99)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a23edc0950fb5362603b92229aeb0f2491b490f849e243a646c05d19190c762df831c93771d644dd4d6789423b820e6c1cd1ae90c4609583109abb073473449698a6625a2423c019108d356e3a88f4e9a2702943cc4cefa03e49da549c24b1ffa3792125c24b1cdd23ae1968a92805300a470c4519a59232820bdc17b051d0bbe28c82ee8bf300642fc88ea995725541ad4ca1a2560f5441a90c098e71d5425b89aa929f25d44a794d68497092c76b417b81ba05ec0d980c7285e040c01e80810dad30ce66493e918e526a604280810055241e3908caa91d710bc150c3c7082505ee12e817a847f45145638c5b135232e20bdc23f02f60a8416348a7896244ea150c23f114e0a840bd82bf053a241c47549d39ea2494c7f2490793a6229a475c4c917822b4c7f542a1851a08fc0bd82bf114e0a84070801911d6150c02185eb01e6241c30e875d0bc2096473489a291d723ac45349078bbe218c2f581f704b228fa475c23f02f60afc14e82490756274c94884c913022f045698f61042623aa0f9c5d90bbe07cc43148a7851a4c14270823f02f6092445390ff25221324143936b125640047ab8ff7261a4012453d30509c208fc0bd82bf07561b8412c8c33114d240e304842e918706bc9e548a79cc23b2c75d89031d811be61ea84150751119e7798f151cde359c6e5425ba00e400434a9004847f037411f801908ce0b1c0f0825b25ee2882233c019047e187494880dd11861c9c67780850102170c07e802b210a1be420a8ad31d26241c2338ca118b6229c6144cef826a4c14658c1bb082a0902461d15d082a08fc94881bb04ba037487f861d00320b1c6cd9305020a03f4263824101021be63f8886b01e60a32120c241026d0bc697b86ca847f177c06e91610eaa176425b841507ca1be4250801904b2097451081050d96466404083d3047e0a341a982f1209e138414588c297ef0bf417d8a109443459c09a80850d950bc60898689205a09d417849d381ba177c2ec80190d12096412e942510c60a342f581f713a60bc240ac4b517ed03760bd80dd01524c1445e881519492776a2189dd14420cbc4f440dd81ba31ae8f880a88c17069c89840dd851a0c0c054860b02f6096412e85430bc243fc635922701ba06540cb82ab206e3292635c3030a861b24382c0170086511230acc6b19622ab2305c17b0eaa096412e80a90a8646cc36482c5002e182c30a8705231e3d14146827b031e13ca305c0a90a8646cc364803f04b20f346778d1304ba02a42a191b302f61be425086c9007e004c3aa83032592413c3054d13a25644da0bdc433015205ec6c483c5085e1c2c146409b828e026a0bdc17b05191f46873880082f70d4c2ec825904ba00640548543085e0f341e285710c1205ec38587d10ae220542a193051e8a0b14895913725f21eb4364801507d51f462a1930513620b7c3e84cef8a8600642ec87510a7a436a663c059126d30f661e84329143425438588a098d712ac25a8c6a996312a455247d183ca080c37c86ff136224bc8a587d10d2132960dd8130994706ec41a4c9b878a49f2646c27903f530f61e28d9493cf279c51845a59e8216948084c2fa3aa104a5e6c05b07922f32326c5670c99309e642857b190d30467ee83b11fbd303680c90210762387a5fbc4ab198d03fe07f899c80cf019c0154bf38e2e30ba5bec1ab09d52b3e1559490951b2fcc5fe832f151912962528c88948343fc30e854128b250ec20946218c3a188492a42698dea1bec334826893db450c953850f1a2526760cb818f02d9241e64d8a4118aa241c658498196922d0c58e921714b5251e2bc899c922b24545be8c0d06160cdc48a493b9c86081c7e0490d842a08246fd49099ec63d7c34a8f6491d73d8c929901491bb105497d48db8412374a450cc4903f638ec02e84128e6b07ec3e59192804f009c8c6468b8166236a30ccf9b040e384a30ac72311b916be5f7853503ba4b6c49d439b81ca26b2192c6cb026102a618480a8854b46548f140a987360eac2cf80a90c320ab439a8259057205d415293eb064a185456942a581520ae41cd87350756167c9f5861902ea150412c82a50ce644a456942a58756167c0ff85410032176437a86690df60a9443180710cca1f442fb8e22873702a42d7839a8c331c0492a46158032096438086f50cd21bec4319409125e26022d7d25508d31c048b0439b81520ae439a82f508d249542cf8541003209742ec86f50cd21bec1528863019e01c4497928907362c4c2ad8c1488d302a492a82b90e6a006437a86690df6218c964897f0cca0f521cdc54100321c0433486fb054a488c214817510c609f4646839b0d150a9600c82590dea19a437d857104d324bc43141ff9a3634cc1dd83b919dd06f69ac89ec836f42f4217416982d605a40d140af9be2082471340a984d202a40db828d04b210b40579102836f02a49e9827d015209a439a82590b860bd40db8921098e36bc56993eb0c322f520dbc27d015209a425087350032096412e85c305ea177c2ec86f90dfe01c456790db015e2484234841d096e185400c82f5037a06dc1a782a50fa24cea0dbc1ff114223ac0d4832f036e309a0dec01905ea48d42d7917b037a0aac02345af83fe22848a2861911d6388c48481a9036d11a625084c10c7a36bca58855b1f860b7683f8bb083ff) (ReplayFast.packedGroup 6 0x255c04a88ac873b3b8428f84c1091235e48d7432580ee0c24a698967299e486c0dc8835026244ac7f387ab073a011c47a8325021e0a145a98071147e0f942649282873b325c3c9424b8832108c04382f5037201dc1ea8303212a032c142839f073a048c0d1824b0bce35fc0388505012a09140aa84c11256378a125c0fd020a0a14130814307aa0c0c84a830905ea092c04a802b072e0e5426ccae7235e070a1cacaed0c49092e15c854d01fa0414155828504c2050c1ea8303212a0c241d582f51b7228fc4d189cf19861cbc3958b4f11021954377898b235e2b4c1ca824a873b0a14130814307aa20d4098912b1942011c08781110a1e47142b1802b1fce0e721cfc2b5106a44ac650850f09b247147f38ada873b4c74192c09915b5021e0668077010e4f4c181830901520bd40dc827d064a032c3e582ab02460ae408280fd0032097c0d1809500560e749018ee1083a13b41cf81fd1c7615a455b439f81562c141cf8b6b098e055457a8baf922a2fd2582c3a12816159c55b439d975e480c450839d160a1c246568c26960b128458247cb80ee02a4043832527a606e413e8303049204c48958047211e006412f84ad01322bd433580bd178e494ca8e432580ee4f4c18480a9056e0aa412b832509ce2efa192c07709ce3b62043c3030832108c0438077015209240dc827d064a032c00c825f09ee343c155800902460ae408281a3012a00ac61987cb078e02aa619c3ab1a3e3b8405e84c90dc230ca687c835026244ac0878adb0896333c1624325837209f4181830905ea071c0ef82b5106a095c19283d7126318f4887840127d241fc258893099e7006447a4c33827230cca8e85af118d325e00a83e915b52dae00c854d16d52e765ce8b9496a7048c5a94c0da35e2e025e3cb331cfd2dee0278032966754748628af396f637023eec40716550ec65988a5715e62ccc0a88c970be63bec7988ddd0b8615bc746419b8426084471340978816025c5e3819a804730341d880231eb6082c1658e150fba384a672cbff05ee30ea66dc48f09812ade04a819b0b7a343a53bd1cf15d629da49cc93914ae2ae42bd8ab699af01dc6354c279b2e46aa45fcc83190a2ac445f8c8087633f3c6ff83b11fa10b0e22582c28a27144c285859a89cf3edc2738c2691bf2c649c88a571652237c5994b9d973a30ec6428ab118f20ce481a46fb8dea1bec99d4c6da45a05dc15f4b3f98762ffc5589473190d101e59f8b47168a101c59c413998da04e2014d01d205200a47b04cc3a12a01c20bbc54702ed32be04b83e8978f12541f54baf80ee10a25cecb950b9e3212038c07700e24c72213c8ed084d2d4e02386ca86370254072831b1f292c8e0aa8500900b039418d89ac8ddf09ec0388baf0dde20124dfc11119ca0e9c28986ca8a4b41f4292904b0a5a4122292c5250a4e41323bacf611f3e404c3ba8e18886f2ddc8a08a6880eb346c699887107760d22019c075006610da0becd2502fa0eb44df4af19bbe3e8c9f24a7995f2455452a8af125de2c8a353cb3114f2324a2f2cd9b173a1a9c2f2424ba9622d4c1258bc69923123420f4b0580ee147c5aa8b05169530cea8e8e79218a36ea1a4ccdb19e60d2466b4c2b9b5609ec881940a97eb3b4476d47678a661d9a5dfcf1b1d3e3c744878eb296af3ba478d83f51e292d565df8f1a95af43448334a758d3a41ca19dca7506760ce456b4b258d6a167a582cb5720fe330a57cca5f15f22c846648b5495d72c149f48b568cb315e432c485590aa2bac9d88c9727d22c7c59291cf262d2d5e8e78c2a960b29e45828c3294f315fc2bd8c9090ab2bac42a8b57195e29e242acaeb16ae325c9d091cf10aa2c925abcb5714be2c845aa857917e934f600c93db226e49c430e835494ef4fa453b4aed939e4b148d24ae795da2b9c69e93609b372bb43538ae09b2b150c7a14d3d88da2ba2451cf8b11460ed47218dd71c6a379a451d06320a63ccc4518f7299df41a483b8f3511463de2669cfeb15aa4012664c5f321dd330e5a58cc30af62c12661cc91198611bc6644b058afa324a46fc1a911bd266630793ac90ab13ac98b8855160a22544cc46878e061a1c5b544d98a06143426c90a89963264462b4c1b8842179a510c0dd10f9220608184c88ca303742f346218f524cca2fcc08111e9176634282ee84d309a46d84571864621cc6694469a12e201213ccf0f1b92085473641f3a25611f20bdc2791e9503760bd80dd03e618bc2a0825901520a3492a93050d9200fc8fb81c90ca209ea0f9c0dd02f618bc35586b300320a341a9948f0c4103760bd862f01b9063e0c7819d180604ca0bdc62f0bae07cc12c817b24aa072423485708baf150c98286c9010a04d20f9c1f30032175c146835304b217642a0866d29261874a1d92f70b6236743df8a211962300c81b45d98032175c146835304ba096416382bf0d7a43a407e85390b1e33bc2908c1b1b3907ce00c85d7051a4f0c0fa8273176607cc9ea868520ce09742ec82b31101176621782c70d7a04140e685f907c20daa290c5d90a4133be2d98d3d25ed306e2f0875918364af46d7922719de131c6f94d938eb21afa47ed1ef11f936161e98134910304d41e491e68baf175c40ac62b1b09161e440852b2655002e3bb800b00f1075e29581d70b0d03fe00c80fe84d312c440a41c98392)) (q (ReplayFast.packedGroup 6 0x4e404a859f0d26346c4388203069201d45bd409580ee06e4011819f00e24b2409b92d1152e02a412487330756108c1e3927b259206e40cf8137056a346c43882ab1a66080c05e8139012a1a4c5bd8348812b0ad4396834f0e4e425c0438cde80e30334011819f037204dc964807119ae3e4c0cf8a9703fe1cb41a787270e06245468a407180e206e4011819f026e4b2415a8249040601dc05e83ab078a02a43b6825f266e2cca038c023259201c47c981b90046067c09b807119ae4b2415a872d069e1c9c0ff82b904be1c0c99b8bae80e306e4011819f026e4b2415a820303ca1cb41a7872707aa01c498291b12962021e3818ad280e31ccc93d92c91a66108c1ea909723624b1a011c0cd004500a636987550e05008e014808f037200a409b811321ea449409a8345044201dc03880870ade19dc90692f3194e50442cf8fe7020a144c39b8023083a510404a811904b214e491f8d3d0e020a1a08cc27d026a04649ae81c30cda0acc12f887307da2ebc11e8fa315e5070e6f4935d00ee115c6f68d8115e208f208cc27d026a046433682b304be21cc1f680aa823309f4349824900ee115c09c8da11bda294c5958ddf17de43cc11e81dd0f4a1f9c1808a5b15ee33245a24095857607843e092ae804704d4082807704420d140dc81370226504413e83130e6e0c4c2cf92f3241a15bc2148605082602641ef802304be14e491c923e80471a4c07782af057645cc439836115a622fc0118118810f01c40148087083a06e487a8137026a0414110810f022601dc13e81fb012a070c12c80190d96478c2d98b011b5e524c87f8286838707ec6ec8135020a1f7435e9441225e35941598ccf098e006412f920324cd025615d86bd267a1f72043c02900e204d47c98029037201c403b8087044206e409b90f5022609f40fd8dd9059e04d4082824900ee02f421480190e6e070c12c89bf0d96388c1ef83b10129070e12f80990a3d021e09a8105026e044c0e382af057645cc12b873710e61b2c35e842907be24ac260870909c2334a038c029084610640388087079a04d408281b9026e044c1109411075643d4892807704fa070c2c7859500321cdc11a82590c3e1484178423580320d8412f84c909ee08d44f6849912562b4c3ba41c3837209f409a8105068a04dc08990f5224a01dca6789671fce15740e182592522187c4d882a50d95070e12f84f715b5046653c915b15f1021e0388419084600a41108345037204dc124811321ea449409a80bd010e175c1e291b304fa141ca8981fb1fce02547d388fe810f04d411081b9026e044c87a912500ee43ec12083d5138e3764281850d0a1e159c13e80870d7a518c89782b329260c9c12f93350157294c5fa4087a12e410412c85e11a7a1bec14340718832108c01481b9026e044c87a813500ee071c15782bb00821cdc8b9887304fa095c36583d7010e15bc0388361015610045e0910f01972b4c8aa40ab94a629e49458af880e30f5c0384087826e044c87a86bd00e313844984029810e14f40668087005206e453e83790a0616141c08de100ee0bd40438369005206e453e811500e210741848325080e237a038c087005206e453e8369022a0de40ca85030b0a044c8f88f9307020bd403b830903860e541d34029810e0f14211836907020bd40dc8077017a032c184839d02464c148d981a30a0e01c44ab89cf0156118493d8449275635645698281005102ae4e791af04f22b9a038c1b90246010c14291b30a16141c0d1830306120bd403b831101564c7403887f10e5e04621cec3090196021c1e2841908460da41c082f5037201dc05e883522560e744ab87af0a06143428791c50d923f9c00a83e911fe24ac2608c0d1cde3c5447282150c790e7604380cb03720bd41c0836908460c241818285106a01dc03884d91b2a0e52038c07700e2179c2648395235e1bba1b4c08703720da40ca8a7d06d244ac0cb8303010e0e040dc83c5260a46cc281827d03fa0c4412f436986060c24124808707020bd40dc80bd01961fac0d1810f0222048c13e81fb073e109c20e947f06d2249c162844b0739109e184808707020bd40dc807703860e9ea3f8379058a140c2259099114629dc67741c3a3462c4c0e1439f84920e0405e842308320f141cf8547199e1b2400a809511fe13dc418825e812b24ac2608094873f0f1420c842304920e0403b80bd058a112c1cf854304b236243648d3d002a1c144d6883121fe1bfc47f892b012b379404a439f8896097c27b88ff125613043848de508d10e761ce88a31eea33bc719930320a10e766f08b2a812b425c5c04087819a01dc04a93d3010d0c962f28b87175629ac5d181a912b1058e93a84491af1021e04a8163083a021c57a82f500ee2e720b1c30902c5092e33283a682c7032c0dc8087012a092c192812303460c0c07782f515ea468c1cf8163073a320a0b1d1a923462a4c16e84c102aa058a1cfc077084e17b44ab81c2864b0bd40dc88350262044ca358324873b12c4558432580ee0c941ce85f70f22070a1cecb1304f1092e04a8087037201dc125841d05ea2bd45ce424b856a04c4089912b106a51ac17a82a915ea092a192d09710a9092e8d18b13086e2bac59f4095810e06e403b84230832092c1e3921b0612533ca6980cb064a0ad4091810501fa068c657839d139e) (q (ReplayFast.packedGroup 6 0x2340288dcc811b051477a8f0f011a0f5c94791b31f26373428283ab006207743cf82230ec20e2c864838f07fe13ec27b83e91d3e022c07c8228811b11442298f0929ce450a006cf0f01a6051477a928f1b9a014401a8531039e170c1da800d10361de43d488791bc2077412489d905c1003629880d3028a3bd49478dcd00a20ed401a81cf0b8602342a784fd0ab23a24006838b08a2114c784844b1d66035c10887d305320b2407a87890f4a07f40ee826d05c108463c292fe801b051477a8559006a073c1eb83ff070e13dc17080f9244213dc74f81451dea156474484fd0a9e13ec111882d0452003404583e907ce141428a847b0d920de42208013002e3c241008c9b227d02361da8051006a0d9429881cf1a7e350c2e181bf071e0ffc228845308aa13dc78482e11d3e112c2d48eb301ae077479e879f0f4e0294046878b0f32069c07841bf80a20ed41c640d39282034c06ac2511db1034e78083f11dd225544a08531037e169c1b380d31cae3e4c8d891b3251e0eac1e28f1d0a06141c6e68ef5006201441088ec701aa1e7c3d282230fa621dc1558eb30c76217c2ac8e891db21bac6bb94b31d3e3c248a18c9b04da07f206ad0bf1db1034e6a081cf1e1e034c78e878f28fe4a3c009801707560f146e68ef500a20c9467493f91d8e035421d8f0881ab51fc2a38647199e52e464d8487209e13b437e94950d621d72069cd3f1a862064249879f0f4e3c243b2878b1082034c9478dcd2196000400680d501ae3acc225865308a211ec1ed83ff124e11d479e81af1a25249e1d583b5124e3bd2005c0351aa24b9400587a692ab3c041f98f14928f035c31d92f492833c041f8893d1dd11eee06b863b0f7510ee06c802f08a610ec07a493d870239c2419c4ed0dfa13223d5c627086510fe2968639087e20cc41687a9110e2e5c40c44938f4e00d46c141998332124a30fc0190f55072e0e5861e924314a4638458581721612451c71f12411c1606687048fb70f244514437856e10da290c72f0a410e7e1b9839e82f702cc9c5414d829a2ef202ec05d02f512a607487da87970f2c25448c38362008c4614937a1a6305a177d3e105dd24c6a668a40846f006411b44938316124a490c72b12a9245e0e5911091ff008c4f540338a5e29cc019455d8aba306a47ac2590a2523965338bf0874b119423185670749237e46f87470e9230fa46fcc930e9e310a45fd1df058d22b68978d390b81228e20493849103033406e421184220c9243ec6b5011d21ce4898245010204b40928ce290e321c425a84af156921c69208c948b0f15542c34855a162357462f47339b56440c8c48c2a85db461c176411b82360baa35bc7570d75021e39387330d6e34cc0818f9308420f1404390e3212d211e011828c9063258c147480b84ae3a423f7d19b25a51f76011842c8faf442c0b647cba2da06cc00c847d252a26a489547c98032178c39b45738ae63e223e0c2090f5f3a2c1288e7c8f57335489b46899ab21a223cdc6310a7e2532226c023089a111c8ac808910691e4e17a892286031ca4390892f060106de06e81b68f231d2417e8fb4836f19b40db8e8c8e3b1d341a382f90cf61c744d047758cda1d445da476f8d9e490a212d12f1a7210923b6c1090b3d076e29a80310422076a1dbc52b042a42e41db896e8e0b0f3c49b46ff807a429237dc55f0edd1bbe1c081088d970f34916464b890a140231ec3bb1281152e2a592d4800b33343eb80048c4b18941dd83bd20ed189682583bf2089187e2f5940e87631c84aa141b780320ec2087c023021e14fc29c86310a76187c1f681b68c3f043c2ca8631217a17de0118432836f437c12f8501051a1c2c0db45e580460372087c631020605d430f81f3019a043c2f688ab251a1d442fb8ded0bca1ca4369808927a63fcc7bf41f3820607ca30fc19914c1043e06e810e8bef1d4400c8561262a25347c3851d108e037433f921c8bdb1bf437b866d12fe16622f3c2571579179600c87c91bd917863a4869e8baf013c10383248b0b30ac385455d88460372290c19d1015136634584d90f35144e011887c8a1753f434e86991f0513ce011828889b31cbca8684128953033424cc03d1f7911a66c995130f8110de4e4808e885718a4883442989e61d6c2164427885610a220ec023051d106632c89a087b30f648e944078e7e173494c4401841239aa1f6c3c70b3d0ec63e48dac845716a411543a7927a3b021cfcb7521050e765ac8b1514be0e563f791ec83db07b4693433f867e40fa1b8c3f11ddd0da6756890f1d310cfe19f8ee48693427405f433f87ea3c4219dc97129d90c9e89f914301ce04ca192c03126610c460118310862f0f4c9e94089802e007c04440bb80aa02ea0ffc1ff132a4162189cb0f14ae27cc18b8b36862318bc147862f01ba31aa180c2df03f90bc631780a8854b069c0b0428195e60854a8e4279895232d45604241867631dc19f8aaa847b37bc5c742358b9a251a110c97306e20d6a03fc07f172107fe2a985591f75070e22d85670c961a420dcc8ab0d0d046607d8132821f167c90685130a722db491f87c11361008e06689210045021e396834f0e4e021c48b4095821e308203ad25902c101c6175921123fd008e03892e9004501c606680710492008c0cf81b900ee02f409b92c9056a0aac96880a9152e) (ReplayFast.packedGroup 6 0xd4699a8c2e869f06cc36b4343810e1ce2162c2c5005e0b0219bcd9112410b861e28378849f093c78f42a98afe1e4214ccc5d0b9a3162101c4ab104d07b62858f7d1ea907061e99366833f06cc9a941918bfe240a043c087038248b40c8819f010e0dec0e0419f8382010c0438017069e0d441bc850728890646043947f0381021e0e083cd079e067c0c8835325d2008c5d38131051a037415a91b1010d07060f681c125d20bc468841c184060bd467081c1057d080e0f6825d25d107b697482a9053207b412b82b1056e3504101834f06a234546858d071a220b2c186820d15f907b668d834f06a607b412f42a984920a6468d820319c20b8467d803905510b86393872d0e06080c1a7835106a6095c68a8d0b1a8e353468386eb061a2c5a154cd411a16351c6a6825f0aaa18ec10f851719b107b699a81ec8537008c0e3429986a6008c96641bfa62a4bb20adc6f70dfa24ba07bc5612651029e4bf86be811709ec8818a7e80671d34053402f870200bc14c83111dd500be0df82e1055200bc0198533128e0b8401982a9005e035c96c8367037e0c44045815b0a7e0a641b982e100660aa40178343075614cc06b9383066e03dc3c5888d25a61a4c14d859c868714cc1a1429b8abe38c214cc2e100660d9c0df82a90a5a1bac1ed415b86220e1c170803305520d9c0df8381056e149431d802f01ae3c6c77583bd0532246c1ba829b02b6201c373879706d10e1e1c08033037e18ec1b382a901160b843758af5070e3b949938ee885370ef41c3424f849e3a8a0dfc1bf056e0e0477641bf86ce0b84154802f0066035c18882b706e610ec83c83bb22de03d427c84f50f0a1d843e9829b061a3f2c46384f7261e0ffc0df906488770dcc154808b056e10ec1d583bb0c4a38f429f86fa88770b84019852f233d0d9e15b8edd06223b6c1b3852d00660b84154802f088211ec365843a8883035c34987ef01e910ee766895d1d9d0d9e1c0803305c2022c1b393eb12bd0d9e170803305524054993901085530aa40458dbe855310ec15482e10066022c15b8dd1245a14b437583671b8110ee188808b1b9d0aa6188808b1b9e0e0415b808b0552387c01983ab05c2257c70942a9875600cc04582e1055218ec3758387070237021c3c037070d0aa604582b71ba100ce04582a91b7600cc21d83ab055248b429f844108aa157c608445586121672220c3ab07760ed437d8fda80670e0401982a91d5100ce170802f05520adc75b84410a5a10ec29f831105ea0dd4406883f08aa124c019855f1fa618f423b847502b21a4c26d85990b3a16345e084c91fa900ce6b78d71005e14b41ba880d107e201c3b0856f1fa201441c592e70bea13f42ab83f528f60e1c37286e310ca219c31e847521ae00cc0d384e889270b8415482b71d6e00bc220852d06ea201c22a87610dd60e1c27e849325ce3aaa249c2e105520adc75b84410dd6137c349843b08f714fc2af83c70b39115615482b71d6e0b8401784410a5a0dd4408878d219652f40688ea708a20aa415b8eb708821bac1c38635227e3aba220c31105523ad221dc2a906223ad41c082a91d660aa40458dbb05523aa41de82a9056e3adc170843b0dd6137c34a8eb088770aa415b8eb701160c441708fd91ae23f5c6ff8d6f07023f3c21d8fd3077a00bc2968375101a20fc43b86e50d2a18f46cc847909fa18dc94089651332214221dc2e101160aa46ff82b71d6e3f5c1de84df0d2a3f4a1edc02f128d0e36164909486d31f4c9c143178af62cda116c55f0a7e42b2115c1ad0cf61e420e3c28d04f6095c147414d80463ef4224898c81ff06a46b4408b8702022c12b80fe8117022c0a68ecd05523a9c01e82e10612257c1d581ef0875053604580ff049200f417082a9029a1bac0e3890f0b523aa47588037019a08ac26f822d0d2a183418b8eb284570eac1d68fbd1d55071e3758e9506d23a3a0a6c3111d42022c07f831105c20aa48578eb5006e2a42045c0ff029a0aa418882e1056e3adc76e8f1f1d46035c124830d1dda3c4c01b80f50a5e1e143c48223101a08ac1ba808b075a35d477c414d86220adc46380ff04ae092418882e105522fd40a681c706d21bac75087bb1e050da62998367806e251a0e3ceb507e20da20a6cea91d2a243c3dd903881ff0f6c01e90a90a0a0c0c8c0831105520adc0e38023024a4ba420e8367071a03fc8ce8913048a1104a4889b51c2e2e6207fc41d050a17fc4188a3f01fe05345bc438d883a0a142ff812d007a42a4282830323020c4415b82b5038e0e3404084210dae110451f814d01f20cd2220d2e9233a21ca1b3c2850bfe008c01e911d23024ddc1d58fbd011228fc1b3851f271a2d5221dc0cd071d0f6e15b82a905c24ddc88e803d06221494011838f1d9a45bc06b8ea6871f0eac7de85a4871b01dc01e90a90a0a0c0c8c08311056e429402a92e91b1a20c48858e171c5d0e1e3b3845886cb151412e85b31af50a66293829885c30b8418882b51cb10a66376829885c30ad41548e4b056e396c1708365121e39221b2c2a906ca0d9e280949104ae44d21b2c2b50b860e0472942e1856a393a14cc66123420d8a108c2511e4907f614080d2828b12c453540f98ea62ed206ac3550a3a26e4383400d801a24f2046d0570d92005400b8b02801b034c0068e5701aa051477a8531251e)))) (q (q (ReplayFast.packedGroup 6 0x334463187a7108234d426784cb0281079e0f38d1d0ec635241fa8d3a849b134426784cb075a11d441d883f0ec220343e541e78ec6353c6a48d1d087233dc01b83f11a5234d43b28d43087e121432591eb0cb634242968cd11b1e079c6918cfd075a0934929452d899e132c64583bb25c5079e29f84cd07a60f2c066802f1a4650dc69583ad1a0609ec6008b2f03ce2f5a21fcd4f1a3a33dc01b8d350eca350c3b18d49099a34bc8db843f07760eb467e8cd10796348a21cc5f51a5e345c6a78439105a221c3b18d490a5a354a2fac5f5101234a22facd17099a132c242864b29e21fcc8f58d090c9e34342fa830d09da30b2404c76307e23522239c0cd1f790e2e066943682831a541df847280a3134426784cb076a01440a0838a8f974d1c1c54765899e132c3e547638eca144a27ec53308b2448c40484fd0ec5216e85b930a8f970ee46a284588ecb008c06e824904b247c46848d1d28ae18bc3e5842d1a6a1e7c3b2925328aa0eb469484091a451f2e6668d1c8ecf1d6447d474180b60f2437f467f87a64292132c265171517e6009801d0bf114664d093f326b5001600285118366040c3e54509806a35ca25cc1ad21c10bc600c80f3046214620b6c1230242023a080c3091089001685e81b3004607cc080812b000a05b41818309011210743ad86270c4a0b146968ced133a1f5c8a8883082db07cc080812b0a110016080867f05e207cc42d803d0046097c0028233051a07cc080812b0366001485e885b007a0c24696816d08361442123c4fb24e500160d981f30e82216c01e825f020204ac8d38125097242f4123827f04e200143b386770dbd00160d981f30e82216c01e825f0202049409591a7048e09fc25c8501049219fc0ac830909ce394ca8e80d3000a412242dc101005e040433f82f10e8207cc01181b30b3a3ef48528055020204ac8d38125097242f412f850106a20c242888d2d1396091a288c30304be0b14254827f0fb90d463858350820307cc0d98511033a01540998101214914460d981f30e821e4c1a985108f270064009801d022205a4448474180321d043c98013003a040c448479383e606cc01184290e8204643988353803204040908352823306cc00c819d00aa02cc08c474183e604ac0ba467fa4d607ca2edc25f051d146625681a2895f0bd4063446d822a23cc87a4163882a0f1c1e48518820f058c1848023259a041a221c6770cfe1ada083cbcb095e2fac3a18023141e06b457b844317aa058c2ed868517860bdc1af828d10021e040838bdd083611b45f245db8046058c6d4828c895f058ca6d828502c6110c1b0c66d28c60d8422b916b0d025292221c023051a008c507842117ca06bc2218beb0e82105c5ee84af2a5911b60118a0f035e1d0425784e910ba200c0b1875717961e4c35f868515ee216c5e1444388422f940b185970046283c20b8bdd014a2f2c3a7844316c603746b244438046283c8fe884d065a29ec45d8bc482c72f2c4238163088610845f2444390ce211c0b18be9124641fc9f48beb0962128c236875314f62f8c5f084432306176c87248679796219c5f442a9835a0aa20b1c16317d22f2c3a48023141e2f740528bd510ce4aac0398af682c72fa45ea886b08e22f9420d846f17c2058c5f48bd517ce15e40118a0f15ee167c03980d32a56397a0b1c115037610242068163034521ae4358be50046283c5f487472546215c3bf8af70046283c5ea887380e602fa435c86b08362f9a435cbcb0046283c5ea8be90832219e17e8af690cb2de419c88ea8dc70d6c36886e290bf018432940d5a48a15b406a4827827a0c5240cca6b0352069c50148058c5e10b412c8c228fdf206410282131f7d0a2e14587ef100920667c0820d1e8d2016738820d1cb91fbe10282131d111fae7238e450412395a0a6c6570e11021e043814c814f021c05340d5810e03523e7c0871b191f26043931e8f7f021c3e447bb810e34da3cbc087138517b604385ec884b021c212424b810e092a19dc08706751e4604388048637021c18d4221810e08823b3c087164905ce04381728e73021c4a7472d810e32aa0b4c08702d11c9e0438d608737021c1cd41bd810e06f237dc08711451bb604389288dcf021c85145b9810e16e2072c08701c91b960438fe68b6f021c2db46e3810e3e3a36bc08721e11b2e043914a8d6b021c54746b1810e4262332c0871f2d194e043904e80c3021c0304193810e064a323c087112d191604386648c7b021c489416f810e05ba31bc0871361189604389ac8c07021c4d345f5810e267a2f1c0870c891676043898c8b1b021c3f54559810e21aa2abc08712fd151604389728a4b021c4b84517810e178a285c087128913ee04386b489f3021c3df4009810e00221adc08706b5068e04381a289bf09bca0144ab810e3fa2249c3cf011d0cd66789476848f021c4e18246833f1a149e18307004610749da8335033e50dc09a419f810e0cd43428307083a4ed43ab917102264f0c01180191e8a19b46d481350c5620bc0cf8cc70b6e01fc5fa43358d0a0c1c20e875722c60acc35d407f866a01fa23dc1ad014a47ec4d0445582062112220cdaf0bd2499403fca6b16c201fa21dc6031ca10f6e8358b37095e2cc21c3c08710f90de604381270bc50da6334867106a90d9e04389c3151d0d4e04381b30f9d) (ReplayFast.packedGroup 6 0xd4c00c80b323bd02de1a9801906aa02cc05b91de86ab19bc00c866706ce0eb4302893f06aa0f4420985bf04be27521b3c353075a033400c83d1005a016c20883c92a0e36a4093812106ce176a1e8c0cd075a0f4420b83d329b619421e8c353005a006407e868b075a18142ac83d126e6104a1e8c0190b6649a440a83cba88210ca1d6c12b06a50e36066808886a736cc1cf928f05ff2dd473242ef8bfe17ec2fe8fed20bd0b5e1ad912f0b721aea166d285045e4c8206ec62f085a037421742cb99fe092428942c997422e6c4998b8285830efc28f422589ee16fc0de41db805e0b3207ad0d105dd01ee3cb825e808b34e449f40079db2149c75c86571b0e001c73182bf04260a440228dbf077e076c01888ef256a25843d387a50f421f942a8804d0eee1f9c112807b05fe16240d682d7257e476a022ced9000e398c75c82131aaa4a3c76640079db2149c75c86571b0e001c72780451d9a00dc1dc912308b21bc41a98635101a3b4c068883f1abe11da022c00711f236fc76c804507661d0476740459db23ae432b8d870d7a001c47c8dbf0e0a0f3c42d40079db23ae415780451d4e36fc31d83bf000e39f476c8217077e195c6c38ceb09aa223c2a9876b1d9e0e3417f4045855e011476683cf18d9011675c82bb1dba1a641578ea7008a14cc9698889044a03d473e8da312a63b641d683cb1d9d03d634c838b075625a45a382c91811011675c869301ea0abc15d80451d4e3b7435e8ecd0c7614cc32f888d101e322c6df83cb1d9e0eb44a98969089e39f207ace4f0d2604d407a82b11dba1af41e883cb1d9a01f429980370de2112c76940f588aa04d40118eb91c9e1a4c1608ea722c619b406b92d71d9a00dc07a87850f0e1e243b0883d101a02a476c83cb23763b3c73e83ad26360b2c23c8a1318164a1c5434045808a0aec85386bc87a31af41e8813490b739f475c820d1669070e39781c30825094676c8f1b04a239c2108ce4f04223cda3f4d0a50ad3016c2b447e38416008c09a847f0b39082e01e80410269002e1df800a800f082c34c82cb05fe1f8c3f487d30eee001ca77433386662de242cc1cf14ce3e44701484f8102021466a483baa56185a41cc023226520b6461891d154d2026a7991988e0b016438247f38eb210923e5c1ad014a239c8fe47c5909e107c1f38acd1eda068a3ccc8590aad0b8620882e081d703ac9e642db858e0b1407282db054d1de6a828b428667219419946458aae19141ea442380462882120c2411711037621180dd25511da66cf937e8ebf4034483876885e70bcc5fb875e8ecb028c06191bf10711d8e1478233051918ae463862b0a3d1d7e4fd8a3105ee285a1a9c52922dd0d3e1a9834e8d73033429f803d214a25349f88055038d18ae34a80d3176d146e47c928f1c210ea6066803d0a7e18c49bb83d30a364fc404485e6849b1aa42db824c85db42c41d4856705d9175600c862b0d7217541d8462b803218ac3e247438dee1bf41ad45d58baa205238ec22f051d1c6e3a48713814a12e223fc18b08fd1a969bb808e8267037412f400b8a4e085400540c58046006408a90f5225a04cc02d90a1018918a61a493c08c230c2445689108beb1a142f5c6311b511396272808e8b63189416245a18c4e0d6a2cdcf8b1afa3bd22b4c055082514be39e86a48a5b00c46ea40bb881a02ea290c1bb18c114262138601098113d68e4828889a314ec2ab859a899f24bc87644cd87d6147a00fc2b3133a22f44da86490566007c153840f8366235200fc017003e0d3a100c2e50ad2080400f86248743103c1d044cb832653fa0a1c261028617aa21fc25f1061036606c850880a3014438e443980a216821fac0510f310ebe028875e874719a43388610871346ec889436b80c208021b1d2251ac50cee48e88c5188a288c940921910a606049004335992a28dc55a8c3f17361d0c0f5c84d030207aa170c3a50745093629d85e306a908b63c68779000221e20f3c2511999061e242865b067505fe2908132828318cc1ad40518282014467b817f236234720bfcd3509a2133c265817f1a460eb4126847509ea0e2441d417f9a6a133c265817f08ea20fc406831f19fa014467b82bb028105fe69a83b90776350c0f38cd082e718bc97b40a9877214a41ba4051899e132c69a81731a3a00dc0288d430a520ee4971837480a334d405483d3078e33440288d22815334d40b98d1d015234ec38d84d102fe061c38984cb045a03340f38d23075a320c63c8a3508360fd48988c84845b34d40b98d1d01de133c2658cd10776320c6518c7e83cf363c69483f1161235220b9c14125ae151c668805105c2348a054c1410872347401b81e719a202a469181731a921c041168d43075e0cd2116c5410c520f4ca1d822c866b216c9a741738a5e0fc4694817307560f4c1ba885b1a8505ce26884cd099634d41d68c791902320c242848d083652ac6c040a99a3a2f341e484d1099602a46a483f11a521f6c2048567193a1714276835a815334d468e814109a2133c2658701045a350c1dc8c7918fe320c91d84ed083602a44dd8172845b18a419a836b0b6213e20f3c4391a3a133c26581e71a4634d41dd8475107e20346d3831f06c614bc67e8d431a9218a41164439828251fc96b83c519a2348c0f3c0511a6905066a781e7070214f49478cfd1a86)) (q (ReplayFast.packedGroup 6 0x1ac2297c02308661eac0a040c987a60322290d28f0b49138e1178d048947040c398433999720bf45a1415f8e9a06b49bc833920aa2134400806903021e540af83f981de04d212ad3790ffe21fc3fd87c71002208c3c0833929be1d342e788cd154647f412a80bf0c2e17bc04f89d118c6207c1fc407b91020204093812100f6477a1fdc2fd166d0f2e8b2839c8787040ca5143c18b7a2fea161cccf05850286050808f033e4b7404083ad1a72063c13d43ada37610921c2c07125850d7e31880c886b31af45a3434d8a6237da196c62d00fd09e665a827885ab1584146828f04da0eb2168c91f143d0aa6295834c801b003478d429580321352149c3b12231099649d890084570bf42bd888506be1c64a42421d843a08ac85e84a11686128c5a0823d8296497a115c21d000a1de210ec21d14b612d45a4421da2b62d0c2509160843744941a28520842313045358ae90356128456f874f22aa41fc19784e90ed20bd456e8853246620842bb87510eea19b42e188fb07f60f5ca4641e9846204ca0e9c059106107460028c56838b17cc3e6887f222a0f2ca324183896a229419e925a82f3352c280410b986e372a078c257058d00d634e8b46804f00642fc402186060c2417a8005004600d40109361047a009c0788a091416331450040f1a7d22eec1158b6e804f280c5b48265171d008645d803506060bd400280230216009c3a480f102f21ff444a93e913f228542bf802082f3434c1ac832d143903c6013810b006a0c0c17a93e9000a03c433d82a9168503c60d68d6910021e049f48873160d009e085803506060bd4011802701e22bfc0398a1081e3008c002806d13e228b42bf8747272e226c86b818309c501b60398b1c804f042c01a8303005e0bd40818005036601b45908bf90afe19ec078821b0f621ed43ef889905a21a8c29782910cae50f401340f182160014181806d17f22c842bf8c130046040c0d981e501e20a4c4ce8831052a074a078c00500da0c0c5fc8b211306261c0118a2d02f208741d584d703d2079417a810b0afe074401a81c5075600bc081815905aa168c2da879d0f1a03c410842d5805e008c12290a10ab5074e01a83ab03a50a563e485150fad0876002806d06062fe4590810b0afe304c01a83ab020606cc31a8295133a1f240e9c4d71fc107460e880bf202e08720e2c57f03a608743db87b50fee22641e185330d4505e601181e512f220c2036c10b006a0c0c17a80230e8e18a44f88a19142223242bf867b20864e5c9d28a0d1136224c44e817921ae1fdc3ef87b926da0b5446883c3078201b410e829503ca07a4250853700720e0c8e48a25070a28a408a81c5211620c20e2c373006a0eac1848103036605643cb8245038a49cc3c280f11e59042e01a8309000a008c62d8b4705ea042c03993e91499042e17a93e90216293201ac30306120bd4344868b006a11c41848c5b05ea0b4e83f81838942443201ac103036601a401191a7000a00d45268c6f021730c40d6832d23b20d5a01ac005006a315a036c29302164db201ac103036601a401183ab234e00140ac87492a36290c4d989b7180e30942bf899b00da0cb4a0281810306027c3fe82d30f66393c149821d006a355a345c3ab020600140d9883519591a261d58005235108f69b0857f0479192632487c88bf7008c09940c98192167a2b1c023085d117600285f6800f3b740038ed4840317fc51f41f9805e023a064c3d303f102ee06480ba823b1c84100411982320d12080c103020102d608e80b4814f1a04053439f832e17ea0ccc1970331039e073845c85ff0e7c17f43a18ac60e82296c0390a591a1e01786a48cff03349b946778a7e45d218dc1970635197e00c8686837300640dc46519dc62b5a323c0190d1118ee3f78e3e8b6f00648ef459b8b363ffa04bc5b7012d01c608980708bf7062c3c84571803215c218dc18b0635176e14e82ea8bb309fc961445d88ba421c9a14589a61204222c3d47f0e111546909938e8a4f08dc26ac84f2249134617a8454892b18bc24a427984f22b22050c3d3011d01b603680a125551256924801f1c2d08e69358238889714f422583cf08ef1af422cd1b10269113e28685b71515112e97e947f0d7910b62c38e7c832710242138c910b8a13bc27681930cc90f4647b94308797087c4e243ad84be04cc8bf43678e72140412f4353a84a218a0b3d3bf02cd0c86117825e83f303340fc86310eb210ca0fcc0cd061218c404483530cde4fc44a693c303f2447c35c828d051e09ec15e822f0c4907e63188677019a02241a98019241a244433684d12142049c28b91df064207e4966432186421b7c24783ca86a703341848631241a428404480190b8e115c874853f130a46ec1a981270a2e0c2415f81970f2209ec966435386120064318920d173e171a05bc757246102ce00c835301661eec05b805923bd02ce1d680b30d7a0f4c00c8605005a1fa205bc3ad01661af41e980cd00320d4c3dd91df00ae02dc2df882f024e06f41e540b7875a02cc0668019081a181413d92cd0d7902ce1d680190c0a0f441a9802d0cda19bc15980b309f21abc05b836700aa15a41268559092a1e641908db904be0a121b3c02d0cfe02ca05bc6af0ac2191c8dd824d0bb102ce1a983ad003218141b380b700b202cc20983558f76477a059c0b700b2) (q (ReplayFast.packedGroup 6 0x5043a488df27de32620a0cc3b152a0bd40a884350282317c272927c828330ec54a82f502a24efc22590b105220cbc09e80770856454c3fc87ed062a1b0c3478113129205020a8c15100d20de403b8c3b085632b426a8c930692094a26ac379195a05440348077187610ac17e8629166105461bc8c3b152a044c17a9149224a32b464382fd02a22384496444b961e0bf460f437998762a5417a8005086a0de410d443594ae0bf455c437980ee10ac03480bf0efa43dc20d8089214200640dd88d5085203bc1bc84a102760a92217ca57161e2cdc1ca8b1882a32d2c0a8442b93e60bf451c4405961a32b21dec8c1208e0ef481843f78a56160a1f7c30908950d3629a834c87b3009400a8a3f04620a3a1c3ccad1d850b2647682c886cb18c40644205840a37ea187cbf3061d0d8621384c5131d0b261648a6a83270eac0c9852286bf1a5c5a343578bbe51e218cd44f0c2d0b5e2648d9685ab0d9c14040db861a036a110c22105890b4e73982151e350b462bc857d168d0a061408b5481b7036c320422d88ea08b442142a18c46102c3ee40cf819e13bc21940dd924a0fbc2d982a10bca10ac06e42a180460fbc492862f054214e486e894d10090a861f7892501bb0d940669365043a3b12066c0cd124a0374150892507de23d4611842308660164146827d0376458423f861d0a6d0a86317892485130b449b2427d824e00ec09580190f76103435a42638076008c8528059051e2014011812b0076429402c8263051e0a34093859d032e022445583b10bce28fc7f982bf045e0e6c3aa843284c7008c01d8fbd024e0224852805902060acc147827d0dee0a344578263096e10ca13ec66d0b3e19c4334802300320a340a18a3f04b208cc922856d06d1098e044859d2142055a126c52d03b908fe11b862483ab532c7ae41778b7e268a099c0b9054103de10e906a8013002408782bb075204d2004c133021e00241af8134801304cc1af813302ee043c29d808f0eda1aa4004894d04fe0acc07b40098266043c09a8631068a4494011853b011e3484146802304f610cc0dd8009020a0bc2018c03103aa256a099c133047e008c00c853b01fa04141318631049a1664147828d0abe01ec079823100cd098e29d8934849b008c29d863127be2af2099c0230032043c2c785970d5e0f4c1a28133049a16e4150826304f6202421742638046165c1464133821e163c2cb86af0d52098c011813284c7008c14480a104e20b5a099c28d04e204ca11fcd85021f14ec3598631021e1acc318859f0572098c11f83d323ed098e1e9912a847f18c401186b312ce0a3c146853b22ea4f7c13d82310b3233b48b082b902ea460c2af94d30622475c1f583cd0f5a1b940d2833f0d6614ec318859919da008c147828d22ea4f7c13d823129a6157c8b091d707d61b442ab873b045e195c84b806d047e08ac00842558eb64572114c7470d3e45dc27441bf8bc235b46b441b78c62534a0b2c5310f45043e4b385ed0ce5041e29c81070a7e141408791f3003a490a087c53f0a7225aa083c5610da614e42828d5b119e1c24014853f021e0b5413e80cf086a06fa080c1011586041c6128c5700da290c8ee81b7197620043ca8164836f315c0368107184a290c56191dd10021e5409e8fc30ea219b495c84a11356264a083c8bb158608a40368c57148600640db8107061213540e2928504aa2ea20e2c6db225d06de62b874d11762b0c52180a3109a2ea400c8309036e135465d927127b647b447887ff0d7a44bca4d81c48453320c0368c570e9a290c0d68b4304c615f44e08073020e32740c581e515960bdca748c06817b131ca20406f8fa20d5a036c06f18b232f40368ac5168a0bf405e9197196d02f65a282fd0e92008c52280bd190a10543898c9e817b01b45628b4505fa03fc4008781004621cc522406f80de32dc0368ac5004612c405e8c8518b24554462907f067a2eac17a81b7197d02f60368ac500de32dc2588023148a2d140d38073017e1dfc42b84e90e9e3162037cb450046291405e8c8500e6074465f8023148a02fc3bf87ff00dd0746184866d02c3536c861845706c203241c340bd804629140368ac5034e0c2420a8c9f014a03043bf87ff00de32fc04fd4db07a616d2037c06d158a47b462c406d800a32dc62c84d105a50046008806b8046289a008c63118b215bc064801109b60f6403681d11542069c05f883b0efa0a6487b859f2882128425b8c55027e0584077946a802302f4318856f0866315c217861b07560f1c3708c590e9602f44bd89770ade0a3c1468b1d0492043c130870b15420f5c2588f312322470438b85ef2276214442988570b9601ac03787ed21ee20843bf83f72a7e0dd40c0809f100e204486a92b9044600443fa822901ae0c641a0406d8c620f640368c3a87b331642b78415188e17c405285ab217a2a840d380c10ef6209420283d907ae31544cb8b008b57029462c85f118ba0a6439f86130b56182c62a888315424f5c415871f13bd186e62b8c59053232c48e045f98e1a1c5c30d442d9cc610b476c418b8e3a440a074c1970316002407482c48be712848868bc08b7b040c4c4434f810202141a745b580460c240db808e8677040ca53409181220264209433594d221c419a906f067641fc54e453784e631841b5424f849e3b72299d309224a) (ReplayFast.packedGroup 6 0x4734077830322be09fc0118253066905a613f819e823f008c05f8a2281d70c0c22a81690d2605043a48199023e008c87591ff0392079414881ad1ad21fe487e87ed02de2ad40c18c7b014a46f442680ea830706b42fe84b90302060c64a87530d820d6c60e86c3065e209a0b7c41b02dd03ae0758b9a847b034c80441698332047c2f5816883ef00d410d4169822605a464941c9822605a451b41998d0a0504347816f08360e1a0b7c113084e05a60dd8035026d047e08f845502d1047e183816727d241fc250811f09b618bc01181c902de51343a9835b0da23ce20b7c7530c4e006408981b3078642840448cad02de066440941c982ce41fc250811f0c5e49120b4c16720fe128408f862f248a12843a984db0c5e51341ad86d11e75059e17a85f50281047e0b384d1023d059e0b384db028221c483f41679912059c559915529d224520b3c11f05ea322490b84db003213440b4868502cd05a60be82f71509059e3ab86bf0d6e16442c58623106e13e208fc4db20fe128408f84a520fd047e11e887081d709fc5ec409b801226ea032c023109609642f283110046006413982750136019402c90a1117e07242a0811f0ad64c2484a816701d5047e31789308137008c2f290ba80cb1794317831100320194385843301364bdc0e48c730eaa0afc4ba8545226e218c0fb828681370c4428185430a82177c16382bf01360b8c9d3409b8bca0c4435e8523036a07d458c92b102d20372032c5e506220064032856b212a36ac0b3811f06a61a3c0758541058e006423281b514a603ec04d83df259503ae34783112162047c654862f10aa10cc3ac84f108ca25b416780eb14a50b3e188930103690a7e01185130bca2012122c2d31b9d090e1948323056236920e9c5cf230906d6749835882fb2cc458c908d1bba45520bcca0525562e0a062c27f00e102ce02c85970eae1092048c0b30c620244062811311b2252c0a0928f07a1046637f81b5003a015428284dd048a20c2062c631003618bc0bc803d139e09243198627007600fc3188091006a050406282bd08fa1cb41e885670fb604620bcc631003601dc7de928f0c6203c404841198c5e0af439686fb0c9a116c24f83610c5e13043b840cd88e218a2062c31b057902ce12480770166016413690a10ae902ce317838b139d024616580b3007a031412480350c5e01dc85090a9139214141228e17066a02cc124911d0c62024461a40c58366040c1248077059602cc0da90a1234e4c4a059c62f135d02463178077093226ba02ec63100374a3c01a8757084e18bc00d8ee1081201f45ab80cd00ee0174044827f0f5636a435e912f067e128c34288b70122493415d817904bd024603e847f0dce0b3c24d8ce5041a24ac1d98fb0803701dc01a80890f56109c6d4829f0d7a541c04894ed08aa006a048c6930c5e18342b48b55275e1bfc059951d04260fdc2a785550aa6162438591f51d01017601a80770f56109c00c8da92a0e0174048817d018a1c2c209824302321f6428440c5a26a22ec062417d8d7a36a4321912f0eae029c14f862f067e3b848a389d90a920a2c167405d9b52541c8978757014e1af414f803500ee1eac213862f0032017423f911f082605f419f84a303a60ddc1ee891086ef36a435e8643053e111a0e9c49b125623dc78393491de505f66d49507006a01dc3ab87ab084e447c20980c50f26109441840c58982121400dd12f0eae029c35e80190982180400d84c880bb0064081803b249a01742b48ee10b82499c4a1405d84fa10340e94035a51e0ddc2108631018a06ec01a87e305764b04078403588420ddc318841b018a00d412a875b003218bc07886bd225e029c02e8c910c21017621083770c6201dc062803500ba06ec04490a1003218bc28b911f087d03c61e8814080bb06ec3ad862f00b24294212803b028211fc88f817d18c217642bb403580ee10840dd841b006a016402e826d214a07ec630803b08fd00d603b842104aa106c27b821f000a031404486270c620ddc3ad80f1006a0a7c33684c716ca0a2c1e88312806b18bc73b8b55051600d2078c077084200140dd80c501124284313863106ee1d6c31792c1085e15340a085a50cbe03c401d87bf057e34c45694377884209540dd928f083618bc1bb86ff0a1632449d74377a51e03143188c35081e09fc03b842104aa428420d875b0c5e01a41bb8435275e0a2c1f3848b1d7d10d65a38b29163226944f94377a51e031461a840f04921a4c92592c305163aec7308ec71cf600e41bb440f80ee1084850928f083609540dd862f275e0a141f4818f081d10be96084d300ee108420d92c121424a3c317843507d2031421793ae818b10840dd841b0db244842b380c4886b095420d81bb251e18bc142818f081e4ebc20d8421258214349c2928f085f0f4418a442b84262d52207c50d192214dc0bb4395803212b21bcd43f19ba21d21aec15b23e90d260d4835c862b07d40a084f283eb2a540fa82f504360d220fac02321422a5418a81f50b6e0d240dd88d48693008c0a08432862b008c0a08433000a05040118a9505ea43ac397837922f20a4408985db0b3e0d24131831486f3022401e80f3038d0d260dd88d515290c5648a849d085d094e9dd8b7682832a540a081518206103a0a0cc3b152a0bd40a893bf089642c41488435072a))))) (q (q (q (ReplayFast.packedGroup 6 0x167c090c8b3037600143ac84f10d7a43a431887dd02f6074426340df837603240828377000a3e4c45980df0eb213c433684c7024204243ee4121875205ea06fc2bb019206ec08283771f26037c38084dc81bf04240dd813702da097c1188846819306ec01d837f025600d4090803b0376001406f80c922ba1f7413190a500b20f2c2398197098e05542468351089610c2064c197025600d406487210e461d6427984ed09ea104c13e805921d63e4c06e83d1152913d601d867e89e700d43ee44f18a66157c2b386be897f008422a407d80fa0f246514203814a080a0b8c10302e20d3c2de44a9802600740dd8376892b0eac31885f684971c6446b4161a206211a04fc66d0612175404f816080b7092c2d2805b27d5092e1d5824b0b490b0624a82c0894b069c92b435783c20d5a02fc19d00bd11f618885e882671824099445d8da622ba05dc09301750476397811c889f18bc3b844438aba137a1e1c24915d90e2e2d987c483fb170c0fe43678dea1dba170c4df17690b0626f87c283870924665405f80be0b820d9c44319e1059629d85ec82b31414227414b842a4ce20a4c51101b1051e0a383d303e5051e01080c903e5036622e8021861203640108005221a128417a92ac81b3040c23e81470296001426f802f117a26740d991a7084e0c0c886860d02b2092412f827f06ce48a42548149114214bc16285a324e6070ca3f84bf0dc20bfc26f866b0a3e394c5aa951d2a3603640b282091f710a7e31985a084bb0b0457941ab8356069c19a4047820a011a0ecc38b03b1019612e806483b3230c0ec84a4808b01141e1406580ca0a7a272cfc5165a426a12dc25b14ea41ec34c907089bf18bc21185f689bb18bc92a44d9a1aa0604a9e40198c0e006226ac27b108d0b6e16d81a289a737341e78b5489730fbc1ea41d9835a076221dcb47043a455c46193e926a22c7a0b4c0d320e9006600c843a8047008c0b444ad803226a20bcc02302f10f6601183d880f7006403d4101804604020c5c0230315071600c81c483d3008c0f4436980320da2033c01900cd028601180a0889f006422740f5803203d21aac01906a902de01180b6894f006429344a5804620b2251c0190b8d127601187628933008c27a4469804620621b1c01906c50e8e00c83a288cb008c26f41918046064207dc01901f5116e01188308853008c214444b80321362223c01908d10c4e0118312887f006499744378046279a21ac023187910ce00c87268863008c5b9439380320e4a217c0231491103e01189e085e7008c179440580322d9a1fbc02313b90f7600c8aae8797008c85040838032020a1e1c01912210ea600c8604871f0064478438b804624721c3c0190fe10dfe011859c86ef006439b43618046500a015c01900550d6601189da86a7008c4f8433580462822199c02314050cae0118a0a8647008c500431580462862183c02313dd0bae01189fe85cb008c4fa42e3804628f2169c023140d0b3e0118a248593008c51a42c3804628ea147c02313e50a360118a0484eb008c4fb42538046291a128c023143508fe0118a2e8477008c4fc4205804627f20fbc0231421076601189e483ab008c51441c9804628c20e3c02313c506e601189e8833f008c5254199804628ca0c1c023145505be6df8ed9042a398a093ced9042e36fa08ccabf14a60f2a083c009020d03565e98bce81373764004809b1c2208146f5409b9f320752044c09b0ecd021e3e0825080af0c8c03f401b8046021c1c5802f0fc606ec00d828f02de10c200dc087005e1f8c0dd801b00ae1524916843704ae0ea401780230112428424c9215007a0e2c00c86330c4e1bb433980d50dee0f440a08ec3070e101425394eb0b81015e043802f0fc606ec422847f245a189c319802f01220ea400d802309320e2c02b811900ee15dc61a82c880af0b141d4801b007a429402b80230112126490a838b03c206e4093927d283e08fa093c02f007a429402b802307160e1c27081410bb62b4c1c7401b803618c435c401b805e008c01e90a500aa0e2c69c801b038d021e0cc8127004600f41c582bb055e078485280550306071c146816f0e5e1cac0a18655010e10a421941838752066412b812b006a008c24c922d0576060c01e86bd01e204ac0938103024230d41c3887108c6193c04389151fd50666095802302420e2c15d93770d7a0a3c1578091006a0bac2bb901a830704ac011818305764ddc35e8077051d060e1c580230576078424c8263065618bc31883b124b905be12b8c2282d309b414641678da21bdc886892b0da60ccc76b40778c5e023c0b3816900ee105c36886f725ae164c77040778c5e1d4c383816902ce10dc338808f006a115438a8077003200241428417098205bc0428081031e1fc4418855909ee0af493389cd01da0b0c11d875e82df18bc38a875306b61c1c21b86710cd2023c00c88b700b20b940ad8ffd057a0d542ee416982ce19c404780350c5e1c543a98019012246a41bf8ec30c620c542bb828502d20d6ca8683d082d31ca40ec851c82cf023c01a84550c5e03e20a8c753082e1b8a08fc8cf0d9a0b6a075c0eb060607da075c167014705440758c3f153a028c3bf885702d2237c08f41698d0a0c1c2f5411f97622df2051c0eb153a008c08f8069187e288ca9f818101462f240b488df27ee) (ReplayFast.packedGroup 6 0xf2c00d8055002600ec02f82fd08e21d3c0ec84eb10ba200c42b877f017e0bcc1ac8349092e0c1a02fc74f006a0764034805f14d60cac258909e80bf2d1c01a805f092e09fc31892c30515017e5a3805f0ea61254145827f058e0d9c267405f95323ecc8aa405b805a00d402e8338805b12fc02a803f0c5e016c28f801b1dc200b421380130c622d5402f83b307723b7c20887cf00fe123c244829f25d6293c1dc85652a3501fe25f8055007e18bc02d802d084e10443e78ee107960e3426282c102ad017e25f8055007e016c016805e80df39e43d780d70551017e17a862f1ace4ab202dc02d084e10343e784bf00aa004c00d86330402025c70e8154805b049417a84bf00aa00fc009801b079618bc3ad841b22ba1284318802d04fe017c648816d09ee0f9c25b848506520e9403f805b00dd017e318802d04fe12fc02a803f0c5e006c335841b09b601a4306851f16aa022c3e7809d08ca017c2a983b301921604437884108f1032617a862f0d36273c0bc405f88361d6c25f8055007e004c317805f0cca032202fc4bf00aa022c3e7862f007e017c064cedf06e23bda02fc75b22ba106c09693850192017a045c4bf00aa00fc317863116aa147c016827f08361d6c009819701c60ecc1dc8edf284219941e0808a81c718c4016827f0c4e1d6c8ae84bf00aa00fc01d801b07960e3431780eb01e24b1445b80e3091e273ca4c8b9881e303ac0cb827b063618bc3358bf514d22ddc9c8943d11720892016c6310c4e12fc02a803f0c5e006c335875b22ba106c01d802d0c1a0d8414287cf04923244a8e8e5316aa03c407592c304be0e7c0ed40f1802618bc12f8ab70e5219941e840c98a1e121c22640558c620dec239805500ba006c03480f100a606f202ac0c9084e429402a81fd00b2006c3e7815504032c8c45841558c5e097c22d40c9a14a015400d862f0eb600d406487cf0c4e0554142820104be0b14181839e840300d40aa82850492429402a87cf08361d6c8ae8c9106f6032402c847307a2006c17f862f0cd61834156951d1ca62d540edc1dd1ed61e9c73c878b01ae4bfa0aac37b0036032417f90a500aa00d43e7875b22ba18bc335805908e60e34306827f04020f0414f81db0d560554a5c83d1044a4e4421642258aca1faca5e8f0908023a120aac4b702aa34b488541db84fe429402a80350f9e01641c682010eb645740648473044a12dc0aa807f0a42076c5954225a14a01543e78a89058907f62fe856881bf037c6f2414b9f3a052c79f41fb95062fb45fe41d185da42520c4cde1212d033ea10940104f5026612c808e80a70dbc0e890cf1cc23b1c29488f51d9202641458e7b0aaa033c0c4933300a64caa0c4c8f51d92092447482610b9e4c3c19b8ebc819f0dcc9d7409991ea0dcc04c93ae80a7433c730930f09ee3af41ff80530faa173c310881a8133074404c89d904da062412493351d92033c28080eb0c661b748dc41d18596061e9298e60819f170c41485f709b601b48678e611d8e14a44308ebd019e3b0c0e881871d82483c229857b2895074627286bd190d070e1b28dbc837b3aec9478dbc81f7097c047406180c203ea0c9c2151f51003e0908193001e06f49688121084646c478f83ef0256003434a802f048a2d1a0dec00f0242108c77581bd032610841d584db03860f1c0878ef7118e322c406883f08f211d4349845108a6259c8a18f0a8387003c09084231dd606f40c983ab09b62d5415c88c70d2a322c9708478801f06f409081930846003c0e182b9118d070e21181c316aa04ac1d584db0d2a11e4421883f107a1ea44368889005e54740fe90b90ba219720e1c423025610841d5810f056a231ca8e806d0b9a173c2d7925305563aa2007d2d102420f14069812108420fbc8d881bd032604ac007916103860fcc78286950dd1070e8d88f190d2a070c1c08466801f0fbc8d891b30702140c0078ef91cce1a5410a8b46801f0e040dd800f029639d2007c12b07021a54007830302962d1c7358de108920daa0dec0050242064c095842303762bcc8d883ef1ba2373c1e283cd2366370c6e68507001e1a546e3915916022b3c0568dbe832704ac211851f079a0f146e481690a3e3bc41c0814b1cd9048606480750242064c7c9831109ae039a0c9c075024604840648f9302da0c440dd8193037a10a419f810b08120eec1da8ede832751040c982a109f506f60c99273026d05ee59b8a57205e2c620b6c1bb0e3e16ec8ae8137a6b206f4a5481a280df273c12f8a6b08d20a340378b82824301d409180c9037600147c9802f026e135c090413786222fd440b8225139e097c5ca4121805e0c44090891516ee3c8423e82d482430ae40178311159e00a453482d51bb903be0f7852281cf09745aa4075820a3e4c06488b3037600141a28137224a086c1bb8075288209548b0915d08521c7c39184e11d863bfc073849b04f2382c7fb83bb00da3224558902f0591039e30180e702f501d60648f93021201d206fc27f03f501d606481bb020a0ddc06f81210942086c09b8f93116603bc00287dd02da0744580827d0a462a546438c3b1562320407f81a9027e01d213ec3a10812117c31b84e1275d07463ee80c9037604141bb80051166131c0e883a11b5606ec064810506ee0f6442341d187be1c2c423416d819206ec082837701be)) (q (ReplayFast.packedGroup 6 0xc0c18482c116fe1b2413f9318801b144421083ab00160c0c0178631000e18bc3068633001a01a4095803f00b6134c5fa8ee12a3a0bfc1568f6b00264d1496188b702b609fc1368a9b00ad004e003862f1ca6002c017806f2a39003631386330a221084029800b060600bc31880070c5e0a04006805f09921e3c37b80130ca6378202fc0070c5e014c318800b005e0a042a3830308420c2436b86c90e0e1b4400981671256037a006c0070c5e014c318800b005e0a040068053001600bc02a86951ba2085473a405b80aa18c4003862f00d200fc2698695118d014e005830905ea2d1c02d841708420874029805f16761c6c590405f8e8e41fca9e80a51635016e02f800b005a0c2402a8631000e18bc073947f001a0efc02d405f80160c245a382f501ee0a3c58c841b0e921c4c594405b8c62373402a8b470d2a374202ac62f00aa001c28f40558c62002c003862f0c1a00bc0b48e6d19f200fc2958dc9042a0edc77883c51daa3c4477e947f0b4e0de4789403f879e00b201ac0750269002e01a80070c5e00fc9d78dbd0a7a0154210922d1f2651fc7618e611c9a146c005823c80ab001c01f805508aa132422a8035000e18bc01f93af026a46c407c40558c5e3fba01fc0350212016c2b7803508ee00fc02d82170ade00d45a3869d08b2015202dc00700b618bc29e800c80b718bc3188b5480ab3c4c35e835e807f001c317803515e614f46e68dc90d3a0e046da891f08ee2d1a01ac03f04fe115401a81d9005a105c1e983cf00d2001c31793af09a6147c7708d670d3a02140408055168e084c106951d04ae2fd402d861f097a10dc5ef80c30ef61dfc87e885709d21c443a7826b17a1016e2628daf01590156a6d84c8807f0a1401683d3079e115403480070c5e0154136803f17ea536c02d828b0ed1015601683d3079e11540348007014218bc9d784d30a3e2fd434e8b7f04820a5489b403f8c5e4ebc269851f0d3a2d1c10680379d063a2c1f88e7e800f001c01f8037082e08e201fc037082e00fc003c309006e18c40038055005e106c17a8417005a18bc010830300be03dc03b807f011609fc5a6855a811703dc016816f05ba3b9a03fc007005e00dc20d862f058249b203bc4a10b0e21c202fc0370812105c01686310b35001e0038037082e0084535805f0c62106c02a82f5005a18bc5728077232e2eec2bf800c80ef0ccc5c780730afe373202fc037082e106c003805e80ab00dc20d8417000e015403b805f9736017c010814480ef00dc20b8631081200b4291405f85ea41ba02ac037082e106c204840d005e0bd4016862f04fe18cc07780a3008e097c90188b1063a0a8c8dc8cf500cd00de27b80370c5e097c02a405d810a02041ee80bb0f9d015602a800700ba108403b805f094212c40b88a6a80ef0c2417a8335174a2eec38d8b8a80bf0c2417a907f170a0ccc5c780a50e8e54f202ec055000e0f5c02e828d05a623fc02f82eb03420c0c191405d800e01dc02e8b9280ef0a1402fc02d00aa13dc2ff805f07d2143428285bb019e091c673405f8bfe00b427b8015004a28fc318942106f6148a02ec4270eb613dc00383d701d6017402f859307ce0074329405f970618bc22087ca80bb18c40038ae1005a00dc6f0405580ba017c02a849280bf0424003805d0842015401b863108aa0eac034808106aa01dc1eb84f700be01fc14582ef010a0f740458213012215dc1968e6281230af489b811d02a1022e02e80070842015404083c9006e18c422a83ab00d201dc1eb84f700be01fc1458a6d235e3c3a03fc21d04223fc45a3405f88aa29ac21081ab00d202cc050805e80ef061c0de405f8516017a02ec037005a13dc02e405f91fe2b8c3b28ad880bb18bc07d4055806e13dc4854037805e13dc01b83e50b26107c19486ef0a96115401a805500be00d402a8455098224ac2278d2d04b632cc6608c5b113e2b1a02ac3d3005900de1c081090c620154317827f00d200b42a583ab079218cc05d805d037a3b0c99280dd0b8a324424280810ab2133c7268e7b006e0dd44038761074e3af202ec05509ee36bc13f863100ee18cc2a5807f00ba0ac406284e080bb115401a862f1152132402e407f88aa18bc03f88a909ca02b203fc03d0562152403f86d1089e0d742708117087e046c1f1802a80ff00d422a81d9015a2b4452982fd05f61cf4537838522f207ec27440778a96115401a805fa9b61324569805d8c5e205a02ac687223a042400389c900b613945d640078c5e01544e7800700ba092488e810900b718c44e486bc800f015402e82cb049218bc4e780770c62016c4e48455049e3a6c00386990481016e317805b139d017602a862f005e273a02dc24903f1015627b824900aa105c01682f5011d015602a84f7082e00b4124863113b24cf40178de080ab087427b8417083641ac27b8417005a4c3c124863100aa447429140558c6200b431789d7261e166a029c35320fe08ea01fc109005b18bc03483cb003612fc02a803f005a016c0de93af038635d4029405b805a00d402e8091097e015401f801300360f2c0a0805b00fe2e2c590827f0c6618c402f407f80d201fc5c780cd066501fe034827f0c6618c402f8353019a2d1a02fc62f05163124267805f0856547202fc62f10d22d5c1098f6680b701a425f802d006a024402e814100b6) (q (ReplayFast.packedGroup 6 0xc2418884b709de1d5485e80290e0622ac2d886cf002e00941f58037099a2fd45aa88c70d2a451206bc0d7026a006416340d78cd2458437b84ef01ae025446a8135004e006404282bd0b5a018206bd161003e13bc02b83a302fe1d0a00dc7550c8a1be200cc019003501c61e2947e804715fc011405180a2108c7644051875601a40de803d063e20443d481e71d7100f673080198756108c080811b003200f40388069056e095c00482bb02263934403881104461f4c3fa8eb901b61b848bd806d0492202c7648ec71d4a16a41868d770c1e035c14b8c2904a20d0431f805081b71524980880b1d4a036c7604071807a006408d8101056e19b415d8e4d0012018489788af08aa03bc56980d71f9900f61588100803304041588101007a046c2a482b708460064038916322f22ecc48b91ff01ea19cc00f924480330064270811b02020aec15b847f0a961cd445a808108aa027c1d681010a96108c4198ad3102d006608082b70576447c2708061003202ea08dc9c90201044e0de9325235a3932080c055020200bc084c4030a2201a41e984e5158e094c03688a7197204246208c5a8213459c08984e08203095c0958081055e108c0f083550ca201840c7810121d20084a0880ba8203020401e812b06aa0abc2b881030a96108c1b28bf50c56451207dc24900a903e611989a281e303e464a8c4501f604049ea80f11809040662280fb07f6326207dcc45058601b44d088010f0203ec07c8c95024223e405f40fb8586311403682f502024adc63e830903de03ec5ed89a10ffe21fc400881d01f232540028abb0bf20c0c02a8ed9122a03749b588a1191e0f5c09f848282030c2464c831700d903ee130806081f3136c01f40f185ee2cda077c06908460eac72681bd22de0d949924003813e11540788abf00062c9c22a8a6501e203bc067820502be2bbc3a581d909d245545299117052a07149428afa81e3000c22a944127aa03ac20a84a1013e08145a88b3d161602940868a65019e2c9c3a68347040a07ac0d48aef23fa0fd4529813b24e24f6c07840ef813e2d62001c455000603e452a400388aa03bc0ec80cf0d260eac07d921709664a041a9885310ae20843bf887f0b9a486405f83fd0c2e0c3c00184fc81f703bc59080f988aa03bc0ec86e1019e08742e685510ed2294c0308295038a4a12077c455019e10540778a5905ca40bc58d40ef8eb203bc28a85070cce128a077c0eb0dc2510422a84c70eb206ec19380f101de1afc957815907a6065454b40f1871e111a077c6810e5e115407c80cf0be21b843ac850501e203ba07cc0cf0be21cfc1a98a55014a069c68040f18ed2129c52940ef819e173406791c323f20d62075c1bb0d0611b2011c2d1019d001e003802281ab001c06a40e7800e0f62071c00704c501b6003806c81bf001c08040dd800e062a067c00716890336003849c8193001c1f640c5800e0a62061c0070ced02ee003829a816b001c0b240b3800e1a9a056c0071271028e00384e68143001c21a409d800e24da04bc00715a902460038966811b001c5c6408b800e383a03fc007216501de003875c80df001c6264063800e08fa02fc0071551016e0038c6680af001c3ee4053800e31d200fc00700a6015c00f84b70cb6140426a401f80aa017c031801f0e024d7c12f401f800e007c17a805f00b6158c20684090bee002402b866d0cae1f3c1ea808d1af206242ad843a803f001c00f805500be158c20485f7001201bc22c83d480df01ec15e401f800e017c02d8563081a1024004805700a61d0c380866d0942007c03182b300de192c2df813500d201dc0c6846300fe3b0c5ad8b451daa191c5dc913b05e501fe145909680ef068c173864880df001c0b0406380aa016c9288061800e211a02fc00700b6158c20480570dee017ca4d849880bf001c2b1805704ae058202dc0070ac64d6402b840d02ee211a02bc0070dfa1bdc497836900a6178c3a1866d00ae12ec00f8839217a196c2b183e100b6017c15e82df22a20cec348405f887a05ac030405b805e0aec1a788e280af1bf437b892f06d2015c02d841500be00bc00d803480bf1bf437b892f00a6178c38087431ab2451c12f805480b7001c27784b70cda1c0402987431ab245d437e86f7125e0da43ee83e70716005417480630f1e45441ea4057800e2dc42b14055800e1072029c007081647ac25b8562807f001c2fb4037800e4a34679402d800e158a010c3090d79004e05a9096801b3904375800b92022434132400780160034010802d00a600bc31880070c5e004c3ad915d0242328c0dd862723ee44ac3658037050251fc16d948d098d00de006802d0026048402a81bb026247dc651805300160c0c318802f0c5e0f0c1848007252e047ca3f82808027002c0068021005a014c0178631000e18bc0098753050251fc1704013800e002c181800d084e2284010802d00a600bc31882d6801b014c005802f0c62001c317800d00d200fc269951d041200dc003862f00161084006803f1dc218cc18192c3116e09cc1a78cdb0f9d0036029800b005e18c46f08421001a189c319801300160524029802f0c6205bc170800b06060c24017862f048202b413f825f0602323455b837d06860882009c00b0612108400680070c5e014c318802f0502189c31985470a2205bc36b85470016) (ReplayFast.packedGroup 6 0x25ac02a4087a4a6073c043409380c2008c0fa404f8362136c26f867b05f235ac027932c811b3c9479482071bad007600e806080fb45541ce401d87a6023c014801d115e023404f800f08aa17cc03e408d87a6023c00482bf04ae43a42c7880916b900761e9808f001243a40148d85011a108c099801d016e1512046c08f21d200a421182af12d6097c16684f7082a027c47e88e5018e2b4a03ec0cb01bd01ce073806080e316dc09a406b811a095c3cd827a801b0034a58405d824200fa01ac25704da3762019c02f04bd008e007802300ba001400b8033158e0cf46604033875607bc76c83ab0145008e011805d000a005c0308055001e01b4019803506b229940d6807114a6138c531806b00dd01c60d68072806b00cc1d581ef00ba008c76c800f00da008c0028017006a10bc17e8749035a08ac035c6eb072100d60028017159100ce02e806100aa00d4036800f0e92008c0028017035201ac19e807105fa2b2c01981e510021ffc3c0887f11a602fc1fb80dd05c501c6007833d000a005c1028a5309c62d7c620403580da003c02e803505ea01c40348023000a005c1d58121194601f432c80ff0372071c33c823480fb11bc0cf81c7067a06a4039c5cd063101c6034800f0376001400b83ab00e610642378121106a2d448178a5c806b01a402e83ab006901ae011806a80df092c0df405b80b60b1a035c3ab03de3b6202ec3ab007d01060cd870e801f01b402e8c5d00820174007899100d606bc2e691c1061e15bc06d406392d6376202ec09f0081003e00780df0083003c62b8c5b00d6003c0208cb1204612c44658aa080832c74036857b23824d540d78041001e137c031931700ba195c0628c470526314a031c06d227601a425782f5227601a43a58aa107f2136202fc107126901762bd91d10e3208a202dcffb0579014e00c80d6808300fc007cb1d0082003c039806a80a34dac0304041963a01b4020857d001f003c61d404180da005c0358c5d0b9a20ea013c05529f20182007c005004e003c1d58017163a185420a80530082014463b8c69039203bc6274051820217346e2888310f61e543c0881d1046222c02d8051034e03041fe8c4b03021b1424082a50b9252f202dc2cf04ce060a029c06300be014c037805b04ce21243bf84a48083017c5568a9f00e22a92013c017001e001405e401d8b2a0e3c0a1920a801f005c062800e8023063c030400f8022460c0dd801708862c7400790f500320d9404280810c760e1c29b8060801f00440078c5b0376105400b8443163a0074013812b00ba1214248844524ea16341e383c5072e024c19f8b5702160fa40158695042a34b40208f8480bb04540dd8d79072e16dc082836307c604da013c115230606ec20a8ca3004e017404280b107d200ac28284450d92058c6bc401d8022003c62d8115002e110c58e811b00d20d94269857b00d9003ea7d944101d601f4242800e8023005c036811318b64f5420a80110332075416781f70e7e17342f8834b0cfa10e4363805501ea0182008c11318b610549ea806d000a005c58e801103a617345568c6518a22ff40d380a5094a0d2c08683f50ef604f487e8c1922fa4dac06a40118226316c0dd8759002e110c58e801d023a0044088801906ca142c18484250c75044608e806100aa4f540dd83ef0eb2005c221811b033a044425590fb093e02ec07c86d5071e0a0208ec195029e054c256811b994a003c8cc40118226018413b872f18b606ec1f781a30222004200ec11300c2015462d8759082a51049ea81bb07de123424584f710be046c397827712fa068c00e8011823a00444e3411d86ca04946c9411b87de0d6c13d84cb023600642fd411b87aa1ab41a2411380da001400b84150e8a2c742bd805500c22a8408085cd096a185c43d888b0de64dac18a8051181d04060cc805118a103d69b5831481df1b14101407180e2101a06dc6570041035e4b5806081a701dc36b40238d26008a05ac059007612b4852407186da220a028c4a50f06409a027c4a1029900a6897800908ad006e0288dbc802f458400d8017096e048420a800f0cb632441a1401b802e458409084ef009e00a437b82bb012a041405a80d30f7e007403890f50035034e0389124805300dc45583b1009e005c0908029055e00648ff84a9068a43ec05d4029802e00dc3aa8703005204844de821b00e301ec03f404f806e005c3aa91b1251e0e040148703043626f201bc01708460482012c1f1009e1dca00bc0d7004a005c156805508ba018200bc05501ae009415691610cd219c4087801f005e0c4425b84db0492097c10f800701b64a3c3c7947f00e2005400b83ab082a072ca5c87430cea034c7228e5d006e39b46da820f045a40ac73340d3a8fe0eac038806d021e195c017831105ea034c72a816903fe156c95d852b03ae1e7c3a286a121563a1c6e4889303e248aca4340d3a8fe0eac03882ad021e0c4407780d31f7e41847f1895120d903bea3f83ab005e36cc03682ad021e0bd429581dd0f4e1e2c3bb884101de1fac13a8b3908f62c72077d2ff000211e4700857b00f1036e12483110cd60bfca8e8e530a3e2d540ee87a70f16203c05487251d5100de0698f80806305bc7318dbf1db200c40a54025a2c2009494780d7062213bc3aa82c5005222ac18191f7073500968b080d70606)))) (q (q (ReplayFast.packedGroup 6 0xc600a805a8043073c00a8001057d005602a8021002a0c240e7825f000e00c40f78001021e0b140e7825f000e006c0948123008e03f40308797005603cc0e04031803630e2010c015039e097c00d853d003f001c6f040158036073c00a801f020a03f418484d700c2015406b81e918060324033401f802a048c094801b039e007c335800d00aa092408280fd04be035c030879704de019c2db930f00920c94579401f802a006c0e7804300ba018407e8c0300aa035c0f483c500cd00560008015021e0b1200ac2f50036073c00a866b06060c2401180fb001e018402a802103e60f54000801b225622d45a381cf008e097c1188cf3034a06ec6b4802d0ffa1fe400f87e100690056000801b23ee44ac0308055009622d400d805503e6018407d83090046073c12f896b043e09c400a801714a60c4c1e28030802b195c00780fb06122d1c18180cf05ea006c0e7803f03b202841e2806f002a00c404b9245009e49ec84b404b80020b12020c001039e0afc15e825f003601844b5826f04e208c411983952332034c1b480fd0b6e0e640334039a326074201ac5d7068e2d1c1928d19009601340d6900b075e2bf409e8a50803f006c2048af2802b151c3c7801f28fe005469683e908161054069400d87560172000c00100a9002e00d81cf0511000612480390a7a006c0e78061006a0c4415582ad01ae097c1a68db304de08bc0ee87a70f4a1e2c3bb887706120c0c0a4802300c6005c0dd80410f9218d4000800b001a1982000ca531b7e000403c406380c2073c01a831104be08bc18192f900360ab40a4830904920aac6d980390a7a0d340ee87a70f1609c406b82f500c60ec4384912d0942378484b85d280c70ab415580390a7a01dc2d880d125fe0106727806314a500d603080390a7a006c0e7805b00860384020803500ca06ec12f82f1032a466201ac53d0036073c6ec803512d617ec82e404180b60acc01c8043001e0184124853d0522006c0e784df04be25ac1a680cd006a08bc11881cd07de008c0818049168e01041928dbf123236f201cc0fb00fe073c18880a50072002403f82ab039e01f404a802324a6023400d8311027209343d288770f3e088c03082610106362c04390b509fe18e402a80a725f20c2c11782270ae5029e00d8e21040e3e9204ac30900fd0236181807f807200240e780610036023c892808d00fe007404a407f801201fc0f7408d8072002400d808f0436137c01f801d011a0ec402f8ff2811b00e403e80610012073c163801b011e0a7410d84df020625ac00d8ad310b101f601c800900c2073c03e8311055604e41818309028e003c02a809106420a9c0688b1114b64b941978e4e80fb00e400480610036073c03e808f224a02340f780958122108c1908286811b0024001807f805206cc942828680fb00e400481cf058e040c148801b053a023c10d800f00fe06dc020805f14a62afc03e404189be317c7f990970c8e010203fc09f130100e607d803880c7006c0e7808c8073015400d81cf00720c4433582ab049a1e9443b8061052201fc03183090046494c053806d012a440423083d518fe321c5ff80a30f7a3b6481e8d53209101fe030800f00720c440e7866b05ea006c067830903e6008c595827514b60f541c191010a3201fc59c832f01ba2c42053c0ed05064dac97c406380720b6418280950046494a01cc01b011e006c01c82b30269013e007890514a6013c5dc40418232003a01cc0610d7a008c020801b224a073c22a86bd001e494c05384e1007249448f489d28083073c030801b053a115410d84df08d6018c35e80230036073c0da8f2107aa25ac02040a7a4a600e40da84551bf1025604a82070325025600d80ae811b023410a88da80ff006c0e78dbf2962483c03f4087803638a41038faa8107006c30c407f8bae3e6a02dc01b0269010634680f9080900e600d81cf0081008614780cf05ea036407b801702f5006e02a801b039e01ec1b2801b0072048401080230126038c1ed402182560084030401b80aa006c01c805b00c2020404283030622073c1e783c900fe00b400b80050bf613dc11780aa80ff02e438587cf070e4824041405b80360c2406c800f00722d1c17a80690046295c14791d901fd006e00d807f00b5006e043801700d2016c00d8039000a06ec46a80cf0006003c53182f3205e2d7a043c05b021202143c7805b0072000c0308365075601a400d8b4703220f240168249001e0be404081cf010e425c34e845114da494c81981851f51021e030842312d6003c034801b00062d1c17c806109a201cc06e84ad1daa045c482405b80aa00fc002801706ca00e40e78059019e003c01180f114ae40bc147405983760b1c3ac93d50cde11fc04a80291a72016c0538236808b0c2400e403986ca021c0228ec300d206f401c80fb199a1e9c40780a91d8d0116043806100aa02c40498021071a073c014847f250a00ec02c87f309be25aa01dd3c300b500861c683cb0076300c05a8473004203e402240b1810e03ec94780690756006c109836524a63ba2043c311039e015412f8309004601840e7928f02560c4413680b1058a00240438564816318f40308055045e09bc136830900460c0c0e7928f02560bfc096831101f60ab497c80e50f9204e42568cf12526494c05187a70cc6360c81e40a580c2) (ReplayFast.packedGroup 5 0x2b2002c0070006005c002800f058e002402c8023006203c4000801f067a02b2003c3110016135c001c00307a60034001801d000e030c04583450175001e0068345000604d408285fb0042001c03883950381003600183d3001a005400182b501fa0414013802d078e019a00ac00d056a1794052400d8006051c006804500050036001810f005e02442f2800f05ea0c0c8fb912b058a01b400a81a5037602743fe88010f66435c00d8013001a2b4c2078fc30e1212848c8401b8ade079402f801b130100561c480130f91000e00a85e500161af401282bb004a00542f2800b0d7a195c001807b056612e404d91632129009600a85e50016536c22a8029026a11fc012801915a6003200ac5e5002900ce0358060806307d4030402d83d20182015c73300c1009e6018060804b4a14030400180023d62010c23100c1007e0008f508037000410c4015803e006c00c83d50016449409a820b04ae005415780fd072600e49a684e08037002c00a8061003617ec4b58231095a045c270401f87020f3c00dc0011cc60004005813501fa04148928061031e11544b585fb1bb203e40098231168e294c2db806703da0e641b440158036000400a825703be002c01e8061025e04d489283d501fa0e4c01688b3095223744e380ba80370e0400ac00100163982009c05500c208bc194872b004d002e000802f05ea002c009830900aa04ac0308023002a3deca408f5f0036036460a80171bb9006e0008f23010a02040f483cf00563da4068916e802b002c00983090046018400780cf00aa01a401782f5002a014c06c828f035a2684400878122122ca406e8f21001900560058013025a0184017805503d20214040802b0612097c2888233045e09bc3e7852501d2003452980170ce210cc84b401380aa004c000802f1cd9004e00a800b0026006c184951a8037004c15c801702060004017830900462d1c6ee89088027007c017825f00c2001c118826f003616dc04f8012803f005c017825f00c2006e00082b9005e08bc1848103168e294c484401580aa07cc030800b0612008c0178db304c2003c12f896b045e37e40008ed91b7e009479f400b80aa002c1848023005e0bd4095800f00c200cc117826f002a006c0068fc700d9006e1a78175000a4edc0594015800239c2006c0011cc5002e017801f0065000600583110002006c0e784230132018415f84df006e15040b9831109ba015c04485848017002c00a8001039e002415f400b802a006c04780310016040c08280212362003403081cf04be006c00a9125049219ac00088b5046201c402483251b7e294c790946706ae0102005c0150015)) (q (ReplayFast.packedGroup 3 0xc04980090002077c00c8007018e095c001809f001e0d14019800b000a05f2005c0f105ee049c5388d05122900260008019000e000c011800900ea51aa004c0030002006412b8023245a001c1a2803327d6003c04f80c700160bdc006801100a2193c134800880232a3419e83311501003600080190046458c157946a8017000c000801904ae008c91693eb013e001c0638a53157e01443278009898653ec01583bc80030004001805c800b06ec3ac83771a7212a421280728003001c000800509be000c008813508fe0e340298013007500060018023000e0b1c0048005001e024c0008e4d003e02cc83f845502ba) (q (ReplayFast.packedGroup 1 0x7bc003800501463b1a000c0010032001c063800504ae000c04f8009068a00cc75c8915224a090a004c001000a00640038003068a48b401981e2800b) (ReplayFast.packedGroup 0 0x2a80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33412 : (runProg 6 (evenMask 217) (s33412,get4 s33412 0) p33412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h38 h42 h70 h76 h84 h88 h90 h94 h96 h102 h104 h106 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33412 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z7678 u108 108),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),Z4786,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1990,Z5612,Z1990,Z1990⟩,⟨(R u127 Z2846 127),Z6812,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z176 76),Z3830,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 Z1218 88),Z5115,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2318,(R (R Z5769 u42 42) u106 106),Z2318,Z2318⟩,⟨(R u127 Z3049 127),(R (R Z6923 u6 6) u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4206 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5237 u84 84),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u49 Z2524 49),(R (R Z6038 u6 6) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3220,(R (R Z7013 u6 6) u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z732 15),(R Z4534 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5362,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2668,(R Z6450 u94 94),Z2668,Z2668⟩,⟨Z3397,Z7290,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3672,(R Z7704 u94 94),(R u65 Z26 65)⟩,⟨Z1025,Z4848,Z1025,Z1025⟩,⟨(R u104 Z2073 104),Z5671,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u88 Z2889 88),Z6842,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3868,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1265 90),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2348,(R (R Z5821 u42 42) u106 106),Z2348,Z2348⟩,⟨Z3094,(R (R Z6944 u6 6) u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z593 76),(R Z4248 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1493,(R (R Z5264 u84 84) u96 96),Z1493,Z1493⟩,⟨(R u113 Z2540 113),(R (R Z6066 u6 6) u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3249 127),Z7043,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4638,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1812,Z5381,Z1812,Z1812⟩,⟨(R Z2699 u84 84),Z6558,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3489,(R Z7350 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3730,(R Z7760 u108 108),(R u65 Z69 65)⟩,⟨Z1071,(R (R Z4884 u42 42) u106 106),Z1071,Z1071⟩,⟨Z2109,(R Z5714 u96 96),Z2109,Z2109⟩,⟨(R u49 Z2932 49),Z6881,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z3992,(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R Z5173 u42 42) u106 106),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z5852 u42 42) u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R Z3123 u108 108),(R (R Z6976 u6 6) u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z630 15),Z4302,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1522 u26 26),(R (R (R Z5293 u42 42) u84 84) u106 106),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2572 113),(R (R Z6090 u6 6) u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3267 63),(R Z7183 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4668 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1843 u40 40),Z5417,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2750,(R (R Z6721 u6 6) u70 70),Z2750,Z2750⟩,⟨Z3522,Z7396,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7794,(R u65 Z128 65)⟩,⟨Z1129,(R Z5070 u84 84),Z1129,Z1129⟩,⟨(R Z2236 u108 108),(R Z5739 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6905 u6 6) u70 70),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z4138,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,(R Z5198 u84 84),Z1377,Z1377⟩,⟨Z2470,Z5990,Z2470,Z2470⟩,⟨Z3177,(R (R Z6993 u6 6) u70 70),Z3177,Z3177⟩⟩,⟨⟨(R Z693 u6 6),Z4460,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1659,Z5317,Z1659,Z1659⟩,⟨(R u113 Z2624 113),Z6202,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3318,(R Z7244 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4761 u42 42) u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1913,(R (R Z5488 u42 42) u106 106),Z1913,Z1913⟩,⟨(R Z2800 u102 102),Z6755,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3575,(R Z7624 u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7685,(R u1 Z7 1)⟩,⟨Z974,Z4795,Z974,Z974⟩,⟨(R u104 Z2004 104),(R (R Z5636 u42 42) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2852 127),(R Z6824 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3843,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5123,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2328,(R (R Z5773 u42 42) u106 106),Z2328,Z2328⟩,⟨(R u127 Z3057 127),(R (R Z6929 u6 6) u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R Z4216 u84 84),Z512,Z512⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5244 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u113 Z2528 113),(R (R Z6043 u6 6) u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3228 u94 94),(R (R Z7024 u6 6) u70 70),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4542 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1786,(R Z5367 u96 96),Z1786,Z1786⟩,⟨Z2673,Z6462,Z2673,Z2673⟩,⟨Z3417,Z7297,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R Z7727 u94 94),(R u65 Z31 65)⟩,⟨Z1046,(R Z4853 u96 96),Z1046,Z1046⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5691 u42 42) u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u104 Z2897 104),Z6846,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1316 90),(R Z5145 u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u38 Z2356 38),(R (R Z5840 u42 42) u106 106),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3099,(R (R Z6961 u6 6) u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z603 76),Z4266,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1497 u94 94),(R Z5269 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2544 49),(R (R Z6071 u6 6) u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),Z7065,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4648,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R (R Z5399 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6618,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,Z7359,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z7766,Z88⟩,⟨Z1076,(R (R Z4888 u42 42) u106 106),Z1076,Z1076⟩,⟨(R Z2131 u106 106),(R Z5726 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2947 113),(R (R Z6886 u6 6) u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4007 u96 96),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1341,(R (R Z5177 u42 42) u106 106),Z1341,Z1341⟩,⟨(R (R Z2400 u102 102) u106 106),Z5869,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3137 63),(R (R Z6980 u6 6) u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4312,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2576 113),(R (R Z6095 u6 6) u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3271 63),Z7187,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4698,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1851 104),(R Z5454 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2764,(R (R (R Z6726 u6 6) u70 70) u108 108),Z2764,Z2764⟩,⟨Z3531,Z7451,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3793,(R Z7834 u108 108),Z141⟩,⟨(R Z1153 u24 24),Z5078,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,(R Z5745 u96 96),Z2241,Z2241⟩,⟨(R u90 Z2998 90),(R (R Z6909 u6 6) u70 70),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4158,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,(R Z5204 u84 84),Z1387,Z1387⟩,⟨(R Z2478 u40 40),Z6006,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3194,(R (R Z6998 u6 6) u70 70),Z3194,Z3194⟩⟩,⟨⟨Z704,(R (R Z4488 u42 42) u106 106),Z704,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5341 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z6302,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,(R Z7252 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z926,Z4767,Z926,Z926⟩,⟨(R Z1920 u102 102),(R (R Z5492 u42 42) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2804 u102 102),Z6762,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3586,(R (R Z7638 u94 94) u108 108),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R (R Z7692 u94 94) u108 108),(R u1 Z18 1)⟩,⟨Z984,(R Z4827 u96 96),Z984,Z984⟩,⟨(R u104 Z2010 104),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2870,Z6828,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,Z5128,Z1235,Z1235⟩,⟨Z2339,Z5783,Z2339,Z2339⟩,⟨Z3068,(R (R Z6934 u6 6) u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4230 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1456,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1456,Z1456⟩,⟨(R u113 Z2532 113),(R (R Z6054 u6 6) u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3234 63),(R (R (R Z7029 u6 6) u70 70) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4564 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1796,(R Z5372 u96 96),Z1796,Z1796⟩,⟨Z2684,(R Z6494 u94 94),Z2684,Z2684⟩,⟨Z3452,(R Z7332 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,Z7737,(R u1 Z38 1)⟩,⟨Z1052,(R Z4857 u96 96),Z1052,Z1052⟩,⟨(R u104 Z2081 104),Z5703,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6854,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3883,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1323 90),(R (R Z5150 u42 42) u106 106),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u38 Z2363 38),(R (R Z5844 u42 42) u106 106),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3110,(R (R (R Z6966 u6 6) u70 70) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4282,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1504,(R Z5273 u84 84),Z1504,Z1504⟩,⟨(R u49 Z2548 49),(R (R Z6080 u6 6) u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3258 127),(R Z7140 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4656 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1822,Z5404,Z1822,Z1822⟩,⟨(R u113 Z2731 113),Z6706,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3508,Z7366,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R Z7782 u108 108),(R u1 Z92 1)⟩,⟨Z1094,(R Z5060 u84 84),Z1094,Z1094⟩,⟨Z2189,(R Z5731 u96 96),Z2189,Z2189⟩,⟨(R u113 Z2956 113),(R (R Z6891 u6 6) u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,Z4028,Z406,Z406⟩,⟨Z1363,Z5189,Z1363,Z1363⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5955 u6 6) u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3153 127),(R (R (R Z6984 u6 6) u70 70) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4422,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5302 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),(R (R Z6100 u6 6) u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3291 127),(R Z7227 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z876,Z4710,Z876,Z876⟩,⟨Z1860,(R Z5462 u96 96),Z1860,Z1860⟩,⟨(R u38 Z2773 38),(R (R Z6730 u6 6) u70 70),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3543,(R Z7579 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z154,Z3800,(R Z7843 u108 108),Z154⟩,⟨(R u88 Z1159 88),Z5084,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2259,(R Z5749 u96 96),Z2259,Z2259⟩,⟨(R u90 Z3009 90),(R (R Z6914 u6 6) u70 70),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4172,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1392,(R (R Z5211 u84 84) u96 96),Z1392,Z1392⟩,⟨(R u104 Z2500 104),Z6022,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3198,(R (R (R Z7004 u6 6) u70 70) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z720 u94 94),Z4506,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5350,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2654,(R Z6407 u94 94),Z2654,Z2654⟩,⟨Z3341,(R Z7260 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z940,(R (R Z4773 u84 84) u96 96),Z940,Z940⟩,⟨(R u38 Z1930 38),Z5594,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2814 63),Z6769,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3595,(R Z7642 u94 94),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7696 u94 94),(R u65 Z22 65)⟩,⟨(R Z992 u24 24),(R Z4838 u96 96),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u104 Z2063 104),(R Z5662 u96 96),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6835 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1259 u26 26),Z5136,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2343,Z5788,Z2343,Z2343⟩,⟨Z3087,(R (R Z6938 u6 6) u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z551 79),(R Z4240 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1473,(R (R Z5258 u84 84) u96 96),Z1473,Z1473⟩,⟨(R u113 Z2536 113),(R (R (R Z6060 u6 6) u70 70) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),(R (R Z7033 u6 6) u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4624 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1801,Z5377,Z1801,Z1801⟩,⟨(R Z2695 u84 84),Z6538,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3460,Z7342,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,Z7746,(R u1 Z45 1)⟩,⟨Z1063,Z4866,Z1063,Z1063⟩,⟨(R Z2104 u42 42),Z5707,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2920 49),(R Z6875 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3982 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1330 90),Z5155,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2378,(R (R Z5848 u42 42) u106 106),Z2378,Z2378⟩,⟨Z3119,(R (R (R Z6971 u6 6) u70 70) u94 94),Z3119,Z3119⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4290,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1514,(R (R (R Z5285 u42 42) u84 84) u106 106),Z1514,Z1514⟩,⟨(R u113 Z2568 113),(R (R Z6086 u6 6) u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3263 127),Z7173,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4660 u42 42) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1832,Z5412,Z1832,Z1832⟩,⟨(R u113 Z2739 113),(R (R Z6716 u6 6) u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3515,Z7386,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7788 u108 108),(R u65 Z117 65)⟩,⟨(R u88 Z1106 88),(R Z5065 u84 84),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2214,(R (R (R Z5735 u42 42) u96 96) u106 106),Z2214,Z2214⟩,⟨Z2976,(R (R Z6899 u6 6) u70 70),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),Z4048,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z5193 u84 84),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5970,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3164 127),(R (R (R Z6989 u6 6) u70 70) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,(R (R Z4444 u42 42) u106 106),Z671,Z671⟩,⟨(R Z1628 u24 24),(R Z5309 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),Z6182,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3296 127),Z7235,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z887,Z4726,Z887,Z887⟩,⟨(R u38 Z1873 38),Z5469,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2788,Z6748,Z2788,Z2788⟩,⟨Z3559,(R Z7586 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3826,(R Z7848 u108 108),(R Z165 u12 12)⟩,⟨Z1167,(R Z5091 u96 96),Z1167,Z1167⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z5761 u42 42) u106 106),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u63 Z3024 63),(R (R Z6919 u6 6) u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z4186,(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1401,(R Z5218 u84 84),Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R (R Z6032 u6 6) u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3211,(R (R Z7008 u6 6) u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4526 u42 42) u96 96) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5356 u42 42) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2664,Z6418,Z2664,Z2664⟩,⟨Z3359,(R Z7284 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z962,(R Z4780 u84 84),Z962,Z962⟩,⟨(R (R u38 (R Z1947 u6 6) 38) u40 40),(R Z5604 u96 96),(R (R u38 (R Z1947 u6 6) 38) u40 40),(R (R u38 (R Z1947 u6 6) 38) u40 40)⟩,⟨(R u127 Z2834 127),Z6777,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,Z7649,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7679 u108 108),(R u1 Z4 1)⟩,⟨Z969,(R Z4788 u96 96),Z969,Z969⟩,⟨(R Z1998 u40 40),Z5615,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2847 127),(R Z6818 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z178 76),Z3831,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1224 88),(R Z5116 u96 96),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2319,(R (R Z5770 u42 42) u106 106),Z2319,Z2319⟩,⟨(R u127 Z3050 127),(R (R Z6924 u6 6) u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R (R Z4210 u84 84) u96 96),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u113 Z2525 113),(R (R Z6039 u6 6) u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3225 u94 94),(R (R Z7014 u6 6) u70 70),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4537 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R Z5363 u96 96),Z1765,Z1765⟩,⟨Z2669,Z6454,Z2669,Z2669⟩,⟨Z3399,Z7291,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,(R Z7708 u94 94),(R u65 Z27 65)⟩,⟨Z1032,(R Z4849 u96 96),Z1032,Z1032⟩,⟨(R u104 Z2074 104),(R (R Z5687 u42 42) u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 Z2891 104),(R Z6843 u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3874,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1267 90),(R Z5142 u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u38 Z2350 38),(R (R Z5822 u42 42) u106 106),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3095,(R (R Z6945 u6 6) u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z594 76),(R Z4250 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1494 u94 94),(R (R Z5265 u84 84) u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2541,(R (R Z6067 u6 6) u70 70),Z2541,Z2541⟩,⟨(R u127 Z3250 127),(R Z7048 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4640,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1813,(R (R Z5390 u42 42) u106 106),Z1813,Z1813⟩,⟨Z2700,Z6566,Z2700,Z2700⟩,⟨Z3491,Z7353,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,(R Z7761 u108 108),(R u65 Z70 65)⟩,⟨Z1072,(R (R Z4885 u42 42) u106 106),Z1072,Z1072⟩,⟨Z2121,(R Z5715 u96 96),Z2121,Z2121⟩,⟨(R u113 Z2940 113),Z6882,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4000,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1338 90),(R (R Z5174 u42 42) u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2397 u106 106),Z5857,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3124,(R (R (R Z6977 u6 6) u70 70) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),Z4304,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1525 u26 26),(R (R (R Z5294 u42 42) u84 84) u106 106),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2573 113),(R (R Z6091 u6 6) u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3268 63),Z7184,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4672 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1844 u40 40),(R (R Z5436 u42 42) u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2753,(R (R Z6722 u6 6) u70 70),Z2753,Z2753⟩,⟨Z3525,(R Z7434 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3771,Z7795,(R u65 Z129 65)⟩,⟨Z1141,(R Z5071 u84 84),Z1141,Z1141⟩,⟨(R Z2237 u108 108),(R Z5740 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R (R Z6906 u6 6) u70 70) u94 94),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z441 65),Z4142,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R Z5200 u84 84),Z1381,Z1381⟩,⟨(R Z2475 u40 40),Z5992,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3182,(R (R Z6995 u6 6) u70 70),Z3182,Z3182⟩⟩,⟨⟨Z694,Z4466,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5320 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6222,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,(R Z7245 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z913 u84 84),Z4762,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1917,(R (R Z5489 u42 42) u106 106),Z1917,Z1917⟩,⟨Z2801,(R Z6759 u108 108),Z2801,Z2801⟩,⟨Z3581,Z7630,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,Z7687,(R u1 Z9 1)⟩,⟨Z978,Z4797,Z978,Z978⟩,⟨(R u104 Z2006 104),(R (R Z5637 u42 42) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2855,Z6825,Z2855,Z2855⟩⟩,⟨⟨Z194,Z3847,Z194,Z194⟩,⟨(R (R u88 Z1232 88) u96 96),Z5125,(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2329,Z5776,Z2329,Z2329⟩,⟨(R u127 Z3061 127),(R (R Z6930 u6 6) u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4224 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,(R Z5246 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R (R Z6050 u6 6) u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3229 u94 94),(R (R Z7025 u6 6) u70 70),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4544 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1787,(R Z5369 u96 96),Z1787,Z1787⟩,⟨Z2678,Z6482,Z2678,Z2678⟩,⟨Z3418,Z7304,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R Z7730 u94 94),(R u65 Z34 65)⟩,⟨Z1048,(R Z4854 u96 96),Z1048,Z1048⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5692 u42 42) u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u88 Z2898 88),Z6847,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1317 90),(R Z5146 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u38 Z2357 38),(R (R Z5841 u42 42) u106 106),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3101,(R (R Z6962 u6 6) u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z605 76),(R Z4270 u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1499,(R (R (R Z5270 u42 42) u84 84) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R (R Z6072 u6 6) u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3254 127),(R Z7118 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4650 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1818,(R (R Z5400 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2713 49),Z6662,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3498,Z7360,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,Z7767,(R u1 Z89 1)⟩,⟨Z1081,Z4893,Z1081,Z1081⟩,⟨(R Z2133 u106 106),(R Z5727 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),(R (R Z6888 u6 6) u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4018,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1343,Z5184,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5872,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3140 63),(R (R Z6981 u6 6) u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4340,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5299 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2577 113),(R (R Z6096 u6 6) u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3272 63),(R Z7191 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4700,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1854,(R (R (R Z5457 u42 42) u96 96) u106 106),Z1854,Z1854⟩,⟨(R u38 Z2765 38),(R (R Z6727 u6 6) u70 70),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3536,Z7488,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z147,Z3794,(R Z7835 u108 108),Z147⟩,⟨(R Z1154 u24 24),(R (R Z5081 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2247,(R Z5746 u96 96),Z2247,Z2247⟩,⟨Z3002,(R (R Z6911 u6 6) u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,(R Z5205 u84 84),Z1388,Z1388⟩,⟨(R Z2479 u40 40),(R Z6010 u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3195,(R (R Z6999 u6 6) u70 70),Z3195,Z3195⟩⟩,⟨⟨Z710,Z4494,Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5342,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z6310,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3328,Z7254,Z3328,Z3328⟩⟩,⟨⟨Z934,(R Z4768 u84 84),Z934,Z934⟩,⟨(R Z1922 u102 102),(R (R Z5493 u42 42) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2805 u102 102),Z6763,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3587,(R Z7639 u94 94),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7693 u94 94),(R u65 Z19 65)⟩,⟨Z985,(R (R Z4831 u42 42) u106 106),Z985,Z985⟩,⟨Z2029,(R Z5659 u96 96),Z2029,Z2029⟩,⟨(R Z2880 u40 40),(R Z6829 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1247,(R (R Z5131 u42 42) u106 106),Z1247,Z1247⟩,⟨Z2340,Z5784,Z2340,Z2340⟩,⟨Z3071,(R (R (R Z6935 u6 6) u70 70) u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4232 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1465,(R Z5253 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2533 113),(R (R Z6056 u6 6) u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3235 63),(R (R (R Z7030 u6 6) u70 70) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4568,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1798,Z5374,Z1798,Z1798⟩,⟨Z2685,(R Z6522 u94 94),Z2685,Z2685⟩,⟨Z3455,(R Z7338 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,Z7738,(R u1 Z39 1)⟩,⟨Z1053,(R Z4858 u96 96),Z1053,Z1053⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5704,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6869 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1324 90),Z5152,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2364,(R (R Z5845 u42 42) u106 106),Z2364,Z2364⟩,⟨Z3112,(R (R Z6968 u6 6) u70 70),Z3112,Z3112⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4284,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1508,(R Z5274 u84 84),Z1508,Z1508⟩,⟨(R u49 Z2549 49),(R (R (R Z6082 u6 6) u70 70) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3259 127),Z7142,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4657 u42 42) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1826,Z5406,Z1826,Z1826⟩,⟨(R u113 Z2732 113),(R (R Z6713 u6 6) u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3510,Z7367,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,Z7784,(R u1 Z104 1)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z5061 u84 84),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2191,(R (R (R Z5732 u42 42) u96 96) u106 106),Z2191,Z2191⟩,⟨(R u113 Z2958 113),(R (R Z6893 u6 6) u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4032,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,Z5190,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5956 u6 6) u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3154 127),(R (R (R Z6986 u6 6) u70 70) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4426 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5303 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6130,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),Z7228,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z877,Z4712,Z877,Z877⟩,⟨(R u104 Z1863 104),(R Z5463 u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2775,Z6732,Z2775,Z2775⟩,⟨Z3553,(R (R Z7583 u94 94) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z160,Z3813,(R Z7845 u108 108),Z160⟩,⟨(R u88 Z1161 88),Z5085,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2263 u42 42),(R Z5750 u96 96),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3012 u106 106),(R (R Z6915 u6 6) u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z4174,(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1393,(R Z5212 u84 84),Z1393,Z1393⟩,⟨(R Z2503 u108 108),Z6026,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3201,(R (R Z7005 u6 6) u70 70),Z3201,Z3201⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4510,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1712,Z5351,Z1712,Z1712⟩,⟨Z2655,Z6410,Z2655,Z2655⟩,⟨Z3351,Z7262,Z3351,Z3351⟩⟩,⟨⟨Z941,(R Z4774 u84 84),Z941,Z941⟩,⟨(R u38 Z1932 38),Z5597,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2815 63),(R Z6774 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3602,Z7643,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R (R Z7700 u94 94) u108 108),(R u65 Z23 65)⟩,⟨(R Z995 u24 24),(R (R Z4842 u42 42) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 Z2064 104),(R (R Z5665 u42 42) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6836 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z244 u70 70),Z3863,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1260 u26 26),Z5137,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2344,(R (R Z5818 u42 42) u106 106),Z2344,Z2344⟩,⟨Z3088,(R (R (R Z6941 u6 6) u70 70) u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z555 79),(R Z4242 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,(R (R Z5260 u84 84) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2537 113),(R (R Z6062 u6 6) u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3244 63),(R (R Z7034 u6 6) u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4628,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,Z5378,Z1808,Z1808⟩,⟨(R Z2696 u84 84),Z6546,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3464,(R Z7343 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,(R Z7754 u108 108),(R u65 Z63 65)⟩,⟨Z1064,Z4867,Z1064,Z1064⟩,⟨(R Z2105 u42 42),(R (R (R Z5710 u42 42) u96 96) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2921 49),(R Z6876 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,(R Z3984 u84 84),Z349,Z349⟩,⟨(R u90 Z1334 90),Z5156,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2384,(R (R Z5849 u42 42) u106 106),Z2384,Z2384⟩,⟨(R Z3120 u108 108),(R (R Z6972 u6 6) u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z618,Z4294,Z618,Z618⟩,⟨Z1515,(R Z5288 u84 84),Z1515,Z1515⟩,⟨(R u113 Z2569 113),(R (R Z6087 u6 6) u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3264,Z7175,Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4662 u42 42) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1833,Z5413,Z1833,Z1833⟩,⟨(R u113 Z2743 113),(R (R Z6718 u6 6) u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,(R Z7389 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R Z7789 u108 108),(R u65 Z118 65)⟩,⟨Z1109,(R (R (R Z5066 u42 42) u84 84) u106 106),Z1109,Z1109⟩,⟨Z2229,(R (R (R Z5736 u42 42) u96 96) u106 106),Z2229,Z2229⟩,⟨(R Z2986 u42 42),(R (R Z6900 u6 6) u70 70),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4122 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R Z5195 u84 84),Z1370,Z1370⟩,⟨Z2454,Z5978,Z2454,Z2454⟩,⟨(R u127 Z3165 127),(R (R (R Z6990 u6 6) u70 70) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z683,Z4450,Z683,Z683⟩,⟨Z1629,(R Z5310 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2621 113),Z6186,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3298 127),Z7236,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4751 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1897,Z5472,Z1897,Z1897⟩,⟨Z2790,Z6752,Z2790,Z2790⟩,⟨Z3560,Z7588,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3827,Z7850,(R Z166 u12 12)⟩,⟨Z1181,(R (R Z5095 u42 42) u106 106),Z1181,Z1181⟩,⟨Z2295,Z5764,Z2295,Z2295⟩,⟨(R u63 Z3025 63),(R (R Z6920 u6 6) u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4190 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1403,(R Z5221 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2514 49),(R (R Z6034 u6 6) u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3214,(R (R Z7010 u6 6) u70 70),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4527 u42 42) u96 96) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5359,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2665,Z6426,Z2665,Z2665⟩,⟨Z3392,(R Z7285 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R Z964 u84 84),(R Z4782 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u38 (R Z1948 u6 6) 38) u40 40),(R Z5605 u96 96),(R (R u38 (R Z1948 u6 6) 38) u40 40),(R (R u38 (R Z1948 u6 6) 38) u40 40)⟩,⟨(R u127 Z2837 127),Z6778,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,(R Z7655 u108 108),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7682,(R u1 Z5 1)⟩,⟨Z972,Z4789,Z972,Z972⟩,⟨(R Z2001 u40 40),Z5616,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2849 127),Z6819,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z182 76),Z3832,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),Z5117,(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2326,(R (R Z5771 u42 42) u106 106),Z2326,Z2326⟩,⟨(R u127 Z3051 127),(R (R Z6926 u6 6) u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R (R Z4212 u84 84) u96 96),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 Z1424 90),(R Z5241 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2526 113),(R (R Z6040 u6 6) u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3226 u94 94),(R (R Z7015 u6 6) u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4538 u96 96),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1770,(R Z5365 u96 96),Z1770,Z1770⟩,⟨Z2670,Z6456,Z2670,Z2670⟩,⟨Z3412,Z7292,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,(R (R Z7723 u94 94) u108 108),(R u65 Z28 65)⟩,⟨Z1044,(R Z4851 u96 96),Z1044,Z1044⟩,⟨(R u104 Z2075 104),(R (R Z5689 u42 42) u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u88 Z2892 88),Z6844,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3875,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1268 90),(R Z5143 u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2351,(R (R Z5838 u42 42) u106 106),Z2351,Z2351⟩,⟨Z3096,(R (R Z6959 u6 6) u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z599 76),Z4256,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1495 u94 94),(R (R Z5266 u84 84) u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2542 49),(R (R Z6068 u6 6) u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),Z7050,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z758,Z4642,Z758,Z758⟩,⟨Z1814,Z5393,Z1814,Z1814⟩,⟨(R u49 Z2701 49),Z6568,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3493,Z7356,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R Z7762 u108 108),(R u65 Z71 65)⟩,⟨Z1074,(R (R Z4886 u42 42) u106 106),Z1074,Z1074⟩,⟨Z2122,(R Z5716 u96 96),Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R (R Z6884 u6 6) u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z4002,(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨(R (R u90 Z1339 90) u94 94),(R (R Z5175 u42 42) u106 106),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R Z2398 u102 102),Z5860,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3127 63),(R (R Z6978 u6 6) u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4306,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2574 113),(R (R Z6092 u6 6) u70 70),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3269 63),Z7185,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4680,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1845 104),(R (R Z5447 u42 42) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2755,(R (R Z6723 u6 6) u70 70),Z2755,Z2755⟩,⟨Z3527,(R Z7441 u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,Z7796,(R u65 Z130 65)⟩,⟨Z1142,(R Z5072 u84 84),Z1142,Z1142⟩,⟨(R Z2238 u108 108),(R Z5742 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2992,(R (R Z6907 u6 6) u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R (R (R Z5201 u42 42) u84 84) u106 106),Z1382,Z1382⟩,⟨(R Z2476 u40 40),Z5994,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3188,(R (R (R Z6996 u6 6) u70 70) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R Z695 u6 6),(R Z4470 u96 96),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5323,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z6226,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3322,(R Z7247 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z917,Z4764,Z917,Z917⟩,⟨(R Z1918 u102 102),(R (R Z5490 u42 42) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2802 u102 102),Z6760,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3582,(R Z7633 u94 94),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R Z7688 u94 94),(R u1 Z12 1)⟩,⟨Z979,(R Z4802 u96 96),Z979,Z979⟩,⟨(R u104 Z2007 104),(R Z5653 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2859,Z6826,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z211 1),Z3848,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5126,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2330,Z5779,Z2330,Z2330⟩,⟨(R u127 Z3062 127),(R (R Z6931 u6 6) u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4226 u42 42) u84 84) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R (R Z5247 u84 84) u96 96),Z1452,Z1452⟩,⟨(R u113 Z2530 113),(R (R Z6051 u6 6) u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3232 63),(R (R (R Z7027 u6 6) u70 70) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4546 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1788,(R Z5370 u96 96),Z1788,Z1788⟩,⟨Z2679,Z6486,Z2679,Z2679⟩,⟨Z3420,Z7329,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3697,(R Z7732 u94 94),Z35⟩,⟨Z1049,(R Z4855 u96 96),Z1049,Z1049⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5698,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u88 Z2900 88),(R Z6851 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z334 79),Z3881,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1318 90),(R Z5147 u96 96),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2358,(R (R Z5842 u42 42) u106 106),Z2358,Z2358⟩,⟨Z3106,(R (R Z6963 u6 6) u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z608 76),Z4274,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1502,(R Z5271 u84 84),Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R (R Z6078 u6 6) u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3256 127),(R Z7132 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4652 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1820,(R (R Z5401 u42 42) u106 106),Z1820,Z1820⟩,⟨(R u49 Z2719 49),Z6690,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3500,Z7361,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,Z7768,(R u1 Z90 1)⟩,⟨Z1083,Z4899,Z1083,Z1083⟩,⟨(R Z2134 u106 106),(R Z5729 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),(R (R Z6889 u6 6) u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4020,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1344,Z5187,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5879 u6 6) u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3151 127),(R (R (R Z6982 u6 6) u70 70) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4342 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5300 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2593,(R (R Z6098 u6 6) u70 70),Z2593,Z2593⟩,⟨(R u63 Z3273 63),Z7199,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4706,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1856 104),(R Z5458 u96 96),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u38 Z2767 38),(R (R Z6728 u6 6) u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3540,(R Z7567 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z148,Z3797,Z7840,Z148⟩,⟨(R u88 Z1156 88),Z5082,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2248,(R Z5747 u96 96),Z2248,Z2248⟩,⟨(R u90 Z3004 90),(R (R (R Z6912 u6 6) u70 70) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4162 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,(R Z5206 u84 84),Z1389,Z1389⟩,⟨(R u104 Z2494 104),Z6014,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3196,(R (R Z7000 u6 6) u70 70),Z3196,Z3196⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4498,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5345 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z6338,Z2645,Z2645⟩,⟨Z3331,Z7255,Z3331,Z3331⟩⟩,⟨⟨Z935,(R Z4771 u84 84),Z935,Z935⟩,⟨Z1923,(R Z5587 u96 96),Z1923,Z1923⟩,⟨Z2806,Z6767,Z2806,Z2806⟩,⟨Z3589,(R Z7640 u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7694 u94 94),(R u65 Z20 65)⟩,⟨Z986,Z4834,Z986,Z986⟩,⟨(R u104 Z2061 104),(R Z5660 u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2881 u24 24),(R Z6833 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1248,Z5134,Z1248,Z1248⟩,⟨Z2341,Z5785,Z2341,Z2341⟩,⟨Z3085,(R (R Z6936 u6 6) u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4234 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,(R Z5254 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R (R (R Z6058 u6 6) u70 70) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3237 63),(R (R Z7031 u6 6) u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4576,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1799,(R (R Z5375 u42 42) u106 106),Z1799,Z1799⟩,⟨Z2687,Z6534,Z2687,Z2687⟩,⟨Z3456,Z7340,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,Z7739,(R u1 Z43 1)⟩,⟨Z1057,(R (R Z4861 u42 42) u106 106),Z1057,Z1057⟩,⟨Z2083,Z5705,Z2083,Z2083⟩,⟨Z2912,Z6871,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1328 90),Z5153,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u38 Z2368 38),(R (R Z5846 u42 42) u106 106),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3115,(R (R Z6969 u6 6) u70 70),Z3115,Z3115⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4286 u42 42) u106 106),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1509,(R Z5275 u84 84),Z1509,Z1509⟩,⟨(R u49 Z2550 49),(R (R (R Z6083 u6 6) u70 70) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3260 127),(R Z7164 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4658 u42 42) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1827,Z5407,Z1827,Z1827⟩,⟨(R u113 Z2733 113),(R (R Z6714 u6 6) u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3512,Z7368,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,Z7785,(R u65 Z115 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z5062 u84 84) u96 96),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2198,(R (R (R Z5733 u42 42) u96 96) u106 106),Z2198,Z2198⟩,⟨Z2961,(R (R (R Z6896 u6 6) u70 70) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z411 1),Z4034,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1366,Z5191,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5958,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3162 127),(R (R (R (R Z6987 u6 6) u70 70) u94 94) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4438,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1622,(R Z5307 u84 84),Z1622,Z1622⟩,⟨(R u49 Z2598 49),Z6158,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3293 127),(R Z7233 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z885 u26 26),Z4716,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1868 u108 108),(R (R Z5466 u42 42) u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2781,Z6738,Z2781,Z2781⟩,⟨Z3555,(R Z7584 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3817,(R Z7846 u108 108),(R Z163 u12 12)⟩,⟨(R u88 Z1162 88),Z5086,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5751 u96 96),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3018,(R (R Z6916 u6 6) u70 70),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z4178,(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1394,(R Z5214 u84 84),Z1394,Z1394⟩,⟨(R u49 Z2509 49),(R (R Z6030 u6 6) u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3208,(R (R Z7006 u6 6) u70 70),Z3208,Z3208⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4522 u96 96),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1736 u42 42),(R Z5352 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2656,Z6412,Z2656,Z2656⟩,⟨Z3352,(R Z7278 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z960,(R Z4776 u84 84),Z960,Z960⟩,⟨(R u38 Z1941 38),(R Z5598 u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2823 63),Z6775,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3604,(R Z7647 u108 108),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3658,(R Z7701 u94 94),(R u65 Z24 65)⟩,⟨(R Z996 u24 24),Z4845,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u104 Z2065 104),Z5668,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6837 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨(R u90 Z1262 90),(R Z5138 u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2345,(R (R Z5819 u42 42) u106 106),Z2345,Z2345⟩,⟨Z3091,(R (R Z6942 u6 6) u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z556 79),(R Z4244 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R (R (R (R Z5261 u42 42) u84 84) u96 96) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2538 113),(R (R Z6063 u6 6) u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3247 63),(R (R Z7035 u6 6) u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4630,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,Z5379,Z1809,Z1809⟩,⟨(R Z2697 u84 84),Z6548,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3465,(R Z7344 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,Z7756,(R u65 Z64 65)⟩,⟨Z1065,Z4882,Z1065,Z1065⟩,⟨(R Z2107 u42 42),(R Z5711 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2927 49),(R Z6877 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z353,Z3986,Z353,Z353⟩,⟨(R (R u90 Z1335 90) u94 94),(R (R Z5165 u42 42) u106 106),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2390,(R (R Z5850 u42 42) u106 106),Z2390,Z2390⟩,⟨(R Z3121 u108 108),(R (R Z6973 u6 6) u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4298,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,(R Z5291 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2570 113),(R (R Z6088 u6 6) u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3265 63),Z7176,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4664 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1834,Z5414,Z1834,Z1834⟩,⟨(R u113 Z2744 113),(R (R Z6719 u6 6) u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3519,Z7392,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R Z7790 u108 108),(R u65 Z126 65)⟩,⟨(R u88 Z1115 88),(R Z5067 u84 84),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2230,(R (R (R Z5737 u42 42) u96 96) u106 106),Z2230,Z2230⟩,⟨(R Z2987 u26 26),(R (R Z6901 u6 6) u70 70),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4124 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R Z5196 u84 84),Z1375,Z1375⟩,⟨Z2466,Z5982,Z2466,Z2466⟩,⟨(R u127 Z3166 127),(R (R (R Z6991 u6 6) u70 70) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,Z4454,Z690,Z690⟩,⟨(R Z1630 u24 24),(R Z5311 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2622 113),(R Z6190 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R Z3316 u96 96),Z7237,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z889 u26 26),Z4756,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1911,(R (R Z5481 u42 42) u106 106),Z1911,Z1911⟩,⟨Z2794,(R Z6753 u94 94),Z2794,Z2794⟩,⟨Z3561,(R Z7592 u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3828,Z7852,(R Z167 u12 12)⟩,⟨(R u88 Z1211 88),Z5098,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2300,Z5767,Z2300,Z2300⟩,⟨(R u63 Z3037 63),(R (R (R Z6921 u6 6) u70 70) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4202 u84 84),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1412,(R Z5235 u84 84),Z1412,Z1412⟩,⟨(R u49 Z2515 49),(R (R Z6035 u6 6) u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3215,(R (R (R Z7011 u6 6) u70 70) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z729 15),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1761 u102 102),Z5360,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2666,Z6438,Z2666,Z2666⟩,⟨Z3393,(R Z7286 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R Z965 u84 84),(R Z4783 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R u38 (R Z1950 u6 6) 38) u40 40),(R Z5607 u96 96),(R (R u38 (R Z1950 u6 6) 38) u40 40),(R (R u38 (R Z1950 u6 6) 38) u40 40)⟩,⟨(R u127 Z2840 127),Z6783,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,Z7656,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7684,(R u1 Z6 1)⟩,⟨Z973,Z4791,Z973,Z973⟩,⟨(R Z2002 u40 40),(R (R Z5634 u42 42) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2850 127),Z6820,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z185 76),Z3842,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R Z5120 u42 42) u106 106),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2327,(R (R Z5772 u42 42) u106 106),Z2327,Z2327⟩,⟨(R u127 Z3056 127),(R (R (R Z6927 u6 6) u70 70) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4214 u84 84),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u76 Z1430 76),(R Z5243 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2527 113),(R (R Z6042 u6 6) u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3227 u94 94),(R (R Z7023 u6 6) u70 70),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4539 u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1782,(R (R (R Z5366 u42 42) u96 96) u106 106),Z1782,Z1782⟩,⟨Z2671,Z6458,Z2671,Z2671⟩,⟨Z3413,(R Z7296 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,(R (R Z7724 u94 94) u108 108),(R u65 Z29 65)⟩,⟨Z1045,(R (R (R Z4852 u42 42) u96 96) u106 106),Z1045,Z1045⟩,⟨(R u104 Z2076 104),(R (R Z5690 u42 42) u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6845,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3878,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,(R Z5144 u96 96),Z1287,Z1287⟩,⟨Z2352,(R (R Z5839 u42 42) u106 106),Z2352,Z2352⟩,⟨Z3097,(R (R (R Z6960 u6 6) u70 70) u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z602 76),Z4262,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1496 u94 94),(R (R Z5267 u84 84) u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2543 49),(R (R Z6070 u6 6) u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),Z7058,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4646,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,(R (R Z5397 u42 42) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2706 49),Z6590,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,(R Z7357 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3735,Z7763,(R Z87 u70 70)⟩,⟨Z1075,(R (R Z4887 u42 42) u106 106),Z1075,Z1075⟩,⟨(R Z2130 u106 106),(R (R (R Z5725 u42 42) u96 96) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2946 113),(R (R Z6885 u6 6) u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4004,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R u90 Z1340 90) u94 94),(R (R Z5176 u42 42) u106 106),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5865,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3128 63),(R (R Z6979 u6 6) u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4310,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5296 u42 42) u84 84) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),(R (R Z6094 u6 6) u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3270 63),Z7186,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4688,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z1850 104),Z5453,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2762,(R (R Z6725 u6 6) u70 70),Z2762,Z2762⟩,⟨Z3528,Z7450,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3774,Z7806,Z139⟩,⟨(R Z1151 u24 24),Z5075,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2240 u108 108),(R Z5744 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z2995 90),(R (R Z6908 u6 6) u70 70),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4146 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,(R Z5202 u84 84),Z1383,Z1383⟩,⟨Z2477,Z5998,Z2477,Z2477⟩,⟨Z3190,(R (R Z6997 u6 6) u70 70),Z3190,Z3190⟩⟩,⟨⟨(R Z697 u6 6),Z4482,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5340,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z6298,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,Z7248,Z3324,Z3324⟩⟩,⟨⟨Z922,Z4766,Z922,Z922⟩,⟨(R Z1919 u102 102),(R (R Z5491 u42 42) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2803 u102 102),Z6761,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3585,(R Z7634 u94 94),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R Z7689 u94 94),(R u1 Z15 1)⟩,⟨Z980,(R (R Z4806 u42 42) u106 106),Z980,Z980⟩,⟨(R u104 Z2009 104),(R Z5655 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2860,Z6827,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z213 1),Z3849,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z5127 u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2331,Z5782,Z2331,Z2331⟩,⟨(R u127 Z3063 127),(R (R Z6933 u6 6) u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4228 u42 42) u84 84) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1454,(R Z5248 u84 84),Z1454,Z1454⟩,⟨(R u113 Z2531 113),(R (R Z6052 u6 6) u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3233 63),(R (R (R Z7028 u6 6) u70 70) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4550 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1789,(R Z5371 u96 96),Z1789,Z1789⟩,⟨Z2681,Z6490,Z2681,Z2681⟩,⟨Z3451,Z7330,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,(R Z7736 u108 108),(R u1 Z37 1)⟩,⟨Z1051,(R Z4856 u96 96),Z1051,Z1051⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5702,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6852,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3882,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1322 90),Z5149,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u38 Z2362 38),(R (R Z5843 u42 42) u106 106),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3108,(R (R Z6965 u6 6) u70 70),Z3108,Z3108⟩⟩,⟨⟨(R u76 Z612 76),Z4276,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1503,(R Z5272 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R (R Z6079 u6 6) u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3257 127),Z7134,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4654 u42 42) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1821,(R (R Z5402 u42 42) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2727 113),Z6702,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,(R Z7365 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,Z7774,(R u1 Z91 1)⟩,⟨Z1085,(R Z5057 u84 84),Z1085,Z1085⟩,⟨Z2135,(R Z5730 u96 96),Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R (R (R Z6890 u6 6) u70 70) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4024 u42 42) u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1355,Z5188,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5954 u6 6) u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3152 127),(R (R (R Z6983 u6 6) u70 70) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4344 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5301 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,(R (R Z6099 u6 6) u70 70),Z2594,Z2594⟩,⟨(R u63 Z3274 63),(R Z7216 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z864,Z4708,Z864,Z864⟩,⟨(R u104 Z1857 104),(R Z5461 u96 96),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u38 Z2769 38),(R (R Z6729 u6 6) u70 70),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3542,(R Z7578 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z153,Z3799,Z7842,Z153⟩,⟨(R u88 Z1158 88),Z5083,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2250,(R Z5748 u96 96),Z2250,Z2250⟩,⟨(R u90 Z3006 90),(R (R Z6913 u6 6) u70 70),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z459,(R (R Z4164 u42 42) u106 106),Z459,Z459⟩,⟨Z1390,(R Z5207 u84 84),Z1390,Z1390⟩,⟨(R u104 Z2495 104),Z6018,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3197,(R (R Z7001 u6 6) u70 70),Z3197,Z3197⟩⟩,⟨⟨(R Z719 u70 70),Z4502,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5348,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R Z6405 u94 94),Z2647,Z2647⟩,⟨Z3335,Z7256,Z3335,Z3335⟩⟩,⟨⟨Z938,(R Z4772 u84 84),Z938,Z938⟩,⟨(R u38 Z1929 38),(R (R Z5591 u42 42) u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2808 63),(R Z6768 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3591,(R Z7641 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7695 u94 94),(R u65 Z21 65)⟩,⟨Z990,Z4836,Z990,Z990⟩,⟨(R u104 Z2062 104),(R Z5661 u96 96),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6834 u94 94) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1256 u26 26),Z5135,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2342,Z5786,Z2342,Z2342⟩,⟨Z3086,(R (R Z6937 u6 6) u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R Z4238 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R Z5257 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R (R (R Z6059 u6 6) u70 70) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3238 63),(R (R Z7032 u6 6) u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4584,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1800,Z5376,Z1800,Z1800⟩,⟨Z2690,Z6536,Z2690,Z2690⟩,⟨Z3458,Z7341,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z7745,(R u1 Z44 1)⟩,⟨Z1058,Z4864,Z1058,Z1058⟩,⟨Z2099,Z5706,Z2099,Z2099⟩,⟨(R u49 Z2914 49),(R Z6874 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3942,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1329 90),Z5154,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2377,(R (R Z5847 u42 42) u106 106),Z2377,Z2377⟩,⟨(R Z3118 u108 108),(R (R Z6970 u6 6) u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4288 u42 42) u106 106),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1510,(R Z5276 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2551 49),(R (R (R Z6084 u6 6) u70 70) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3261 127),Z7170,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4659 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1828,Z5411,Z1828,Z1828⟩,⟨(R u113 Z2738 113),(R (R Z6715 u6 6) u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3514,Z7385,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R Z7787 u108 108),(R u65 Z116 65)⟩,⟨(R u88 Z1103 88),(R Z5063 u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2212,(R (R (R Z5734 u42 42) u96 96) u106 106),Z2212,Z2212⟩,⟨Z2965,(R (R Z6898 u6 6) u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),Z4040,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1367,Z5192,Z1367,Z1367⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5962,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3163 127),(R (R (R Z6988 u6 6) u70 70) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,Z4440,Z669,Z669⟩,⟨(R Z1627 u24 24),(R Z5308 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2608 49),Z6174,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3295 127),Z7234,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z886 u26 26),Z4718,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1871,Z5468,Z1871,Z1871⟩,⟨Z2783,Z6745,Z2783,Z2783⟩,⟨Z3557,(R Z7585 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z164,Z3823,(R Z7847 u108 108),Z164⟩,⟨(R u88 Z1165 88),Z5087,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5752 u96 96),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3019 63),(R (R Z6917 u6 6) u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4182,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1399,(R (R (R Z5215 u42 42) u84 84) u106 106),Z1399,Z1399⟩,⟨(R u49 Z2510 49),(R (R Z6031 u6 6) u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3209,(R (R Z7007 u6 6) u70 70),Z3209,Z3209⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R (R Z4525 u42 42) u96 96) u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1754,Z5353,Z1754,Z1754⟩,⟨Z2662,Z6414,Z2662,Z2662⟩,⟨Z3357,(R Z7283 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z961,(R (R (R Z4777 u42 42) u84 84) u106 106),Z961,Z961⟩,⟨(R (R u38 (R Z1946 u6 6) 38) u40 40),(R (R (R Z5601 u42 42) u96 96) u106 106),(R (R u38 (R Z1946 u6 6) 38) u40 40),(R (R u38 (R Z1946 u6 6) 38) u40 40)⟩,⟨(R u63 Z2826 63),Z6776,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,Z7648,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R Z7702 u94 94),(R u65 Z25 65)⟩,⟨Z1023,Z4847,Z1023,Z1023⟩,⟨(R u104 Z2066 104),Z5670,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2886,(R Z6838 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z302 15),Z3866,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1264 90),(R Z5140 u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2347,(R (R Z5820 u42 42) u106 106),Z2347,Z2347⟩,⟨Z3093,(R (R Z6943 u6 6) u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z557 79),(R Z4246 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,(R (R Z5262 u84 84) u96 96),Z1492,Z1492⟩,⟨(R u113 Z2539 113),(R (R Z6064 u6 6) u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3248 127),(R (R Z7036 u6 6) u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4634,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1811,Z5380,Z1811,Z1811⟩,⟨(R Z2698 u84 84),(R Z6552 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3488,(R Z7349 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R Z7759 u108 108),(R u65 Z65 65)⟩,⟨Z1070,(R (R Z4883 u42 42) u106 106),Z1070,Z1070⟩,⟨(R Z2108 u42 42),(R Z5713 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2930 49),Z6878,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3988,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R (R u90 Z1336 90) u94 94),(R (R Z5172 u42 42) u106 106),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z5851 u42 42) u106 106),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3122 u108 108),(R (R Z6974 u6 6) u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4300,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1520,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1520,Z1520⟩,⟨(R u113 Z2571 113),(R (R Z6089 u6 6) u70 70),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3266 63),(R Z7177 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4666 u42 42) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1838,Z5415,Z1838,Z1838⟩,⟨(R u113 Z2745 113),(R (R (R Z6720 u6 6) u70 70) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3521,Z7395,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7791,(R u65 Z127 65)⟩,⟨(R (R Z1127 u70 70) u94 94),(R Z5069 u84 84),(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,⟨Z2235,(R Z5738 u96 96),Z2235,Z2235⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z6902 u6 6) u70 70),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z437 65),Z4126,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R (R Z5197 u84 84) u96 96),Z1376,Z1376⟩,⟨Z2467,(R Z5986 u94 94),Z2467,Z2467⟩,⟨Z3175,(R (R Z6992 u6 6) u70 70),Z3175,Z3175⟩⟩,⟨⟨(R Z692 u6 6),Z4458,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1631 u24 24),(R Z5312 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2623 113),Z6194,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3317,(R (R Z7243 u94 94) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u90 Z907 90),(R Z4757 u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1912,Z5486,Z1912,Z1912⟩,⟨Z2797,Z6754,Z2797,Z2797⟩,⟨Z3572,(R Z7600 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3829,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1212 88),Z5100,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2317,(R (R Z5768 u42 42) u106 106),Z2317,Z2317⟩,⟨(R u127 Z3045 127),(R (R Z6922 u6 6) u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4204 u84 84),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5236 u84 84) u96 96),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u49 Z2518 49),(R (R Z6036 u6 6) u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3217,(R (R Z7012 u6 6) u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z730 15),(R Z4530 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1762 u106 106),Z5361,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,Z6442,Z2667,Z2667⟩,⟨Z3395,Z7287,Z3395,Z3395⟩⟩,⟨⟨(R Z966 u84 84),Z4784,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R (R Z5610 u42 42) u106 106),Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z6807 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3617,Z7674,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33412 ok33412)
