import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s24058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084387479601361141788) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 1004406082137194534) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357961242) (lf 801717702841729036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457297) (lf 9002947957855609290808) (lf 3457297) (lf 3457297))) (node (node (lf 11476770955) (lf 9298023799943902789678) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 936846585403932722) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2007269) (lf 115458653700144) (lf 2007269) (lf 2007269)) (lf 3424597)) (node (node (lf 1237127) (lf 16106913878) (lf 1237127) (lf 1237127)) (node (lf 869299194305118368) (lf 936859785985917002) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990771) (lf 7231952430489609371686) (lf 1990771) (lf 1990771)) (lf 878301993364799516)) (node (node (lf 1564827) (lf 1004406080392364044) (lf 1564827) (lf 1564827)) (node (lf 14832672909) (lf 7305658325498614562824) (lf 14832672909) (lf 14832672909)) (node (lf 139105067245789) (lf 107759387836464) (lf 139105067245789) (lf 139105067245789)) (lf 702640712478588944))) (node (node (node (lf 873778601320824964) (lf 1080983767806066716) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1433647) (lf 1004400584847409194) (lf 1433647) (lf 1433647)) (node (lf 68725718605853) (lf 7674674273965792755724) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195179) (lf 8560226102284798001212) (lf 3195179) (lf 3195179))) (node (node (lf 10537279629) (lf 981884780768084022) (lf 10537279629) (lf 10537279629)) (node (lf 12953526441) (lf 1004423675531460664) (lf 12953526441) (lf 12953526441)) (node (lf 1621361843598311524) (lf 909828289731313720) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3539297)) (node (node (lf 6107389979) (lf 122605479723016) (lf 6107389979) (lf 6107389979)) (node (lf 1613957) (lf 1004423677142073424) (lf 1613957) (lf 1613957)) (node (lf 8389599349) (lf 936842186350526506) (lf 8389599349) (lf 8389599349)) (lf 131954482987054)) (node (node (lf 12953329821) (lf 1044940126306500620) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092566125297862) (lf 1098953083654111240) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007711) (lf 114356457701424) (lf 1007711) (lf 1007711)) (lf 6862972500923845558288))) (node (node (node (lf 9597689991) (lf 1080963977401778216) (lf 9597689991) (lf 9597689991)) (node (lf 35737416572945) (lf 122607492284464) (lf 35737416572945) (lf 35737416572945)) (node (lf 1827023) (lf 7748569336651822268428) (lf 1827023) (lf 1827023)) (node (lf 3391803) (lf 936856481880997956) (lf 3391803) (lf 3391803))) (node (node (lf 18143082815497) (lf 131953878368314) (lf 18143082815497) (lf 18143082815497)) (node (lf 68723839311931) (lf 891820484734795844) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 936856484565352516) (lf 7315742763) (lf 7315742763)) (lf 3482023)) (node (node (lf 10478164998020239958042) (lf 909832137216704520) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1630345) (lf 1044957723861254236) (lf 1630345) (lf 1630345)) (node (lf 135805928259766) (lf 882803388063301680) (lf 135805928259766) (lf 135805928259766)) (lf 107215269314624)) (node (node (lf 100617059377319) (lf 122607493087282) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712273) (lf 7674692286165279014920) (lf 1712273) (lf 1712273)) (node (lf 1827007) (lf 7674728338052042227762) (lf 1827007) (lf 1827007)) (lf 1080966174814453776))) (node (node (node (lf 11342520455) (lf 9298140890235679752232) (lf 11342520455) (lf 11342520455)) (node (lf 4094107699) (lf 122610311200816) (lf 4094107699) (lf 4094107699)) (node (lf 1925351) (lf 91269398102054) (lf 1925351) (lf 1925351)) (node (lf 3227975) (lf 8117513259410799607882) (lf 3227975) (lf 3227975))) (node (node (lf 10134659219) (lf 1135012667535917120) (lf 10134659219) (lf 10134659219)) (node (lf 139101174472861) (lf 1098986069003329604) (lf 139101174472861) (lf 139101174472861)) (node (lf 16175194343) (lf 127553281818728) (lf 16175194343) (lf 16175194343)) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 1098953083654496264) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12175328513094792527882) (lf 7674476113383164837896) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980598971) (lf 1098979471933243440) (lf 16980598971) (lf 16980598971)) (lf 13087211606)) (node (node (lf 31338833174537) (lf 120956211945564) (lf 31338833174537) (lf 31338833174537)) (node (lf 133055068520594) (lf 9003001974662858768392) (lf 133055068520594) (lf 133055068520594)) (node (lf 3219847) (lf 7748479288848530505784) (lf 3219847) (lf 3219847)) (lf 1134986279256850448)))) (node (node (node (node (lf 90119) (lf 9297996768450533867548) (lf 90119) (lf 90119)) (node (lf 12550791339) (lf 909832139229970470) (lf 12550791339) (lf 12550791339)) (node (lf 121510733373595) (lf 891789696731316236) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490077) (lf 8560280143281303289912) (lf 3490077) (lf 3490077))) (node (node (lf 11476885643) (lf 131953073061934) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 122607492759602) (lf 1515577) (lf 1515577)) (node (lf 7047274535) (lf 134150351650864) (lf 7047274535) (lf 7047274535)) (lf 3490135)) (node (node (lf 1237141) (lf 138554572243030) (lf 1237141) (lf 1237141)) (node (lf 1153027620231119008) (lf 1044946177043005514) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577896691) (lf 8560136018197622521894) (lf 16577896691) (lf 16577896691)) (lf 981891931620196380)) (node (node (lf 1826967) (lf 891817738975625228) (lf 1826967) (lf 1826967)) (node (lf 120960239353996) (lf 6936741458422261956616) (lf 120960239353996) (lf 120960239353996)) (node (lf 139104664395965) (lf 945864778902454320) (lf 139104664395965) (lf 139104664395965)) (lf 702640714760290320))) (node (node (node (lf 4630618117) (lf 1134992876326617116) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 1004410480452206634) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8389369885) (lf 9002839847275296391180) (lf 8389369885) (lf 8389369885)) (node (lf 3522863) (lf 1044938474891575356) (lf 3522863) (lf 3522863))) (node (node (lf 1286285) (lf 131953610129462) (lf 1286285) (lf 1286285)) (node (lf 94905178124558541550665754) (lf 882810542942093372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1621361843598311464) (lf 1044936278552674360) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3309923)) (node (node (lf 14698127515) (lf 122604673695752) (lf 14698127515) (lf 14698127515)) (node (lf 12027736546106338197510) (lf 114362027966544) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 958565) (lf 1098971775351783466) (lf 958565) (lf 958565)) (lf 131954483052598)) (node (node (lf 319523) (lf 76973062479884) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 7231952413996934955016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105583) (lf 1044956066809086000) (lf 2105583) (lf 2105583)) (lf 783705506442493968))) (node (node (node (lf 11208351879) (lf 837761897721184296) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 122608163455024) (lf 1466419) (lf 1466419)) (node (lf 106390194929471084095471648) (lf 9002947933666353479692) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408193) (lf 8560280149878373056580) (lf 3408193) (lf 3408193))) (node (node (lf 44533509398537) (lf 927847082797678656) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362575901) (lf 1004413780731969604) (lf 4362575901) (lf 4362575901)) (node (lf 16846250187) (lf 108861584146502) (lf 16846250187) (lf 16846250187)) (lf 3424633)) (node (node (lf 86322065875085) (lf 936823495659749384) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027366537) (lf 1099000919389798492) (lf 14027366537) (lf 14027366537)) (node (lf 113643749955258445950943288) (lf 990889780730806320) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 107215269593152)) (node (node (lf 127005875314855) (lf 105015978131516) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107619411) (lf 846751503984590856) (lf 6107619411) (lf 6107619411)) (node (lf 8658067553) (lf 9002902918560800620594) (lf 8658067553) (lf 8658067553)) (lf 864770299735310352))) (node (node (node (lf 11342585993) (lf 131952670605352) (lf 11342585993) (lf 11342585993)) (node (lf 1387172460931514418) (lf 7248535600) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 1990851) (lf 846770198366617642) (lf 1990851) (lf 1990851)) (node (lf 3195211) (lf 945870278205522000) (lf 3195211) (lf 3195211))) (node (node (lf 12013723795) (lf 113256140816462) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 936857586962661446) (lf 516155) (lf 516155)) (node (lf 16040943791) (lf 7674611237864660615206) (lf 16040943791) (lf 16040943791)) (lf 878287698908119056)) (node (node (lf 270359) (lf 122605479755788) (lf 270359) (lf 270359)) (node (lf 13893197963) (lf 747678911131074568) (lf 13893197963) (lf 13893197963)) (node (lf 16846250171) (lf 936852081955274800) (lf 16846250171) (lf 16846250171)) (lf 119859854639194)) (node (node (lf 57728186064937) (lf 12819005548) (lf 57728186064937) (lf 57728186064937)) (node (lf 7852499027) (lf 846758103201841164) (lf 7852499027) (lf 7852499027)) (node (lf 3318163) (lf 7674728341350577111096) (lf 3318163) (lf 3318163)) (lf 6420223628153316507676)))) (node (node (node (node (lf 1204357) (lf 1080969474154692636) (lf 1204357) (lf 1204357)) (node (lf 15772115115) (lf 1044940128051331110) (lf 15772115115) (lf 15772115115)) (node (lf 9224371956933029609626) (lf 1044912086343614476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490079) (lf 9003056044246666379320) (lf 3490079) (lf 3490079))) (node (node (lf 1155085) (lf 1135002771931463726) (lf 1155085) (lf 1155085)) (node (lf 66524816023607) (lf 860290895269298232) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638257863) (lf 909824991196430386) (lf 15638257863) (lf 15638257863)) (lf 3277149)) (node (node (lf 1220745) (lf 1135026961187274842) (lf 1220745) (lf 1220745)) (node (lf 680003) (lf 111057922941002) (lf 680003) (lf 680003)) (node (lf 16577880243) (lf 8560172046994641551398) (lf 16577880243) (lf 16577880243)) (lf 1135014318951071772)) (node (node (lf 2214830097) (lf 909804096918732812) (lf 2214830097) (lf 2214830097)) (node (lf 44535523139655) (lf 846751500763267080) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153060609606779068) (lf 1098987168514752560) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 6862945479326081286160))) (node (node (node (lf 1155205) (lf 6715398561528040243240) (lf 1155205) (lf 1155205)) (node (lf 131403384938639) (lf 1004418177033715754) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103053766813) (lf 7674728317161321299980) (lf 139103053766813) (lf 139103053766813)) (node (lf 3309873) (lf 7674737355146901635140) (lf 3309873) (lf 3309873))) (node (node (lf 13892722831) (lf 864793389479493690) (lf 13892722831) (lf 13892722831)) (node (lf 7010609527555859234970) (lf 990896933999181884) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175145189) (lf 891816090245054524) (lf 16175145189) (lf 16175145189)) (lf 3309929)) (node (node (lf 14698111115) (lf 1004403881100640264) (lf 14698111115) (lf 14698111115)) (node (lf 1035941177349128326) (lf 990907373118521426) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443654372) (lf 846770195682263082) (lf 16443654372) (lf 16443654372)) (lf 927848738104918074)) (node (node (lf 1876137) (lf 1099000914021089292) (lf 1876137) (lf 1876137)) (node (lf 1513262256791076880) (lf 7748461248061741924360) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2056431) (lf 1099005860212703280) (lf 2056431) (lf 2056431)) (lf 7084369458605781860368))) (node (node (node (lf 13356032135) (lf 1080969474959999016) (lf 13356032135) (lf 13356032135)) (node (lf 133603213631667) (lf 122608834625584) (lf 133603213631667) (lf 133603213631667)) (node (lf 942187) (lf 1044912086612508684) (lf 942187) (lf 942187)) (node (lf 3547567) (lf 9003056050843736145988) (lf 3547567) (lf 3547567))) (node (node (lf 7674566190327676371080) (lf 105559559422016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953559227) (lf 1004423676336767044) (lf 12953559227) (lf 12953559227)) (node (lf 1639378441399517284) (lf 114359142285392) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3187075)) (node (node (lf 88521223348365) (lf 1004423672310235144) (lf 88521223348365) (lf 88521223348365)) (node (lf 1908945) (lf 1099005860212703327) (lf 1908945) (lf 1908945)) (node (lf 13872528070710125199416) (lf 846777889042399280) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 113262784675918)) (node (node (lf 1035927981531660455) (lf 122608701046852) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 6107586579) (lf 8117450172732132589576) (lf 6107586579) (lf 6107586579)) (node (lf 8657838145) (lf 990889781804892210) (lf 8657838145) (lf 8657838145)) (lf 1080977169930895376))) (node (node (node (lf 1138699) (lf 7084369475098456277038) (lf 1138699) (lf 1138699)) (node (lf 65424767508519) (lf 134155384815664) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852597349) (lf 1098971777499824170) (lf 7852597349) (lf 7852597349)) (node (lf 3457359) (lf 9003002014245277368400) (lf 3457359) (lf 3457359))) (node (node (lf 14161436819) (lf 9298140911126400680014) (lf 14161436819) (lf 14161436819)) (node (lf 1564859) (lf 1044943978019749958) (lf 1564859) (lf 1564859)) (node (lf 8855513644349823500462) (lf 882796790993518630) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 927848735286345744)) (node (node (lf 86441664369572614215221262) (lf 1004396184787566604) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14832771275) (lf 882786899952435208) (lf 14832771275) (lf 14832771275)) (node (lf 68727329366109) (lf 103361341259824) (lf 68727329366109) (lf 68727329366109)) (lf 138551552344160)) (node (node (lf 11342766217) (lf 134155385077876) (lf 11342766217) (lf 11342766217)) (node (lf 186924762103876) (lf 1044916486806503436) (lf 186924762103876) (lf 186924762103876)) (node (lf 3227913) (lf 882806689282687032) (lf 3227913) (lf 3227913)) (lf 1080956280014962716)))) (node (node (node (node (lf 1597575) (lf 9298086840443081441308) (lf 1597575) (lf 1597575)) (node (lf 1400973) (lf 1098983323579875366) (lf 1400973) (lf 1400973)) (node (lf 68725987057755) (lf 8560090967907697573900) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227943) (lf 8560172059089269456956) (lf 3227943) (lf 3227943))) (node (node (lf 1206980094371930116) (lf 1080969475899523126) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 66524816023593) (lf 909832140437930040) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577781959) (lf 1098976175546335282) (lf 16577781959) (lf 16577781959)) (lf 3440993)) (node (node (lf 828750302433935496) (lf 138554572243064) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1728707) (lf 1099000918181838922) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 828755793683021866) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1135014319756378152)) (node (node (lf 6509830161) (lf 945832893937762316) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967755) (lf 936823494652854280) (lf 131405666967755) (lf 131405666967755)) (node (lf 1056887) (lf 1098989367538040880) (lf 1056887) (lf 1056887)) (lf 756683908678221840))) (node (node (node (lf 1105927) (lf 1080959579355201576) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 122606955888682) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778331) (lf 8560181039900245147660) (lf 778331) (lf 778331)) (node (lf 3408183) (lf 8117477227315245695044) (lf 3408183) (lf 3408183))) (node (node (lf 13892706439) (lf 1080977172749467706) (lf 13892706439) (lf 13892706439)) (node (lf 9224227823600260169882) (lf 122608163848252) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 1044938477575929916) (lf 1925227) (lf 1925227)) (lf 3244397)) (node (node (lf 33537319477261) (lf 882780300131205128) (lf 33537319477261) (lf 33537319477261)) (node (lf 1712327) (lf 115455969452114) (lf 1712327) (lf 1712327)) (node (lf 8121147447) (lf 9002920928561263624234) (lf 8121147447) (lf 8121147447)) (lf 131954483085370)) (node (node (lf 88858040197222780681601030) (lf 122606956216362) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16174948559) (lf 9002839845076273135624) (lf 16174948559) (lf 16174948559)) (node (lf 2023647) (lf 7231970451485188653106) (lf 2023647) (lf 2023647)) (lf 819734305072136208))) (node (node (node (lf 9740061023700435124228) (lf 927833890268758056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133053390700723) (lf 114355585286192) (lf 133053390700723) (lf 133053390700723)) (node (lf 1892581) (lf 846767999343362086) (lf 1892581) (lf 1892581)) (node (lf 3293509) (lf 9002956972751445442630) (lf 3293509) (lf 3293509))) (node (node (lf 936836693155217544) (lf 1080983770221985856) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16980091067) (lf 107764958199876) (lf 16980091067) (lf 16980091067)) (node (lf 200119438647396) (lf 1098993767732379730) (lf 200119438647396) (lf 200119438647396)) (lf 3416479)) (node (node (lf 121508719730829) (lf 105012488142856) (lf 121508719730829) (lf 121508719730829)) (node (lf 1044949476048404616) (lf 630578717843881992) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 8255135803) (lf 936849882931986480) (lf 8255135803) (lf 8255135803)) (lf 119859854393430)) (node (node (lf 1384489) (lf 122609103700042) (lf 1384489) (lf 1384489)) (node (lf 102158438020456222074355730) (lf 9002947931467330224136) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141304157569216) (lf 7231970454783723536440) (lf 141304157569216) (lf 141304157569216)) (lf 1080983767000760336))) (node (node (node (lf 5033271307) (lf 864786791738638382) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957927) (lf 1004406082942500914) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852564549) (lf 107762072191024) (lf 7852564549) (lf 7852564549)) (lf 3293521)) (node (node (lf 85771907383428) (lf 1135039061318139982) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738222010417) (lf 108858899685446) (lf 35738222010417) (lf 35738222010417)) (node (lf 132507124957392) (lf 91266713255974) (lf 132507124957392) (lf 132507124957392)) (lf 131954482741264)) (node (node (lf 1564833) (lf 1004400582834143244) (lf 1564833) (lf 1564833)) (node (lf 14832722061) (lf 1098959682066612232) (lf 14832722061) (lf 14832722061)) (node (lf 114852675792889672658419804) (lf 936856480001851440) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 6198808649475800924176)) (node (node (lf 12416524425) (lf 1004400584578973734) (lf 12416524425) (lf 12416524425)) (node (lf 12618104422856248672278) (lf 7674593209172499939340) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195149) (lf 9002902921859335503928) (lf 3195149) (lf 3195149)) (lf 1080959578549895196))))) (node (node (node (node (node (lf 90117) (lf 837755299040804892) (lf 90117) (lf 90117)) (node (lf 10994520702000933650442) (lf 882810541465698342) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 104576584825608357357895706) (lf 828739301008605196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490065) (lf 8117513249515194957880) (lf 3490065) (lf 3490065))) (node (node (lf 13624254603) (lf 131953072980014) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 990896933328093234) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876165) (lf 120956211920944) (lf 1876165) (lf 1876165)) (lf 3359063)) (node (node (lf 1499287) (lf 8053850198) (lf 1499287) (lf 1499287)) (node (lf 1153027620231151800) (lf 936859779543466058) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852679251) (lf 8560118003799113007142) (lf 7852679251) (lf 7852679251)) (lf 878304192388087836)) (node (node (lf 1826971) (lf 882810539720867852) (lf 1826971) (lf 1826971)) (node (lf 120960239354052) (lf 8560036922513145774088) (lf 120960239354052) (lf 120960239354052)) (node (lf 139105067245757) (lf 1098986069003108400) (lf 139105067245757) (lf 139105067245757)) (lf 8043483056850111528976))) (node (node (node (lf 1089541) (lf 9298140883638609985564) (lf 1089541) (lf 1089541)) (node (lf 26941189349415) (lf 860288695306485802) (lf 26941189349415) (lf 26941189349415)) (node (lf 8389402717) (lf 8117396131735627300876) (lf 8389402717) (lf 8389402717)) (node (lf 3244331) (lf 9002947960054632546364) (lf 3244331) (lf 3244331))) (node (node (lf 1187981) (lf 9298140897932261146678) (lf 1187981) (lf 1187981)) (node (lf 105565532897448) (lf 105015709368376) (lf 105565532897448) (lf 105565532897448)) (node (lf 13282196222757368004648) (lf 936849887495585848) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162467)) (node (node (lf 10537361555) (lf 860278797419986952) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 1044949475577888848) (lf 1630279) (lf 1630279)) (node (lf 8389599349) (lf 990885382684278826) (lf 8389599349) (lf 8389599349)) (lf 878304194132918326)) (node (node (lf 1319057) (lf 1044912086343999500) (lf 1319057) (lf 1319057)) (node (lf 8191291231262545068174) (lf 6936777487219280986120) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 115457138689183988937637950) (lf 1098992666072973360) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 7084333429808762830864))) (node (node (node (lf 10134560903) (lf 819747499211669544) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381430824) (lf 105015708942384) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12987084341976450695248) (lf 8117504218126684389388) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3506491) (lf 9002947964452679057476) (lf 3506491) (lf 3506491))) (node (node (lf 26939175837705) (lf 131953878564922) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094124061) (lf 1004411581708681284) (lf 4094124061) (lf 4094124061)) (node (lf 7181262891) (lf 1044942875622441028) (lf 7181262891) (lf 7181262891)) (lf 3252619)) (node (node (lf 85837127663781805736280076) (lf 909801897895477256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15637995657) (lf 120953527591004) (lf 15637995657) (lf 15637995657)) (node (lf 66528306077753) (lf 891810587452260400) (lf 66528306077753) (lf 66528306077753)) (lf 981891934036115520)) (node (node (lf 96218610196615) (lf 101165002383416) (lf 96218610196615) (lf 96218610196615)) (node (lf 16174948497) (lf 7748479262460251439112) (lf 16174948497) (lf 16174948497)) (node (lf 9445859000902036996286) (lf 8117450195821876772914) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 7600923328666862616592))) (node (node (node (lf 1122439) (lf 131952670408744) (lf 1122439) (lf 1122439)) (node (lf 7852204083) (lf 127556167467056) (lf 7852204083) (lf 7852204083)) (node (lf 1990887) (lf 1098969578476568614) (lf 1990887) (lf 1990887)) (node (lf 3260743) (lf 9002956974950468698186) (lf 3260743) (lf 3260743))) (node (node (lf 10403094675) (lf 131954281218112) (lf 10403094675) (lf 10403094675)) (node (lf 16980091037) (lf 1099000917779185732) (lf 16980091037) (lf 16980091037)) (node (lf 16175194319) (lf 1099005862360285288) (lf 16175194319) (lf 16175194319)) (lf 3408255)) (node (node (lf 8117414155484147122316) (lf 1099000913752653832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175328519691862294538) (lf 8117197971152999383048) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315739) (lf 882808885621522480) (lf 16846315739) (lf 16846315739)) (lf 138551552344150)) (node (node (lf 57728185999399) (lf 122610311659612) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970752647314) (lf 81373256089612) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3227907) (lf 8560136028093227171896) (lf 3227907) (lf 3227907)) (lf 131951059992592)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7600923335263932383260) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 936853736994242598) (lf 11745452171) (lf 11745452171)) (node (lf 9224371956933029675210) (lf 909804095509233676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522845) (lf 990893080339775544) (lf 3522845) (lf 3522845))) (node (node (lf 13624369291) (lf 95665565466670) (lf 13624369291) (lf 13624369291)) (node (lf 4362543159) (lf 1098976173398417458) (lf 4362543159) (lf 4362543159)) (node (lf 6912794663) (lf 828760197903614002) (lf 6912794663) (lf 6912794663)) (lf 3359067)) (node (node (lf 1515671) (lf 119854821277786) (lf 1515671) (lf 1515671)) (node (lf 565315) (lf 1044946171204460618) (lf 565315) (lf 565315)) (node (lf 16846332147) (lf 846767996659007526) (lf 16846332147) (lf 16846332147)) (lf 107212853477404)) (node (node (lf 1564815) (lf 891789698409218060) (lf 1564815) (lf 1564815)) (node (lf 120959836651660) (lf 7674611221371986198536) (lf 120959836651660) (lf 120959836651660)) (node (lf 1153060609606975708) (lf 990900775847247920) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 9297861653864642740240))) (node (node (node (lf 10000343173) (lf 131951865298972) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943849737030778894) (lf 891817740988891178) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12839492374438441861148) (lf 7674692288364302270476) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3178801) (lf 9003056046445689634876) (lf 3178801) (lf 3178801))) (node (node (lf 3154255887) (lf 1135039059707527222) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558541550600218) (lf 1004413780195098684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1621361843598295080) (lf 101165002752056) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3178857)) (node (node (lf 12550627475) (lf 860285394489851912) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504384708614) (lf 114356457824336) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 138554908754148) (lf 9002812842170206535722) (lf 138554908754148) (lf 138554908754148)) (lf 107214598504502)) (node (node (lf 352291) (lf 122604942622732) (lf 352291) (lf 352291)) (node (lf 1712209) (lf 7305739390291907379208) (lf 1712209) (lf 1712209)) (node (lf 2105567) (lf 120953527566384) (lf 2105567) (lf 2105567)) (lf 1080959577744588816))) (node (node (node (lf 13355835527) (lf 9297996775047603634216) (lf 13355835527) (lf 13355835527)) (node (lf 3959873587) (lf 107764957872176) (lf 3959873587) (lf 3959873587)) (node (lf 12987084341976450596896) (lf 9002956940865608237068) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440961) (lf 990899677409542212) (lf 3440961) (lf 3440961))) (node (node (lf 82209907429036952849072140) (lf 1080977173152120896) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389140541) (lf 936856481008582724) (lf 8389140541) (lf 8389140541)) (node (lf 15772246187) (lf 1098987170662613062) (lf 15772246187) (lf 15772246187)) (lf 3449251)) (node (node (lf 103914386186389) (lf 1004417075240370184) (lf 103914386186389) (lf 103914386186389)) (node (lf 1908933) (lf 127556167499880) (lf 1908933) (lf 1908933)) (node (lf 13872528070710259515448) (lf 1044932977064558640) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1135014321366990912)) (node (node (lf 100617059360903) (lf 122608164175932) (lf 100617059360903) (lf 100617059360903)) (node (lf 7718232147) (lf 9002857859474782650376) (lf 7718232147) (lf 7718232147)) (node (lf 8658067521) (lf 8117477217419641045042) (lf 8658067521) (lf 8658067521)) (lf 1080969473349386256))) (node (node (node (lf 1187977) (lf 1135039058768003112) (lf 1187977) (lf 1187977)) (node (lf 1499191) (lf 14966161456) (lf 1499191) (lf 1499191)) (node (lf 1089999768121016514) (lf 882798995385647146) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3244363) (lf 9002956978249003581520) (lf 3244363) (lf 3244363))) (node (node (lf 14161207443) (lf 131955220463694) (lf 14161207443) (lf 14161207443)) (node (lf 516151) (lf 936857580520210502) (lf 516151) (lf 516151)) (node (lf 16040911055) (lf 8560054953404329705510) (lf 16040911055) (lf 16040911055)) (lf 878301992559493136)) (node (node (lf 778273) (lf 860278797688422412) (lf 778273) (lf 778273)) (node (lf 15772377291) (lf 81372987654152) (lf 15772377291) (lf 15772377291)) (node (lf 16846119099) (lf 945859281344233520) (lf 16846119099) (lf 16846119099)) (lf 1135026965952036954)) (node (node (lf 57727649128457) (lf 9932996703) (lf 57727649128457) (lf 57727649128457)) (node (lf 7852417093) (lf 882786900220870668) (lf 7852417093) (lf 7852417093)) (node (lf 3350935) (lf 7748515317645549535288) (lf 3350935) (lf 3350935)) (lf 6715371533333206204444)))) (node (node (node (node (lf 1597573) (lf 864776898415689756) (lf 1597573) (lf 1597573)) (node (lf 102816082649227) (lf 1044957720237375526) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956382669815962) (lf 76973062094860) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522847) (lf 1098979471933669432) (lf 3522847) (lf 3522847))) (node (node (lf 1206973497100812292) (lf 8043618185729653817398) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4362543145) (lf 1004406083345154104) (lf 4362543145) (lf 4362543145)) (node (lf 15638257831) (lf 936846588960702514) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 1515669) (lf 16107110496) (lf 1515669) (lf 1515669)) (node (lf 1614019) (lf 122609103372362) (lf 1614019) (lf 1614019)) (node (lf 16846315731) (lf 936839989206581286) (lf 16846315731) (lf 16846315731)) (lf 878307491728326696)) (node (node (lf 4362346525) (lf 1004413776973873164) (lf 4362346525) (lf 4362346525)) (node (lf 61028197556295) (lf 882780298319101960) (lf 61028197556295) (lf 61028197556295)) (node (lf 1139548161054572732) (lf 990902974870536240) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 7084306408210998558736))) (node (node (node (lf 1220741) (lf 6862972514117985091624) (lf 1220741) (lf 1220741)) (node (lf 855780147877691534) (lf 1004423674591936554) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16980353181) (lf 8117450174931155845132) (lf 16980353181) (lf 16980353181)) (node (lf 3326257) (lf 8117459212916736180292) (lf 3326257) (lf 3326257))) (node (node (lf 11745222795) (lf 1080969476167958586) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150620029098) (lf 1004423675799896124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241449) (lf 909830488754569276) (lf 15638241449) (lf 15638241449)) (lf 3342697)) (node (node (lf 14698373275) (lf 860290892048072712) (lf 14698373275) (lf 14698373275)) (node (lf 14027382981) (lf 1004423677276291154) (lf 14027382981) (lf 14027382981)) (node (lf 138554908754148) (lf 9002857878166480322602) (lf 138554908754148) (lf 138554908754148)) (lf 107214866661434)) (node (node (lf 15302197380) (lf 105014501736486) (lf 15302197380) (lf 15302197380)) (node (lf 184723389923344) (lf 8117396129536604045320) (lf 184723389923344) (lf 184723389923344)) (node (lf 2056415) (lf 134148204101680) (lf 2056415) (lf 2056415)) (lf 819734302790434832))) (node (node (node (lf 7305658333200028598407) (lf 864783495485456424) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133602945163411) (lf 111063492804656) (lf 133602945163411) (lf 133602945163411)) (node (lf 876611) (lf 9003056020057410568204) (lf 876611) (lf 876611)) (node (lf 3178821) (lf 1098986069003436100) (lf 3178821) (lf 3178821))) (node (node (lf 936828446616682632) (lf 131954280939584) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106115557187741) (lf 1044942878508122180) (lf 106115557187741) (lf 106115557187741)) (node (lf 200118431989860) (lf 1098992668220751952) (lf 200118431989860) (lf 200118431989860)) (lf 3219847)) (node (node (lf 121506840682645) (lf 1044940126038065160) (lf 121506840682645) (lf 121506840682645)) (node (lf 1712265) (lf 1099005867393450088) (lf 1712265) (lf 1712265)) (node (lf 2056315) (lf 882806686598234160) (lf 2056315) (lf 2056315)) (lf 131955220398115)) (node (node (lf 1035923583082487942) (lf 108861584040006) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 63228026216531) (lf 9002893888271801679880) (lf 63228026216531) (lf 63228026216531)) (node (lf 17249050865) (lf 9003001997752602951730) (lf 17249050865) (lf 17249050865)) (lf 79171280355344))) (node (node (node (lf 1006739467) (lf 1080963977804431406) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855654) (lf 860288695843356722) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7047258181) (lf 97866467393584) (lf 7047258181) (lf 7047258181)) (node (lf 3178833) (lf 9003002015344788996178) (lf 3178833) (lf 3178833))) (node (node (lf 7748434236364146507923) (lf 131955220545614) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564855) (lf 1044943972181205062) (lf 1564855) (lf 1564855)) (node (lf 141303419314385) (lf 891803990382477350) (lf 141303419314385) (lf 141303419314385)) (lf 107212048089104)) (node (node (lf 1319067) (lf 105012756086796) (lf 1319067) (lf 1319067)) (node (lf 14027415693) (lf 945837294735736840) (lf 14027415693) (lf 14027415693)) (node (lf 68727329366077) (lf 1098981670956531760) (lf 68727329366077) (lf 68727329366077)) (lf 16107724920)) (node (node (lf 15637749927) (lf 860280998456541222) (lf 15637749927) (lf 15637749927)) (node (lf 65426781003847) (lf 81373256581132) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293449) (lf 9002893914660080746552) (lf 3293449) (lf 3293449)) (lf 756690507358601244)))) (node (node (node (node (lf 1204363) (lf 85768350122012) (lf 1204363) (lf 1204363)) (node (lf 12684976269) (lf 1099000915765919782) (lf 12684976269) (lf 12684976269)) (node (lf 53332555816989) (lf 9002812825677532119052) (lf 53332555816989) (lf 53332555816989)) (node (lf 3309863) (lf 9002893916859104002108) (lf 3309863) (lf 3309863))) (node (node (lf 10537246859) (lf 864791192066850870) (lf 10537246859) (lf 10537246859)) (node (lf 106115288719529) (lf 1004413779926663224) (lf 106115288719529) (lf 106115288719529)) (node (lf 16577781927) (lf 846777894948012088) (lf 16577781927) (lf 16577781927)) (lf 3473761)) (node (node (lf 1269787) (lf 860264503768612872) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 945870277333106768) (lf 1613893) (lf 1613893)) (node (lf 2007157) (lf 846770192460939306) (lf 2007157) (lf 2007157)) (lf 878307492130979886)) (node (node (lf 6510092321) (lf 1004418175020449804) (lf 6510092321) (lf 6510092321)) (node (lf 114912858300559) (lf 990866690986606600) (lf 114912858300559) (lf 114912858300559)) (node (lf 1056863) (lf 945870276460675120) (lf 1056863) (lf 1056863)) (lf 1080956279209656336))) (node (node (node (lf 2617319431) (lf 783718702192640040) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622121) (lf 1098971775352168490) (lf 35737416622121) (lf 35737416622121)) (node (lf 778327) (lf 9002902897670079692812) (lf 778327) (lf 778327)) (node (lf 3424567) (lf 9002920942854914785348) (lf 3424567) (lf 3424567))) (node (node (lf 13892968591) (lf 131953878286394) (lf 13892968591) (lf 13892968591)) (node (lf 1548349) (lf 1098983325056270396) (lf 1548349) (lf 1548349)) (node (lf 7449976939) (lf 103364026007612) (lf 7449976939) (lf 7449976939)) (lf 3309933)) (node (node (lf 51131384569869) (lf 891817738707189768) (lf 51131384569869) (lf 51131384569869)) (node (lf 15638077639) (lf 122609640243282) (lf 15638077639) (lf 15638077639)) (node (lf 7986667575) (lf 936842188229836842) (lf 7986667575) (lf 7986667575)) (lf 107214866939962)) (node (node (lf 88859811120685952419553314) (lf 12819005488) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14027448465) (lf 7231970428395444469768) (lf 14027448465) (lf 14027448465)) (node (lf 2023615) (lf 7674692309255023198258) (lf 2023615) (lf 2023615)) (lf 9297978747454954586128))) (node (node (node (lf 1188972292462395396) (lf 131952670326824) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 133053122240658) (lf 122609505796144) (lf 133053122240658) (lf 133053122240658)) (node (lf 1925349) (lf 882796796362391590) (lf 1925349) (lf 1925349)) (node (lf 3342661) (lf 9003002008747719229510) (lf 3342661) (lf 3342661))) (node (node (lf 1204243) (lf 9298140903429819285568) (lf 1204243) (lf 1204243)) (node (lf 139100906021021) (lf 107759388057668) (lf 139100906021021) (lf 139100906021021)) (node (lf 1957999) (lf 1044956069761974364) (lf 1957999) (lf 1957999)) (lf 3441021)) (node (node (lf 6936696433977169445004) (lf 74774039224328) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663051) (lf 6789032397843495747592) (lf 1663051) (lf 1663051)) (node (lf 16980599027) (lf 990893079265738800) (lf 16980599027) (lf 16980599027)) (lf 13087014998)) (node (node (lf 31339370061863) (lf 114359142178896) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605361344659) (lf 8117513223126915891208) (lf 133605361344659) (lf 133605361344659)) (node (lf 3162371) (lf 7305757431078695960632) (lf 3162371) (lf 3162371)) (lf 9298140877041540218896))) (node (node (node (lf 5033517067) (lf 864786792409727022) (lf 5033517067) (lf 5033517067)) (node (lf 101717107859607) (lf 882810542271004722) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443580645) (lf 108861583835184) (lf 16443580645) (lf 16443580645)) (lf 3162451)) (node (node (lf 5838659591) (lf 1135020364117508174) (lf 5838659591) (lf 5838659591)) (node (lf 96718788228421268288241696) (lf 122608834936902) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140753663541456) (lf 1098969576328527910) (lf 140753663541456) (lf 140753663541456)) (lf 107212048367632)) (node (node (lf 1826977) (lf 860288693293219852) (lf 1826977) (lf 1826977)) (node (lf 14832771269) (lf 747672308155727880) (lf 14832771269) (lf 14832771269)) (node (lf 114852675792889672658419772) (lf 945863679390810160) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 6420169578360718196752)) (node (node (lf 15637881001) (lf 860288695038050342) (lf 15637881001) (lf 15637881001)) (node (lf 1794139) (lf 8560036924712169029644) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 9002920936257845018680) (lf 3244301) (lf 3244301)) (lf 7084369465202851627036))))) (node (node (node (node (node (lf 286725) (lf 1080966175619760156) (lf 286725) (lf 286725)) (node (lf 10994736874783047434250) (lf 1004410480183771174) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510733439179) (lf 846753699786522636) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375389) (lf 945857084065988664) (lf 3375389) (lf 3375389))) (node (node (lf 11476787339) (lf 981880382721572910) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 1044940128856637490) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892455) (lf 127553281785904) (lf 1892455) (lf 1892455)) (lf 3408215)) (node (node (lf 12282159251) (lf 138546787385430) (lf 12282159251) (lf 12282159251)) (node (lf 9445602264933595545760) (lf 1004417079669555274) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852679219) (lf 828753598149492774) (lf 7852679219) (lf 7852679219)) (lf 878307490923020316)) (node (node (lf 1237135) (lf 882782499154460684) (lf 1237135) (lf 1237135)) (node (lf 990906280788394124) (lf 765686706665242632) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 141304224719069) (lf 909835981346619440) (lf 141304224719069) (lf 141304224719069)) (lf 702640713149677584))) (node (node (node (lf 872488965) (lf 131951865102364) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 1004403883382341674) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510321693) (lf 8560117989505461846028) (lf 6510321693) (lf 6510321693)) (node (lf 3309867) (lf 8560235109484052758588) (lf 3309867) (lf 3309867))) (node (node (lf 10537246853) (lf 131953609932854) (lf 10537246853) (lf 10537246853)) (node (lf 1531963) (lf 122607895412792) (lf 1531963) (lf 1531963)) (node (lf 1621353597059760168) (lf 945857086750343224) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3195235)) (node (node (lf 10537361547) (lf 860280996443275272) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504854511682) (lf 1044949469739343952) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 991349) (lf 1044928579018031146) (lf 991349) (lf 991349)) (lf 981891933365026870)) (node (node (lf 1581217) (lf 1044957718492545036) (lf 1581217) (lf 1581217)) (node (lf 8781650092566125297806) (lf 9002812823478508863496) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2105595) (lf 990907372917112880) (lf 2105595) (lf 2105595)) (lf 783705505771405328))) (node (node (node (lf 11208302727) (lf 7084387486198430908456) (lf 11208302727) (lf 11208302727)) (node (lf 1369121227842846736) (lf 122607894986800) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12986944728738600452128) (lf 8560226075896518934540) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 8117513256112264724548) (lf 3350935) (lf 3350935))) (node (node (lf 44531361882121) (lf 1135039059975962682) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107771) (lf 909834889686761540) (lf 8389107771) (lf 8389107771)) (node (lf 16040943819) (lf 107762072518724) (lf 16040943819) (lf 16040943819)) (lf 3375481)) (node (node (lf 10478164998020038606860) (lf 1004413776705437704) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1712325) (lf 122610311331932) (lf 1712325) (lf 1712325)) (node (lf 70926621024313) (lf 909824986230177840) (lf 70926621024313) (lf 70926621024313)) (lf 107215269396544)) (node (node (lf 127005338443943) (lf 105015709696056) (lf 127005338443943) (lf 127005338443943)) (node (lf 16174948497) (lf 8117414143935113560072) (lf 16174948497) (lf 16174948497)) (node (lf 2105473) (lf 9002893911361545863218) (lf 2105473) (lf 2105473)) (lf 864770299064221712))) (node (node (node (lf 11342520455) (lf 92367030583336) (lf 11342520455) (lf 11342520455)) (node (lf 7852236851) (lf 127558314950704) (lf 7852236851) (lf 7852236851)) (node (lf 1892547) (lf 93468420866090) (lf 1892547) (lf 1892547)) (node (lf 3342663) (lf 9003002010946742485066) (lf 3342663) (lf 3342663))) (node (node (lf 12013707411) (lf 1135039060378615872) (lf 12013707411) (lf 12013707411)) (node (lf 1135012671898730652) (lf 909835989198389318) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16175194287) (lf 134150351650924) (lf 16175194287) (lf 16175194287)) (lf 3506559)) (node (node (lf 8117414157133615890572) (lf 105013293711372) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14698537163) (lf 8559919828922833928200) (lf 14698537163) (lf 14698537163)) (node (lf 16846315707) (lf 891816085010481200) (lf 16846315707) (lf 16846315707)) (lf 119859854442586)) (node (node (lf 57727112241161) (lf 127556167827560) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089990970752647314) (lf 801722106928054284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3285391) (lf 846777892263657528) (lf 3285391) (lf 3285391)) (lf 1135039057157390352)))) (node (node (node (node (lf 1106053) (lf 864776896133988380) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 990896932522786854) (lf 15772016811) (lf 15772016811)) (node (lf 8191345281055680184474) (lf 936825693676109836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3359007) (lf 9003002001051137835064) (lf 3359007) (lf 3359007))) (node (node (lf 13624500363) (lf 131953073258542) (lf 13624500363) (lf 13624500363)) (node (lf 3825655849) (lf 1098976173398679602) (lf 3825655849) (lf 3825655849)) (node (lf 16040927463) (lf 846774596413128754) (lf 16040927463) (lf 16040927463)) (lf 3391835)) (node (node (lf 1319061) (lf 1135026961187078234) (lf 1319061) (lf 1319061)) (node (lf 581699) (lf 1044957722653294666) (lf 581699) (lf 581699)) (node (lf 16443662547) (lf 9002857875967457067046) (lf 16443662547) (lf 16443662547)) (lf 131954482839580)) (node (node (lf 1826959) (lf 1004411577950584844) (lf 1826959) (lf 1826959)) (node (lf 120960239304844) (lf 801715503818473480) (lf 120960239304844) (lf 120960239304844)) (node (lf 1153060609606975676) (lf 1044943972181000240) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 6420223621556246741008))) (node (node (node (lf 1122437) (lf 1135039057962696732) (lf 1122437) (lf 1122437)) (node (lf 96218744414351) (lf 909832139498405930) (lf 96218744414351) (lf 96218744414351)) (node (lf 16980353243) (lf 8560136003903971360780) (lf 16980353243) (lf 16980353243)) (node (lf 3211569) (lf 1098981670956924988) (lf 3211569) (lf 3211569))) (node (node (lf 5301739535) (lf 1135007169977974838) (lf 5301739535) (lf 5301739535)) (node (lf 103916399648923) (lf 936853738470637628) (lf 103916399648923) (lf 103916399648923)) (node (lf 16175145191) (lf 1098979474081218616) (lf 16175145191) (lf 16175145191)) (lf 3211625)) (node (node (lf 14698111123) (lf 1004400582565707784) (lf 14698111123) (lf 14698111123)) (node (lf 15503843527) (lf 122609506025552) (lf 15503843527) (lf 15503843527)) (node (lf 138554908754148) (lf 6936804527508742930474) (lf 138554908754148) (lf 138554908754148)) (lf 1135014320695902262)) (node (node (lf 417827) (lf 1098983321835044876) (lf 417827) (lf 417827)) (node (lf 53331750412305) (lf 7453313342881852227592) (lf 53331750412305) (lf 53331750412305)) (node (lf 2105535) (lf 1098999263142838320) (lf 2105535) (lf 2105535)) (lf 783705508053106704))) (node (node (node (lf 11208417415) (lf 8043645199630836695080) (lf 11208417415) (lf 11208417415)) (node (lf 3691405331) (lf 107758515421232) (lf 3691405331) (lf 3691405331)) (node (lf 876645) (lf 8560280119092047478796) (lf 876645) (lf 876645)) (node (lf 3506497) (lf 9003002007648207601732) (lf 3506497) (lf 3506497))) (node (node (lf 114908697043081) (lf 927847084408291392) (lf 114908697043081) (lf 114908697043081)) (node (lf 68723839311901) (lf 945863686705791044) (lf 68723839311901) (lf 68723839311901)) (node (lf 1126030764498567338) (lf 111060607402058) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3506553)) (node (node (lf 121506572230805) (lf 1004418174752014344) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613961) (lf 127550597431391) (lf 1613961) (lf 1613961)) (node (lf 13872496543863466164280) (lf 97863783039024) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 113262784593998)) (node (node (lf 127005875364007) (lf 107764958527556) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839151123) (lf 7674728314962298044424) (lf 5839151123) (lf 5839151123)) (node (lf 8658034785) (lf 9002920932959310135346) (lf 8658034785) (lf 8658034785)) (lf 864770301345923088))) (node (node (node (lf 11342585993) (lf 1134999473396580392) (lf 11342585993) (lf 11342585993)) (node (lf 31339772796967) (lf 134153237332016) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876069) (lf 936842190914191402) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 8560280156475442823248) (lf 3293515) (lf 3293515))) (node (node (lf 12013756563) (lf 981897974907617358) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 990900776048754758) (lf 516143) (lf 516143)) (node (lf 16040911023) (lf 828753594659766310) (lf 16040911023) (lf 16040911023)) (lf 878304191582781456)) (node (node (lf 221207) (lf 1004393985764278284) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 828743704423890952) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2072701) (lf 990895278289027120) (lf 2072701) (lf 2072701)) (lf 16107724896)) (node (node (lf 57728185999369) (lf 14966489196) (lf 57728185999369) (lf 57728185999369)) (node (lf 7852499013) (lf 936830095749414924) (lf 7852499013) (lf 7852499013)) (node (lf 3178761) (lf 8117450199120411656248) (lf 3178761) (lf 3178761)) (lf 6862945485923151052828)))) (node (node (node (node (lf 1138823) (lf 9298023790048298139676) (lf 1138823) (lf 1138823)) (node (lf 1053944579064422538) (lf 105014501408806) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1810525) (lf 1098955282677366796) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 7674728343549600366652) (lf 3162407) (lf 3162407))) (node (node (lf 1206980094371930122) (lf 1080966177364590646) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8120705081) (lf 882810542673657912) (lf 8120705081) (lf 8120705081)) (node (lf 16040911047) (lf 945853788215459890) (lf 16040911047) (lf 16040911047)) (lf 3375457)) (node (node (lf 1515681) (lf 138554572243040) (lf 1515681) (lf 1515681)) (node (lf 1630403) (lf 1098989372571549770) (lf 1630403) (lf 1630403)) (node (lf 16846315699) (lf 1044926380263669798) (lf 16846315699) (lf 16846315699)) (lf 981891932425502760)) (node (node (lf 6509830173) (lf 936853735249412108) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644900102929465358) (lf 891787497708060680) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153060609204125884) (lf 1044946171204288560) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 756683908007133200))) (node (node (node (lf 13221666949) (lf 7600842277067709333544) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260774) (lf 1044940128319766570) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138553297944732) (lf 9002893890470824935436) (lf 138553297944732) (lf 138553297944732)) (node (lf 3375413) (lf 9002902928456405270596) (lf 3375413) (lf 3375413))) (node (node (lf 13892706443) (lf 864793391090106426) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150620029082) (lf 1044940129527726140) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16175145129) (lf 936852086518841404) (lf 16175145129) (lf 16175145129)) (lf 3178861)) (node (node (lf 1286173) (lf 1004406080123928584) (lf 1286173) (lf 1286173)) (node (lf 1630405) (lf 1044950569250971730) (lf 1630405) (lf 1630405)) (node (lf 16913440996) (lf 7453367404769078444074) (lf 16913440996) (lf 16913440996)) (lf 981891933633462330)) (node (node (lf 1368103) (lf 122606687780902) (lf 1368103) (lf 1368103)) (node (lf 184724396580880) (lf 8560117987306438590472) (lf 184724396580880) (lf 184724396580880)) (node (lf 2056383) (lf 7674674294856513683506) (lf 2056383) (lf 2056383)) (lf 819734303461523472))) (node (node (node (lf 1122313) (lf 9298023796645367906344) (lf 1122313) (lf 1122313)) (node (lf 133603213598867) (lf 122609103093808) (lf 133603213598867) (lf 133603213598867)) (node (lf 876579) (lf 91269397610534) (lf 876579) (lf 876579)) (node (lf 3195205) (lf 8117504250012521594950) (lf 3195205) (lf 3195205))) (node (node (lf 936836693155233932) (lf 1135012667535835200) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 139101174472891) (lf 1044942872669577284) (lf 139101174472891) (lf 139101174472891)) (node (lf 200119438647402) (lf 1044950572203835474) (lf 200119438647402) (lf 200119438647402)) (lf 3375485)) (node (node (lf 121506572181645) (lf 1044909887320743944) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638077577) (lf 134148204101727) (lf 15638077577) (lf 15638077577)) (node (lf 8389615707) (lf 891813885987192880) (lf 8389615707) (lf 8389615707)) (lf 113262784872526)) (node (node (lf 1035927981128999046) (lf 122608835264582) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 50033618214931) (lf 7748569334452799012872) (lf 50033618214931) (lf 50033618214931)) (node (lf 17249050817) (lf 9003056040948131495986) (lf 17249050817) (lf 17249050817)) (lf 131951059714064))) (node (node (node (lf 1812045835) (lf 7084387489496965791790) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407855638) (lf 1004403883919212594) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852630117) (lf 101165002326064) (lf 7852630117) (lf 7852630117)) (node (lf 3211601) (lf 1098999263142969436) (lf 3211601) (lf 3211601))) (node (node (lf 10537312403) (lf 113257751511118) (lf 10537312403) (lf 10537312403)) (node (lf 1564847) (lf 1044957722384859206) (lf 1564847) (lf 1564847)) (node (lf 1153054011731804368) (lf 909818389160394790) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 981891930814890000)) (node (node (lf 1319063) (lf 122604942131212) (lf 1319063) (lf 1319063)) (node (lf 14832722117) (lf 1044916486538067976) (lf 14832722117) (lf 14832722117)) (node (lf 68727329235005) (lf 891820483057057840) (lf 68727329235005) (lf 68727329235005)) (lf 138554572824700)) (node (node (lf 128105521160359) (lf 105014500917286) (lf 128105521160359) (lf 128105521160359)) (node (lf 47834326425623) (lf 1098959682335047692) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 7674737348549831868472) (lf 3326217) (lf 3326217)) (lf 9297915703657241051164)))) (node (node (node (node (lf 1597579) (lf 131951865020444) (lf 1597579) (lf 1597579)) (node (lf 1548429) (lf 105014769352746) (lf 1548429) (lf 1548429)) (node (lf 8389369947) (lf 7231952416195958210572) (lf 8389369947) (lf 8389369947)) (node (lf 3326247) (lf 8560199080687033729084) (lf 3326247) (lf 3326247))) (node (node (lf 1155211) (lf 9298023804341949300790) (lf 1155211) (lf 1155211)) (node (lf 12953526455) (lf 1004417078461595704) (lf 12953526455) (lf 12953526455)) (node (lf 15503777959) (lf 882806691967041592) (lf 15503777959) (lf 15503777959)) (lf 3490145)) (node (node (lf 3959660571) (lf 630578720997998600) (lf 3959660571) (lf 3959660571)) (node (lf 1459221259480481796) (lf 990906280049344592) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121131123) (lf 882798990016774186) (lf 8121131123) (lf 8121131123)) (lf 981891932828155950)) (node (node (lf 1319069) (lf 990868890211549196) (lf 1319069) (lf 1319069)) (node (lf 131405532717255) (lf 1044909887320358920) (lf 131405532717255) (lf 131405532717255)) (node (lf 1007735) (lf 990906273405468720) (lf 1007735) (lf 1007735)) (lf 756683910288834576))) (node (node (node (lf 4764803079) (lf 9297942731852075089960) (lf 4764803079) (lf 4764803079)) (node (lf 26941189333009) (lf 1099000916034355242) (lf 26941189333009) (lf 26941189333009)) (node (lf 778319) (lf 8560199054298754662412) (lf 778319) (lf 778319)) (node (lf 3506487) (lf 7748569367438147846212) (lf 3506487) (lf 3506487))) (node (node (lf 7600842263877932630150) (lf 981886979791339578) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362575931) (lf 1099000917242314812) (lf 4362575931) (lf 4362575931)) (node (lf 8255283307) (lf 1098981673104474172) (lf 8255283307) (lf 8255283307)) (lf 3342701)) (node (node (lf 10478020867438799962124) (lf 891787499385962504) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14027382921) (lf 1099000918718709842) (lf 14027382921) (lf 14027382921)) (node (lf 16577880247) (lf 828760191729549360) (lf 16577880247) (lf 16577880247)) (lf 1135014320964337722)) (node (node (lf 88859811084653856798556166) (lf 14966489136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174948559) (lf 7305757404690416893960) (lf 16174948559) (lf 16174948559)) (node (lf 1958111) (lf 8560136024794692288562) (lf 1958111) (lf 1958111)) (lf 7084387473004291375120))) (node (node (node (lf 1188972292932182022) (lf 981877084186689576) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 133053390676114) (lf 122609640030256) (lf 133053390676114) (lf 133053390676114)) (node (lf 1990885) (lf 945847191145693222) (lf 1990885) (lf 1990885)) (node (lf 3162439) (lf 1098987168515063878) (lf 3162439) (lf 3162439))) (node (node (lf 5570256915) (lf 131954281021504) (lf 5570256915) (lf 5570256915)) (node (lf 12953559197) (lf 122608700719172) (lf 12953559197) (lf 12953559197)) (node (lf 7449731119) (lf 120956212052060) (lf 7449731119) (lf 7449731119)) (lf 3539325)) (node (node (lf 8117288054694580748428) (lf 122604674187272) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328519692063694914) (lf 6936606350433440595976) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980599019) (lf 1044936275599491120) (lf 16980599019) (lf 16980599019)) (lf 16106831907)) (node (node (lf 26940786663433) (lf 122609506353232) (lf 26940786663433) (lf 26940786663433)) (node (lf 133055538421954) (lf 9002956938666584981512) (lf 133055538421954) (lf 133055538421954)) (node (lf 3187075) (lf 7453331383668640809016) (lf 3187075) (lf 3187075)) (lf 131951059795984))) (node (node (node (lf 9597722763) (lf 1080969475362652206) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 1004410480989077554) (lf 135802102669479) (lf 135802102669479)) (node (lf 1908965) (lf 111060607123504) (lf 1908965) (lf 1908965)) (lf 3277139)) (node (node (lf 5838921751) (lf 119853210615894) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288176160) (lf 1098987168514957382) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1153054011731804368) (lf 9002812839971183280166) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 1135014318145765392)) (node (node (lf 1269911) (lf 1004403881369075724) (lf 1269911) (lf 1269911)) (node (lf 14027366541) (lf 6789149491433807593480) (lf 14027366541) (lf 14027366541)) (node (lf 114852675792889672658288700) (lf 990899676335603760) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 6862891436130552741904)) (node (node (lf 15637749897) (lf 1004403883113906214) (lf 15637749897) (lf 15637749897)) (node (lf 51133398278219) (lf 6789167508031340363788) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293453) (lf 8560226100085774745656) (lf 3293453) (lf 3293453)) (lf 1080963976596471836))))) (node (node (node (node (node (lf 548869) (lf 837755300651417628) (lf 548869) (lf 548869)) (node (lf 10994736881380117200906) (lf 1004411579695415334) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510733439131) (lf 882782497342357516) (lf 121510733439131) (lf 121510733439131)) (node (lf 3391773) (lf 9002956965054864048184) (lf 3391773) (lf 3391773))) (node (node (lf 13624270987) (lf 9298140893534214635566) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 105015306715186) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274567) (lf 9932996656) (lf 7047274567) (lf 7047274567)) (lf 3424599)) (node (node (lf 12282159239) (lf 16107110486) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231151776) (lf 1004418179181199434) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7718199347) (lf 9002839861568947552294) (lf 7718199347) (lf 7718199347)) (lf 107212853395484)) (node (node (lf 1564823) (lf 1004410478438940684) (lf 1564823) (lf 1564823)) (node (lf 114362766885004) (lf 6789167505832317108232) (lf 114362766885004) (lf 114362766885004)) (node (lf 141304224719037) (lf 936857579513495600) (lf 141304224719037) (lf 141304224719037)) (lf 1080949682139791376))) (node (node (node (lf 4630585349) (lf 85769960816668) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060967) (lf 882810541734133802) (lf 61026184060967) (lf 61026184060967)) (node (lf 68725987057693) (lf 828739304498331660) (lf 68725987057693) (lf 68725987057693)) (node (lf 3359023) (lf 8560280145480326545468) (lf 3359023) (lf 3359023))) (node (node (lf 1155205) (lf 100063611977782) (lf 1155205) (lf 1155205)) (node (lf 33539064487979) (lf 1099000916973879352) (lf 33539064487979) (lf 33539064487979)) (node (lf 13282196222757368004648) (lf 990893083024130104) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3228003)) (node (node (lf 12550643867) (lf 105012487651336) (lf 12550643867) (lf 12550643867)) (node (lf 12027664488512300269574) (lf 1044957723055947856) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1024117) (lf 93465736511530) (lf 1024117) (lf 1024117)) (lf 107214598307894)) (node (node (lf 12953329809) (lf 105012756578316) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092566125265038) (lf 6936804508817045258248) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2105591) (lf 115455969345584) (lf 2105591) (lf 2105591)) (lf 8043564121643404345360))) (node (node (node (lf 13355786375) (lf 1080966176425066536) (lf 13355786375) (lf 13355786375)) (node (lf 1369129474381381648) (lf 105015977410608) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 12987084341976450695200) (lf 936825695555420172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375425) (lf 9002956971651933814852) (lf 3375425) (lf 3375425))) (node (node (lf 44533509398541) (lf 1135009369001230394) (lf 44533509398541) (lf 44533509398541)) (node (lf 68723570860061) (lf 909834883244310596) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943787) (lf 1098986071150985284) (lf 16040943787) (lf 16040943787)) (lf 3408249)) (node (node (lf 10478164998020239958028) (lf 936853734980976648) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 15638077637) (lf 1098999268176199772) (lf 15638077637) (lf 15638077637)) (node (lf 13872528070710259515496) (lf 936846584397054000) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 131954483134528)) (node (node (lf 100616656707719) (lf 122607895740472) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 8560136001704948105224) (lf 1728595) (lf 1728595)) (node (lf 8658067577) (lf 8117459203021131530290) (lf 8658067577) (lf 8658067577)) (lf 8043645186436697161744))) (node (node (node (lf 1122437) (lf 1134999473396383784) (lf 1122437) (lf 1122437)) (node (lf 7852236857) (lf 12818677808) (lf 7852236857) (lf 7852236857)) (node (lf 1990891) (lf 828755799857102890) (lf 1990891) (lf 1990891)) (node (lf 3162443) (lf 1098989367538319434) (lf 3162443) (lf 3162443))) (node (node (lf 14161191059) (lf 1135012667536113728) (lf 14161191059) (lf 14161191059)) (node (lf 532543) (lf 909835982755938374) (lf 532543) (lf 532543)) (node (lf 16040943823) (lf 6789167522324991524902) (lf 16040943823) (lf 16040943823)) (lf 3539327)) (node (node (lf 270363) (lf 81373256474636) (lf 270363) (lf 270363)) (node (lf 15772278987) (lf 9002641686692668473352) (lf 15772278987) (lf 15772278987)) (node (lf 16846250203) (lf 909830483788398640) (lf 16846250203) (lf 16846250203)) (lf 131956026663002)) (node (node (lf 31339370061833) (lf 127558315311208) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241804357) (lf 828743704692326412) (lf 6241804357) (lf 6241804357)) (node (lf 3293443) (lf 9002857885863061717048) (lf 3293443) (lf 3293443)) (lf 1134986279257047056)))) (node (node (node (node (lf 1138821) (lf 864776896805077020) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 1004423674323501094) (lf 12550758539) (lf 12550758539)) (node (lf 9224371956933029675162) (lf 990868890009862156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440927) (lf 1044936275868319800) (lf 3440927) (lf 3440927))) (node (node (lf 7453250302387237781643) (lf 1135039059170656302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120639543) (lf 1099000916571226162) (lf 8120639543) (lf 8120639543)) (node (lf 16577798375) (lf 882803393432158258) (lf 16577798375) (lf 16577798375)) (lf 3490139)) (node (node (lf 12416360585) (lf 1135039062123446362) (lf 12416360585) (lf 12416360585)) (node (lf 614467) (lf 111063493083210) (lf 614467) (lf 614467)) (node (lf 16443662515) (lf 7674728331454972461094) (lf 16443662515) (lf 16443662515)) (lf 107212853674012)) (node (node (lf 8191210140627507527822) (lf 909832137485139980) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 828737101985349640) (lf 1695823) (lf 1695823)) (node (lf 9445872513900345000124) (lf 108858899480624) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 6715371526736136437776))) (node (node (node (lf 10000375941) (lf 1134992876326813724) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 936853737262678058) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832853149) (lf 9002857861673805905932) (lf 14832853149) (lf 14832853149)) (node (lf 3244337) (lf 7453376426261984362564) (lf 3244337) (lf 3244337))) (node (node (lf 5301985295) (lf 8043645209526441345082) (lf 5301985295) (lf 5301985295)) (node (lf 102816351084699) (lf 936852082962071612) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257833) (lf 882808890990297148) (lf 15638257833) (lf 15638257833)) (lf 3228009)) (node (node (lf 12550627467) (lf 860288693024784392) (lf 12550627467) (lf 12550627467)) (node (lf 13893165191) (lf 1098992666073096272) (lf 13893165191) (lf 13893165191)) (node (lf 16913441010) (lf 8560118005998136262698) (lf 16913441010) (lf 16913441010)) (lf 878307492936286266)) (node (node (lf 1384581) (lf 1098955282677751820) (lf 1384581) (lf 1384581)) (node (lf 184724396580942) (lf 7674674271766769500168) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056439) (lf 127550597431344) (lf 2056439) (lf 2056439)) (lf 9297942718657935556624))) (node (node (node (lf 13355901063) (lf 864783493874843688) (lf 13355901063) (lf 13355901063)) (node (lf 102816619585683) (lf 108864469516336) (lf 102816619585683) (lf 102816619585683)) (node (lf 876647) (lf 9003001976861882023948) (lf 876647) (lf 876647)) (node (lf 3522881) (lf 1044942872938086468) (lf 3522881) (lf 3522881))) (node (node (lf 720655664502898824) (lf 9298086860234290741312) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8389107741) (lf 1004418178778546244) (lf 8389107741) (lf 8389107741)) (node (lf 1639378441399517284) (lf 1098989369685868618) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3539321)) (node (node (lf 121508719730843) (lf 990866691188293640) (lf 121508719730843) (lf 121508719730843)) (node (lf 15637979273) (lf 127558314983528) (lf 15637979273) (lf 15637979273)) (node (lf 13872528070710259417144) (lf 1098976173398310960) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 981897981551394894)) (node (node (lf 819750800968704134) (lf 107762072412228) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7718264915) (lf 7748515291257270468616) (lf 7718264915) (lf 7718264915)) (node (lf 8658034753) (lf 9002947954557074407474) (lf 8658034753) (lf 8658034753)) (lf 9298023783451228373008))) (node (node (node (lf 1384585) (lf 6863008546213539004462) (lf 1384585) (lf 1384585)) (node (lf 31339772698647) (lf 134148203995184) (lf 31339772698647) (lf 31339772698647)) (node (lf 7315726437) (lf 93468421357610) (lf 7315726437) (lf 7315726437)) (node (lf 3342667) (lf 990906274479308880) (lf 3342667) (lf 3342667))) (node (node (lf 14161240211) (lf 1080983771161509966) (lf 14161240211) (lf 14161240211)) (node (lf 1581247) (lf 1004423676470984774) (lf 1581247) (lf 1581247)) (node (lf 16040714415) (lf 846767993437683750) (lf 16040714415) (lf 16040714415)) (lf 878307490117713936)) (node (node (lf 778267) (lf 860280996711710732) (lf 778267) (lf 778267)) (node (lf 14027415749) (lf 846758102933405704) (lf 14027415749) (lf 14027415749)) (node (lf 68727732019261) (lf 1044938474622779440) (lf 68727732019261) (lf 68727732019261)) (lf 13087211616)) (node (node (lf 12416524455) (lf 134153237594228) (lf 12416524455) (lf 12416524455)) (node (lf 186924762103890) (lf 945837295004172300) (lf 186924762103890) (lf 186924762103890)) (node (lf 3211529) (lf 8560172056890246201400) (lf 3211529) (lf 3211529)) (lf 7084306414808068325404)))) (node (node (node (node (lf 1204359) (lf 1080977170736201756) (lf 1204359) (lf 1204359)) (node (lf 1548459) (lf 122606687453222) (lf 1548459) (lf 1548459)) (node (lf 6510321755) (lf 7674647252368028483596) (lf 6510321755) (lf 6510321755)) (node (lf 3211559) (lf 8117450201319434911804) (lf 3211559) (lf 3211559))) (node (node (lf 1206980094170578948) (lf 864791190456238134) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8120639529) (lf 1004410481391730744) (lf 8120639529) (lf 8120639529)) (node (lf 16040911015) (lf 97866467868722) (lf 16040911015) (lf 16040911015)) (lf 3408225)) (node (node (lf 1515657) (lf 138546787582048) (lf 1515657) (lf 1515657)) (node (lf 1663171) (lf 1098989367538212938) (lf 1663171) (lf 1663171)) (node (lf 16309182643) (lf 9003056034351061729318) (lf 16309182643) (lf 16309182643)) (lf 107213658783784)) (node (node (lf 4362346513) (lf 936825694683004940) (lf 4362346513) (lf 4362346513)) (node (lf 114912858300615) (lf 909801896485978120) (lf 114912858300615) (lf 114912858300615)) (node (lf 1056891) (lf 111057922768944) (lf 1056891) (lf 1056891)) (lf 8043537100045640073232))) (node (node (node (lf 1613957) (lf 783718700582027304) (lf 1613957) (lf 1613957)) (node (lf 1071961176664260750) (lf 105014769844266) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 794719) (lf 7674737324360576057356) (lf 794719) (lf 794719)) (node (lf 3359031) (lf 7674755369545411149892) (lf 3359031) (lf 3359031))) (node (node (lf 11745222791) (lf 9298023806540972556346) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150619963546) (lf 105015977803836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1080992019110461608) (lf 990895282047385660) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3195245)) (node (node (lf 33537051025421) (lf 882810539452432392) (lf 33537051025421) (lf 33537051025421)) (node (lf 13356277897) (lf 1044957723190165586) (lf 13356277897) (lf 13356277897)) (node (lf 8121147479) (lf 7674728333653995716650) (lf 8121147479) (lf 8121147479)) (lf 107214866743354)) (node (node (lf 56628540203047) (lf 105014770171946) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712335) (lf 828737105475076104) (lf 1712335) (lf 1712335)) (node (lf 2023663) (lf 9002839868166017318962) (lf 2023663) (lf 2023663)) (lf 1080963975791165456))) (node (node (node (lf 1188959098322862084) (lf 1080977171541508136) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102266796662930) (lf 114362027737136) (lf 102266796662930) (lf 102266796662930)) (node (lf 106994141370981130044981282) (lf 828753600833847334) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 8117513257211776352326) (lf 3227973) (lf 3227973))) (node (node (lf 936836693155233928) (lf 981890278326222912) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12685107357) (lf 1044957722250641476) (lf 12685107357) (lf 12685107357)) (node (lf 1639378441399517284) (lf 115458653913170) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3391869)) (node (node (lf 121508719730837) (lf 1044957718224109576) (lf 121508719730837) (lf 121508719730837)) (node (lf 1908873) (lf 134155384815724) (lf 1908873) (lf 1908873)) (node (lf 8389615675) (lf 909828284765110320) (lf 8389615675) (lf 8389615675)) (lf 1135020368882270286)) (node (node (lf 1035927981531652230) (lf 111060607295562) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 63228026183699) (lf 8117504215927661133832) (lf 63228026183699) (lf 63228026183699)) (node (lf 17248952513) (lf 1098976173398786098) (lf 17248952513) (lf 17248952513)) (lf 981863890047156240))) (node (node (node (lf 2885787659) (lf 1080966176827719726) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407757334) (lf 860290894866645042) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315693637) (lf 103364025614384) (lf 7315693637) (lf 7315693637)) (node (lf 3244369) (lf 1099005860212736104) (lf 3244369) (lf 3244369))) (node (node (lf 10537312389) (lf 131955220742222) (lf 10537312389) (lf 10537312389)) (node (lf 1581121) (lf 108864469827654) (lf 1581121) (lf 1581121)) (node (lf 140753663541480) (lf 1044926379994775590) (lf 140753663541480) (lf 140753663541480)) (lf 107212048171024)) (node (node (lf 1319055) (lf 860285394758287372) (lf 1319055) (lf 1319055)) (node (lf 13624713357) (lf 81372988145672) (lf 13624713357) (lf 13624713357)) (node (lf 68726792364093) (lf 909834881834975280) (lf 68726792364093) (lf 68726792364093)) (lf 138551552344184)) (node (node (lf 128104447402121) (lf 860285396503117862) (lf 128104447402121) (lf 128104447402121)) (node (lf 12618104422856248672326) (lf 6789149493632830849036) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178765) (lf 8117459206319666413624) (lf 3178765) (lf 3178765)) (lf 7084333436405832597532)))) (node (node (node (node (lf 1597587) (lf 981870487116922908) (lf 1597587) (lf 1597587)) (node (lf 12617859212) (lf 860285396771553322) (lf 12617859212) (lf 12617859212)) (node (lf 6241869853) (lf 7453313345080875483148) (lf 6241869853) (lf 6241869853)) (node (lf 3162411) (lf 909830486070214716) (lf 3162411) (lf 3162411))) (node (node (lf 10537279629) (lf 131953609850934) (lf 10537279629) (lf 10537279629)) (node (lf 12416639145) (lf 1004418177973239864) (lf 12416639145) (lf 12416639145)) (node (lf 1908841) (lf 891813891221798968) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 6107144219) (lf 1004379691844468744) (lf 6107144219) (lf 6107144219)) (node (lf 1876165) (lf 990906273606893648) (lf 1876165) (lf 1876165)) (node (lf 958579) (lf 909820588183650346) (lf 958579) (lf 958579)) (lf 107214061436974)) (node (node (lf 10805813393) (lf 1004423672578670604) (lf 10805813393) (lf 10805813393)) (node (lf 113813078204559) (lf 74774038839304) (lf 113813078204559) (lf 113813078204559)) (node (lf 1007727) (lf 1044949469739221040) (lf 1007727) (lf 1007727)) (lf 9297915697060171284496))) (node (node (node (lf 4765048839) (lf 7084369471799921393704) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622097) (lf 105015306240048) (lf 35737416622097) (lf 35737416622097)) (node (lf 1827035) (lf 9002920912068589207564) (lf 1827035) (lf 1827035)) (node (lf 3359035) (lf 8560226106682844512324) (lf 3359035) (lf 3359035))) (node (node (lf 1187857) (lf 1080983769819332666) (lf 1187857) (lf 1187857)) (node (lf 35738222026781) (lf 891820491177246788) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 891820488291565636) (lf 7315742795) (lf 7315742795)) (lf 3285391)) (node (node (lf 10478164982626875817996) (lf 1004411577682149384) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1908935) (lf 1044956066809110620) (lf 1908935) (lf 1908935)) (node (lf 16577781943) (lf 846774590507466800) (lf 16577781943) (lf 16577781943)) (lf 927848738507571264)) (node (node (lf 88859811120682653817520134) (lf 105015307042866) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1974481) (lf 7453331357280361742344) (lf 1974481) (lf 1974481)) (node (lf 1958079) (lf 9002857882564526833714) (lf 1958079) (lf 1958079)) (lf 837748701971038224))) (node (node (node (lf 1188972292932182020) (lf 1080983768611373096) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1089973376620322962) (lf 120959097602096) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1876163) (lf 1044926382948024358) (lf 1876163) (lf 1876163)) (node (lf 3211591) (lf 936859780415881290) (lf 3211591) (lf 3211591))) (node (node (lf 5570453523) (lf 105561170116672) (lf 5570453523) (lf 5570453523)) (node (lf 16980123837) (lf 1098986074036666436) (lf 16980123837) (lf 16980123837)) (node (lf 16175194347) (lf 1098999265290518620) (lf 16175194347) (lf 16175194347)) (lf 3359103)) (node (node (lf 8117414157133615939732) (lf 1098983321566609416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175256455500754599946) (lf 7231754255613330292744) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980599003) (lf 101162317971504) (lf 16980599003) (lf 16980599003)) (lf 16107724886)) (node (node (lf 57727649128487) (lf 122609640570962) (lf 57727649128487) (lf 57727649128487)) (node (lf 119860928987282) (lf 8560280116893024223240) (lf 119860928987282) (lf 119860928987282)) (node (lf 3195139) (lf 7674692312553558081592) (lf 3195139) (lf 3195139)) (lf 79172891050000))) (node (node (node (lf 10403029131) (lf 864786794020339758) (lf 10403029131) (lf 10403029131)) (node (lf 7010591510958326464662) (lf 936853737799548978) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443547845) (lf 114359142055984) (lf 16443547845) (lf 16443547845)) (lf 3391829)) (node (node (lf 1237139) (lf 131956025802838) (lf 1237139) (lf 1237139)) (node (lf 96718788228421268019740704) (lf 1099000917913403462) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 140753663492304) (lf 6936804525309719674918) (lf 140753663492304) (lf 140753663492304)) (lf 878294296783290396)) (node (node (lf 1269903) (lf 846753702135431180) (lf 1269903) (lf 1269903)) (node (lf 14832771213) (lf 6936723444023752441864) (lf 14832771213) (lf 14832771213)) (node (lf 114852675792886373586534460) (lf 1044942872669356080) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 7084252365015470014480)) (node (node (lf 1044936279962468488) (lf 860290894061338662) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 104575551798932480008470554) (lf 8560054939110678544396) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3326221) (lf 936849884811231288) (lf 3326221) (lf 3326221)) (lf 9297978754052024352796))))))
set_option maxRecDepth 524288 in
private def p24058 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4635f86908cef1b0c33b466b8d8619aa317c6c30c5d17ee36185fa8ceb1b4c33a462d8da618b2309c6d10c25176e36885da8cf71b4433d45a38dce168a354c6e30b451a9e37285a28d4b1b7c2d144578d4e115a351c6a508ad184e35184568c231aa422b41718c2205c2307c61302e1183630781708bcf18340b8400b8bce002a2f1c5e30015177e2ef800a8bb7176c0054607832a10dc22486970db2181c7a442a985d20aa2155c2e90555100621c840087ef10ec1fb43f988760fe21afc30f06bd0d8e187836286bb0c3c1ae4f27886e111a221c4370885111621b844498bb066c62e44e185e21382753c43f1d4d3c6e1788f1a833f02840cf4ef986323c9a767c5d11d9d3b362618ef887cb145c1f24ea985d23b32742c2f51d5110c62188e84846b0bd411a43a988820ea2205c43f08150db618b836c874711041d143a188820e821d3c441074d0a061798280850b0bcc142428785e60a1a1eec31907b90ae617882b885670bc415942b185e20ac21efc31907bd09fe179827e85070bcc141489b85e2226a198c31506610f8e18c83e286070bbc181430585de0c12180c2ef0601104e21f8412881f10fc207440d887e1032208c43f08213d3e18a8f4e9e4b0c647924f6f89023b9a170c1a105c13db623d852c9ed70f040694f69877e3b1a7b3c14b031d3d9623d84b71ec7118c2964f618c7a1a2634f86888c771b2c31d4f5f89ca13da7aec20905613d6e093815a9eb3073c0e8800d08b206ca62dcc5b18c53d5e0d083069eab06941834f5380923d340e94f518b8608c40c74f4f80a212741984f4d816e02cc0104c5d886e174422343e186320f8262dcc5d07d6316a7a5c193057e3d2608e81409e8f173421d8f4307921a2c34686e10db21a54342844702d20fe27a2c5cd084a3ce40ca86a10282182e328860a9e5b066c7964f43824215641e4840089c31584159444b886e112a26fc4e109be11aa7a0c2f3020609fa79fc195084a3cf621b85cd088e151c79dc6990d931b2c3644f39886e065421284469e6f234c1e488d89e6b124c25b4f338b4e16bc2c543e18a2e0f82798c1250136056a797c5d30b190f8607883e09e5b10dc2e884471da60bf2795c317099611aa15ac2f105693ca60b9817d02313c9e07383e29e4b10fc1ee4f238936125c2e14f2184120aca78fc19d02313c7618c80e707c13c6e2b082b49d97174c7654f1986320f8278bc487007a129c02d8f158d6217ce34985f29e2730ec61f8391189138d671a8e3b0722390a788c49303a1067e0cf82db08663c3215bc2f1056d3c3e1788561056d3c3609381609e17171c291857c813f067c04f80d484730bd411c4f0985de06841804f079dfe3c0a782c473094d080e0d58077040513a611a84ed09d211aa781c1ab00ee081a780c1ef0506075a77fce9f0bed3bf677e8b8f018a300a77ec0c701922d6a74ac30f09863a5477c4efb85e2142c28782b29df306ac03d82068cb31a4c32c4ef7890600dc0d94ef5890214b2779c5890a5d2f6e5ed8be107d62f42741c49d1d053bc62ea859085c30b842ea83069ddf172c17d4eed861611dc18e4eeb80ee3b0a33ec4750cf93ba618a84410661036603d820481a703640bb80d29dcf00cc0d943e581e20f9213ac2eb04e93b96013831d00ae3b8e2f786549dc3009c0128c309d9f0b9c7674edf804e0c7276ec315009602ec1984edb80423a1c12982828c4f1b843134ed98d2e3b5e36c86068ab715742ad846a9dab1314278430985de0c220d3c1a701b1100e08f8402874b110405d83a49da7193434ec69f0d393b4616f858c9d9f066c17f4ecd8ab204841544ecb89be170a764c51701e2096a0b2c5090a61058e0b1817302c93afe22b8ebf09ad17be36985ee9d8f139427d4ec58ae2135a761c025018a024a760c4571d7f1ad436886a29d7b12fc2694ebb8982134a75cc57309a93ade18e84d70cae1ae636186b88ccf199c36886529d6b14542b5825c9d6706540b884470c1a1b8434a4eb18cce1b442fb4eaf87723ab627184fa9d5705dc0ba82390b6e0a12754c4e504713a9e2af840e89ff09ec26cc04d03a9135626c844d09a913e627c85a909fd3a9625f84d69d4311ac278850b0b853a5e07180e1031d18567508614874b13bc1d2423785ea08da2cac44109de0ea22c9c5930b4a1652336c00700063a5a30ec441074917ae2f5861c8c3f19b430f465d8da2199a2eec5dd0cb93a8e0028001091206f2750c6d10d553a7e368861e9d3b197c3344e9b800a000c26082048cfb15cc26b45e58bca19f274cc00700021ab624383288bc31784356465f8bc2197a74bc4bf06c13a561b08e938bd21892748c4d71d1f199c336c6d10d69185e369861684670bd411945e98bd219b2746c6170da61882745c6d10c29188e36186229d13039c07c46018d821802743c107020a008207fc10101fe0082183c2ef060d3a162af8129081d3a0e02881d491370b4c0d08306908718fc37086d485fb0b9c17e453581ca096a297c53508ba14ba146c28d052a0a2c1498842851b3a0c44d828d10a53a0e1478297107d388e0728dbb8a1e096a6dacdbb1c4636d41328e009c47099c1308dce9b7736ec6ef82631c453a060bb817f02c1381e1f683e71c0d39fe231825103ad39f62d685a5024e0ad2390c7470e4208fc37c4e7b805e03e273cc19b05f5) (q (ReplayFast.packedGroup 6 0x1ffc4d94a0988de134a4fac50f04b11ffe50a87ff14320bcc1788feb13ee28243ff8a1908ea283417982f11fd627dc81382ef05ca15b481a821d13e627d44b584c100ee135c35d85fd0126030c49181f904c627ea506ca1505e60bc47f589f70ffe40d44f981351432130481b821d02ae25ac50680770dae3e8c04b50379412286281aca19042e282613289fe8fff0bc417a87ff141204d481b89f3043225ac04b807100f240d281bc135141602a44b54a0b80ee025a504c03301f2006c3ff848105e60bc47f589f7204e0bd4297853108ce08544f98a0900de248a504ca0912d601dc04980c313e928262da82f10b7e16b410e80a313fe16444fa82a706fe282c27d80c90f811ffe50a90370bfe1af42fb8e9f13fe0bcc1788feb13ee1ffc4b5821913e60a9c7668a090a5e16d42d683790b211ffe4ff82f305e23fac4fb87ff141a40ec4f9903f086614ba81fc03309020bc417a80f90036085426a8467207b15b4299503b854e40e62608f028fff02442da82f10b5a05e40c082f3082a04ec2bb81610b221ffc1258808a06f17fc35e82f105de285481b82e50ada135281bc2e30a5d40d650484cb042940ce2868fbaa063196418e4e7b82aa39ea817c487007a0caa816c4871e0940ae2b6813505c940a62868ef8a04f40844fb90271432098c4d9811313f5409e7b789b2a04b00b4811c4810365408617882f304b2095c22e80110365407e17982f5008a073a80ec2cb0d81406e17485570d493fbe0bb817f1fdd40662eb81a28a23145428842738a72092c14782729fab00847a68fd49f3f02bc7cf5017883215542e481951f220b3c76d4395833202b41ca844aa02b06941805013826615ac2074fe98b923fa2808c11d0aae0aa2787c2d91e1d403e16e830684ef14ec07e8276a01b1904354416982d20fe2805cf7d03a9402629b854a81d703bc075818ea00f0bc4093818ea00b049c15b48cd875a2332801c4231e5923de48987e3075a23da800c4ef01760e9a7f0c0fd1fc13f067e0831c9ebb066c7ae4fff886616427fec1271e351ee614587b89ff7143c2984ff9823e107c0a04ff781fa14ec0b8863d04e93fd605b81cb04713fce01d81be9fc713bc7f1427f8b5e3ad41414105820a09fa1cac3950ce319c434d4ff181520b5c7864fef8152056a7f6c24b1d5130be6b98c2f01862f2a7f5c0e504ad3fa67938edb9db615f27f3cf4d04713f9618c831708193f8e05d82389fc314ec13a4fdf8a4e337a7eec17f0c393f6e14d83090b4e16a47e6460b8c16050a7ecc6090c853f5e0a0860b0af9181e21386069fab082c11b4fd38c8618240a04401823e10027e8c17f08213f2e0e08235046616dc7e54fcf86e2104a7e6c1c104723f2e0c282849f170b447c54f0181763c027e4c029063a3f1e04985ff0cb53f1632d831c9f87002c3124fc1894e3efe2f08654808316d42c8402b805601040104fbd9db63c9a7ddc47b0a613ee619783a29e93066c7a44fb788b63ed623385309f4f083c7d34fb38d1a1a5a7d8c6090c993ebe2e98ec69f5b11f40fd8ee69f173e34104830702e605dc7c54fab8b623de27d4c177060d3e9e12780209f1304747c44123824604940104f89858e3e227d2c47f0a613e8e2ff86bc9f4307cc7b74f9f89ba0e52288c5110b853e762eb83069f3716a411c4f998c9a1a742254f978ad20ada7cac2091ef205fc7874f93823a0afc0a14f91884e17242244f8f8baa3d527c6c2090b4a16a415b817f1ef13e2e7bc85b1056d3e262ab82aa9f0f03dc07a802089fb0efc27e4f858bc21ada7c1c18502313e0674382849eff15ac20944fd896a13f20d1c1a505420c22034c0690346033a7bec1030505180e11f80ab05fa180c0654f7b8aca04ac12a82b89ef3082411b46dd896a13e2305c60b0db93dde08182849eeb01140e94f7389b613ea7b8c49303a5180e301864c9ebb174417e4f51805a06ca7a4c5d105fa3d1e76984489e8700b40214f2189ca08da780c4ef046d3bbe26e82289dcb0b4412e4edf8aaa100276dc6bf0d2d3b2e1df84f89d8b00cc021c47d036501060208043031d3ade0d283089d6705c43534eab87d631e20d3c3c1034d145e272823481e303c428b825c9d2b003400b80f89cf30bd47a846e79e02074a372c2f31db51b8e21b8eb28dc30c2c75b46df8a6e3d1a274c2f509d11b661858ee4888f173422346d788ea3b12369c2f11eb91b4621c8f428abb157476546cb80f63a52361c2f51e411b061738eee8d5b0c2c76f40d98986036234fc5d709f5100e21c84028d2705e4755468f861a1ab217fc2e705fd081e0d58206840b06ac1024449886e1122192c30d06490cae186832a84ef0bac13b41bf835206fa0ddc1a9037506f60d481bc837306a40dc422985da08a21b0c30f06c109ce175827284570bb4115465185ce39e217dc2e705f50c76185831c864f0c341934329861a0ca21ecc31107b10ffe21c83fe872b10f41ca460f8ca2183a327c6510c9d18a6328862882e31a7c0b846098d3e1822322c69f0d1d180e34f86028c67191431945ff8c8a17fa2fac6450be9002e349800a8cf31a4c33c45fd8d2617f2338c6c10ce11a0636586808d0f1b2c34346bf8db21b5a346c6d90d1919fe36c867e8c831b6432046a58dc21a922f3c6e10bcd1a2e370868a8d071b84341463f8dc218fa31bc6e10c6d) (ReplayFast.packedGroup 6 0x2ca60f584a4964700fc0de4b0f892627da580cec109a52bde2af840a95d3031404c40dd80f2024a03ac31101ba01d42ed4a5f822a042c0c74a2f8252104a508c07914212866243803d0651284625f83608d1f121c34749f784f207524fac5610b1927ce24384a693df09e412d49e980f212fc74883609313083c09782b08c5f06f4122862f0c3125ee136897a92df173c17d89470a952596286853092b309b455149538982135a4a3c64f0d9d17ae2f5865a928324ec4a089ef1276251c4b2821d04ce27224a3c2f105e6095c12c846705ea006c10a9021128e250449d80d70b6a16fc2d68965138a26dc10e81fb0b1a27244dd84f70ae6088c4474947927627a24a0c2f105e627d249dc2f105e63faa121c223048524ce26086d6924b01e41fe83628d1f00f4347491b80b21ffe78a84a48d1f0e4419444a9898212fc51a8a111611035e82d87ff0952035c34789a1208a00944a9468f8ffe411425480d7146e1a3c3ff89f30906246c0128965131227fc243897b03da2b9435786b91412130425f896e92371ffc25480d7146e246c4f9893b06361a3c82d85bf031616b40bc80cf09ee249c82f904b0d5e1ae450484bf128e27da06bc68f0952416c3ff895901ae009c23b895314320864492905f0fa313047c240d792b2416c3ff89f301ae24cc1bb837306b1035e82d818b02f22b4c1be80d70fa2298a499c9590d1e416c3ff89f30b7e062c2d68179128228bc55f893b06fa13d449980d714be293a4a0d05b0b7e062c2d68179158a25041be84f51266035c5298a5f95d2297a517c68f097e121c4ac84a90cda24cc1be8937149611bc0f58f849267062c0bc80d714ae2ba44998219145d19b61c8866d1d3a3a624acd0450ffd1a3e25487ff208a1a3c4ac4a37946e009c0128982946f24dc014891a92b3269c01289588d1f000c82d87ff13e61a3c1be837716522c3c5a58af707223a64330866b06c2130c10c8a368d1f1ffc8228ad9004e2562254d04713ee12a43478a6715b21ffc822905b0b7e062c2d6817906fa13d459480d712b2032481b468f895227dc0ec904720b61ffc4f98b01208a298c5278a4b124e0df41bb803d2096295c52986ab07221a3a580c4a913ee411c3ff818b02f241145748af18782035a574c5bf0b5a416c27b87ff208a1f445749037098212fc82a837d06ee2c0406489408fa3416c56987d106ee2c22574c7ff208a16fc2d6905b09ee07644f9846f206e134c35b85e1209a0df48258ae9019224ea3e8c5bf0ffe27cc0c5835b075216b482d84f715a62bc44a9837d16460e4406487d0895327dc823905b0ffe16fc0c585ad02f2411406784f70952254c53189a1018640da515c0930bf217bc02c44a98b7e16b482d87ff09ee062c0bc9045019e07bc0ec84a91456130425f896f128e28745088a5292df25bc508898e928f1ffc82290370186031c49b894706de250281bc1ef05e60bbc3e587b7206e41441458a72895316fc2d6905b09ee062c0bc80cf0ffe27cc5338af712b22a8c4d38487007a030c02c85f50d660bcc17784a90f960a443db4a2b94562822825c48715cb11bc2524a2b8ffe41140ec89f30d761adc2f985fd0bc241748258a2b149e41044934a2b88de41843ff89f3127628ac0618a11012601e4572505d88de41844c4504b8d6e178435d85fd0d6a3a7c23787ff03b227cc03b82050126419423781ef208a076417982ef047e030c44c8a19125e0a3c2514b1d963a1aea813d0270d6d407e23784871f0b12947c284d2963b17f481a4aad85161eda53fce9d06c1297e064905c93ef1ffc17a82f31eb124ce3ff89f7203e416c4f985bf0b5a028c10e84f714be24ec49b892b12660df41bb82a7128e25041c886ca94bf297c53d8a3f06fa41740648a7e94bf0bc452f8a4b155207ac153884694bf16d417885ad06fa0e042c8904b14be03245948aad20ce2c7252fc5ad0b6a16441788a67148e297c833c2a70aee2312825c2f120ba412c523505d83d61e6a825c2a70f81411e3ff90450636416c3ff90472096254c50c831d0caa178482f84a4a0971ffc17982f520ba412a832d061149d412e825831b20b6411c35686550bc2196c2fa87ff05e60bd4252848503ae00e402d50638186024a830c4870949412e3ff831b20b6411c35686570d72412c51a8ebb1695417e17982f520bb07647ac505b8ffe0bcc17a81f31e2141662338214a0af01dc03c9055944e2844562505383da009c32d85f500b5414617882f30f82092c3db504f804a40fa826c9f3157e121c0ec90470949412e8228953004e28445848b4b097e412618e86570d72134a823d04715a611dc5a5504788de11cc56c504583e2407a821c0df0bb50f7620283dca08300f402d503f8186016281dc50d1e3927de17882f305ea073c0e8801713ed40de17882f305ea096412b8463002e075a81ac0770125409e2f084a4943327cc17982f5090a121c0eb80451275285623081d694230bc417a8a0d8996023410a4a038982184a4ffc1ef1dcd27ee06180c514ad27de231825e8d1f177434749f385e60bd44d9c49d00a2075a4b5c4870649248e03d84c306c518a603c80968b4718a42d147ff8ffe26cc4b580250052248c1a68a0293671ffc001902705e20bcc10c821d142a27cc4ff84c113663fac4fb8261054e27ec10381fb1d3e284435a8a088fff))) (q (ReplayFast.packedGroup 6 0x149425548ff94620fa451948ef947a2bfc260901e879f001409089ed079e11cc2388add16ae1e5e1ba852f0ebb16cc2d58fb50b210f4e28e821e879f04841e9800520ca28e41e780010052009456e895d06de2cb477b81d903e229ac50b80c70bd3088c31743cf824200144f690551676419451c81ab00660f4c21f84410bd20c7456e8ef703b21d7435586b10bfa0f3c25c879691d7006c505813501f117a632a85e10bd21d743ecc1d91ded1d761e984a48bd319542f0865b0bfe27b401983d320ca28e421f844115ba17a4253875d16ae120429884670f2f282c1b681350f2b006c07c475d8a86044c55245e9a0aa2cec0ec8f6f07d62d5a1e9c4410912121c2f443cf86223a7c3098f030a0e140c1528a8920ba2d5a19bc65b0bfe40d201cc4c11d3e184c81c85070a060a9453e905d15c5001e56e8ebb1451001657a83d300720094014800515ba0d344ae4005a0aa00a401281210b7a16ac27b8007000a0094048818d02f60dec1a680d5128a0cdc4a54007959e0d344a6400588de00a40038003000a2b2450284bf09a61ad432e8613079e0d8a19bc0250cda178c0638929066e29422f1c43f0fb100e61e98039162601e482a8b3b14d6024409085e30eba0d4c1a683868ebb29ac048818d02f610fc4ae80cf03d6030c3ca83c90f2d178e0ec811112ba030c4758a2a87a30e444ab403987a62bd409085bd0b5613dc477905511fe00e425f846f167a29747b784d30d7617f406e80c300de253201cc4bf00f211bc2d5817b087e00e4538851d060e292479b84d30d7617f41648096807312fc03c830f08de10fc26986b50d761ae432e85fd06c6037404b80c3026a10d42b6846f07920f441e7875d0bc63afc01c84850912121c7748aff127e281c0f88f6e91ff4154048818d0b5605ec21f8b0714aa2c6428e8f6f060e2aac79b82f9153607e4067894501861f62477c5bd0b5613dc57a83d320aa23bc58388ff06f60fac56448ff94aa02440c6817b087e2c1406a80c70fb123be090846f20aa12fc5a78b5311de17fc35e84d291df00d42de85ab09ee415409080dd06f6120c0d9806f11de030c47f8a5a96a712fc03c830f0b7a16ac27b812108de0c745678a050a06134c35a865d0c260d8c1e4875c969f12fc03c8afb887e196c32b85ff15f52d061c886b50cba284257dc6b9012e135c09a8a1294cb122401d81e503791f663ec83c90fa923fe03c846f1d7a3e8c76148ef88de25144a6894b00f212fc75e86b50d7619742fe8a1106c603741d683c9120123ae220803d007617a657d8f4f142d14760ab843f14c90f5e0cd85d105fe3b4c62e43d395ea27641eb83d313a200a40908473063a195c35c8ebd13d90f4e1bd830f02422ccc2de85ab087e11044ee839113da13d423784bf14221d4c47788eb0cd219742f4831f0bc21ad430884a1099e14041e9851d0ada3c942958cd887af276457a812113aa2d045a789d113da11047a789b5066e248401d81e5004a23fc4ef81a900f20c3c599846f097e0f5c35584a487af176c1eb8612969f2754090802908e60c7432a85e108823d3c4da8b33094a077c4de4b4193aa2d044e88121169e0d044904b4f805211cc22089d51e9e26d459981e5166d2d0619b8921012216f40c685ab02f610fc1bd89dd01a213d406287d8966f3a6418e4b338882122424389b515873d3c4ea4a05888212242438a051e9e2b0a57fc44114363d3c57f4b2787160d141c44aef87d62cca507c4410912121c5078f4f15dd2bd60488af507152c3601480970bfe3f1257ac34501220e2256bc5e10941279e072825c934b07e47a84957807e122c19448ff887e0f7c792801708c63ba244fcf3b0a9d1836343860c82432d3c47f8ad708ee269458684bf0242227c4f38b5320aa2cdc1e4811112ae009c356905b0ca6196c32e85f506c6002402d489f87d6227c4f348ff91fe2cdc09083c9134a2c342de85ab087e110419a834515ea2c9c27a839111dd269621f89a5166e11045a0836d00360f7a5a0c9a5166e119c79249a5968226941bb837920192d0609085bd0b5610fc5a79067168241ac27b906d0ae214bc5a9506d8792243a835c9e720ce16cc2d585910b163ed61718fb4a0d311dc3704fb5890200cc21f844101f2006c7da836ca0cf279c833815720d216245a9837507d62b5a834c43f0869419e8328091043d419621f844120bf0234265836ca0bb0394287825ca01b2b5c1f38b4094cb162421a4a138ada10d247fd05513cd227e82a8b36903b05ec0c1815d043a057a320c51b0b1518e62b6852e824304842de85ab09ed0aae79d844284e717ec2f84121920229945098b27103a234c09083c10fa9048621f88ff0b7a063411f82411106216c11b82391ef2070410081b51176227c48382730242156415e86390c820aaa40ec9010b5605ec18382d1201e241c15d82df117620742e6860712113fb62ac900d1fd9284e22088eb031a05ec1d583ad142603543ea4a13964e41745a0838106f22d3c56b8b0d08ee110447583ad07221f5457a806b1e9e255c509803b0db1417620b843f11fd416e0ec8f6e9df310fc28085031df2266a818d0310d61415621f9046a09b1434792504781ce0f7a1f2c31907c915fe2e4857ea08b15ac09982b6a06f0ef41d35021886e108c29084471f0b3cec2a54e9d853e0a1274ccfbf0949) (q (ReplayFast.packedGroup 6 0x1b1a583cb0720c13e4e31b86c520113e46076818e9ec30b2458c4d13826604ac1f14b238446344a0b3c48b164505160a28167028d3d0e08e8f449e6f239446e88111166181e2e486069dbb3d3c76e82329e4b104c21a4f17851e1ec2782c63704ed3c0e471828f11313be620a838c9dd33ba45da81df16f93ba60f581dd1a053b8e216858a9d4b04cc15c4ea380a2074a74ecee300bd3a6601d8afa965b02cc59646158912299430a84a499b7232c1d688dc98bb0bec4a3854e96a714e455545ed8bda01625a7c24b04e925d6661897519c52d262e385230a952cee01390689667066c5894b2d810208ca594c2d504b92c6662e8ed30ca12c4e2e88f990ca12c1e78a8058960b00f457d489f913e112a580c1c11471026629c854e812b0264001809495f7009c02c8af59dc61ab2577cf3b08952ba6472852311c508be11784f095c7113c5044add8912129435586b11d161964751831c95af00a459b45eb8bd60c72567c48909492b2625f90688b8309e42e089f6958711cc7e04ab988763fda372c4690dc924a620b8928956700a418e4aab8b8e4082535c02515d129762378b28872b0eb41ca4603832e180a52dc4291fbd181e1628606928b06544a24933883624ca52ac4771d4929462378ebc888f10dc2234987820e261a51cc1031d3928c6271903694570b1c8084a29832a3e4206cc1ab01b119462e88650886310fc2184a1788e61ab2507c07709820812503c03302ae03e2502ce9701f1280e1b480b5074527660d0900e84eb14e413a49ab85ae0824822499b8252103a4c9c5b70b62146426f44c5898a0db24c6c04b031d261e0e3828492eb0fb466d4971891206f24b6c1fd1e852576288825c929b03f429d828b04960fe47b08fe092970c5424e855a928b106c79344e789ce11aa49fc5a90b62162a499c11f123d24a63688fb30889247e0ca81429223064c7c948ff8b9a4022477c6a10c9e3b3a475c48103de06ca3cbc45d03651d7624085308ea7006c1b646e181ca03e2332c1f11ea1178e0f890248b83005c12d44f583de3bda268ce8b0bd912ae0d5822301b1115e2fa86648243108c478401584f20962002c121002a001401884ab1666115c240838113a211cc4f6837913b206cc0ec84cfa04e3af222bc4ab13e212ac268812108e22ccc00280150b7a16ac1bc837f13b227b427a89dd061e12fc26786a308ae2b5a267c44103521d4c4da83911585115e22b86b90a42133a268c43f0a0614144ef83e5138112ae00a8005022612ac1bf83811ede110403783591e9e07fa255c005002a16ac0aa85b3087e10d4253c21d0b190f2e28384871d7d001600a800512d2044c0c485b912fa0f2c14284ab094e263425589b120aa266c1f58335130d12ae28e8e23130209844bc44a7864625f409083cb12da078c24481a9135611bc82a899b062226c42a18ef9022212ac25383750d56264c25f8612879711047a7898d12fa26ac09085bd0b5605ec184897503d213dc1e581f11ede26c41e9c54310d10f2e4ba848708de41544cd8311087e247c01e8b290d56177419583cb01a225c479b82f9042e26021e5d0550796266a068c1ab08de280a00ac005024216cc2d5818308820054068856d0b1616442408f6f042e08740ec8f0f12e226ac4ba905d098211bc4bc84d10d6a1adc74585e107a625f42e0896d1e9e07c44c6891f090e2ca22e0c489044609b40dd43d388de08744ff81f912da1e5c48f40d1800a034429783d2895726ac4c3891f131a11bc0138f1687a70f4c4d88b57169215dc10e8abc87a70f4c2b885751356087455c43d3933e2d142b9821d1565034600285bd0b6616ac0bd818309ee0f4c068899f043a08641838ab3056e239415e88c487a710fc48743cf882e2442068c417122900564f189ed000a25a42de85b3031a16ac0bd821d0432028c4e58591137a08dc27b83070aee001e472888f047e1f92002c00502420f3c003801520ca26e4237837513a200a42e04015800e001483289b9079e278c00a89f107da24cc4e886bb06de0d342fe89dd1dd6248200ac121079e001c00290651372278c04885bd031a16ac0bd904d13be00544e8836f069a13d44ee892101a203142f1401589021304599846f005223fc37085012079001e09083cf000a12ac003905520ca005447583d30eba28c21e9d0650a060f4c3ae8a3c91d741542d98183159e140c2838ae314fa147415b905c802b41542379065002a28a45028acf035613041888b00802b41943ae801487a702441e9475d805211bc2e0c31d098201dc0148afa802b024400a83d3147900e67df8f04802b41541f58a30800f12ac8328007146628a482a83e71461001e0d584ab024211bc832905511de00542e08acf062200e435a80068b830484255905511de0054260846f061600a447588ff0a0217041f38b3c8b8312043ae8532802b419409085c10b7a06340c485b9087e11042428489090e2bfc240875d0a66119c287836d002a3ba450382370dcd23fe014830b098206ac22b8ebf0bf610a450548eb835600cc090843f0882283c5a484810eba14cc280846708ae0db42fd88ea91df23bc1f68aee91df13040d5846f159e281456883110ae2140c75f479789122ca2255c79706ea4154090846f20ca3bdc0ec84ab147a23bc26084d30912409a255c8ff098211bc26986b70bc2) (ReplayFast.packedGroup 6 0x3df412889870392093c7ff821f055a06bc0d8908b216a00842738ed5011e05dc8138be10186313a7ffc251035e427a589c5a9034601b486490cb0dca1f540cc854d051e2c4a7fec5a9034601b486490cb0f661b943ea819905122c4a3eac23f052a41343fc47b380da16a40d190cb0f661f543f288cb00da16a40d187c121921e1c7f0c11d05863d123eac06d0b52068c3e090cb21920b142ab8fe10f82173421b84db203614dc3ea4fe18daa108c7854fa78aae0b140cd8f368f6701b42d481a321961c8404c85bf0b6216f42db87b30fca3e9c0ce812705ae40140ad82b5041e03dc07a80ff1f0e063c7edc049017228e4836825a9f4f432486587870f963e162138f608f6701b42d481a32192173439080990b6216dc16c858d0b22087c28d8415035e06c47c287b31e4e1a643648fe11fb63df44c38fa69fb743243dc8fda9fc30a2414f8fdb8a9614e42a64f858b6216a416c858d1ffa143c85b4f378a42108c7f44f179842030c5d74ef1859e1f3a01fc03f037d2ba625a8eca928f0b2c77848cb85c616c42d48ffe8a9b15343db481585860b1440a413d8b9e42f204cc099027922764a39008827b01b42d481a3027a432a372c8e5047e223a320c28f113908ae2aa88ae828f066c225413d813202a47c2814700da16a40d18721027a16dc11583ad013a029c0d886e51196139c84d8899051e3c5a115cf850332051c2d481a3027a173426d85b708961a543138641052a0a3c408887d0a9a02ac51c81b504563f6c100821d11ca3cdc8528ae9084e3fa42aa904511b119067c285a90346051c09e8f170c8215347edc5b71efa06c47fd84a69f0b02a403685a9034604f43e590730f0d051e2d481a3027a0a2414f81470a9a3c5e05485390b52068c2e686e51022149478b46e5847e41cc3fc464183321b945894147827a01b405485a903460a7c3db8539051217342d887cb218e1e1c0a3864b1ec21b2420a86410a95129e2d885a9094d3c5e7c28f389de30b144594c5d8d7e15e22a6c54d11312c4e2e688111fb62392372d08d1625051e86887ca827b01b42d481a32192026676581fb013216a410e8302813307ec24f806d0b6e12cc25a90c90132051c147829500de22644c38a39036a432c86482950e420a3c44c81031de2204404884db0b9a066443e86e50156433c29b844b0d321a5434b86c90c4e3b5c2a3822b04ce2ba4100813d0236047478788b2828f12d403690c9219602a425a80910b6e051c0f98a388dcb16dc1d688cb0dca139a44fc5cd0a6e227a0a3c49f028d026603684b52192026414a87ca813301b425a90c903f6127c865806f0e4216dc8678099130e040c62e8ef181363e1c78f4c5d8a6e434a04cc0a901311b9604e80a70dc91ee63dc8f170f991ee614a87b88c6b0b7c77846098c6e3f822a7c2cb05921e2a0a3c5cd0b6216a404c8199219a14dc0a3854f0d9a1b1434e86371e4e10542c882bb05b2317444c9085116502662e680990c6a1b343bf869d1e71153611f8872828f42b4292854d0d9a1824838823f11ca20440c88429028d41c643e87f920e2223a869c787218a1f2a31ad0d10f0e0b2431a50d18fca3ed43c350c583264312867d0cd0fa9432e86587dca19b220c11f88d2a197237411f8888a1931f8c471823f1119431e3e590770f0d1ece0cd900e8133153c04c85370f6543161648c5ca1870cbc02950c182761e2a85fc11d123d42f62e388e0a1770f0c1c3406d80da42ba7c8c5bf0b7a03a47c850b78b6216a417190b6a17316c42d490b78a62163285ac1f903e20a12859c089214142c624a8330a13f3e9c84f90a0a15f0f0484c50ada11a4292058c0b1074542ae84788b305862042854c5cd0b9e237262ec5cf18b9429e23b8e98960b11dc58250a591ca428e1678810a143131c10a509f8036097284ec8e510220b1c459509b930e1b92404c2bd05920b2c40450998146034a84bc21f056a085284ac22318b518d658c8651082a192c49f86c90c69424e23b8afaa123064c16490771f6204f2847c2c9057a2012846c2c9059620b283fc5bf0b6216f42d4907ea117143c77a508980fe01f40c75087801a003c05e508584963f82841c3db081d42061988358a0ff3c8c0eb507d84ba0a1a31ac51b0aa109a631a82688dc7106c08f86e2a0f70c64809876aa0f316c42d4858ca0ef064c16482faa0eb06641d6844a9fef108c7fb5073884a3d8614a8f60a0e3064c16686c120df251c5a4506d88c6119c278506b884a2c62083c2830502041c0e9506782e60c1a7ebc4291fad41362e381951fb540f608e82c30281403679d85509fb70b3c2138523201a3c9a246c48d096d3f4e51582c7023a3f4a273c4eb09cd16662cc864a9e0b070c02946939e0a1b1231dc29b1fb6070434945998a7603f42d885b70d0e18ec1fc8fe1078e092428c45518aa216642a643e382520f8a81bc12902b9409e0818f7d023240860728a06a02302f40c7500f832a1dfa806c6990d2e1b2435f854b0b3a3c2a48fc91f088915ee36486bf0a4615ea7fbc2cb16313e667cc854a9fdb1a6434083ee9f7b006c00b80bc8aff3ef42bf4fdf81fa0fe27e2c2eb1fd93b662e68868923f3b6448f4fc188ae01622bdc57b0b3a152a7dfc5c908463c9a7dac427059a2c622efc0590bde177a7d9c411081604b478c4f478ba23d1c3284f998d7e)))) (q (q (ReplayFast.packedGroup 6 0x2b4a2edc2f505e228345628ad90432260c25f82171552256c53d89cd146e176c06e8adf0bfe1af433e49cd842e2aa44cfc9cd133e099456f499f9ede07e41308a948bb70bd41788a0d158a2b6410c898320ae0c3c06b81a9126e28dc01d80dd0bee19742ed90c701be0fec56690291399256e49d89cc92ab035c1118a2692a33ffc5f140d5800a298406a847d1dce278a06ac18d12aa0eac4a8817b01aa267c06381890b5616e40f981fb050a2a8418487b892a32d141a58ad108ee254432b86b904323aec519495186962b4423b86ad12da25424aacb2106a200124a7c477097e1b0635686570d7211dc26946498186409a31fcfc70d5915ee2e582950d82192c2bd86488aff17242bf427599320fac64a4269851e092c2ab852304d218dc31f827491d3109c0ca8fe88d1b10743684401883e1002342c68d0d0913b617a84ed0b85011e21d8437087a011c4744943885a14ba1d8c1310761182e16e8f9c881b182c2be4047808e14bc21c8437087623f402383ab085a10e421b843b11fa157c1b28fb30a1a103233bc1330ad60ad21d8c12d00410ebe7d882fa808f10e421d843711fa0ec40238a3b075619cc33b83af07420e8c2d8817f082519de1d583b10ce6250c49e842d0ced250e0238a3b067e0cd41a08ad512aa11e41f690d9167d19de51d843b086e19da49ec3a1074616c47e8440d881610342d88fdc920704cc7bf4675885a102a2b3c5630ace11aa339c43b087a10dc47443b1887210ec21b88fd087a10ec21b836511d10ebe19a833f15aa0fac59a4047927a19cc51d83b1008e11c421e8437075e19d433c86b70d620d0449c890314ba293249ec3350ce70ec449e8a3b087a10dc1d786730cea177435b896b01062bb249eca3b0762011c86f90db15820dd45734903889e134a041c57109a9011e23890d521be19cc33a85dd0caa25ac77686ad004600a44eb894307d60fb43568903008e0de4598404781060c5c1f686ad06f227844a780e7008e0082481c9d312790ec651d83b115b60fb41f58b4313d62ce4073843b086e0f7c2168677920a148448143b1887a10dc1a6895b066a2be44b586610cee29a41d850e38cee1982870c65f12d5199e014835f0cce0c724ebc98b068224724a1c9430222275a748c4bf1d220d7286fc43d086e0d741d790dd8cea19a286dc96b087a10dc3308677075d0d7e21e843906bd29a60648a68a1b3101458586ad0ca619741ae8b4c93a704444e950d7818a42fa1aec43d087212fc1ae496b887a10ec4b5434f869e2d421afc07906bd435621e8437075d28ee51d8ae1087a10ec21b834b16a20d3419a83af12c22bf433985dd205d434e01e83269fb3141c1ec4a3ba1a626bc21e8437043228ec5aa84c108ee134c7ec83aea1a729bc0638029087a10dc1d886750caa3bb45aa508f8866423a868c5d50605433600b81c704ad431e25f8362a17f009402c50538076414a7bacf5108b23dd27a3c19b1e8d42f629385250eed3e2611b80b703a91c8612587209087171c2ab8f89108615f21dac3b5113b19dc32b45098a1614242e142ff832e173c44e82fea173155420e85789db7172421185270aae3b6c2214eef815e3bba758c0dd1d62284285bc4d51f46025202fc3db0825017602f800100b920e641c879b047e2142852c525214942d6147854ca167356c6af85711ac142b607b80f505ea3d340c781251f0d4296293886c80c3018478250a3862e0c4c1c542fd832e0bf22d1c41d079239ca114c43d05da13742d18228a13f040c08c4eff9dfe320a847c2e30b25423625684b10ab5422e0548162a0e316c42d284faa04f00f423781eb160d3ffe09d8c769ffb0b044164ff98b922392410c425082e20827f0c1db03d234227edc47315651b7e23b8ab2898f105c36f422f898e08ba09ec5cd02793a8e24e8ea29fb319d435b4f9f80520cde19b831c9ebb1d7c1e4876695df2bbc6444eff99120fb463c4ed58bfe1af426a4497892e0742117c497045d33b65c78d5d03ca33b2246c47d09193b4e7758eff141d2f761f683e717b92dce64e8cad07d632925b8cb7116e60fac5bc491f832a247a68fc4bf1a3d3a7635680271d393aae01e803b19e53aa60ca90be8ce319c47cf40eb81d60f7a589cc110a863052449c11f023a224a577ceab1901112e0cd85d108963b4c7ae43f78a6e0fda51cc0a3070d1f56104812705ae0ada3d9c0e70a311826362824b0c111c861618ea91fb23fe2372cbb9018630a224ac5cd15de23fa156c06f03fd01b6574806c81331b9484690a280db01b42d481a321921ecc04c82ad119601b42d481a321921ecc04c90cb092a20447f088b2892b08fc84788771e861fe2156c5a90346432c0cc86e5092a22cc16282ac89e316fc2de84c7042a42cc042818e84eb09d40b682a8892b066411f82cb10ee0ab62ab8f36813316a40d1806d0e4202643ea82ad05b2087c0d781b1041e125485c85b10b5216342df85bd0a1e0ad40b9817f0256281401080611e51125604c806d0b52068c39087d5055a0b6410f820f035e03fc26381b10b6207bc0fc8a39056a05fc095802100a6125486184f0947316a42d88ffb0b191f562d885bd0b6e067409382d7200a056c15a820f01ee03d47c380ff1fb6401a156c06d0b52068c86487b30dca148c8658721013216dc3ea8811084e3ff45898a390206) (q (ReplayFast.packedGroup 6 0x1c14054874706260c5c86f44db814242ea224c315062e42721ddc74507761d242e390db02821c6c1768317063210dc0ca84271e4e1a5434e86a7203643521ddc1410e360c5418b84db09ba1d1c81b873e81630eec0584421823a183a20dc5c9059e06547eb42e18e061c444cf870084d310848728710828305040a1c313062e0f0451c4141889205040a1826908363e2c17087750ee6267c39c463b85a639f220dc70d04d309a430590190dfd09a60ec90e882870504224814304d22d1213ec27d03a909a6305829d0e51050e22f80130c761c020a0c44902861bac7c5841b0752050405687570e6209a44cf875482833e2c20d8415028209a60c88469003e097413485490e561cb439185c70c1f155c1638fd68a93069414e81031f660a0a134c01f062e0c6408d811f023a1cd43918413053a040c13f4141875209a47c583170632050408d811f023a1cd439e84130aa6169439d82cf0b8e14e4785828f0a461b6c3648549093e3d7c39c4269886e10f43a841419f1606441d4860f0d421b3c0a080fd0c7a1d8c16382690ede278c3aa463d8e7a1cec2f3c28f0a722d220a0c2eb0bce05c4302863d0c861bb439e82cf02811bb65158777051e2d3a307c2eb1f16064430780fd0ec61ccc4cf87608dd72b74224441b8dee106c37481950df2175c3758f5f093e1bb437e89d705121bcc44f86fa8ddb175c3758f8b0c0e1bb2375c3ab1d8d106e20d86fb0df2175c170889b1eae276437e441ba0221be20a1c44908be004c0a1841b0c7718ec0d9441b8dd63da437d85390df21bdc2e683a90de210f4234801f062a0c5c1708af70dd21bd420d8fe505762ca416a86ed04963f146e383931b953f962eb8f549ed31be42eb8f550dfa1bec7c589d985761bac13486ec828711240a182dd154202a44ec85a903420b74180801908ca3a0411c829d03a9050e22490a301223e2c87590ed1fca050c8738f690ee9439e234845f05be14c42c950e5a1ca1dc20a1c4211ed2050a7f2d0e704363f927b4c5d71ed1050e0c890ef02861ce2877ced70d2e28a43b64a2b849628aa876c313062e0eac1c150eb86260c5c1c183bf0e193f9618b83191fca102c0bf85b1046d43a622f80130365439e18b83191fca102c0b983078b4a0c1a872c41b0ed52bde18b831915ed419e2ea82d520ce3c6a210d0e50842109c3b250e58e1610643844c4f8852108c3854be1989e2f840618daca1b714dc3a044498e8e0c4c18b844912670efc1c145c58122437a224c44908661d2c3a286ef033210bc3a185550e923cdc15d85c506fe436a2e2c313062e02a41c34449882a0ea439f86ef0e8e1d141d681990e0a43947638faf0b8a1d2c22486971dae24ca872c3bf0e8d437e1df83869faf149c7eb4933884e0c4c18b8319070e02440a1872f12061d0c1678932a1b70b1410f82090e5d24de1898315126e0d6233ac3170632157c33a50d9885e415a1d4c4ef07514356397855512061d0a1d4c315062e02ec1d450c781520e2a84ec4e30741415e0948fe4a06f0ee41d045958176165273ece7d1ead40be7418fe2a05306748035011834a175c14e83089fff067481b489d913a0eca7fec2d71eb51fae3f687f5133e1faa7f9c08b06d93ed67da87789fbb42248084fd196321e627e3c7e5048223927d9c5a706113ec612088dc9eff169428c4f67880a10d27b1d09d1ec6201416688c49ec70afc7fe4f0990ae0eb44314ecf8f0e08fc3fc4e7782ee16a411b461f9d76187c06c4c95885a3a9a5a2c2dd1e112ce61b38330966b244c45289151663267c4604b2190d21f8c12088e293eb0bd4059808b031d22de16788b692e317544fa4205844613044b88009040912ae2558d3695f313045044adf83f2409256ec2df1f1d1846233861095b32b6411e823b0f952b663d5824110f92b4e2398adc95a300a4566c47309122cda562cae3094911360148077012617dc2ff8e9f0cb60814226831c89b3040c26c40398072285a55fc40507c91a8e0d2909e8c23083427443cd807a121c188802508de06ac03b84c10d46184432f800b079a40ba121c6210c5a09120ddc1df091211bc53d82230c42185c2f0862d0376128c14882428c9300943244aa98442283a299c47f0a652a861509014952b135c30f8ecc82870474163814294f7088c5074801901220544004a6981520582532c22314c92986202902894970b7c1834a3b85be3e72305c1a10c1528ce74b80f902123d9a268c03d03ba122c02c84d11fe5289e79383f10cfe1a5a4f5c3390751278e1d68a2893af0b7c86849d392da13e24e6c4591ec5267e16282689307090414c8ece92b711dc23984791ced2556230845b096d24de232845f096d21be091815a8bb7035c17882f305ea292c2ed8a2712aa256c4c1894114f627344cf893703ba087455482a710de20cc13681fb152927364ad894114f6292c2ed895505e216fc2d682f305ea13dc43b824b10e5267e4cf895b128229ec4c18a4b0bb6255451382f105ea08740fe8aa9054e20ca4cfca4b01ae077c4e6495b9496035c4e985db144e2b645258955141e188430b80d702ce2afc2ed8a2715b2292c4aa8a0f1d3e1ad42608a0915a60d0c2ed8a2715b2292c4aa8a0f0c4a17f482b8091126e28dc83145db949608644c185db018624dc10b8aa912b6267c53d49d383ba077c49b89cd92da) (ReplayFast.packedGroup 6 0x69c134842305c21a8432787050e1a0282134d0bd034e11a422f852b0162100418b83190e7a240c3b5841705c21a6436486ef052a0a5c050871915421d8c16983c9086a39ca0b6c16d076e09a20b6c1a70162100418b83190eae1cc43a8890308460b843a786990d2a1a1c345874d0a6e0f241fc816d1dbd09a60d3846908be14ac0588313062e0c641348e431cd60f9c738873f070a1cc448184db08690e1618a831706320ee41d183a102fe16c42098f5c84d3100429085c4834f09a40d3838507fe0eac234845f0a5602c42008313062a0c5c18c843512061c0c39b84650e620e44665811106b21ccc24f85371e7d09a61c284010a420c6418b80b10e7a240c21a81a7a17a0e14234845f0a5609a418c81a71ce509a60588317063209a462786f0834f0eac22283ff08d2117c2958605072202c418b831907ce069c39889030c79069e18a8cdf02220c5c1d48449074224dc03681a68c0b0c5418c860507da0fac72b4605862a0c6472c83e71cb50e1630283848c7b1d341e4874e8c0b42f4234845f0a560c6430283ab06260c5c26d8cd88c0b10bc1ff846908be14ac30283ab06260c5418b83911996136e0aa8386888b111426d842f217a11a422f852b06260c64723831707560c5471a86058c0a0f247ae83b90e9918163a783b91eb9136e222838587560c4c18b8384888b0ffc1d5846908be14ac20083130632111426d86050c7a1484388907b083e39141e487628c7b0c4c18c8e4d1c8e0ff4384842920f51816234845f0a5602c420083130e7a1cd4290841d1c99136e234845f0a5602c42008313062a0c5c18c8903127a1cf439885211c6911161d5846908be14ac0588313062a0c5c18c84451c6a10d4481873108cb0ee439c44458162100418b83190a421cf4481843487ff11a422f852b06260c5c1ff90bd1c750ffe234845f0a560c5c85e84450632398c1f383ff199e05541d58313070d1116234845f0a56111426d83ed08c9136e222846908be14ac18b83191cc60f9c232c43507fd11161d5846908be14ac058840106260c5418b831912061cf4381852108521cdc667819502220d64399849f0a6e3cf21ffc313062e0c6471c8e6107d63992170c5cd0885069e18983191b5a36941f58d7c816311941ff8445054a1004234801f01621c2c7d380a104ba152417040b188ca069c82b84db0eca107405844db834e415c23284230161069e20a842f01630c5418c86c1080211942e3855708d2117c222852b05d20c5c29080b10eb61be43b2868d079219147318e590d4e0e4c3a883b90ed902c605884650aae100405482c51e6e06640cd86f3014201ac0d340b18d82119420082c5098e14dc29085c70aae3cdc2be819903361b5437a8141203602c438e84dd0e9d11962228771088a1004232876b098e1d8a232c44507fe4364388438581520e121ffc44508020ffc23287710b9a065426d45c58eae0ee43ba4465884a1dc21ffc42908d2117c222852b0aae10041638521108623a409a82a500320c4c232831907fe32f417282f70282171437e8aef03ae425438f45c588be004c15081b287ff04d41ff44458cea11122cbc313062e431a2accc310e5a3102222c597088a0efc2ac8765080217142e686f508921d3c83a86a10c9e2ba44c187148ab30c4c18b80a3217511162cb83bf0802111437c85590872174c15282e906260c5c1c18387082a10cc04885c50b9e1b8c3028f730d49171638d80a0888b0c4c18b8445086624ca222c401098e1c1c20b8401032a1114389459788021db43b384c70ebd136e79c84458d2e3b5c81e440387923f7a200c7730ede0c5c18c8401120619d439d87770aae172431e842f0e1e0654163811d1fad100631e876908d2117c26d84330a621c3c08f876f032a105c1dc875507fe17143028ed70d161a5c79c84450b2e100420183910e5d171618983170b8a04fa26dc46908be14ac3bb84350df60c4c18b84da8df70c643b783b90eaa1bec1d687410a4e0efc735474187721d543b783ad06260c5c3a0815521bd1d0618983bf0e7f334c1f58cc08e5f0c4c18a8ccb07d632fa396c3eb18911cae2ea81a28e5323bc0a3471b834a28ea389c5cd12891c3614e86fc8e0b0b2c14a86508dfb11a400f86fc8dff0c5c18c86a52036155436746fd8a923b9480a46f98a6e1d6a360c43b08721d62056c0ad01561b02378c9030e791bbe47f87628ddb317434b46eb8baa292a371c70b12221cda173c2e705da050438f46cf8eca240c39b46c18ea20ea438f469b85960282341c73312061d62307c4730c3d0f6621d843907b118062fb865d12490ffe00f801301f10fde0f981d4877711dc356419f88ee1b0207dcaf500b500fe245803e819716bc2c640a18e8a032c1dd874b07820284382819501f61d02050c313086602841c640fb81f61a541dd874b0cea1d0c3a28749082e111a07dc68b0d060eec3a58019019602c433a87430782050438d873f015e1d1405f82ed062611940359081093e1d2486d85cd0792131c20b83f70e5e3cf40cf87050dc60c4c18c816d01f60ffc1c88e6908ea2f5436c8e3c81630c5418b80b081971d1c189831721be1bbc1dd874b0c7a1d1430784330e0a064420a81410e3602ac0488ae90e2608f406586010d36111231ec313062e24ca1dcc3b90891183e1d583ad0e8e112439f43bb8776))) (q (q (ReplayFast.packedGroup 6 0x1ec43de87c701f61f1237fc96d08fa01a406a8ffb125a10fc1c08155043229f454484351442009c26086f18ada41a21eac47d1f4201a406a8ffb031a16f411c82890b720624142851d0b5605ec184896d140229e413683d50dfe0dfc27d854c87ab24d42d5817b05120c240c680cf0de22602005c00512da0a240c681890b5605ec2dc8703036a0a1438583090016098c13383d5043a033c387897914821bc4496470f80d2408406a46f181861ee21eac289006616e40c4828512da16cc0c183d514f1002e14480050e16415401985b903121c0c0da828512da16cc0c18b3d00162af41308a8f07ab03947f582b7041e008419f86f080170c444b1803b14e206d40c685bd047206a40bd843f043a085c06789b1147a2d5c01280c300ee29ec11186250f4e1e941ea800a8e1b0fac4ef470b82f60624002896d05120462381c00500d20354381826304ce1c2438089f920422802384c47d0b7a06344da89cb03e6124c10b81b3046e00340e94703800a286c4f8870188fa07cc77343f789260fda248c49106611bfe0c6817b15e11106062863e813f12bc23540698b6601a42d584150b22001410e809e8453414c50b406980d210fc1738229082e10744144229887e0b9c4118423103d051e0318020813f10541a58351071901a60348415103901a638182e320aa1c0c034841d013e1c0416e80af02262a7a057c8e1052a245a034c09f0e0610540c6818902f6060c2dc843f088223b447e80a91fe20b74171815d117a235c48690550aae172c293814705120a2c14988a110ba0a0c1428b0100d241740da88850fae2cf457f80af047e0fcc1144147887e2434293852f0243044c553409f8e0610fc2118417013e0b8c16e88da813f1c0c171841708461c0c15d818d087e02a404f8b33028e0a24149869510c2189c03486ff02420a2c4514121888210fc47885bd031216e41428fcd036a0284443409f831a0eac04f81208da3066c29b86d08e0f3eb40024703882a05ec0c18a688e0310fc48283c91219048620b843f08821bfc1d681208dff108c3ed46fd8a4e10a42be46fb8ba613ea37cc53b1fbd0b061608b188def08fc12088368deb040c143455f8abe3b8a379c9531d1e248a378c189031a014a027c04f13191bbe091815c8dd30674794815a8dc73c8c24980048db702e401046c783323cda33fc03d01922c1a121c243141d05a629b8417079205a422343198aa20fbc33f86c681f70c6407d46d1852a41bc80e401380263f9a308c0130c21159e00985668763004c1d846cf802621ba091c01302451b0600990ac8d47004c7c046a180264232273c01309cd1a6e00989928d1b004c7ea468b80263e1a015c01300551a1e0098f5289bf004c26f44e9802613a22adc0130ab51a160098ea08d07004c74340ff802603fa010c013004111ae009846a8ceb149c211857c8c9f11dc36c43b987720e1a058c1950161191616c8f9480c302dc030424f8256093a0a3c5d1028d18f62eb8ec68c770a74351460d83e23dd202fc12d00bd18162e88ff8808f011c4ed45eb808e29622f3c0471595171602389488b47011c5924597808e2c7a2b7c047150114ae023899689b7011c5954469808e2c0a232c0471635117e0238b2e8893011c575444580263d32201c2952189100629e909a85d70bac55c43ff857a20521e2c0b921850f067808edc87730e34217836c8753011c55743938b523ea21c2c2330b5205dc18443198d0a1b4218bc3ab07110c1e1588173060e0aca127c24f05710c5623c802704da17ac01f431388e62cda182c1e518b50b9e20f8429084a2432170c951190509a60ca819303221f220d3cad9107105b62e8872882870f1427c414184fe102a07dc53b080502c6212903c815b3a3476640a1847e3bba00cc5c91e4d004e0a18019002610cc2cb401f8a4a0a5417f4013803219d4009801f082e1094384401f8e16107c3b24013803219d420080fb02820b9c37c86f70e161d94056875b023e064421c80130e4e100c07e860c80271bdc05887370032100409f80a100260a2414f87170a4a090417f4013803202c439b813f01421004234801f08be0c4c00983190a6203e414a8b72828317342238f3903321ba209fc1a5053a050207dc13f01f605b400c867508020f2438485250802006433a87650d321b2447f82891ec202840d281418baa0b54182413f816205043798707023e1d6c0cc86971dae0c4c18b813f01220e1c1df875e82db006433a80b10e6a0f2439940fb880214947f6401d804e03ea00cc2690ee2006420085210b8e09a40b6843d08d2117c29580b1062a0c5c18c873705ce1be448187652172397436a86ff0726399a00cc26901620c5c18c8019083a1b3a00cc0190039050618b83190d05007620085210b8e09a40b6843d01620c5c18c873705ce1be448187650aaa15f436d86d50d921bfc5a484dd0e3e0a540a0401984d215bc00c87270d3609a418c831701621cdc481876508021be417385c702da10f417b81410e3e1374353868908061d6a00cc31908021484134816d071e069c234845f0a5602c400c801d062e1cdc3ad890302061d942d183c9086a2cf47359029078202f4165814084d310040d3826908460b84350864f0d321b2485e80b108d2007c18b83190e0a02841c2825b0bce1c8c4818725202e18ec38043858802) (ReplayFast.packedGroup 6 0x265e836850887bf10141ef472598f200a45f144ff89821c92276c4ed09fe10fa278c3a3074240040bb818509e126368179000855f2634642425f855e416412f41cd841a0732384c46108b61c224c9c577027642da4c6c1e318a9260629f8b390e9923be09388ee92f325e4506497d874e14662db85b10a32139a4bcc67720bd1d6e1c3875b07190a16231828492d32874527807b14a5258e4b18868904b1f9411e888e902f205c3c383ad1049258e446823d0fc52576784879a92a33fd434641cd839a11aa4a4c74d0d450a6614c88f687833a8c24e83c0928b0efc4e9492381b23a4c4914797820641f237ec2cf0df919d62e486748b6706742d9461188b618422b1c0330f2d04062e68f3880c30404030405f8ac6017a371c1b50dc518fe013863e927b0b3c7eb49378982067a30fc4770c3d24d61628eda8c2b079430a4933804209560958254913f175c75b470988ce1c22204c409070d03ce28780f2880714e4201487990f2227c43f4931827a172447346838d060a0a3cbc79713cd095612a82b6925b03b40c743c39aa22e9c0ee8cfe8287050c1e1492181ba3e8c75e414392da050a48dcde31aa207ac5d3491190a620fc422899f10a9243601d84890bd123f67748cec91e33f8467781e31add22de67f8d5103be378a401c80305920b0c4584803901e0af440142558422095415a43ff87fe22da477c08904290f0e1e190988af70b2c2bd48ed9f22095a474c379081d236e262837907b503ce28680f2917b1c1c0e948a3896211aa450cf3b088d22762e68525201a3ce244dc5b10b21221e58e8eba8dc7035c371488588e21cca047c17d011e1a0a437c56b10c1219e23990310941218678c841287b70f6c753482385e2063a39dc41710450ed61da8ab28e670794399440986da10241c6408b81160ec41b644c3913a3bb21e8c3d107221cea03dc4c300f60e4453f83d08fff0e4450890dd0765112e433844b10a901763ff805c90bb11cc2378d8090871d3414148398e9a3df240ec3570e1920563a8838c8ff7032474e47db82f2061c08c47bb83ba316a2b4c2b90aca15a23d3c425123d1dde409828f0ff51dd62b282b88ee716bc266874c8ee315ac7524369870e0e341b5843483170da430e40cf82f2062c067476f92262cc4452476d803602f22a0c5090a6211642a0476b80920752391c72311bd1da60cc86c70b3a2aaa3b3c41d11ad1d9620b842311b51d8e7bd82b90ad315a4235476181863a723afc0c300b91d6e202905e8eb3417c216838c8eaf2fac5fa83eb17dd1d5679583828ea33d9c1c3474f87da329a3a6c53f0a7a11aa208c3b108211d2e07984448e9307ac1894747810a02f23a2c109021a063a3a1c301060605dc7cd47418192424a24dc49b18551a862e986a10b19126e06380c3178109f624d827c8e7f0fb4715473d88ee2274356473ba1c60eca12ac25508d51ce6284846a8e6f088c569473588e62b5a399c03b0912246a398c5d30a5d1cbe091818e8e5b039401047298ae215dc6b9472796463682392cf0720691c8e14788968e3f169c2db84fa8e3b1ea411d87c88e330c341888d88899313241b6471789822a5238ac56708211c4e1c88eb0825f04bc388c12b00411c3e01290628ce319c4514470d82ee3e0a385c2f30206063a098c01b02623ad420947099e560e1a383c04d0092063a220c02708811c0e05d8a308db302240c7404f8aae0b1c4744005800a013a360c00513e91a160028fdc8cff001481445c3800a28ca2dec00514bd13b600284ec81d7001407545b9800a25722d9c0050d8116ae00290888a130014284455d800a2812288c0050a21140e002900680570014015443f800a39e2206c0050ab90f560028684875f001474b4361800a170a0c7c005031d0afe08e85570819064e0c982bf075e3d2a143c23b047a1f120fbc44f06c1011602281f71ee10a1622e84b683eb0dc41ac418d88ce0db20c4cf35050d060e231853082f712fc80f406983d619fa005c1f5161d0016002800b0e0e01a2002c00500161c1c4f880d589023fea002c43f00161c1c03483e501aa0012034c0691381035600581fb0e0e3bdc38689d0801701a400585bd0b6606340c485ab02f6060c2dc843f14ea0f9454f831101aa2a9c28183d51526271c002896d0e0224c414289fd047229147f581a9056e419410c8a9b154a16344be80cf08ea12fc2b980c31d7e1eec0db87ae87ab002c0348a750e1e271a090c077035600ec1ea40d5800a002c03480d514e901a6034800b04ca0484381800512da24c44e3870113fa00ec522834b152e0d445528a9d08ee032436c4121824227c2381c00508f60d5c089833f124227541a5835103f627b401e89d113ba06cc23b80310db203144b446ff83fe3bda28ec223048501a600580690a3a271c00285bd031a05ec4b681fb042e248410e8709046e26e44b489bd019e088c0ee80c30f1914760d6800b20aa00143838a9f0622037c4b687011262087410b8aa513fa25f45128a450076009403b83d59f8629ea034c9cb00161c1c549400b801600141ea80691482035623e8ffa80d30f54005806901aa09844de851d14910f560bd8289000a25b40c481190b5605ec14483090016001423e896d00d203542d9818d0312060c2dc843f1f4214741428ffb056a0f5413082f9125a1bfc06789790186)) (q (ReplayFast.packedGroup 6 0x226e2d4889a957b0efc0d34ab98a4240347df4aaf83e607f41e1488781ee03d40108123110d2aae219816284fb1c1c13e405980b23c544f94aa78b4e3dfa552c3810b251ca62ba87291b652a7e6d585731b59177e186803d0bbd2a6e0128b6a94f311d42378db08b17130468f44c98abe13242c54a7581ce39ea534cded1c2e09846e14a5b97a238cc6198e490c92392a52bcc8514f22daa522cde11bce0fac6ec45418a820d820c1c459030515ae2b58fcf202514b64ad852d1ca211d4727452d88de11c472940418b5a0102095c12b1df614b212fc28b052a22a2074c18f01d2097a4c4c031036510663e387c908321f3a414ccdb0f9520665c980c5180d1e2e40c8829075a1e2a182cb71060a28f24b4c0d712d2295a4b8c30b061a38ba4a8c23d10fd093e1278950921f2f6462480c31b45095600d825504291a5634a862701411c4615889890e2120c611f8830890b1214252490d81862fb2478ca45153629a2181c22d0e8d0b9e1738302882f105c211890e916f0774486420583be08121edc59514e90ad62b282b484bf022412f40b981723ee2096c12d07b50b5616a897090df01ac85745418b4e1502090c0250241207e47888b68e9304cc437473b804e1d2238ac81714b623e2181c73b103d062e1db830303150cbe38a845d1e390c0e1978a0086030c0c73b8300953b0cd41d04a9b8192031c5b14a979c0e37ca220cd53180634645c78d6108823562047c08f0505212e15090d08cff0a7c84f453593ce14d4081867e820f118c29e8106828f3fd40e585b70d45019e03381468db71b6c42582c30fe92a5679a828509d10c560f08314952706648074a7d94fa31d2289c51317b522be5dc8ba907d62ec244fc89f19350a46449811f023a0a444574a8f80661572544cd511ac2099469e4a81856642aa53ecc8904ce31da275c0e904ad0cb619684eb07411b2e69186cb1b2529e60f28c5494eb0e841d1804920fd09de2e385211f2609da538cfc710d529a65cd80c5181d1c5682381290e2927de2118a268d1b070c346474d8e9a0a8a4f7c01113de118c4fb477589d208cc0bf8774940302d41d343b18762280252fc20b118d062e01080b503152096412886a94b31e3c3c8899f0f3d294e2748f7b118d126e06480c716bd0e4e11983930469100e24d8402949f28342784a4b8a4e149448c4933941a0234499490b801a010a029c05300411fae3f587f28f772bbc3dd8b7091730eb445c48c7888a08ca3ebc7d7196920be2118be0900f231c41782c5100d10760e18020879f0f3c48b841d121529264368865084e1fca522cd9d1886030c5eb4a418ff208f43f849978b9a152a404c23d11111db674a855d0eda03e22a7cb7101861d5a04cc0990a9d0e961d283589003002431f47ed932e14c23a6c74d0de91c5678e904708c61c523ebcc9304ca334a3a5c23302fe06143a547b3846a13a411985b70b62111407287b28db70b3c36d47b580f218fa1ffc80110120ffa36dc2c50fd9110623c8440816b02d436d412b89c23c3c0958dba8deb1bd4151415382a605340c745158a2a4012220c07708811cfe39f8e1883131d340c4451397ba2f3c1f48bd287cb067452042b3a08a0f9415982b10a26344a07dc7bf0f6a1f5c07d87d28ecf1d9c470481f9052107440f40f181e20f92520c1631e1a279a078d04501e103b6076825a945f09fc51746e98396040c2d98f1e814b02943744a3d99c633541f58cc2945708fc3f44a018ace104a4fed061094a12245c049df810e1a2a4eec64111cd0f0e1e18eca879f108c1e748a78f920a543ef489f997a098c6464887810a1d121e1c35107851f6e0138b6e878712d41e147238e460a2c14a88a68937126c06380c916b9100e6028d69018a2e421e1c3c3113e28ac14643c393c628ac4ea847d113e127c0a180431d8a003c0088f290e1a1f6c74283c3033a057437484150576085c4fe89dd110e277a1e1c9d5113e050c1e187930f3a1de4201878e878741c438f89d5113e27744ef83c3042e221e4438a008787050c1e1854f081a3cbc6dd909680a703fc0294a2b8e3e3dda502c74d1eed0296052809b01fe3c7a36cc0850db1276e1c689db070d1bb625a89e289bf137c27d40198b921bb400c488793ba277c10e8ee7042e11dc4ea8a2b125a221c5024a3b9ae635c42b88d6c9473066400c4a3397c6031463f42c18f321e4c3cf82c10f2128ae5ad81dd17ed2896111861494431e4c599879894371e4c3cc8fb50f3d28165c381dd19cd28065c789371a3127f67e887928a9f153c778877e8e9f32743a78cac811f061404749f9804a22124fac265191501ee6968ddd19fe377c03d8dda93e30314614495189ca254215ac77504360ad24f6c853047e20ea4f1c0310085277e5db8d0503ba357a4eecd531752077468049db86ca10d245ec6e31179248e01a855c87fb0ff449149d9874e02e47b849d59dfa3c5c6ac49d19f2e11aa4e5c1071e21271e0138056925b009c5b648c785860b3c46344e789ce0e82109c2b3056a084c388473b85ce108c39d47598eb20e1a1d2c3a51e9d1d8e0958762922b159c20747738b6e1dca47cc7e5122a0eb447c40e981d224b24e0c383074e3fca411d05f043d096663c83e7190103b607680e9104609624dec62918f926e610b8742866f11dc19b49b58a4635824d8c2851f75) (ReplayFast.packedGroup 6 0xf9c7024491a15634b46ec861f1bb9104e5d98e0914d2072c705422587020de411242918ace23a420941518e4620840a8407b8432032c29d807d005e03fc02d818f016e052410e844501ca06fc04d8fcb1e0206c43d984e9046a01bc04881ff06a214bc44d88db082a10b40a890ab00f50546855825f0e461ddc4148ea9123e0a4445a41499e0201bc7a7849103fd026e02d814902a2026c345800500c1072e013873a8197044c1ed802f0086044410e8f6f0a76032c2c781ca856305cc158458f95120f4e13082670001072e5c88d511ade35cc0f683d28197042402d810d0b56044410e90151ede14ec10c802f012201f459081bf019606f42c78745075e08cc11b811b029200840e59079051a24442e790910fd5163e7b784451dee039c522829510a106fe38880b7037d032e10e90150a7601f47b78219005e032c463823501ea41e41ff40cb843a40547b7853b01523d8c4c480cb08b23a54805453b9d962ba4017804280fb01f41edc02f063302a4370407f8ee63df203ec0a900b60c6403e807f0e890c6618c802f00b604341db876c8633069c0d8821900b600bc18c834b06ee0d340898335021a18b40ff83db0ed90c6674a858f034e06c410c821d005e008438880e101c60e0c56c805b0226043408887450d0a0e7c1b38839219e14ec2c98db50c56001c04c8527063114ee2a6853b0a360d6486590c9026e127c79f85510c1220122c7c1a70362086402d802f06f2163c73d801b022618b429785850b0201b42a046318b4e16bc2db8af08c5b1dcc341458f8702055410c821d005e3a54388837f0b1e044c315d0ab1bb236e41318e1a8b1f2b648648525022604446da90ab063338b45e584770ff5016e10e831914ea055402d85b50b5a06041bc858d1e490c6604889410632016c2da85ad05ea0bbc10e858f014618ac003862d168e2a0c1328ab08c5b0bc41778947157615c455b462b94da28fc1328a468a8b035c0da834b03fd0c662df85ad09ee3eb42df85ad09f60df406b81b506aa0f0a02dc5bf0b5a3dbc02d84f709f60df4557405b81463dbc02d81fb093e086410e851b0b5a0bcc17a82ef069614bc2ed856d0b220cfc1a8841506f225a48648137219e0c645518a2315320f2423b86f280b7016c267c06f1edd12a61308a3e80b7028c10c82f31c46016c103c0d705e20bcc17a82ef0a9a081c1118a1f049622cc11f9050840f0bcc17782f50a9a035c103824b12562a1c54284a388de1852103c2f105ea21da02dcf6f03b2086410e82f31c46035c5318a3f124e291c50e8a67091200ec15384c115ca1aac3588e9f0be6081c001805a88db12a45a543f9942a08521d2c67707fe10bc0b1417385e205cc0bf8127151d09c60e48a0484df02a41dc422789823b0475d422586fe0e920dfcfab0d8506f648d81e903ce2f1a09bd0b52191024e01e90be80eb1a240b8807507f10006000821d042e375c60d8d4f1a5613040498ba5004a030c81a85f70bfe3a7c35e8a7b141e282467e822112163752049c0011bae085c69584c1043a306c6a78a5d1b6e25b46ea81bb141233f435a860d1d3e2aa2000cdbf14ba36dc0008c1b006208646eb8d4f1a560be40498dd508fa278c0f98cfd0446405409b81bd1b8a0e046e985930aee22020decdbf0002306c01882190126375423e89e303e629746db8d4f1a5633f41119015026e0be418d8aaf10f904de3d98c98812704dc0498dc4826f000460d849f026e04e61be84f8826f29746db8001183640546df8d4f05f2375c1c08dd30b2615dc472409394ba000460d8dd7202a11bc24f82191a5613046df809309f2282482486b5000602a474f8207054a42aa049c0011836375c23782191a561304824802706a62e92000c001163e2e9404981f119fa07646a780c71b9e25b46ea848915a237141b78dd71b9a11bc267409392da375477b8f511b8a11b40148093063a19542f0834120c23722049c96d1baa29740498db680032c7c5d2896d1baa29746db8001012707a46a74001963e2e944b68dd51b7e29746db8a8d1516000404981f1163a353c67e862b0c6218cc2448e8b0bfa1acc35e81bd037e0894113826f04e2375c2378a09012a128c25e81370271024e58f8ba51b7e29746db8d4f00d60be480a8792800336fc0048001012617e43168b1c827304e42a28eb2963f00946eb8d4f163e371439d8dd5164633f43808c989647375c6a78b1f1b8a29746db81e70186429a58fcd4f1b7e29746db82f903ce030c0128993048e374c31885fd01ba0dd46e64b1d94ba36dc6a782f9048d242e0f9890b1ee12c6e0628eeb04e642fa583c0c50e65297608b8ba51bae32647d68dd508de2c1c6e28ef709ea07646a78cfd091200ec30a8a5d04461ac469585f30432413c60d4b079bae32647d68dd5022e2e940138b06961f07ec0214b078e76353a581c47720911cee237873b089e41223e8c46f0fa12c0626084bf1a712bfe16782cb0fdd2bde31d89e70a912bd60148bf495e305941b049f593ea32b2555c0a9155610c6847843301520d141c482e31d02232c81d83350862087c1d3905e81d7067407540cb8b4e032a555c2e315552bae17180a9211e3dbc5554aaf83f62aba39cc18309021ce22c8c5930b22060c240855a95af01e458645c188ba11642e045838a5e160c2a04ad39db2218a565c4c1040d))))) (q (q (q (ReplayFast.packedGroup 6 0x2aac28684f5043a0864017837706fa226c1918a9d102e20a41648cba81f721bc77b8ae909060dd41bd8381082a02b40ec89a50a5e3bcc19a8aab085a087c15084f102260a7c0b182550cee131c66888f710523d8407d4255a1562f22097c75f04e61c3a095c20714cd02b6095812f015a3bdc01b8ae909060dd41bd821102ca082410b82f10a5e060c19a85610b0a09541ea8203816a0e8a0b1cb9f182636846c781f71b2d02b600584f509062694056811302c505ce60980c51b41058e6708b77190e31845f98003018627e2097c113025d04e601b84310dc205cc78d412f825602b40978483042e164c2b0889b12ca404c1048211006e060c7fd8255068a3c6c0c58ff3071104be056812b042e04bc09c852f190e2fcc06181628273120c4d28b76825f120c4d280ad1ed504ae08980ad09ea120c15289a5001633845bb8c6f190e31845f9822314ca3a3410140ad80160a0c670800b09ea120c4d280a90432087477b803701460ddc09c80ad05360c1c0958ec905aa02741c0837d06461c5419680b9004204bc7bd89d0864734ec72f87271cde0ff473440ad94a604e46438377054a02b404c84e11ff62a92056cbc91a62342c70f80ad14c9032e43780ca8507028c01740578d36304c0628684801707ec4b68fad16ee278c5f98c870186002c58780950bf217bc011833f199200f402b400b83f6278c7d6896d16ee2fcc00580c3190d002e7d681fb089a3bdc662896d16ee2c3c0118c870016318401d81dd067e33242688afb04d611e415180031f1e14ba005cfad00160cfc66441cd84ca000a005cfad0d8631bc0fd847d161e00341fb8f71039a002c2268c971dee25b45bb89e317e632ec09d8cdd190e33140118323007a0a0c1d28ccd00f21c3c31f85f708f20544001850d19ad0e960fd8b0f001a3dc400589e31f5a11f482f8371085a0e9431e8f3485070a0c800409383ba255c22b80928d8707ec4f1844d0402087a226c1fb13c63eb45f98ef7198a25b45bb8b0f001a085c6438c6f0186113411082231ee2318234dc3510ced1a161a88da08cef030c0648c468cdb3b2c3cd4665818a2482316c90f018a032460a462b9daa29aa310c0c31241187e45c88c08c2f130458144c78efa1e0c3c48785098e1e02304c1dd212517b64408855047a1f3a2ddc241145515d61db900080b300f402c416397e632ec0018cdd0b26058c2ba90c089f70d1c27d45ab86e23bfa262c0c5004a17d42ff805700123b0a0fbc03d03ed0c462d88379210613120dcce8d0371054618881508b2b11dc75e427d8b7609f2181c049060514ee18789708967066c4378a92892305fc4e0441d83b22902209c7650ecd0f2e7658add077e175c27d8ead1d8e40647f29011034a050c258821d03663bdc84382d10c1623b429788150d350ca601a8e88813f12cc04f431995fe215416487f485232e740628d9e80070a44001833f19c5000e6728003198e0a441a0831916f10a466728003198e0ca4669847719960a445bc86ad007a196c2fa8c890192271a194c35316f2000c6638ce506a2338c18cc1cb19110af6239831880070d2c001829116f107de03c8025018a07dc2f6400399120f2c5fa800301920df4669400399c60f2c5fa8ce5065207ac237902720c2000c35586b30432087474f863318e232f412382bd1595100602a90ae8797338c672864906530cd4665431990022bea158cfa31d750a4667282b1198e322418c8bf50522085c65e832906ae338c23781d903f207c46568c6305f22b3c35986af0c661ae41238ebd018e333c1b78cd28653120c7a8429197ea32241ab8ce308de31c475d86b51d3e283c53d8290863332241ab8ce308de120c10c8c711d761ad474f8e8b040a199463142b199120d5c671847319ca0ac45fa8af51566412432a844f0bc212940f4811719590ac61ab8ce3191211cc10c8c7109823aec82486b51d3e3a2c74d8205052308843068c6285070dc42ca4281818a22120aec17f02ee05720fbc65d0bba00f41c881f7065108960c282830ed506fe2d8899b098905567b883c282a306b482140d99e9e0a0204dca3b0e522a7a03ec07d152e383203ec07d1c060fac6f6407d9c0e0fa46f5402f81960874550802e80d335b46a482a71a4500be08980a9013601f403480cb036214ec10c821d005e03642b686e101f23a54158801b02a205548558d711a3613045c8818303ae07fc1a58b3b1ac50556200853082a301bc065414988ee1c5a06cc52f01370874034809b07b601ea04dc02f06320874034858e80fb0864780822100d2032c0d881d9043a00bc03e87b30c2213a411a88c7165a1434231801701c60a441b6809b1a36359c67780d90c42185c0b390b11ac9026e03e8219019606c429d821d005e1ecc11a8a530a5e226c0aa90aa80fb032c10c8069036214ec10e81f3013600bc07c81c50dc21d8c0e1802f0dc201f42b680f901ce052485587191a7e35c468d8d6f1ad635940d684c108de0f2a03ec3ff0a5e01ee6a88d3f04c635ca034c09d0a7601f40658219005e0434034817f01c610741194069819614ec03e809b005e03fc10c8fcb1e0208840d8821d00b602440c78445016e039407381bf029201ec0f981f1038a0a440a8822500d20ddc1b9908080d3104c1be90ab1bca2e9c6f18ddb1bba377c237866d00d1104e20984911be2) (q (ReplayFast.packedGroup 6 0xedc1c641db836e045c0ec8ef703be08a470781db1a2908a60ec81b7204a14b411481df048e076c6888bfb1a2e00a418e86530cb63a7c2ff824d042e33ac507823d206909361338d08848f07640db90250a5a08a40ef8def1a0630947088029063a194c32b8e9f0d7229ec69782171d72207a114c1df10de00bc11481db195108a60ef886f005e317a0efc1df03d206dc114811718ad08a608881b6840f06743674205933e20aa100c0291605079608b81b683730f2c15141b7836e06e40f381eb03ba23f40898c5e837306dc0dc8b8303b623f40898b74837306dc0f481df11fa044c5b441b794ae06e40db81ed03c233da0f1c50d0eb906e652b8b7b173a078c0dbc11311f9061e0f785c1036506066bc8113030e085c0c08e14830f37a47b781d91a6e060470a821d186239040c38bcd1dc2030c28e82431a1e08843808e3f204e38c44d981b70a1e279c15284fe836f016c24086311ef9061e0fe85e31c7e06ec6874181822603546e082611bd105a61f286e08257138c80089d880bb04ac657805d069632e202ecc7700ba32d40958caf02d20df45f4416982d22dbc65d846f025632bc012836f0c4232ca0b4c12b069232ba02ec12b195e120c0b48f5102d207e464d8c7700ba31640ef849f075613e465d846f025632bc2418037159e1aac35986af1d3e3a2c31986b9040a29446348cb3011a132c4a4886f04322fa40638aad048d05a663b805d18b232ec2378b6f019228943998c69004a05a202ecc77197611bc0958caf03022dbc0f580c9066a32c4243805c830304ac65781f11ded04ae437812b16de061c0c08cb9036e32d40dc8be903e231dc063866d03d2045c64d41b982562dbc08b812b16de061c0f8886f036e060465c8c9b204a183410c8003060231dc27c8543164106de095835316dd061e63b8cbb030232e462c81df08ee061c6348acf0d5606a674f8e8b0409061e0c08cb918ee316424481df0e6a05a20c0c12b12da2dba095ccbb18ee04ac0e58cb8825704ac1a88cb482f300ec304412b9976009c58184c118d204ac0b4c21917d104ae65d812188ee1ab4262865a823307cc79a40d78412294a067c211041e252203dc58f00f5028e6cf84871b0d016e02d80a301ae06d40678119024204ac1a582ac82570a2417a886f05de432c179854d219214e42da82f1030214944cb86cd0d8a433c34e86890c6e05a437c9085078e103c45f4121823216fc2d684fc8233016c05185bf0b5a0bd4177886f034e13ec09540cf882a028c02d8ef7019e21bc090834d02310486574828905e60bbc17a854d0a36028c29790c9155642a429c90cb0a9612cc45041198146151477b40cf81463bdc0ec805b10de0e041ba837b15d2033c08c806f12bd046617a82ef01463bdc57485252191033e179805b05de0bd42a680d70352033c4c789ad134e265418784bf0a4e14a428f80c91d7e06dc3d540cf81ae00ec02d85b50b5a0bd4177802513f642fc2f885fb0e1e40d403c8a2d162a085c293858d000d016e02d8a43022626ea02dc05b14c60d2c051405b82f2035c0f1849f0512028c0da82f304da26ec02d8973069a0d140ff8927019e27ec3c740a38146035c08c81211486176c0c38229124d061e08c818714da133c08c89ba830f04640908a4304c605e651f893b1375048608b811901ae028c2ed8473124e00ec0f2801c8233028c24f85bf0b5a048404882191282046408b84f710de081a08cc86f0242024402d89410432028c24f85bf0b5a0bcc17a82ef043a13dc2a6811901ae2a441368a768243061c090806b05ea16fc2d680a3093e13dc17781a702f2061e08b85db01ae028c51b81df159905e60378120825716fc2d684f68243028c24f80d7036a0bd417781ff0786033c0d34119830e26da051c5db0232048409580a3146a08644d08029169611b43788119024204ac05182f1156a0bbc1ff85db0232048409580a3146a2d2c23b82f505e228345848219134201e409a8b0c8147028c10c82f505e228341a883868147087c0488941014605e2095c11914c626ec7d68a471376290c49d84a88243080408c812100b6087a090c12102562792090c201023226ec0908091128227240c3c0d70446271406b82f305ea0bbc17c887104da26fa090c21f0233035c0da8255024206e423e812b043a093408c8aaf1ea20f0a0bcc12b143e09cc51141198256061c0bc82f505de069c0fe811884e7035c17982f505de076c136854d155e20fc418878e837304844dd412b83f604aa090c2550242299c10b8a1d12da249c49b85da82c706e4507412180b6093449d85db0616035c17982f505de11f47d68ee712da085c557854d04e6058c090826d0516287c495822301861e8a090c0d714e6288c090892e84e7035c4bd8976849b01ac0674121849a048209bc86f026d09562ed82550052298c06b82f105de085c5a58a3508ee29ec3128e9f0bfa1ad4505902b12a5095610e89a0847321bc3dc416381ae2564543412b85e60bbc15140fb8b02161437140ad8926272a044c2cf012902162a181ed13e5010608981631dee1d742978ae910de1434285850f01f602b424189a509ea00dc005829f0082085c2c3874b025615040368c868083010444d821f0472022404285bc8473119c07f8215002608e40bf80f282c73bdc3ae852f15d221bc07d850b0c6a) (ReplayFast.packedGroup 6 0x134c35a8e9f18ea01cc6548b031d360884111804518ad01ce65584c108ee0c6c21490491d3608843064047804e185c6554009811232a4004833f193d0026655800916da00f4062864e80130224654802901220c6c1d589c3195611dc63a80c7066e319c5598b03076a130c7e486530cb6195c2278455097612f41c7800900e617742ff86b906861d6c04a84d5193e32940ca85c906560fcc17c83f5008d02267ed86570d7232ac2308c9b09aa02240638c7481133f6c32d85ff011111867ed86570d722be410b8c668853327424f8c57091210a45f381b70e6910a664e8c57093e086463a81b70e6e319a138c45908c209c220fc41f069a2db220fc4f9195632a465180c908d2107c5f38649066a327a20fcca908de0e041bb80a90432329c650878718ce10a420f86f288d3015484c446583fa2db40f98c57007631d40ec8cab06960d4464e87411945117e293800288933bdc4f1838683a307440db443d9b66150c6d740d98662126406c415982b2055c3ab443b86960f0a167c5810b0a0b3a21cc3bd09c61a7a193c3270e3a1e6221bcb4114a103ee07d89cc8857118c285843f03ad0fe62078ea7139a159a1f4c0350a1e1b84219853287b33db423d85d309bd0eee308894882e719dc0b943a99466032448641c3838616ca026c04900990e5e0618b0486bf27b4120895086bb0d9c273433d91ee0a5441440758dc6074a023c04700e90cce023901a82e3011c0b84325808e1aa217cc0470d4d0b8e02386a48453067455582e3086602a48458aeb11963fc410f838b01ea03dc1148a0c85b7098406a8d4684cb1cb4341425981ee0952112c10304a905be12c8c8282d705fc11681d707f23c6c4e6410789ca041c24b83c282d3121c67940db844a08dc056409788f60be42354047812e0d740234097850610dc0b4843d01b6025a0b4c3b7012d033682e850f0dc205a416d852e812f025c26d847702d6011c1328029019a3bb4333865308d219ec199856f064a05ba199c0d5019905be530846482d7025c18d838c812f025c1db8097087a10dc06dc3bf11e5025e023826501b6025c19a85e6812f099406d809706660e5c1c5409784ca0ccc19e8939004a12dc2d0843d02de05ac2cd8371158e01e41af866f0bfe025c56d893d08de27a21cbc3970ce5036e06d8449068a2b0206dc0cd087210dc1ae85e70696168c4b586630cc21794348866b06be11a41ba859701b604d431c842a81b700d421c843b06521b8407c84650ade036c7ec435d887a10dc1df83b711e509962958265130a26a41b78333068e26444c589a307520d721a7d05b20810c9628380df07b109964b3826502222472132c52b06a2268c50b86530bba134419c898a819b03341a28324819b099443780cd130a00bc4e740cd90de0eec13280cd07da0d3c017899c87770c94132837f06e226a44c28991097e0d7432e86b512ce09944d480cd07d626640738a070cfa25fa192c265019a14ac19283bb08ca29d402343bb87d60e042f343258b2e136c066857108ea099429583ed0bce0ddc748846884cb033419284db04ca165c1f685e706960cd41a685a30892171432485ea875343843344265864a033426d83bb08ca11d421e804707d20ea42b989e908d22afc132856e87d3039c50343bb87d6179c1dd846907d20dd42cb43bb87d6179c21e8a110cd2197c1a585a3066a25ac2244325864a0d1456d835108be2d32192c34506a2033423a843d0876133c56a802906723bb43338af30ca6195c58585dd0d720c9422786d70775133e22f84cf06a624e2267c3391582192452644b786660cec56a445f8672033423c866708be2c441f683711685117e23c866700523bb432985dd12d62b9c1b883ed15d90eee1b88b3e869f0fb44f043278dee213c11e887a819b2d5453780cd08be0c9c19e8960864f117c0668327162e0dbc57081cb09c10c9e22f84bf14de0c9c570837d135e0d7403c866f0cba17fc35a870f14120d3c4b0432786ba3a3c2ca40cd819a2bf20edc46f03b61292066c32712c20eec2ee865308be0d2457080cd0dbe26ba1ddc3bb08bd0336193896108be03340178002877725ac1aa8b50864f10f421d803d064e177432983bb099e26bc25b845e899f10f421d803d064e177432986610cd6117c0128a11162e3bb426744e186762d42268c43d0876434a267c36f15c112de1be8ae08457155c11540e988f612da026c04d038e03a2265c4771002424a1c8c39108d9056e477815a898f0cfc1a5812b06ae0f0a254c49f036d102e1bb840a88db286401e8fc088af320c64083e9000511367008dfb03ee37e202dc05b0db110c602d8738881b016c2c140eb80b603aa1fec05b110d0f9602d87ec87ab016c49143af80b613aa074c05b01d1054e02d8152874b016c3b643a380b622f21b0c05b0e890c8e02d8706800b016c002430f80b6170a185c05b0b790c1e02d85b885f3016c28442f580b61572179c05b0a2100ae02d802a85e3016c20642ef80b61b9a16ac05b075d0b3e02d8360831f016c0c7415580863bdc0068154855f1494001412d80363edc298812d06d90a96161805c8537016c36c821484e7003c3ca424d801e0932136c1ef036206bc06b425580b60674397424d8036297a114c68d002507960148616836f06dc08881e50451091e0ec90248453076c1578c7483bf))) (q (ReplayFast.packedGroup 6 0x1341fe4071809604241da82ab003e08a4297886f068a0efc86480710143357c6b882671b6501c605480f7033a055c0a5830f0716011619189de803f007c022804b00de08a429780a904b6149c6fc8bb91c2230a43248d60803f011403782290a5e21bc038801f0f9e2384292819911aa2ee424a80a913e1007e038804500de08a4297886f01421f842928905003e02a437240a1808a0aac0258109076a02840a080a910de01243a3868b010e087c15d8157062e2cca0a0c19d009604241da82ab045214bc12d80f710de0c3c12a8503219a01ec76580068143012c08483b5045203d407b886f016a0d840948a31000e105c1eb4071808a012c114886f0fce239c48b810901520ed4448823f07ae05b420a83cf07560eb41c4836511f50116155804b00de08a4297825b03b203d407b886f029a07040e380a90d160ff41128071016a021c05080af074605040e188fb0fce239c4488045075a099c30141c38a4a01120a0c0a110de03d407b814d0556071c11280b5038206d411483a3028223ec3f388e711221a5483a414190de08a4155814d01ea03dc0e3822501420e8c345808700e2040c297825b026a0a5429287cf0332089c513841508260cbc0a040a190de0aac0a681c70d1603dc112808700e201bc1fe80a9009608a4297825b026a070c05083a304ae149c11389f7033606643e642578a4603d407b81c7044a02d4345807104b604d4113886f08460fc4340869915d20cf4221422792b62c32050c86f114e0aac0da814d0382071c07a80f7044a02d411388f511be222c05082cb0b96189c3238256844f0a5457488dc838714bc12d81d90a4e01165808c3b18a62d9c61f803d08de00740228c35068a3c4a0a6c2ab00de08a4297886f0f721c8c11380a9033a070c0a6815706460ff410f422793ba0a2c14a88ac8387149c417404b80de04240e1822704b20f347a08f77066214f4025853484b303d407b805104b23d3a0e1c1090556070c4d942ab80de096c0ff4259816a096212dc06f096a127c07a80f710de04240898351067e0ed4114834307c60fa412d80072196432486785270846181436885370a8e20a4155425b81460cf412d43e98212242c1e643e382262d121e6c0f501ee02d41e28254876b01842d943a38ba224c213ec27d07450dfe22e837e828f00340a3412b896a04aa042c471010909c617e89f4823311f408c4227853e09c20d5c1ab044d0e9e2399048826704cc2b543a389da0e8a140c02505010e5e24d8818863b05e418e898686ff119c2878838859b2c4c60140bf90ca0e5c43680bf1092155c1d387f3023a106a05fc3a7072e292443687f3017e0b34429886902861e741af824e859b0e9c1cb80bf107621a42eb886d0fe610e41df837f10b213e4338835b089102fe1cb886d074e29243f98f8b0412214c43482cd02861e747808859075a02fc7a4439790d20e9c3f984250796214c0a1879d0ba60e5c1df8ec706bd0dfe0a1837f0f390e9e43483a7076a0efc05143b5877e182c0a1879d06be0e9c114886d20e21f5449a8848874f0eac1da879d075a21a442c83a7098e13e21dac14310d10e9e305822910da0a247fb8852872f0e5c11482c90fe50e5e2e9886502861e747a4837f875a3abc42c424f859a3cb205fc0bf16421394322886d10a61fcc16682091e0221644328a49075a3d1c514828d0d2e1afc852852f0cea000c2a98033049d0dce4f184f884bf097c781427b84f608b40c740b19dae02c21aac4ad11450d26326869d1f7d0aa62ab824b058a0aa21a3c5c71f3215f216dcea3092e0e9a0b5c3a10406039428c40cd87d20332047c773011d028e63f80a320760d22051c16b1b46366c05183eb1af1028e6d0833518fe0d2c0518d9f090600cc16d8d69042e06cc69081d90fa10b6e63f848302d6368c1338d5913fe31fc019848303660d2c1aa811303fd05ae6cd837318fe12046ac835517323dbc01980d502ca351c28382db1b3e07fc1a3833506860a0c6c3801b002e038c6d08c0d0d060f34690821702d60d821a3c3551ab20d1c16dc34b1af20f9c6ce8ef305b635a21b9c11318fd0d560888c7e868f0d646bc8c7f068e368c1f58d9b0693044c1f08d471b46098c6ac434780663dbc81d848101aa0d0c0b28d9b0226006c07180e10d060f9c0ff89b31b3a14bc4a58585021a10fa1a1c0f9067708a42974337896609a4407432b8a5e117a18ec5a70b5e16dc802830685fb099c00142f9804a11bc583425b91f226d447b4175830a05d4297822907a9095e11f82fc84030abc86440ef81de0f8a0bcc2570a2a096a044d001149d011e3248e128013011c0048ca301120dec64e40899956011c0048ca301120dfc5f34089808e00246518371194212fc1004073818605e2023cc75008e2f9c0048ca300e60d1c0048ca306de32846558ca9069211bc5b680250c4101ce64e8cab00e611dc0238be700520024651831d0cae1ae41a88ca7195206dc0e58b6d0106178c0014073993a32ac23b804717ce00a418e86550cae178435c8073158a32a2039c00919460d5419d8b6d072e327a023cca7008e3274655800919460dcc65084bf043a326c2bb906906a624b2023c00906fa328a022ca7f143100260048c9d0756011420f8c74808b002464e84651ded00260048be7008a08646334045808e2db465584770982) (q (ReplayFast.packedGroup 6 0x21bc23d853103e607ec0d7802f01fe207479480f300a50206040835106960e34779821e81173bcc076408186a20d2c0408219070d0206040894320bd02061ab835120660d2c03a833f08f605841c6838308ce142c2878081043625e41b6840f014e05f40bf8f05011501d64d884ad06960d5c04884670a1e01d40838731012d01d606d833f06a203a409580910a1e0d2c03a8383071a086c091897881d30244233850f067e0d441a5807506ae036c1c1838d01d20d9404484e309220ad2074c21b01ee25e206dcef3024902461a883d880eb14bc1a88075091e1c7c0744075845221bc1a883570a36127c4d890710ba60bc41aa8eaf1d8e143428780db0512044c03a82bb1de60e340b780910796045437a832704fa12cc08d818702f221e43d381898fde08f43bf418796321944212864b0b761b242a8878882f305e444e835f0f9905e63bf83ad1015036e23183c3020e1c7c06d416186a212bc3aa40f78786145c10d80f682bf043416a4153892612d426c414d800a3c7a0a5ce370956343a0a3c005040d050e0028328828315b4195413f85b23c6a094c98d039e012416d40b186ee0df41d040a190c6028442f886f0f3604a442880b110d6155405f82cb0d8d02c60588140825302c400987f0814302c43f88129027e10bc050413f81621fc4431886f045221ac211879b03320aec0a18851027e069c4d588470aae149c7f44143857602c43f8886310de1e6c16988470aae1b1c05f413f81621fc44318229200621aa058c86f0f36064405f813f108e218c212844701621a5a09fc0bf0a4a216c437879b0322218c5698425088e3d8400f86990d2e214414786810d7e21041f7813f078e0f24435885f0dfa240c2cf835b06ca0e5442b414184521fc209ececf102104e643b823f0f8104c601980b4824f156c2ea8ed0824b048c25a8b0f1216278c0078011077e087c25a871f07960a8c37a812506aa08443cb412588ce094410a4123877e03dc03a84b5028618f41ab8ec71f1a3eb45878ef706e6003c10f820d067e1c0c137811505460a241ff84031df2286c65b8751081209ec3dd40f78a5e01d635084b513c6087c1df807481db40cc0b74075961e003c00685d3096a11ec38f90710df63ebc1ec82f100ea428428790670e9903ae7e5820b077503262418ef703b230440758c2509ea26945fd8b6500760cd41a28c39188a034c36e848b019231442f4862f17fe08841e88217187a30b41ba8a0d189a15dc3f2813917e103ae0758483006e3bdc0768345188903b660883ab01921b7402a80d301de1edc14480ed18a603d61bf853081df0a3c3f140ed84c62fc405a8c1881d70d345b240b581ca001407c40af830e00344f740a584e2227a050c005033a057a038c005014901362608a0903521ad2025c955031101162ea84c8807f30a42268bb880571b7477b401f91424022009c33b002500660e68c768027004c5a282a11dee0a74002819d05ba04d48458fef01520dc47ad83af06a214b400c8be5191e2b5c6484019839a0172009cb4505423bdc14e8005033a0b747988f9d10de422c7f7842f015210cc7ad83af022e03ac00983591d0600643ab8b71060a031452c80be80330b743eb401392aa11f419f897d07710016002801901ea03dc0ce886f036600bc22d80130212007a009c0f7003206cc22e845b10de00bc77b800501ea00ac01f814b024a03bc10f821500263f8c0df838a807f21bc017819d02c203d400c8ef71d8a3dbc07b8113168a00142b1802b1e82085c463828d057606dc114819d10de044418783c3016a069c4ae90b3089500ae0898b4501ee00640d9845d08b611647b7886f005e3bdc00280f5033a1364343818f04aa052c09280ef043e08540a3828d00f9007e0ab8153043e111414d40058226007c5a28004803f0b5c09380f501ee067422287d50da61c2c2b280ec800b0b5c4378005005e087a002c2290a5e049c00c80f5033a21bc107868b00560014191803f214a007c0d38ef7078500fe76281b6803f35845d08cfb1b220a340f0826b017e00fc30d85f31dee3b1410c90411b0600a4166401982262d141148045055602a4037852f01ea03dc43780190096007c3e788d50a4a013432081c7044a02d446783ad11ca0efc487404d8332028424a401f8452011400f852f0a4a0132025c52f11c21f8405789050a4a1b9417f40198452007c022852f0a460064025804d852a384a025c229008a04f40258109076a007c15581b501ea03dc43d88d10a6e01340e3822502461a2c1fe80b5010e232426e80710daa42e446b8a2f04fe21841f0846708ba20e2038c87b05da0b8c19985551162235c3b88e7f0e91013629b8723112e1a4c5a44019808a148c4378229055606d400f804b02120ed409e8071084600643e28537009a1ec43dc8276809b21bc3d182ed01ea03dc0e3822502461a2c1fe80b5010e1f0c26e804d0af21afc192404d8aa615542ab87c702821ef200cc2290556007c0258109076a011403884230a4604f429780f501ee066451c857f00321a6415d859d0aa61a04364854b07de09841e38001009a05e418e9005044a1a2c1158087026105064308e7f0ee102864f88bb880e3066c2bd4045855602a407b819d00e202840ab814b061e01141c440a1809604241da801f045214bc12d886f09f24324050404d833a) (ReplayFast.packedGroup 6 0x294410c8bbf080609141d9822101d9033e065802f019e2eec5e480ff02aa1f6a067cbc9016a2e8c5d380cf04c62f2a067c02f0196076419a8bbd20961abc35c863909a9032e0be8b9109f2060205ac05d019602d47d68ba707b612d423e87011f5a00cc10f80d3080603bc3db80cf13ce119c50240b5819601745e480b502ab00bc5dd80ff00520a0c5ae40cb80ba00cc77b80431ede2f245dd802f1796032c5ae8fdb0052043e32b83a70d72113c26a852110cd03fe77686570d720764571831281bb0a4c14a80be81af148429b896e80d7360c2b88d7c805f00bc6f180ff178e38a406b806b1c321b7c32d85ff031e035c06e8e27011a01e40bc40ff821e017206ec06b0e7e0174019802f1bc638a406b806b1c3211dc7b78adf11d607645e38d0901fe3a6206bc0d718590336141805c805f00bc02e406b868a0232017c18702aa38a45e3806b005e30b401281d9011a35bc06181b51c4e033470e836f09963862066c06b005e30b425f80dd019a17fc71286bd20761b5c71541b580d600bc616808d036a0dec70c41b5978e030c046847706e21ed470e418f8e1e35ba0aacf6f02aa38aa0c3c353011b13e4046817d202906060de80a0811b02341a68bc71c42035c61680c500d605f46f187cb052a1f8a06bc06b03010236714818702fa378c710806b1ade13e40468341202a069c80080d6811b01ac0468181043d02366b784f9030e07c40d8802d02fa378c710806b043230b41c38709018e02344a480ef0f6d061e7108e1908ee05f45e38d6f037a1fea0c0c02f00b905f6089805c82f30dc470e415580ba098c0988dbc81ff030c6b7406b80d610045e340db919e1f3c1d688e080e7174c2af403580622c3a006c00d0dba0dca006c4f9001a25b401a80ff1216002c58780230056036c58184c10146049410b8ce900e62e2a07fc00d01e725b425a8154801b03cc0068023006600dc06d80ff001604945818217098231b207fcfaf09ca18f44b683c3103a0fdc7bc86e9024503ce25a8042806b03cc5b080ff188a00d405181cb188d05c67db843081e701bc05180ff188a03cc0f481eb1842045c5b040ff81fe3eb45f640ff97da308401a831b12da2d840298c490ab20cfc61b870117f20c541f08c16815f07bc057403597da044c618803517da03dc07f403598622fb407b8c2b006a305c08982611841059e0028ffe816b0c8405a41638e120ee20b0c8111166226439088d8829700cc13240eb835e06c40e080ea827304740b8409180ba073413a809082470b941ff805c8237321c5b5909318f1041e36f86ad16b5033625f860101b900d601a80cc81ff001401a86e11b6903de06d80f709ea036c07b870101fe0cd41a6821d020e00d400280f9003602d434180e30a92085c2d782b905ca3ccc2418375011d041e01a8005021a0c3c43780b50286041c27c8123046208b412f80a3061216942ea8aa709063bdc0e2846b099a0dac08d412389f2028c01a8e9503ae04dc1d2832d06ca275c08dc37505ce2f5c7378e55188619247364107814637fc5d78dfd1bea192461040ff88fe059401a852f01ea3e942c38005021a042407c8e9501c610aa07bc11301b60d2c1a686fe81db0e3c4bc40e580661cb206dc0e5067e13e407f8c3101b638fc0768e3f08de3902076c0f703b2088405180ed1bd2041c10b8e411a6e090c0dd80c31a1e07c45e64107820e37a207bc0e501460d0405081eb179903b60fc81ef179a185468740db81ee036c15080a3023603b45e680c301fe30c2083c1071c2903b66f480ed1541046e5a289d71bd221bc3f287870fba041c3038e1505a21f0206dc0f7014638fc437811b1c2a087410b8c311a6e036c6f480ed179a030c3e582952191036e0fc81ef179a036c687411b81ee041c6f481f903de343c6608bcd014638fc437802f030230c47708e4301862212083c2671c86060466040f781ca3a8c074c1b70141039605180e901ca03dc71f84f9014207ac254860d179903de072810710de03a4051896300a6390c0d38523104a03dc4eb4107820e03940dc8e31020e0d5c5e6803d1c82039407480a304d604944858373042e343c6188d3703ba088c0b1410786ae0f0c07280e91ee2003402180e580de0392076c0a30c1a07f410e82171a1e390471f8c31037634da072c35903f637a443780531c86099c1318cc11c2a370401780e5140e0e32074c22101da390407481fb03f207bc71f8bcd0946343a074c0ed01d2045c5e640e98146041c71f84f901d1041e07680f79f5a3302076c0ed01ee0d647628cc081ef03b401680f7008603ca07bc02d1bd203dc05140ff90de00bc66040f783d2010c71f40f389f20282076d001044238c405181d9035e06c407681f303fa343c1268bcd0076059c30d86190be6188c0798219118e08cc2748235029605fc18840f3814630c4770903e81db38c41108e3f090e0764051835903e2343c0b38e8b0d56076c72040e983d6028206dc0c3116d035e414829912b9027e1ff80d70131027663a826318e5025e09c88b280b7004402140218042016c4634091995e07346474081870a08d203ad0cb21921254867405380ea0d2c1a8835700a60cfc2ba8a0308f602040f981fb035e143c285846701fe0f1401080910506038c1c68ef3212d024679480f281030d7404f4053810202741ab8075067e)))) (q (q (ReplayFast.packedGroup 6 0x62e1418008820f11dc18d81070cae1ae40048eb9177240ec0c5418d970e2d6c0f28ba883172d6c5d48029115e014c0048bb51ede0764581844f0e6906264ea899282b3043412d414f990e31e45648c7c803f173400f406d80da0332096c3230855040e096852e814f0b1c15f40938186024a025c0550c5900361df800c8037029c0c4819d000a07ec15180cd02060d441a5833f2002006c00681251d8e02a416b838d070e1b0402583dd080a0632025c14f082a0334110822900a60a242a782710f7609e413d8aa700160d5425c8b7102b2067c7698c6a80370a8c11485d912aa006c4f1847d091a3ff4183804a8037006c137418980a625b40fd8ef70086002c00880051dfe2bbc1ef8b6b18fa253c63c40e5846203920adc5cf0ba2244a08fc61f03e103962598227052502de29f8011003606cc0e486a281670d041a9900080b70334059820900b6028431e831905ca158c02e405b81660334104820d016e016c27284f305e60d5202dc28500b6097205bcecb014102ce05980cd01423c8428b80b701ca02bc1df881d09f100567c58393002a0c02059c0cd0166082c79080a0819b033476580a1034e062414e80cd1eb206da066c0cd01420624066825102b6127c144811f047a06f444e8186819b0624066812482b706240668125031203340d38955034200d47d6815b043d062608f8189047a028476580f3823e062411e80f3014106260669015031203cc0d34189831203340c5901503f9062e06690151d9608aa0c4c2f71d96069a0a2c3570875047e08f814501e6033408f8125028b3b2c08fc11f028a20240e341458272069c0668add04ca405414e828904a206645a98872823f094c41b820f034e062c1d6802b1069033608f8189028a03343058245023e062411d8145019a182c11e80ed0a6e08a414382d703c20a5c2ab8523057602a41a3841502ce09da0c4c0cd04520514305811f05760a2c0c4824106be0a1c14b876883130514066860b05ae0a2c11481cf03ae08447d381b4819b051408f82bb019a090411e81890e360b643fb835f040e21d20c4c11f019a08f4120814503120f2c3fb4189823e033411e8241028a06241e5887e831305141e5811f019a090414382970321033608f8189019a063c0da829703ae41340e3418f823e051438d81b5052e073c2e790770c961b240dc85250351033608f823b03ba063c16882d90199063e0a2811f047607740c7818905760f2c0f08207823a3d14145418f81da1c6c0c741dd823e08ec0a281dd079603b20eec189023e0a5c0a283cb032106a647f828a832341341454189828a047c0ed823b079606220a2c11f034e0b7416f82d104ca05140c382510a4607e402781bc828b09442e3823d083a06442108876823f028408f80bf0796051411482d70352077414582071f4e07f2103c3cb023e051411481a905ae07742ab80bf05160aec36341458fd21fbc11f8206823f02841e5811e80570ef401541338066096a08fc0bf0a4a028415d828b0b9a3d142128f39023e04747b086990d2e07740fe884d0d023b5c1f78145078e031c099800c8353215441e823f035107764228833047e0772129c3cb0141003e0078b0e83d701c40f5802e8317069c13e800c825708243ba40a788fa2692015c4f90dba131c36e802b02560f0410b8124805700ac029828913a60a9423384b108721b7414d84e30e9a094c1f0818b014e04947f1838d05761054577828b16321eec2a781fc854b12c41aa833f06b9094e15182530e990a6e27c8299896a3b12113c1970301025e7d881bc800f025c003821b133e089a102c7fd105a081440240b590de02d206dc86f01b506264378188812f21bc04b407590de01d204fc86f013d03be43780ee852b21bc19e429390de0cda146c86f1f7908064378200851721bc193428790de17b209ec86f027909fe4378a7084fb21bc55e427790de106213ac86f0f1509c643782c084d721bc414426990de0c0a133c86f14b1001e437800684cb21bc412425b90de0e9204cc86f013109664378a2084af21bc47c425590de205a128c86f12c509164378286846321bc134422d90de2c82115c86f15b1069e43781a6844f21bc2a6422590de433a111c86f2195086e43790c8842b21bc47b40bd90de02f2108c86f0f41083e437878c840f21bc3bc41fd90de1e4a0fcc86f0f8107c643787be83c321bc3de41dd90de1e420edc86f0ef5075e43787ae839f21bc3d141c790de1ea20e1c86f0fbd06fe43787d2837b21bc3ee41bb90de1f2a0dcc86f0f4906d643787ac835321bc3cf418f90de1f9a0c3c86f0f0d0606437878482fb21bc3f1417990de1eda0aac86f0fc904e643787aa81ff21bc3e440ed90de1f32067c86f0fc1033643787ce81970ba409c40b5827a0a9404b40719792032c017846f00e22eec0668b5d016a0dec1b78bc5177e12fc75e86b50cba24945e1814300b901c60be807101da02d40668b5d06e22efc03c8bc9019e1b7a076cba7178a03b45e583e700ba40ec5e140ed84c62e8c098805c81a701e43148135019f12fc32986570cba1ae41b18a5507f6284a065c351016b032c05a8fad00b902d605a80cb174e033c0658ec500b9033e0f984b51e82405412f40cb805e033c5e480cb172211bc0f78b7f03b202d45e08acf0d561ac435986af035219e431986b91712) (q (ReplayFast.packedGroup 6 0x300c77e811f0ffe34646ab821706ea35444c98d5a810700f41a680a3001e07b404286ab0d621abc2ee85f30d721a3c041809d06ea435c605409d981e23c485f4095868a0cd41a6809519020f8404e40958146003c1e3845716d631ec1ba8381075231f43ff8be280f72e842b88b9a80d336442b88d8a80b70d14051834d173a0cd46c6803d0fb200546088b1b1a4a3214098821700f5002e00782bb000629f400c84750ae602bc5f1800b18aa3214034834d16d6016c54d82f90146025426b86bb06de17f44de4095897e0dbc63e4069857629f40058c85003202bc62a81b70e4a2b3463c405b801e00641708b6b015e2f8c62a8a9b0016321424482f901460abc0db837b00af2b0c63c400b83f63bdc005403581da015a011c05b18c9002e001800b161e008c02b80af006a09244b68c7916d62f8c62a86df0076196c32b85ff0d72016c632821700ba19f425f8c7d00d2046c04a82e1157e1eea034cc7d0b560ea202dc6df0cae1ae432d85ff0ca63a7c23a83ed1f3e40e4505895301823f4a02bc96d0006006463c809d042e002c5b5893718c9013600688c480330064639401581520874141801500b900c6212801e802b005429780150062408c006821d0432005402b805b0506013403680b50baa05c2026c00d043a005410c8057009a42aa02dc21d04320054034856d001e120414185310a1e016c1c08c7318ca0de463b82a718f2052463e405b850600542408069043a14c4286850b015a086402b822900b6017400688031042320a056c42d081605ba034c52f0029015e2408056802b00340548015043200c410e8283019e02b404d8eff08ae0ddc1be833507c2028c12b838f016202e409a8068815b0a0c10e8219002a02a406780ad00620e0421a8aef080e00345778c7701e20ffc55090150a92010c0d9830b08b21dac07440cf801a087400a80a904320a0c56e8aa518ee2a04577406980d21b2a056c2b315de0e0422b40018002201a026c39303de0c0200ac04d019a086410e82831312116422e80a1072600547aa85490b523e22050c00d055e08b204cc073001a2044120818680e70034050404d801a02a410c8031043a0a0c0d88aa100e62c3c0f78093046a129c04f802f009a0034525404d9c5a34cc0268d0c812700341004073801a01bc10e8aa1015208641418f290e1a024c05a8f0f00e5024e0548219043a0a0c11b85b1094e0adc0914073801a026402e405b8a5e17542c840579df614c2015c39b0519006e1a58053050600cc587847d0056016c380821700861ecc22084af00360e340068a070262041412f401b8506006c02b405b80662c3c0988053005601ea02cc20301ce05aa015c47d1dce0d2c1418033026200ac23e8b0f00a607cc02b80eb02561ecc12681630eb21d6c10b874307fe100c11c8a4480af00cc020c00502b100ae006847d161e0cfc029838f200203340f984af00da2804082801b026e086c01b85251852341c0498df880372d1409389da801f003c5cf8111190d003e0068c8700ae006c240800f008214bc0ba8fb71abe275c421825e801f321c00d903b1b4e12040198d81001e27fc298852f02ca08a407c8109021a0dfc07183e7025a16146d5401b8056321c00d843d0226357a02bc131190d003e00d81b719f2321c1418c13001e36ba015c01b1b5e00ac6c080571abe285c32a85e103da40b46c78c870506304c15e833902e5015e0898c868057006c6d780571abe3bdc02081d91b6611c40154057990e04c464381431b4e006c6d781ed09060a0c6098025006635340d680df00ae0d1419a8343014605cc6c780e30722177c2368d9700ee0e3c1ba8d2707f2417a02bc2631b6500ae64382831826009400d8daf068a05cc19a80591b1d006e1a5849f190e0cfc6c7801b03b23b1200dcdaf007a36040298db308f22bec643828300ad003e0128acd1b0100361df84f915d23bdc0068355077e1c7c178801b02d20da2006c35700a6003c039801b00b60f2c07280530512127c00683bf005605a414c812506960aec1c6875116e21d5c06d80c501fe033c0df80d70385003e233805b005602b4007836c815b0efc0b48ae91dee0e1a02dc34b077e0a641ab870d00a605a41c384ad0962006c0158ae9015a3b1c79085d30eb63cac553814515de2dc40f3805a828b0efc0b4802b05320d5c38680ad1e421d6c0298b72815b0efc38f80530532051457480cd015a03b61f08aee80372ba477b8ecb01da0f2c00d40ed877e13e44a283c302a6053206dc0e501b62ae42118b1901d9036e06d906b04e9000629281cd000105a63768eca827f12240b440bd810e02f208fc2b11dd503b646f88cd01d9036606c8e82820f001401983ab1ede03e407182730dc240ec1418255042a14bc7db813f192a0db4083838910961054135829521523d840c9811e82970d3401b41358b6224fc20882e6820f3bcc1c44037820e2ea401b8345175d00de01b8217031100de0838ba9176e2e1c260818b075600dc241800905062d6c77b8b8f13aa076428e824307122df41108701176a2be480f86bb175617f44d98051012a260409a87950295062600483ab031606241418388831301c40c58bb3020e2ea45db83ab06ee06245ad418b80120a0c5ad810717522edc19a834b06ea2eac5da84371759041e5db831b0316063410b810700e1) (ReplayFast.packedGroup 6 0x14b452d802500522f7c3b08c4c8053072c28940259cea098c6e8401d8e020a0c031803306720cd4028849d070e001419a833901f242041cf815e802f014c03181131ede07fc098828300660d0c070801d026200cc089848102ca0d0c070801700a6018c7b781ff01f60bbc297858900ca0b3c05980bb02e5007600b848102ca2c9c081818302220bba006c029004a044c006856d005e00ec19c852f009621740078063216601ec0348487007a007401c806a803b150c00e8d828097003c03181d91ede42cc0f6807a807700bc1418029071900be006856d0226006c297805a801b044c141803300c60094014801b005e0d1402d831f01aa003c051803b1ede0594237834303b2003426a801701c2044435b82ef0bc21212017c28300520e3419c81130506018c012800f10ba135435d86b70cb217840698d53172635d40f69060804b018c089801b1aba00bc1a28d7f05062e74007847701a6196c2fa81311a96009419c8d8c804b006c1418c11004a098c1a78db0805f006c5ce80290146009c6ae82831822027419a805b026236347b78d4b007a076458d82611a4a085c01740298036003c0318283026200a401380a30076022423780c50636034c1ac86550cae01442f086b909aa134c22784a1094a14840ec8f6f01b22e84025809a818b018c00780c516b2301c601833506ea07b4604817b18150316031800f018a2e4c19a8375172a10dc5cb40c5801e11bc20a80250cca031407780c91a8a0dd46a040ef9aa60dd46ab40c9827209840778f2d01fe152409a4089850600a405180630036003c5ce8c11004a0a440448d7f066a0dd46c687131b2902261418c1100c604845ce4085811203c2014c37b0506018c007801b010a35fc608847701a600a41b88d94810b0dec19c83710a762174098828300c6003c0428d771726301c6ba8d41097e009403c80c90d6a3af2064c1ad007a121c30981510a023c746bd40858506018c00780d30caa03242f08b971b0a00f40428d991ede076400e408580c62e5c04281131aad034e36f86ad16b1032600784bf02620a0c32986570d7229542b68029180230240d684870c26140428285071dea3c7462540298cb617fc01480d28173037405a40a9885e02a205ac073026a04940938199016a04ac14b84250a4a007c05c40b5824e049409a8199045202d47df86990d9201cc14b80c90171046e08d80b91252048a094c5250a4e245a08fc0e5101e204c24a880c822f04147a18154822315d419a81de817713bc05d89eb0c39043e084809501ce267c06740c98a6e2d22054c0a902cd02de1688aa08167005410f40818a4a0412033c9b90101018e1a9834d00c600541c3406380c6043c0888357022e0d34123806701923bfc3a781e912e9019e5b98aef03d228f2031c10f03b2018c1ab81b7022e0d041a98a03016604a403381d308b202da087c06f00e5041e2c3840c819310141ee83df08ce1d4a04ec2830719006e1ab83510035026e1c7873c811b000c0a08525010500ee0db802703fe01ca013c0a3001e009c01d846f011a2e4c00a84f5066a2d640db89fd027e2e543e886af086e2e1435c8b97042e13541ba80710aee2e6a046c00f014600ec2378027011a07640db8ef706b23a8c00a8c07072e047c68e82170412358c0aa82c3058a18aa046c015001e028c03981ef011a028c007807303de0cd409f8ae50d5e1ae435885f31d5611bc75e84d309aa1144229856d035614bc0648375013a026c2b882171a5103266cc8c0b050233d2046ccf105f2301a01dc02701462e746bf801509ea03240db8cf7066a0a4401d8d8d217e2c6c0fb85f11a4a36542fd821706ea29ac046813b1b51009e0138107001e028c77686570d72196c26a856d021e14bc2628ba0821f00542978c14804f00a4013801516b1041e08381131909041e007810f1dd90226114812c80cb014c0168379085a16142c48171073a208a016c18306f210b41b885810b12041c240802d1ea214c410f80650a1e417c04482131265041e1ba81f4801b003408341a7801a0812003c00d000d056e006815a82c300340b04075801a01d204fc00d013d03be00680ee8343003459a419f801a24020cec00d0edd064e006825e8233003408c413d801a04f20c8c00d04fd04de0068136812f003404b418f801a0f920c6c00d04d5062e0068a948313003412b4187801a3d920bec00d04a905e6006828482eb00341164173801a08ba0b7c00d044905ae006822282d300348554163801a086a0acc00d0429055600681f882a70034461414d801a21f20a5c00d114905260068882828b003445d4139801a06f209ac00d037504b60068186825700344084127801a238a092c00d11b9048e00688b28237003446c4109801a2232082c00d02f903fe006817881e300340aa40ed801a04e2074c00d1129039e006887681bf003448340db801a230206bc00d1111034600687f8819f003443940c1801a22a205cc00d11a502d600688e48163003448440ad801a22aa04ac00d111d020e006891880b7016c1a2800f069a020c5d08d6103da0cd46c8803d2096000c35882830be6305402590be81070d1402d800f14f20cd404a8131010635541318d4281070d34007830d090e020c0a58b8d0a86141425086ab0d5e034435c8b851d72085c038408385060d34051800f0106))) (q (q (ReplayFast.packedGroup 6 0x149c834807d004d00160068009000a0a2405c81b1001601a407a80728017001405c828900de06c4007800b01ea064a005c0150512016c0018a7d0e4a098c10b8b6b17c6008c63c4009800a0a2405c80770325001e297808c800b00340048005035e06c414f81ef001a002c00b800704520394010851b03c63fec012802d00d601140238031009100b61148064804b085c083804b00a900860038229002e002c0068063000a00540398071007200140f780070452002c006807300e20a7c0d882bb042e00ec01f85a9127e10542af80e502c2056c58c82fb033e16640a54007802e002c08a800d000a07bc14f81af002a14bc0108ffd000e0134028806d004a051c027833504dd009600281ef00160a7c00a800d022a005c29780211ffa001c02682bb042e00f40ae8415015206840198b19031900860f781af03620054031809f00e601c41728024802f002c006800503de06bc0d883ab005a08a4072806700e200840f18ffb00aa085c00b4021800a07bc1d5800b005a08a40728067021606bc08a8339009e00840388345001a0a7c0d88017075608a40728067002a018c15d8217007600fc49f837100be1054072807502c2153c58c83c7033e052c4a680da805b0ce41d5800b022a0034002829f035e0054297802d1ffa001c02786cf0dde0aec20a80a90067068401a81991e8e046a016c1ef035e06c404f807300e20b9402e400b801a00140f7806303b200540138339068a1c9400582290a5e015a005c00d002a018c01383450e4a0ce41d5800503de0a7c0d781b1001615b403f851b00660184170802d029d01867fd81e3001a005410b8ef3020e161c02a838b0732018203fc01500c6009c00683450e4a0ce400281ef03b2015e0068003190a149409f80568017018c00680150a5e000c0058525024d019600a806300e200e60b48025880601d200bc16900b9001601280b5002a018c01c8005045214bc005801703223fdc09c400b804e002c00183ab166604a201ccef7002a018c01c8113004e02841c3838d00ca14ba01ccef7016a00541d5807f02ea026400b82c920e600e203fc00d001e2f8c63c81410dbe195c35c84d480fb0dc42c54075825a045c09c4067808a149403a4039812e0962019c0390066047a014c067005101ee11080cc80f3088407940078442001a03bc0eb00510086010802880eb088403a40738442024a038c26d005101b6126802880d7088409e4069844204da030c221031d01660c5802880ab1d2c01440518c2200a2027c061005101367f18028809708840364049844205ba023c22102d501161108162808308847ac403f89d200a201ec233005100ee11a8028807305b408f4037814a0f845b940338302209c17f881a805f014c019402b9f1600a200dc1d9202a068c01582170b52006c11b402b8052007e0d28073016e01bc375802b034201bc01581a50dd602dc009802f032a00d4055801f0106013405880ad023a092c14782ea803f065400f815301be030408e82a901fa032c321401f884e06542918037028a03a4147801e806f148c0274035820a03fc078899f02a900be03781a700570694006867e805300ac014814c805700ac06b402981ae00a40689073021100a60148229012900a62b680d700520252015c029012a00ac3958072805300a40da8035039e00bc1a48704806b00bc2e4802b00e6004c0ed80b708420842017c1950336076c00981ce80530424014814d0da20522014c01301a200bc01a8029029900d621381990212148c015807300de052400f828f006e033a017c427033217240158073005e04242918aa105a2039c30380c7014d00be0a68f8502c500ae0ec802b00e600bc02a8add006a06dc7ac8037801a18ea01ac0cd030e003400e403386963eb401a402f805600bc16882df00e6018c0848297006e0a74087402f819a00ac0078073202a3e3c14e802f00c601c45d08573012900be02989cd03a100ae05a807301da035c0cb81091306193434e8fbf0202025411480d08053109c1274025801a002200ec34b0069006e006870c802f0904039400d801a044c00d81b7055a01ca006c1130e02005c1418063001a00cc00e80250366116422e802b016a05d406e8525005200da015cb45202a0b4474a8af703a900a66fc8e11008e30a2012c01d0e02005c1418063001a07640128345005200dc4ea8139005e00ac1ba8081007d00be2128423010900ae6fb8e09184619247054029804a050c18f8345003a04c400b8283001a0f4c0148b27005604441b3836512fa061442180050506018c09b901515ba0b4417381a111e2045c0d3402b87a6050c18d802b02fe012404380bd04d207140e080b30ad2245407b800502fa064c0ac8045051e06244498f45033900a6012831f068a007400b803306ea0164014802b800a04341ea4029828604c41418177009209a404780b302ae00a40994025804a003401980051d12018c380801d06b2005c29681d900fa018c01b8033021a0bd43808283076e0dc40208269044200ac061812f1d3a01e403b8d34805730746138c25183e183c5fe4025801a00cc002810d05ea06c407c80e31d12018c380801d06b204c400b8283004a00cc08682f51d2a3a241db8371008209a403f8029838a0ec40148434804b07641c5802b038a070448a802505ce00a64eb8192804b) (ReplayFast.packedGroup 3 0xd4417e84030e12281411c40078002000c002800d0696014c01b4005801a00040298005042e000400181190e1a01cc01e400580020d2c045801c8007000c000805306963eb40fd847d008600bc0bc807b00b20044015821704ba3c64048400380023eb400081fb0002014c050802e800300340018001000a275c2974003800a00044eb808c80030014009800505420004002829d003e01040db4001800a000c00382a100560054031829d15ba14bc00080bf214a1b6c61782668003018c0db81eb015e0002003c00505be001a001c0050542001456e80151dee1c94031800f0a5e000c85281b7015e006463c82171dfe)) (q (ReplayFast.packedGroup 1 0x1e00180050036000c0008005003a01e408c8028800b018c0008003000e04640028f41032500160008003000a005423e81190166001c098834b00a6) (ReplayFast.packedGroup 0 0xc6000c02980008007001400380030035001e0038ec50001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24058 : (runProg 6 (evenMask 217) (s24058,get4 s24058 0) p24058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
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
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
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
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h26 h42 h56 h76 h82 h86 h88 h90 h100 h102 h106 h108 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s24058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5127,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,Z6252,Z1023,Z1023⟩,⟨Z2318,(R Z6946 u88 88),Z2318,Z2318⟩,⟨Z3395,Z7672,Z3395,Z3395⟩⟩,⟨⟨(R u65 Z226 65),Z5463,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1389,Z6423,Z1389,Z1389⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7089 u10 10) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3710⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z5857 u56 56) u107 107) u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1653 u88 88),Z6602,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2912,Z7333,Z2912,Z2912⟩,Z4140⟩,⟨⟨(R u79 Z749 79),Z6060,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1968 102),Z6770,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3209,(R (R Z7529 u88 88) u118 118),Z3209,Z3209⟩,(R Z4762 u107 107)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5184 u56 56),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1129,Z6300,Z1129,Z1129⟩,⟨Z2358,Z6975,Z2358,Z2358⟩,⟨Z3519,Z7715,Z3519,Z3519⟩⟩,⟨⟨(R u102 Z288 102),(R Z5643 u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u76 Z1437 76),Z6480,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7110 u10 10),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3764⟩,⟨⟨(R u15 Z634 15),(R Z5960 u10 10),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6640,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u42 Z2977 42),(R Z7404 u88 88),(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R Z4360 u56 56)⟩,⟨⟨(R u79 Z787 79),Z6090,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2024,(R Z6805 u88 88),Z2024,Z2024⟩,⟨(R u63 Z3239 63),(R (R Z7550 u88 88) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4801⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5244 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,(R Z6352 u88 88),Z1199,Z1199⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7016,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3591,(R Z7752 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z364,(R (R Z5702 u56 56) u112 112),Z364,Z364⟩,⟨Z1504,Z6535,Z1504,Z1504⟩,⟨(R u49 Z2707 49),(R Z7130 u10 10),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3830⟩,⟨⟨(R Z694 u10 10),Z5998,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6692,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7491 u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,(R Z4532 u107 107)⟩,⟨⟨Z948,(R Z6120 u10 10),Z948,Z948⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6832,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u127 Z3262 127),Z7590,(R u127 Z3262 127),(R u127 Z3262 127)⟩,(R Z4846 u56 56)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5306,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u26 Z1289 26),(R Z6388 u88 88),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u113 Z2530 113),(R (R Z7066 u10 10) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3645,Z7804,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z434 65),(R Z5749 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1542,Z6567,Z1542,Z1542⟩,⟨(R u127 Z2837 127),(R (R Z7170 u10 10) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3881⟩,⟨⟨Z721,Z6027,Z721,Z721⟩,⟨(R Z1894 u38 38),Z6724,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3154 127),(R Z7511 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4688 u107 107) u124 124)⟩,⟨⟨Z978,(R Z6155 u10 10),Z978,Z978⟩,⟨(R (R Z2133 u106 106) u107 107),Z6880,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3320,Z7637,Z3320,Z3320⟩,(R Z4900 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5137,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1051 86),Z6262,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2330,(R Z6950 u88 88),Z2330,Z2330⟩,⟨Z3456,Z7682,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5503 u56 56) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1394,(R Z6444 u118 118),Z1394,Z1394⟩,⟨(R u49 Z2598 49),(R (R Z7094 u10 10) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3722⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5861 u56 56) u107 107),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R Z1657 u88 88),Z6618,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2940 113),Z7350,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4172⟩,⟨⟨(R u79 Z753 79),Z6066,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6782,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z3222,(R Z7533 u88 88),Z3222,Z3222⟩,(R Z4766 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5189 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1154,Z6312,Z1154,Z1154⟩,⟨(R u42 Z2367 42),Z6981,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3543,(R Z7730 u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z5650 u56 56) u124 124),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1470,Z6494,Z1470,Z1470⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7115 u10 10),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3773⟩,⟨⟨(R u79 Z648 79),(R Z5976 u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1788 u36 36),(R Z6646 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u42 (R u26 Z2985 26) 42),(R Z7410 u88 88),(R u42 (R u26 Z2985 26) 42),(R u42 (R u26 Z2985 26) 42)⟩,(R Z4460 u56 56)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6095 u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,Z6819,Z2029,Z2029⟩,⟨(R u127 Z3250 127),(R Z7561 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5256 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R Z6360 u88 88),Z1235,Z1235⟩,⟨Z2478,Z7021,Z2478,Z2478⟩,⟨Z3615,Z7763,Z3615,Z3615⟩⟩,⟨⟨Z372,(R Z5728 u112 112),Z372,Z372⟩,⟨(R u26 Z1512 26),Z6540,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2743 113),(R (R Z7143 u10 10) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3860⟩,⟨⟨Z702,Z6003,Z702,Z702⟩,⟨(R u100 Z1857 100),Z6700,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z3093,(R Z7497 u88 88),Z3093,Z3093⟩,(R Z4548 u124 124)⟩,⟨⟨Z952,(R Z6126 u10 10),Z952,Z952⟩,⟨(R u42 Z2084 42),(R Z6837 u118 118),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3267 63),Z7604,(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5310 u56 56) u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R (R Z6395 u88 88) u118 118),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R u113 Z2537 113),(R Z7071 u10 10),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3663,(R Z7821 u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5824 u107 107) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6574,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2847 127),Z7300,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3980⟩,⟨⟨(R u15 Z727 15),(R Z6032 u10 10),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1901 102),(R Z6732 u10 10),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3165 127),(R Z7515 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4704 u124 124)⟩,⟨⟨Z988,(R (R Z6162 u10 10) u118 118),Z988,Z988⟩,⟨(R u42 Z2142 42),(R Z6890 u10 10),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3326,Z7645,Z3326,Z3326⟩,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5145 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1058 86),Z6282,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2345,(R Z6956 u88 88),Z2345,Z2345⟩,⟨Z3465,Z7686,Z3465,Z3465⟩⟩,⟨⟨Z247,(R Z5508 u124 124),Z247,Z247⟩,⟨Z1401,Z6450,Z1401,Z1401⟩,⟨(R u113 Z2623 113),(R Z7099 u10 10),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3746⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5868 u124 124),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6623 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2953 113),Z7359,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4188⟩,⟨⟨(R u15 Z760 15),Z6071,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1978,(R Z6795 u88 88),Z1978,Z1978⟩,⟨(R Z3227 u118 118),(R Z7538 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩,Z4772⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5209,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1174,Z6328,Z1174,Z1174⟩,⟨Z2384,Z6994,Z2384,Z2384⟩,⟨Z3550,Z7734,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z335 79),(R Z5659 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1494,Z6518,Z1494,Z1494⟩,⟨(R u100 Z2685 100),(R Z7119 u10 10),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3799⟩,⟨⟨(R u79 Z659 79),Z5984,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1817 u107 107),Z6659,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z7442 u118 118),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩,Z4484⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z6100,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6823,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3254 127),(R Z7565 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4827⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5265 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1274,(R Z6368 u88 88),Z1274,Z1274⟩,⟨(R u49 Z2518 49),(R Z7034 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3620,Z7767,Z3620,Z3620⟩⟩,⟨⟨Z401,(R (R Z5739 u107 107) u112 112),Z401,Z401⟩,⟨(R u86 Z1528 86),Z6556,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R (R Z2775 u22 22) u56 56),(R (R Z7156 u10 10) u118 118),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,Z3866⟩,⟨⟨Z708,Z6016,Z708,Z708⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6707,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R Z3097 u44 44),(R Z7501 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4636 u112 112)⟩,⟨⟨(R Z965 u81 81),(R Z6132 u10 10),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u42 Z2090 42),Z6844,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z3274 63),(R Z7628 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4880 u56 56)⟩⟩,⟨⟨⟨Z194,Z5432,Z194,Z194⟩,⟨Z1350,(R Z6400 u88 88),Z1350,Z1350⟩,⟨(R u49 Z2543 49),(R Z7081 u10 10),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3684,Z7829,Z3684,Z3684⟩⟩,⟨⟨(R u65 Z452 65),Z5831,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6590,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2855,(R Z7310 u88 88),Z2855,Z2855⟩,Z4020⟩,⟨⟨(R u15 Z741 15),Z6044,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1952 102),(R Z6738 u10 10),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z3194,(R (R Z7520 u88 88) u118 118),Z3194,Z3194⟩,(R Z4720 u112 112)⟩,⟨⟨(R u82 Z999 82),(R Z6168 u10 10),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u44 44),(R Z6898 u10 10),(R (R u42 (R Z2162 u10 10) 42) u44 44),(R (R u42 (R Z2162 u10 10) 42) u44 44)⟩,⟨Z3353,(R Z7650 u118 118),Z3353,Z3353⟩,(R Z5070 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5171,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z6290,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2351,Z6968,Z2351,Z2351⟩,⟨Z3501,Z7694,Z3501,Z3501⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5605 u56 56),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1412,Z6462,Z1412,Z1412⟩,⟨(R u113 Z2634 113),(R Z7106 u10 10),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3760⟩,⟨⟨(R u76 Z612 76),(R (R Z5872 u56 56) u124 124),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6628,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2961,(R Z7399 u88 88),Z2961,Z2961⟩,Z4252⟩,⟨⟨(R u15 Z767 15),Z6079,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2006,(R Z6799 u88 88),Z2006,Z2006⟩,⟨(R u63 Z3233 63),(R Z7545 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4780 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5219 u56 56),Z88,Z88⟩,⟨(R Z1180 u88 88),(R Z6344 u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7006,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3574,Z7744,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z344 79),(R Z5684 u56 56),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1499,(R Z6528 u118 118),Z1499,Z1499⟩,⟨Z2700,(R Z7125 u10 10),Z2700,Z2700⟩,Z3813⟩,⟨⟨Z685,Z5991,Z685,Z685⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6667 u118 118),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z3025 63),Z7467,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4504 u56 56)⟩,⟨⟨Z938,(R Z6112 u10 10),Z938,Z938⟩,⟨(R u102 Z2059 102),Z6828,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3258 127),Z7578,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4836 u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5290 u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6375 u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u113 Z2525 113),(R Z7057 u10 10),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3639,Z7786,Z3639,Z3639⟩⟩,⟨⟨(R Z405 u88 88),(R Z5744 u56 56),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u86 Z1535 86),(R Z6562 u118 118),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z7162 u10 10),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3875⟩,⟨⟨Z717,(R Z6022 u118 118),Z717,Z717⟩,⟨(R u100 Z1867 100),(R Z6717 u88 88),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u63 Z3140 63),(R Z7505 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4676 u107 107)⟩,⟨⟨Z970,(R Z6140 u10 10),Z970,Z970⟩,⟨Z2109,Z6868,Z2109,Z2109⟩,⟨(R (R Z3316 u112 112) u124 124),Z7633,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩,(R Z4895 u56 56)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5458 u107 107),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1369,Z6408,Z1369,Z1369⟩,⟨(R u49 Z2549 49),(R (R Z7085 u10 10) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3694⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5836 u56 56),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1617,(R Z6595 u118 118),Z1617,Z1617⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7318 u88 88) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,(R Z4040 u56 56)⟩,⟨⟨(R u79 Z745 79),Z6052,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1959 102),(R Z6747 u10 10),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3198,(R Z7524 u88 88),Z3198,Z3198⟩,Z4751⟩,⟨⟨(R u82 Z1010 82),Z6244,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2212 u44 44),Z6925,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3373,Z7659,Z3373,Z3373⟩,(R Z5099 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5134 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1044 u22 22),Z6254,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2319,(R Z6947 u88 88),Z2319,Z2319⟩,⟨Z3397,Z7674,Z3397,Z3397⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5496 u56 56) u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1390,Z6434,Z1390,Z1390⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7091 u10 10) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3716⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1654 u88 88),Z6603,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2920 49),Z7340,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4144⟩,⟨⟨(R u79 Z750 79),Z6062,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6776,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z3210,(R Z7530 u88 88),Z3210,Z3210⟩,Z4763⟩⟩,⟨⟨⟨Z35,Z5186,Z35,Z35⟩,⟨Z1130,Z6302,Z1130,Z1130⟩,⟨(R u42 Z2360 42),Z6978,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3521,Z7717,Z3521,Z3521⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z5646,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z6486 u118 118),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R Z2669 u56 56),(R Z7111 u10 10),(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3765⟩,⟨⟨(R u79 Z645 79),Z5966,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,Z6642,Z1765,Z1765⟩,⟨(R u26 Z2978 26),(R Z7407 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4424⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z6091,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2025,Z6807,Z2025,Z2025⟩,⟨(R u63 Z3247 63),(R Z7551 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4802⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5245 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1204 u22 22) u56 56),(R Z6354 u88 88),(R (R Z1204 u22 22) u56 56),(R (R Z1204 u22 22) u56 56)⟩,⟨(R Z2475 u44 44),Z7018,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3595,Z7753,Z3595,Z3595⟩⟩,⟨⟨Z365,(R (R Z5705 u56 56) u124 124),Z365,Z365⟩,⟨(R u26 Z1506 26),Z6536,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2719 49),(R Z7134 u10 10),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3854⟩,⟨⟨Z695,Z5999,Z695,Z695⟩,⟨(R u100 Z1854 100),(R Z6695 u118 118),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z3086,(R Z7492 u88 88),Z3086,Z3086⟩,Z4536⟩,⟨⟨Z949,(R Z6121 u10 10),Z949,Z949⟩,⟨(R u102 Z2072 102),Z6833,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3263 127),Z7593,(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4851⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R (R Z5307 u56 56) u112 112),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u26 Z1292 26),(R Z6390 u88 88),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u113 Z2531 113),(R Z7067 u10 10),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3647,Z7807,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5750 u56 56) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u86 Z1546 86),Z6568,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 Z2840 127),(R Z7171 u10 10),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3882⟩,⟨⟨Z722,Z6028,Z722,Z722⟩,⟨(R Z1896 u38 38),Z6727,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3162 127),(R Z7512 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4692 u107 107)⟩,⟨⟨Z979,(R Z6156 u10 10),Z979,Z979⟩,⟨(R Z2134 u106 106),(R (R Z6887 u10 10) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3321,Z7640,Z3321,Z3321⟩,(R (R Z4901 u56 56) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5140,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1052 86),Z6266,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2342,(R Z6951 u88 88),Z2342,Z2342⟩,⟨Z3458,(R Z7683 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5504 u112 112) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1395 26),Z6445,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2610 49),(R Z7095 u10 10),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3733⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5864 u112 112) u124 124),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6619,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2943 113),(R Z7351 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4176 u112 112)⟩,⟨⟨(R u79 Z754 79),Z6067,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6786,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z3224 u118 118),(R Z7535 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩,Z4767⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5190 u56 56) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1155,Z6314,Z1155,Z1155⟩,⟨(R Z2372 u38 38),Z6985,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3545,Z7731,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z308 15),(R Z5651 u56 56),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1471,Z6504,Z1471,Z1471⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7116 u10 10) u118 118),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3793⟩,⟨⟨(R u79 Z656 79),Z5978,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1789 u36 36),(R Z6647 u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z3012 u106 106) u124 124),Z7422,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R Z4464 u124 124)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6096 u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2030,Z6820,Z2030,Z2030⟩,⟨(R u127 Z3251 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4810 u56 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5257,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1236 26),(R Z6362 u88 88),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2479 u44 44),Z7026,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3616,(R Z7764 u118 118),Z3616,Z3616⟩⟩,⟨⟨Z377,(R Z5729 u56 56),Z377,Z377⟩,⟨(R u26 Z1513 26),Z6543,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2745 113),(R Z7144 u10 10),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3861⟩,⟨⟨Z703,Z6004,Z703,Z703⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6702 u118 118),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z3094 u44 44),(R Z7498 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4552⟩,⟨⟨Z960,(R Z6128 u10 10),Z960,Z960⟩,⟨(R u42 Z2086 42),Z6838,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3268 63),Z7608,(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4856 u56 56)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5311 u56 56),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1341,(R (R Z6396 u88 88) u118 118),Z1341,Z1341⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7072 u10 10),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3665,Z7822,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5825 u56 56) u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6575,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2849 127),Z7304,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4000⟩,⟨⟨(R u15 Z730 15),Z6038,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1905 102),(R (R Z6734 u10 10) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3166 127),(R Z7516 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4708⟩,⟨⟨Z989,(R (R Z6163 u10 10) u118 118),Z989,Z989⟩,⟨(R u42 Z2144 42),(R Z6891 u10 10),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3328,Z7646,Z3328,Z3328⟩,Z5060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5146 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1063,Z6284,Z1063,Z1063⟩,⟨Z2347,(R (R Z6957 u88 88) u118 118),Z2347,Z2347⟩,⟨Z3467,(R Z7687 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5593,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1405 26),Z6452,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2624 113),(R Z7100 u10 10),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3756⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R (R Z5869 u56 56) u112 112) u124 124),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6624 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2955 113),(R Z7381 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4212⟩,⟨⟨(R u15 Z761 15),Z6072,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1989,(R Z6796 u88 88),Z1989,Z1989⟩,⟨(R Z3228 u118 118),(R Z7542 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩,Z4773⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5210,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1176 u88 88),Z6336,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2394 102),Z6997,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3551,Z7737,Z3551,Z3551⟩⟩,⟨⟨(R u79 Z340 79),(R Z5660 u56 56),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1495,Z6520,Z1495,Z1495⟩,⟨(R u100 Z2689 100),(R Z7120 u10 10),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3800⟩,⟨⟨(R u79 Z660 79),Z5986,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1845 100),Z6660,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7443,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R Z4492 u107 107)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z6106 u10 10),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6825,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u127 Z3255 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4832 u107 107)⟩⟩,⟨⟨⟨Z139,(R Z5266 u124 124),Z139,Z139⟩,⟨Z1277,(R Z6370 u88 88),Z1277,Z1277⟩,⟨(R u49 Z2519 49),Z7035,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3632,(R Z7768 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z5740 u56 56) u107 107),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1529,Z6558,Z1529,Z1529⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7157 u10 10),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3868⟩,⟨⟨Z710,Z6018,Z710,Z710⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6708,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z3124,(R Z7502 u88 88),Z3124,Z3124⟩,(R Z4637 u56 56)⟩,⟨⟨(R Z966 u81 81),(R Z6135 u10 10),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2095,Z6847,Z2095,Z2095⟩,⟨(R u127 Z3292 127),Z7629,(R u127 Z3292 127),(R u127 Z3292 127)⟩,(R (R Z4890 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5440 u56 56),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1363,Z6402,Z1363,Z1363⟩,⟨(R u49 Z2544 49),(R (R Z7082 u10 10) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3689,Z7839,Z3689,Z3689⟩⟩,⟨⟨Z455,(R (R Z5832 u56 56) u112 112),Z455,Z455⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6591,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2902,(R Z7311 u88 88),Z2902,Z2902⟩,(R Z4028 u107 107)⟩,⟨⟨(R u79 Z742 79),(R Z6046 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1954 102),(R Z6742 u10 10),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3195,(R Z7521 u88 88),Z3195,Z3195⟩,(R (R Z4724 u56 56) u124 124)⟩,⟨⟨(R u82 Z1000 82),Z6234,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2203,(R (R Z6899 u10 10) u118 118),Z2203,Z2203⟩,⟨Z3357,Z7651,Z3357,Z3357⟩,(R Z5071 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5179 u107 107) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1110 86),Z6292,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2352,Z6970,Z2352,Z2352⟩,⟨Z3505,Z7696,Z3505,Z3505⟩⟩,⟨⟨(R u86 Z281 86),(R Z5606 u124 124),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1425,Z6464,Z1425,Z1425⟩,⟨(R u113 Z2635 113),(R Z7107 u10 10),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3761⟩,⟨⟨Z618,Z5954,Z618,Z618⟩,⟨Z1712,Z6631,Z1712,Z1712⟩,⟨Z2965,(R Z7400 u88 88),Z2965,Z2965⟩,Z4328⟩,⟨⟨(R u15 Z768 15),Z6080,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2007,(R Z6802 u88 88),Z2007,Z2007⟩,⟨(R u63 Z3235 63),(R Z7546 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4781 u56 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5220 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1187,Z6347,Z1187,Z1187⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7008,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3575,Z7747,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5695 u56 56) u107 107),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1500,Z6530,Z1500,Z1500⟩,⟨(R u49 Z2701 49),(R (R Z7126 u10 10) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3816⟩,⟨⟨Z691,Z5994,Z691,Z691⟩,⟨(R u100 Z1850 100),(R Z6668 u118 118),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u63 Z3037 63),(R Z7472 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4508 u124 124)⟩,⟨⟨Z939,(R (R Z6114 u10 10) u88 88),Z939,Z939⟩,⟨(R u102 Z2060 102),Z6829,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3259 127),Z7581,(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4837⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5300 u56 56) u107 107),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6376 u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u113 Z2526 113),(R Z7058 u10 10),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3641,Z7793,Z3641,Z3641⟩⟩,⟨⟨Z406,Z5746,Z406,Z406⟩,⟨Z1536,(R Z6563 u118 118),Z1536,Z1536⟩,⟨Z2806,(R Z7167 u10 10),Z2806,Z2806⟩,Z3876⟩,⟨⟨Z718,(R Z6023 u118 118),Z718,Z718⟩,⟨Z1871,Z6719,Z1871,Z1871⟩,⟨(R u127 Z3151 127),(R Z7508 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4680 u107 107) u112 112)⟩,⟨⟨Z975,(R Z6143 u10 10),Z975,Z975⟩,⟨Z2128,Z6870,Z2128,Z2128⟩,⟨Z3317,Z7634,Z3317,Z3317⟩,Z4897⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5460 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1375,Z6410,Z1375,Z1375⟩,⟨(R u113 Z2569 113),(R (R Z7086 u10 10) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3697⟩,⟨⟨(R u15 Z530 15),(R Z5837 u124 124),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1629,(R Z6596 u118 118),Z1629,Z1629⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7319 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R Z4044 u124 124)⟩,⟨⟨(R u79 Z746 79),Z6054,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1961 102),(R Z6765 u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z3199,(R Z7525 u88 88),Z3199,Z3199⟩,Z4753⟩,⟨⟨(R u82 Z1011 82),Z6246,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2295,Z6929,Z2295,Z2295⟩,⟨Z3375,Z7666,Z3375,Z3375⟩,Z5116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5135 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1046 u22 22),Z6256,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2326,(R Z6948 u88 88),Z2326,Z2326⟩,⟨Z3451,(R Z7676 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z232 65),(R Z5499 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1392,Z6438,Z1392,Z1392⟩,⟨Z2594,(R (R Z7092 u10 10) u88 88),Z2594,Z2594⟩,Z3718⟩,⟨⟨(R u79 Z550 79),(R (R Z5859 u107 107) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1655,Z6604,Z1655,Z1655⟩,⟨(R u49 Z2921 49),(R Z7341 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4148⟩,⟨⟨(R u79 Z751 79),Z6063,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1972 102),(R Z6779 u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z3215,(R Z7531 u88 88),Z3215,Z3215⟩,(R Z4764 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5187 u56 56) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,Z6304,Z1135,Z1135⟩,⟨(R u42 Z2361 42),Z6979,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3524,Z7720,Z3524,Z3524⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z5647 u56 56) u112 112),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1447,(R Z6488 u118 118),Z1447,Z1447⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7112 u10 10),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3767⟩,⟨⟨(R u79 Z646 79),Z5970,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1786 u36 36),Z6643,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u42 (R u26 Z2981 26) 42),(R Z7408 u88 88),(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩,Z4452⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z6092,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2027,Z6817,Z2027,Z2027⟩,⟨(R u127 Z3248 127),(R Z7553 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4807 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5247,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z6356 u88 88),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨(R Z2476 u44 44),Z7019,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3613,Z7755,Z3613,Z3613⟩⟩,⟨⟨Z366,(R Z5706 u56 56),Z366,Z366⟩,⟨(R u26 Z1507 26),Z6538,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2738 113),(R (R Z7135 u10 10) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3858⟩,⟨⟨(R Z696 u10 10),Z6000,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z6696 u118 118),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z3089,(R Z7493 u88 88),Z3089,Z3089⟩,(R Z4540 u112 112)⟩,⟨⟨Z950,(R Z6122 u10 10),Z950,Z950⟩,⟨(R u100 Z2075 100),Z6835,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3264,Z7596,Z3264,Z3264⟩,(R Z4853 u107 107)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5308 u112 112) u124 124),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u26 Z1295 26),(R Z6392 u88 88),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u113 Z2532 113),(R (R Z7068 u10 10) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3651,Z7814,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z440 65),(R Z5751 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1549 u90 90),Z6570,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 Z2841 127),(R (R Z7172 u10 10) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3885⟩,⟨⟨Z723,(R Z6030 u10 10),Z723,Z723⟩,⟨(R u102 Z1899 102),Z6728,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z3163 127),(R Z7513 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4696 u112 112)⟩,⟨⟨Z980,(R Z6158 u10 10),Z980,Z980⟩,⟨(R Z2135 u107 107),(R Z6888 u10 10),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3324,(R Z7641 u118 118),Z3324,Z3324⟩,(R Z4902 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5142 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1053 86),Z6278,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2343,(R Z6952 u88 88),Z2343,Z2343⟩,⟨Z3460,Z7684,Z3460,Z3460⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5506 u56 56) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1396 26),Z6447,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u113 Z2621 113),(R Z7096 u10 10),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3735⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z5865 u112 112),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6620,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2946 113),Z7352,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4180 u56 56)⟩,⟨⟨(R u79 Z755 79),Z6068,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z6793 u88 88),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R Z3225 u118 118),(R Z7536 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4769⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5191 u56 56),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1167,Z6318,Z1167,Z1167⟩,⟨(R u102 Z2382 102),Z6989,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3546,(R Z7732 u118 118),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z309 15),(R Z5652 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1479,Z6506,Z1479,Z1479⟩,⟨(R u100 Z2679 100),(R Z7117 u10 10),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3794⟩,⟨⟨(R u79 Z657 79),Z5980,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1797 100),(R Z6648 u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z3013 u90 90) u124 124),Z7423,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z4468⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6098,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2039,Z6821,Z2039,Z2039⟩,⟨(R u127 Z3252 127),(R Z7563 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5263,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1238 26),(R Z6363 u88 88),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u49 Z2510 49),Z7031,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3618,Z7765,Z3618,Z3618⟩⟩,⟨⟨Z392,(R Z5730 u124 124),Z392,Z392⟩,⟨Z1516,Z6546,Z1516,Z1516⟩,⟨(R Z2750 u118 118),(R (R Z7150 u10 10) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3863⟩,⟨⟨Z704,Z6008,Z704,Z704⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z6703 u118 118),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R Z3095 u44 44),(R (R Z7499 u88 88) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4628 u107 107)⟩,⟨⟨Z961,(R Z6130 u10 10),Z961,Z961⟩,⟨(R u42 Z2087 42),Z6841,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u63 Z3270 63),Z7611,(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5312 u124 124),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1343,(R Z6398 u88 88),Z1343,Z1343⟩,⟨Z2541,(R Z7075 u10 10),Z2541,Z2541⟩,⟨Z3668,Z7827,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z449 65),(R Z5828 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6587,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2850 127),(R Z7308 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4004⟩,⟨⟨(R u15 Z731 15),Z6040,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,(R Z6736 u10 10),Z1923,Z1923⟩,⟨Z3177,(R Z7518 u88 88),Z3177,Z3177⟩,(R (R Z4712 u56 56) u112 112)⟩,⟨⟨Z990,(R (R Z6164 u10 10) u118 118),Z990,Z990⟩,⟨(R u42 Z2153 42),(R Z6894 u10 10),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3351,Z7648,Z3351,Z3351⟩,Z5061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5147,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1075 u81 81),(R Z6286 u118 118),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2348,(R Z6958 u88 88),Z2348,Z2348⟩,⟨Z3498,Z7690,Z3498,Z3498⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5595 u56 56),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1407 26),Z6454,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2632 113),(R Z7101 u10 10),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3758⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z5870 u56 56) u112 112),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6626,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2956 113),(R Z7395 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4236⟩,⟨⟨(R u15 Z762 15),Z6074,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2001,(R Z6797 u88 88),Z2001,Z2001⟩,⟨(R Z3229 u118 118),(R Z7543 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩,(R Z4778 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5214,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1177 u88 88),Z6338,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2397 u106 106) u112 112),Z7000,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3563,Z7740,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z341 79),(R Z5661 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1496,Z6522,Z1496,Z1496⟩,⟨(R u100 Z2692 100),(R Z7121 u10 10),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3810⟩,⟨⟨Z671,Z5988,Z671,Z671⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6663,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z7445,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩,Z4496⟩,⟨⟨Z917,(R Z6108 u10 10),Z917,Z917⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),Z6826,(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u127 Z3256 127),Z7571,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4834 u112 112)⟩⟩,⟨⟨⟨Z141,Z5267,Z141,Z141⟩,⟨Z1280,(R Z6372 u88 88),Z1280,Z1280⟩,⟨(R u49 Z2520 49),(R (R Z7054 u10 10) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3633,Z7778,Z3633,Z3633⟩⟩,⟨⟨(R Z403 u88 88),(R Z5742 u107 107),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1530,Z6559,Z1530,Z1530⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7160 u10 10),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3873⟩,⟨⟨Z715,Z6019,Z715,Z715⟩,⟨(R u100 Z1863 100),(R Z6711 u118 118),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u63 Z3127 63),(R Z7503 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4644 u124 124)⟩,⟨⟨(R Z967 u81 81),(R Z6136 u10 10),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2096,Z6863,Z2096,Z2096⟩,⟨(R u127 Z3294 127),Z7631,(R u127 Z3294 127),(R u127 Z3294 127)⟩,(R (R Z4891 u56 56) u107 107)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5443,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1364,Z6404,Z1364,Z1364⟩,⟨(R u49 Z2546 49),(R (R Z7083 u10 10) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3690,(R Z7851 u118 118),Z3690,Z3690⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5833 u112 112) u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6592,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2906 u118 118),(R Z7312 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z4032⟩,⟨⟨(R u79 Z743 79),(R Z6048 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1955 102),(R Z6745 u10 10),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3196,(R Z7522 u88 88),Z3196,Z3196⟩,(R Z4728 u56 56)⟩,⟨⟨Z1005,(R Z6238 u88 88),Z1005,Z1005⟩,⟨Z2204,(R Z6900 u10 10),Z2204,Z2204⟩,⟨Z3359,Z7653,Z3359,Z3359⟩,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5180 u56 56) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z6294 u88 88),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u42 Z2354 42),Z6972,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3506,Z7709,Z3506,Z3506⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z5607,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u76 Z1426 76),Z6468,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2636 113),(R Z7108 u10 10),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3762⟩,⟨⟨(R u15 Z621 15),Z5955,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6638,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u42 Z2968 42),(R Z7401 u88 88),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z4352⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z6087,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2015,(R Z6803 u88 88),Z2015,Z2015⟩,⟨(R u63 Z3237 63),(R Z7548 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5221,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1188,Z6348,Z1188,Z1188⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7013,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3578,Z7748,Z3578,Z3578⟩⟩,⟨⟨Z349,(R Z5698 u112 112),Z349,Z349⟩,⟨(R u26 Z1501 26),Z6532,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2705 49),(R Z7127 u10 10),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3817⟩,⟨⟨(R Z692 u10 10),Z5995,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u100 Z1851 100),Z6672,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z3057 127),(R Z7489 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4512⟩,⟨⟨Z940,(R (R Z6116 u10 10) u88 88),Z940,Z940⟩,⟨(R u100 Z2062 100),Z6830,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3260 127),Z7585,(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4838⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5303 u112 112),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6380 u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u113 Z2527 113),(R Z7062 u10 10),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3642,(R Z7796 u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5747 u56 56) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u86 Z1540 86),(R Z6564 u118 118),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u63 Z2826 63),(R (R Z7168 u10 10) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3879⟩,⟨⟨Z719,(R Z6024 u118 118),Z719,Z719⟩,⟨(R Z1892 u38 38),Z6720,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3152 127),(R Z7509 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4681 u56 56) u107 107)⟩,⟨⟨Z976,(R Z6144 u10 10),Z976,Z976⟩,⟨(R (R Z2130 u106 106) u107 107),Z6873,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨Z3318,Z7635,Z3318,Z3318⟩,(R (R Z4898 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5461 u56 56),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1376,Z6412,Z1376,Z1376⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7087 u10 10) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3703⟩,⟨⟨(R u15 Z531 15),(R (R Z5853 u107 107) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1630,Z6599,Z1630,Z1630⟩,⟨(R Z2910 u88 88),Z7331,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z4048⟩,⟨⟨(R u79 Z747 79),Z6056,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1963 102),Z6767,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3200,(R Z7527 u88 88),Z3200,Z3200⟩,Z4756⟩,⟨⟨(R u82 Z1012 82),Z6248,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2300,Z6934,Z2300,Z2300⟩,⟨Z3378,Z7670,Z3378,Z3378⟩,(R Z5124 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5136 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1048 u22 22),Z6260,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2328,(R Z6949 u88 88),Z2328,Z2328⟩,⟨Z3452,Z7677,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z233 65),Z5502,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1393,(R Z6442 u118 118),Z1393,Z1393⟩,⟨(R u49 Z2597 49),(R (R (R Z7093 u10 10) u88 88) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3719⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5860 u56 56) u107 107) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1656 u88 88),Z6608,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2932 49),Z7342,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4168 u107 107)⟩,⟨⟨(R u79 Z752 79),Z6064,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6781,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z3216,(R Z7532 u88 88),Z3216,Z3216⟩,(R Z4765 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5188 u112 112) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1136,Z6310,Z1136,Z1136⟩,⟨Z2364,(R Z6980 u118 118),Z2364,Z2364⟩,⟨Z3536,Z7727,Z3536,Z3536⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z5648 u112 112) u124 124),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1452,Z6492,Z1452,Z1452⟩,⟨(R Z2671 u36 36),(R Z7114 u10 10),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3769⟩,⟨⟨(R u79 Z647 79),(R Z5974 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1787 u36 36),Z6644,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u42 (R u26 Z2984 26) 42),(R (R Z7409 u88 88) u118 118),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩,(R Z4456 u112 112)⟩,⟨⟨(R u79 Z792 79),(R Z6094 u118 118),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2028,Z6818,Z2028,Z2028⟩,⟨(R u127 Z3249 127),(R (R Z7555 u88 88) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4808⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5255 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z6358 u88 88),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨(R Z2477 u44 44),(R Z7020 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3614,Z7758,Z3614,Z3614⟩⟩,⟨⟨Z369,(R Z5707 u124 124),Z369,Z369⟩,⟨Z1510,Z6539,Z1510,Z1510⟩,⟨(R u113 Z2739 113),(R Z7136 u10 10),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3859⟩,⟨⟨(R Z697 u10 10),Z6002,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u100 Z1856 100),Z6698,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z3092 u44 44),(R Z7494 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4544 u56 56)⟩,⟨⟨Z951,(R Z6124 u10 10),Z951,Z951⟩,⟨Z2083,Z6836,Z2083,Z2083⟩,⟨(R u63 Z3265 63),Z7601,(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4854⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5309 u112 112),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u26 Z1301 26),(R (R Z6394 u88 88) u118 118),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u113 Z2534 113),(R Z7070 u10 10),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3661,(R Z7817 u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z441 65),(R Z5752 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6571,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2846 127),Z7295,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3886⟩,⟨⟨(R u15 Z726 15),(R Z6031 u10 10),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1900 102),Z6730,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3164 127),(R Z7514 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4700 u56 56)⟩,⟨⟨Z987,(R Z6160 u10 10),Z987,Z987⟩,⟨(R u42 Z2141 42),(R Z6889 u10 10),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3325,Z7642,Z3325,Z3325⟩,(R Z4903 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5144 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1057 86),Z6280,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2344,(R Z6955 u88 88),Z2344,Z2344⟩,⟨Z3463,(R Z7685 u118 118),Z3463,Z3463⟩⟩,⟨⟨Z244,(R Z5507 u56 56),Z244,Z244⟩,⟨(R u26 Z1398 26),Z6448,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2622 113),(R Z7097 u10 10),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3739⟩,⟨⟨(R u76 Z605 76),(R Z5867 u56 56),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6622 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2947 113),Z7355,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4184 u124 124)⟩,⟨⟨(R u79 Z757 79),Z6070,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,(R Z6794 u88 88),Z1977,Z1977⟩,⟨Z3226,(R (R Z7537 u88 88) u118 118),Z3226,Z3226⟩,Z4771⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5192 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1168,Z6322,Z1168,Z1168⟩,⟨(R u102 Z2383 102),Z6991,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3547,Z7733,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z320 15),Z5658,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1490,Z6507,Z1490,Z1490⟩,⟨(R u100 Z2683 100),(R Z7118 u10 10),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3795⟩,⟨⟨(R u79 Z658 79),Z5982,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1798 100),Z6651,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z7431,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩,Z4472⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z6099,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),Z6822,(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨(R u127 Z3253 127),(R (R Z7564 u88 88) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4812⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5264 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1273,(R Z6366 u88 88),Z1273,Z1273⟩,⟨(R u49 Z2514 49),Z7033,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3619,(R Z7766 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R Z400 u88 88),Z5731,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1519 26),Z6548,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7151 u10 10),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3864⟩,⟨⟨Z707,Z6015,Z707,Z707⟩,⟨(R u100 Z1860 100),(R Z6704 u118 118),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z3096 u44 44),(R Z7500 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4632⟩,⟨⟨(R Z964 u81 81),(R Z6131 u10 10),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u42 Z2089 42),Z6842,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3271 63),Z7617,(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4858⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z5431,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1349,(R Z6399 u88 88),Z1349,Z1349⟩,⟨(R u49 Z2542 49),(R (R Z7080 u10 10) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3670,(R Z7828 u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z450 65),(R Z5829 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6588,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2852 127),(R Z7309 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4008⟩,⟨⟨(R u15 Z734 15),Z6042,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1951 102),(R Z6737 u10 10),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3186,(R Z7519 u88 88),Z3186,Z3186⟩,(R (R Z4716 u112 112) u124 124)⟩,⟨⟨(R u82 Z998 82),(R Z6166 u10 10),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u44 44),(R Z6895 u10 10),(R (R u42 (R Z2159 u10 10) 42) u44 44),(R (R u42 (R Z2159 u10 10) 42) u44 44)⟩,⟨Z3352,Z7649,Z3352,Z3352⟩,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5169 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z6288 u118 118),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u42 Z2349 42),Z6964,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3500,Z7693,Z3500,Z3500⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5604 u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1409 26),Z6456,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2633 113),(R (R Z7105 u10 10) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3759⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5871 u112 112) u124 124),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6627,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2958 113),Z7396,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4240 u112 112)⟩,⟨⟨(R u15 Z766 15),Z6075,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2004,(R Z6798 u88 88),Z2004,Z2004⟩,⟨(R u63 Z3232 63),(R (R Z7544 u88 88) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4779⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5218 u112 112),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1179 u88 88),(R Z6342 u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7002,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3572,Z7741,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z343 79),Z5662,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1497,(R Z6526 u118 118),Z1497,Z1497⟩,⟨(R Z2695 u124 124),(R Z7124 u10 10),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3811⟩,⟨⟨Z679,Z5990,Z679,Z679⟩,⟨(R u100 Z1848 100),Z6664,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z3024 63),Z7446,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4500 u112 112)⟩,⟨⟨Z935,(R Z6110 u10 10),Z935,Z935⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z6827 u118 118),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u127 Z3257 127),Z7577,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4835 u56 56)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5289 u56 56),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6374 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u49 Z2524 49),(R Z7056 u10 10),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,Z7783,Z3635,Z3635⟩⟩,⟨⟨(R Z404 u88 88),(R Z5743 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u86 Z1534 86),Z6560,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7161 u10 10) u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3874⟩,⟨⟨Z716,Z6020,Z716,Z716⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6712 u118 118),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z3128 63),(R Z7504 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4648⟩,⟨⟨(R Z969 u81 81),(R Z6139 u10 10),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2102,Z6865,Z2102,Z2102⟩,⟨(R u127 Z3299 127),(R Z7632 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩,(R Z4894 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5451 u56 56),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1366,Z6406,Z1366,Z1366⟩,⟨(R u49 Z2547 49),(R (R Z7084 u10 10) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3691,(R Z7852 u118 118),Z3691,Z3691⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5835 u56 56) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1606,(R Z6594 u118 118),Z1606,Z1606⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7317 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,(R Z4036 u112 112)⟩,⟨⟨(R u79 Z744 79),Z6050,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1957 102),(R (R Z6746 u10 10) u118 118),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3197,(R Z7523 u88 88),Z3197,Z3197⟩,(R Z4732 u124 124)⟩,⟨⟨Z1006,Z6242,Z1006,Z1006⟩,⟨(R Z2210 u44 44),Z6920,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3372,Z7656,Z3372,Z3372⟩,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5183 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z6298,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u42 Z2355 42),Z6974,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3517,(R Z7710 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z5640 u56 56) u107 107),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u76 Z1428 76),Z6472,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2647,(R Z7109 u10 10),Z2647,Z2647⟩,Z3763⟩,⟨⟨(R u15 Z622 15),Z5956,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6639,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u42 (R u26 Z2975 26) 42),(R Z7403 u88 88),(R u42 (R u26 Z2975 26) 42),(R u42 (R u26 Z2975 26) 42)⟩,(R Z4356 u112 112)⟩,⟨⟨(R u79 Z786 79),Z6088,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2016,(R (R Z6804 u88 88) u118 118),Z2016,Z2016⟩,⟨(R u63 Z3238 63),(R Z7549 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4783⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5236,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,(R Z6350 u88 88),Z1190,Z1190⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7015,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3589,Z7751,Z3589,Z3589⟩⟩,⟨⟨Z353,(R Z5699 u56 56),Z353,Z353⟩,⟨Z1503,Z6534,Z1503,Z1503⟩,⟨(R u49 Z2706 49),(R Z7128 u10 10),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3823⟩,⟨⟨(R Z693 u10 10),Z5996,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6691,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z3062 127),(R Z7490 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4524⟩,⟨⟨Z941,(R Z6118 u10 10),Z941,Z941⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6831,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u127 Z3261 127),Z7587,(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4845 u112 112)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z5304 u56 56),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1287 u81 81),(R Z6386 u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 Z2528 113),(R Z7065 u10 10),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3644,(R Z7801 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5748 u112 112) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u86 Z1541 86),Z6566,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 Z2834 127),(R Z7169 u10 10),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3880⟩,⟨⟨Z720,Z6026,Z720,Z720⟩,⟨(R Z1893 u38 38),Z6721,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3153 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4684 u56 56) u107 107)⟩,⟨⟨Z977,(R Z6148 u10 10),Z977,Z977⟩,⟨(R (R Z2131 u106 106) u107 107),Z6878,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3319,Z7636,Z3319,Z3319⟩,(R (R Z4899 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5462 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1388,Z6422,Z1388,Z1388⟩,⟨(R u113 Z2575 113),(R (R Z7088 u10 10) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3708⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5854 u56 56) u107 107),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1631,Z6600,Z1631,Z1631⟩,⟨(R (R Z2911 u88 88) u118 118),Z7332,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z4124⟩,⟨⟨(R u79 Z748 79),Z6059,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1965 102),Z6768,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z3203,(R Z7528 u88 88),Z3203,Z3203⟩,Z4757⟩,⟨⟨(R Z1021 u88 88),Z6250,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2317,Z6943,Z2317,Z2317⟩,⟨Z3380,(R Z7671 u118 118),Z3380,Z3380⟩,Z5126⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24058 ok24058)
