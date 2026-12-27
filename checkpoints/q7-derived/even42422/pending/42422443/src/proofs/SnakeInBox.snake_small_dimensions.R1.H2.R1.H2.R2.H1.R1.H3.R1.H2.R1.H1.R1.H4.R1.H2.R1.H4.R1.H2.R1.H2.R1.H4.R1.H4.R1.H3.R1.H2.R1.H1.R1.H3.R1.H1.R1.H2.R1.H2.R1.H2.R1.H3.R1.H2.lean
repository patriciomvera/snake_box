import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s36659 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 9002956938666584981512) (lf 57349)) (node (lf 56628540153895) (lf 954855485616750608) (lf 936859780415881290) (lf 56628540153895)) (node (lf 127008023109831) (lf 7822257251347178405932) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 1098968476817285156) (lf 1892455) (lf 1892455))) (node (node (lf 11275411590) (lf 3342675) (lf 990873289130475540) (lf 11275411590)) (node (lf 102815948431499) (lf 1135024762163740688) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434569) (lf 981897974504865844) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 120952655151152) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980732527781374738436) (lf 113260637044752) (lf 846767993437683750) (lf 83418980732527781374738436)) (node (lf 92487031319405306755432466) (lf 1135007169977434136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430134471) (lf 8265105231896812109908) (lf 14430134471) (lf 14430134471)) (node (lf 16712130803) (lf 936859779543466058) (lf 16712130803) (lf 16712130803))) (node (node (lf 8117414157133615939732) (lf 107214598111286) (lf 115455969345584) (lf 8117414157133615939732)) (node (lf 33539064422427) (lf 774711499716657192) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135030266232520916) (lf 1099000913752653832) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105591) (lf 738665108900970504) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335435) (lf 3326251) (lf 738671709997269012) (lf 1335435)) (node (lf 8486322024707362447522) (lf 95661001654288) (lf 990907373990936658) (lf 8486322024707362447522)) (node (lf 12101532530700077023240) (lf 837765192095268910) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 66528037642313) (lf 945847187588923430) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 94568470102148) (lf 3539297) (lf 846766893926055972) (lf 94568470102148)) (node (lf 33538393350181) (lf 954848888546885656) (lf 33538393350181) (lf 33538393350181)) (node (lf 131956429430990) (lf 1080987063388209204) (lf 131956429430990) (lf 131956429430990)) (node (lf 140753663541456) (lf 936846585403932722) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14429642899) (lf 107214597963800) (lf 846770192460939306) (lf 14429642899)) (node (lf 64325524299827) (lf 1080980466318344216) (lf 64325524299827) (lf 64325524299827)) (node (lf 16644833494) (lf 9298276025712291807322) (lf 16644833494) (lf 16644833494)) (node (lf 17249018101) (lf 1004418179583852624) (lf 17249018101) (lf 17249018101))) (node (node (lf 1826971) (lf 116561319460936) (lf 9002920932959310135346) (lf 1826971)) (node (lf 9224227824150620029082) (lf 1080956277062271016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695248) (lf 891794096455729172) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067577) (lf 7674593206973476683784) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 81371108605972) (lf 11074183301)) (node (lf 26940786647049) (lf 116553870114832) (lf 26940786647049) (lf 26940786647049)) (node (lf 761931) (lf 1080959575597318190) (lf 761931) (lf 761931)) (node (lf 1117020816129425576) (lf 891806191083634730) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745222791) (lf 3506545) (lf 7453331372673524531236) (lf 11745222791)) (node (lf 96218744414351) (lf 1134999473395925016) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410819158163) (lf 954865381221662778) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 936852082962071612) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537361555) (lf 92369916067880) (lf 846774590507466800) (lf 10537361555)) (node (lf 3691405335) (lf 9297915703657241051164) (lf 3691405335) (lf 3691405335)) (node (lf 8191345281055680184474) (lf 1004392885984198664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 1098993765584724050) (lf 16846119099) (lf 16846119099))) (node (node (lf 794657) (lf 1008926174237950042) (lf 8117477222917199183932) (lf 794657)) (node (lf 8389107741) (lf 8855392010868080934952) (lf 8389107741) (lf 8389107741)) (node (lf 843811) (lf 81371108990996) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 945830694041813000) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7453376399873705295892) (lf 7305658333200028598407)) (node (lf 1044928033423917192) (lf 123151745351696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858267791) (lf 1135007169977434164) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389533805) (lf 97862910623792) (lf 8389533805) (lf 8389533805))) (node (node (lf 10134659219) (lf 3383707) (lf 909817291930681380) (lf 10134659219)) (node (lf 3288703017) (lf 100059182432280) (lf 3288703017) (lf 3288703017)) (node (lf 7852433429) (lf 981902372551442504) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028083) (lf 936857580520210502) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85837127663781805736280084) (lf 13086818356) (lf 990900775847247920) (lf 85837127663781805736280084)) (node (lf 450585) (lf 7822257242551085383708) (lf 450585) (lf 450585)) (node (lf 68725987057693) (lf 1004413776705437704) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 134148204101727) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274378863047984037892) (lf 123151744958480) (lf 8117477228414757322822) (lf 88255274378863047984037892)) (node (lf 1056829) (lf 9150368781461153497132) (lf 1056829) (lf 1056829)) (node (lf 8929278100447367282850) (lf 909832139095752740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 7674737322161552801800) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 1044909887589253128) (lf 155659)) (node (lf 88859811120685952419553314) (lf 1134999473395925008) (lf 945866979670638666) (lf 88859811120685952419553314)) (node (lf 963883583311200390) (lf 1008900880974020652) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040927463) (lf 122606686961702) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033517067) (lf 3359067) (lf 747687701318516772) (lf 5033517067)) (node (lf 6862972516324592599178) (lf 1135026961187029008) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843434513) (lf 981901273039798324) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 12818677808) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840616371656237060) (lf 123156241842192) (lf 91266713255974) (lf 83418980840616371656237060)) (node (lf 133603213598867) (lf 117653516124184) (lf 133603213598867) (lf 133603213598867)) (node (lf 14430036119) (lf 8855446078252865290324) (lf 14430036119) (lf 14430036119)) (node (lf 16577880279) (lf 990902975072010314) (lf 16577880279) (lf 16577880279))) (node (node (lf 221199) (lf 1008906383028650038) (lf 1098999263142838320) (lf 221199)) (node (lf 11585104750433446281242) (lf 9297933724652820332584) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1135028616763703452) (lf 860278798225293332) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056439) (lf 7453223270889304653832) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3457327) (lf 8560036929110215540756) (lf 1089541)) (node (lf 1384489) (lf 927837185984806928) (lf 1384489) (lf 1384489)) (node (lf 7181393995) (lf 981880382318608430) (lf 7181393995) (lf 7181393995)) (node (lf 108807751456828358694338600) (lf 1044940128051331110) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 94568470102148) (lf 3342691) (lf 945846087204601892) (lf 94568470102148)) (node (lf 11068532865974057410602) (lf 1116978477548142616) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 131956429430990) (lf 1135039055815114804) (lf 131956429430990) (lf 131956429430990)) (node (lf 7852679251) (lf 1044940128856637490) (lf 7852679251) (lf 7852679251))) (node (node (lf 963870385950048390) (lf 116561319460888) (lf 9002812842170206535722) (lf 963870385950048390)) (node (lf 4094074917) (lf 1008926169741606936) (lf 4094074917) (lf 4094074917)) (node (lf 104576584825608357357961242) (lf 105012488036360) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 114362027966544) (lf 2056315) (lf 2056315))) (node (node (lf 1564815) (lf 123158389325896) (lf 945853785531105330) (lf 1564815)) (node (lf 4094124085) (lf 9150404808059149271080) (lf 4094124085) (lf 4094124085)) (node (lf 12987084341976450596896) (lf 1004413777510744084) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034801) (lf 747672312182259720) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 7674647256766074994708) (lf 2617319431)) (node (lf 57727112224777) (lf 136347495333904) (lf 57727112224777) (lf 57727112224777)) (node (lf 893009) (lf 9298140893534214635566) (lf 893009) (lf 893009)) (node (lf 7315742795) (lf 936842187357421610) (lf 7315742795) (lf 7315742795))) (node (node (lf 44533509398537) (lf 3309941) (lf 846766897147379748) (lf 44533509398537)) (node (lf 1071961176664260774) (lf 94562832187416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 9298167921729048674362) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306159701) (lf 1004423675799896124) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12550627475) (lf 1134999476013858856) (lf 97863783039024) (lf 12550627475)) (node (lf 135801968418983) (lf 8855220867485170778140) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 765686709819359240) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 120959097733212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 303139) (lf 85763786211344) (lf 8560226102284798001212) (lf 303139)) (node (lf 139100906021037) (lf 8855446054063609479208) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990885) (lf 860278799299035172) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 1098953083654111240) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 7674755343157132083220) (lf 22541666230281)) (node (lf 32438747504683) (lf 954876376337989648) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 1008908577555300404) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 108858027065392) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 13086425104) (lf 936838889694953508) (lf 12013723795)) (node (lf 62125695672337) (lf 116553870114840) (lf 62125695672337) (lf 62125695672337)) (node (lf 134705007206611) (lf 1008926169741606984) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028053) (lf 1004418178912763974) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121506572230805) (lf 117660831105076) (lf 936859778536783920) (lf 121506572230805)) (node (lf 434217) (lf 963856087936204828) (lf 434217) (lf 434217)) (node (lf 8389369885) (lf 945860934235734024) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606779068) (lf 666607514862911496) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 125905692598437) (lf 756690501989793808) (lf 936857581392625734) (lf 125905692598437)) (node (lf 1663171) (lf 94562832252972) (lf 1663171) (lf 1663171)) (node (lf 860261) (lf 1004417077119418404) (lf 860261) (lf 860261)) (node (lf 3293461) (lf 9002902895471056437256) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 738671705970737172) (lf 1204357)) (node (lf 96218610196615) (lf 837764092583575568) (lf 9003056054142271029322) (lf 96218610196615)) (node (lf 5436416071) (lf 8043735273822407524396) (lf 5436416071) (lf 5436416071)) (node (lf 16040911047) (lf 1004406082137194534) (lf 16040911047) (lf 16040911047))) (node (node (lf 1663115) (lf 3342685) (lf 747687705345048612) (lf 1663115)) (node (lf 8633913991695749628042) (lf 1135039055815114768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7584096337) (lf 1135023662652096564) (lf 7584096337) (lf 7584096337)) (node (lf 62129454063665) (lf 134148203995184) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954848892909928580) (lf 92369915805720) (lf 8560136018197622521894) (lf 954848892909928580)) (node (lf 1089973376418857106) (lf 136347495497752) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101255893) (lf 9150566962934502342742) (lf 15101255893) (lf 15101255893)) (node (lf 16577650871) (lf 1044957722653294666) (lf 16577650871) (lf 16577650871))) (node (node (lf 10551960966120767406094) (lf 927843788759089210) (lf 7748479285549995622450) (lf 10551960966120767406094)) (node (lf 103916399583387) (lf 7822203205952626606120) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 105013292957716) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 8560027915313891016712) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 9002776801278559600660) (lf 2483200005)) (node (lf 57727112241189) (lf 1008901980485435408) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 1135002771930906670) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835915945) (lf 91266713640998) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3154255887) (lf 3178861) (lf 1098968476816900132) (lf 3154255887)) (node (lf 12684992677) (lf 819747494782369816) (lf 12684992677) (lf 12684992677)) (node (lf 63228026216531) (lf 981884780365283382) (lf 63228026216531) (lf 63228026216531)) (node (lf 7718199347) (lf 1098983324385181746) (lf 7718199347) (lf 7718199347))) (node (node (lf 2214797321) (lf 136352529055768) (lf 8117459198623085019178) (lf 2214797321)) (node (lf 7852171301) (lf 1135039055815114776) (lf 7852171301) (lf 7852171301)) (node (lf 138003542139083) (lf 127556167467103) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 990907379560972370) (lf 16980599027) (lf 16980599027))) (node (node (lf 2214830097) (lf 1008919577168183374) (lf 9003056040948131495986) (lf 2214830097)) (node (lf 33539064504349) (lf 1008898681950765096) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345474257) (lf 945837291984273428) (lf 141302345474257) (lf 141302345474257)) (node (lf 1056865) (lf 8117333079141820743688) (lf 1056865) (lf 1056865)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 9002812830075578630164) (lf 10134560903)) (node (lf 7046766601) (lf 1080963973643681808) (lf 7046766601) (lf 7046766601)) (node (lf 44535523139655) (lf 9298239972726016966702) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943787) (lf 1044940128319766570) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090458612408334) (lf 3187075) (lf 7748524313849688014884) (lf 10035389090458612408334)) (node (lf 3288719405) (lf 1135001672419213336) (lf 3288719405) (lf 3288719405)) (node (lf 6241820755) (lf 1008919572671742024) (lf 6241820755) (lf 6241820755)) (node (lf 66528305913909) (lf 122608163848252) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14698373275) (lf 1008900885470511148) (lf 936852081955274800) (lf 14698373275)) (node (lf 1107989974220161174) (lf 85766739230748) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398294557) (lf 860285394489851912) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 1098999263142862940) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1351843) (lf 3489857552) (lf 945859283089244220) (lf 1351843)) (node (lf 138551150198956) (lf 9298239969427482083368) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990887) (lf 122606552743972) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 7305757404690416893960) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605864921497911300) (lf 3440975) (lf 9002920916466635718676) (lf 79791760605864921497911300)) (node (lf 32438747488267) (lf 963886874261880848) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092566125265038) (lf 113254932742196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 122609103093808) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 107214061027344) (lf 9002956954059747770404) (lf 14161436819)) (node (lf 7583703057) (lf 136347495333912) (lf 7583703057) (lf 7583703057)) (node (lf 14832803989) (lf 1117024657037197384) (lf 14832803989) (lf 14832803989)) (node (lf 1135043461982863588) (lf 1044943978019749958) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 103914654638229) (lf 123158389325876) (lf 111057922768944) (lf 103914654638229)) (node (lf 8120606761) (lf 8265096193911231774748) (lf 8120606761) (lf 8120606761)) (node (lf 123709890977949) (lf 990866691188293640) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056863) (lf 7674512142180183867400) (lf 1056863) (lf 1056863))) (node (node (lf 1026915284316102818) (lf 954848888546885648) (lf 9002956972751445442630) (lf 1026915284316102818)) (node (lf 1630279) (lf 1008900880973856812) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 990896932388569124) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 909801898767892488) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 7453223277486374420500) (lf 1204359)) (node (lf 127004935774343) (lf 963864884028997648) (lf 990906274479308880) (lf 127004935774343)) (node (lf 7047094345) (lf 9150666019036560490540) (lf 7047094345) (lf 7047094345)) (node (lf 15503777959) (lf 1004413778718703654) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624369291) (lf 3440993) (lf 7674611236765148987428) (lf 13624369291)) (node (lf 59926672416811) (lf 85765396856856) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750363153) (lf 1008926169741606964) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419314385) (lf 891817741525762098) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 116558702747780) (lf 95668450738200) (lf 8560280133385698639910) (lf 116558702747780)) (node (lf 3557187605) (lf 1008919572671741976) (lf 3557187605) (lf 3557187605)) (node (lf 136354475983060) (lf 9150593986731289870426) (lf 136354475983060) (lf 136354475983060)) (node (lf 136905775554793) (lf 1098989372571549770) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1564833) (lf 1080971125435793466) (lf 9002857882564526833714) (lf 1564833)) (node (lf 138001260109979) (lf 92363808997416) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 801722103908155412) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 747672308155727880) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 936830091722620948) (lf 10000343173)) (node (lf 2751782921) (lf 100059182432272) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173196812426) (lf 7822257252446690033710) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905372803241) (lf 105014769352746) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301723143) (lf 3285391) (lf 8117369123332002562084) (lf 5301723143)) (node (lf 61026049810471) (lf 963862685005709336) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668838203410) (lf 9150539923744552026166) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16443662515) (lf 1004411581171810364) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107144219) (lf 107212853280796) (lf 936842188229836842) (lf 6107144219)) (node (lf 64325524299797) (lf 756690504137375772) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410684874907) (lf 666607518017028104) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 115461539594322) (lf 16846315739) (lf 16846315739))) (node (node (lf 270361) (lf 981902379597906006) (lf 8117459208518689669180) (lf 270361)) (node (lf 4094074909) (lf 7822347321140702724136) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 1004423673115541524) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 846751500763267080) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 8117414150532183326740) (lf 13355835527)) (node (lf 128104447385737) (lf 1135009369000722448) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858300615) (lf 981884780365135924) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126030764498567338) (lf 122606955888682) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3422724115) (lf 3416479) (lf 7674755351953225105444) (lf 3422724115)) (node (lf 62125695688745) (lf 954858784151683096) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135158293) (lf 1008922871206674504) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582258228) (lf 909835989198389318) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 33537319477269) (lf 100066497314868) (lf 103361341259824) (lf 33537319477269)) (node (lf 3691421737) (lf 1008892084880834588) (lf 3691421737) (lf 3691421737)) (node (lf 6510321749) (lf 891787499385962504) (lf 6510321749) (lf 6510321749)) (node (lf 139105067049149) (lf 127558314983528) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1351717) (lf 113254932348944) (lf 1044938474891575356) (lf 1351717)) (node (lf 1564859) (lf 783720897994670124) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1004406082002976804) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 8117414143935113560072) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92368171745412) (lf 3195219) (lf 9002947938064399990804) (lf 92368171745412)) (node (lf 90068884532266470469812234) (lf 981902372551442448) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223439) (lf 131948912115764) (lf 6510223439) (lf 6510223439)) (node (lf 16175194287) (lf 115461539381296) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190542357) (lf 107214597963792) (lf 1098968476817391652) (lf 46731190542357)) (node (lf 63225878470707) (lf 981884780365135896) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 8265105228598277226574) (lf 1761367) (lf 1761367)) (node (lf 1135043461982748884) (lf 122608834936902) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12684861589) (lf 136352529055796) (lf 1044949469739221040) (lf 12684861589)) (node (lf 991257) (lf 9298167905236374257692) (lf 991257) (lf 991257)) (node (lf 139103322218709) (lf 74774039224328) (lf 139103322218709) (lf 139103322218709)) (node (lf 974959) (lf 666607518889443336) (lf 974959) (lf 974959))) (node (node (lf 1368103) (lf 783718697226534928) (lf 1098987168515063878) (lf 1368103)) (node (lf 12027664488512367419398) (lf 819749695013699628) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16443580645) (lf 105014367191076) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 936823496532164616) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 8560280116893024223240) (lf 155653)) (node (lf 30239724199943) (lf 1008898681950502928) (lf 9002947967751213940810) (lf 30239724199943)) (node (lf 118211393151111) (lf 8043618180232095678508) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 1099000915631702052) (lf 7047274567) (lf 7047274567))) (node (node (lf 11275411588) (lf 3359063) (lf 9003001981259928535060) (lf 11275411588)) (node (lf 129205167038635) (lf 1008926169741606928) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523123217) (lf 1008919572671742004) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040714415) (lf 122610311200816) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980840616371656237074) (lf 116559171977232) (lf 891803990382477350) (lf 83418980840616371656237074)) (node (lf 102816619585683) (lf 954865381221548056) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577650899) (lf 8855401042256591503444) (lf 16577650899) (lf 16577650899)) (node (lf 16712130791) (lf 1004417079669555274) (lf 16712130791) (lf 16712130791))) (node (node (lf 270351) (lf 927848737836482614) (lf 1098993765584617520) (lf 270351)) (node (lf 32439015923739) (lf 8264916056523206393896) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927827197329564) (lf 860277698713649172) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105583) (lf 6567779555349635563528) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3391789) (lf 9002749779680795328532) (lf 1335443)) (node (lf 8486285992611741450374) (lf 819750793317302288) (lf 9003002015344788996178) (lf 8486285992611741450374)) (node (lf 1663051) (lf 95662343880750) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 1004418176765280294) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10470113412) (lf 3162467) (lf 891802890870849572) (lf 10470113412)) (node (lf 59926672416805) (lf 981870486713761816) (lf 59926672416805) (lf 59926672416805)) (node (lf 15034097870) (lf 1117015860944044084) (lf 15034097870) (lf 15034097870)) (node (lf 1153054011731804368) (lf 945860937054306354) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12282159239) (lf 10939334680) (lf 936842186350526506) (lf 12282159239)) (node (lf 29140480991253) (lf 1117009263874179096) (lf 29140480991253) (lf 29140480991253)) (node (lf 16644833492) (lf 9298240000213807661152) (lf 16644833492) (lf 16644833492)) (node (lf 16712114409) (lf 990906273606893648) (lf 16712114409) (lf 16712114409))) (node (node (lf 1237135) (lf 117660831105096) (lf 8117504239017405317170) (lf 1237135)) (node (lf 9224227824150619963546) (lf 1116985074618105896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600452128) (lf 1004411578487455764) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067569) (lf 7748380183268449107976) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1098959680723877908) (lf 1105927)) (node (lf 57727649128485) (lf 119852807651344) (lf 57727649128485) (lf 57727649128485)) (node (lf 893003) (lf 8855392014166615818286) (lf 893003) (lf 893003)) (node (lf 1117024664621465768) (lf 1004411579963850794) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13892706439) (lf 3539313) (lf 7674692301558441803812) (lf 13892706439)) (node (lf 131403384971431) (lf 783720896249823256) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 1135009369000837178) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 945860937725395004) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361547) (lf 954855490918711336) (lf 936846584397054000) (lf 10537361547)) (node (lf 30239992635415) (lf 774704901304713244) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 747672311309844488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 1099000918718709842) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15100813469) (lf 1080987066810892384) (lf 8560199080687033729084) (lf 15100813469)) (node (lf 68723570810909) (lf 9298113868637915480104) (lf 68723570810909) (lf 68723570810909)) (node (lf 13060808272824844976162) (lf 122605479493652) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3195139) (lf 990866690986606600) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3375433) (lf 8117459186528457113620) (lf 1122313)) (node (lf 127554691580040) (lf 131948912115728) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405532717255) (lf 102259413696564) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194605) (lf 122607492284464) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 3506559) (lf 9002920925262728740900) (lf 10403094675)) (node (lf 26941055115281) (lf 102258474123288) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832804051) (lf 1008923970718318664) (lf 14832804051) (lf 14832804051)) (node (lf 136905641320661) (lf 1004417079401119814) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478164998020239958042) (lf 113262784528436) (lf 1044943972181000240) (lf 10478164998020239958042)) (node (lf 991287) (lf 8264979100320919928860) (lf 991287) (lf 991287)) (node (lf 8389369941) (lf 936853734980976648) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606975708) (lf 134155384815724) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88255274414891845003001860) (lf 131948911722512) (lf 9002920943954426413126) (lf 88255274414891845003001860)) (node (lf 401441) (lf 9297942734051098345516) (lf 401441) (lf 401441)) (node (lf 1876069) (lf 909817291058266148) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 8117459179931387346952) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 9518673074317735018500) (lf 3260709) (lf 9003056017858387312648) (lf 9518673074317735018500)) (node (lf 88859811084653856798556166) (lf 783720896249823248) (lf 9002956974950468698186) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 1080958476085690412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577798375) (lf 860285396503117862) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171595) (lf 3391835) (lf 6936723459416915230756) (lf 1171595)) (node (lf 8633913991695816810658) (lf 1080987063388209168) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 6510223433) (lf 1008922871206674484) (lf 6510223433) (lf 6510223433)) (node (lf 62129722695761) (lf 7248535600) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108525670547) (lf 131952334995472) (lf 1098969576328527910) (lf 117108525670547)) (node (lf 837769598262853778) (lf 119852807815192) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577650839) (lf 9298167936022699835476) (lf 16577650839) (lf 16577650839)) (node (lf 16577880247) (lf 1004423676739420234) (lf 16577880247) (lf 16577880247))) (node (node (lf 778267) (lf 1008913531129298998) (lf 127550597431344) (lf 778267)) (node (lf 11585104750433446215706) (lf 783718697629237288) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1135030266232471708) (lf 747678908379611156) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056431) (lf 7674584199774221926408) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 9002758786880050085908) (lf 1409359877)) (node (lf 26940786663461) (lf 954858784151683088) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979639883) (lf 1008901980485484590) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205353373736) (lf 1044926379995160614) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11544002692) (lf 3178857) (lf 990882084149395492) (lf 11544002692)) (node (lf 103915460059301) (lf 774711497837576216) (lf 103915460059301) (lf 103915460059301)) (node (lf 16107962577) (lf 1135043453861691444) (lf 16107962577) (lf 16107962577)) (node (lf 7852679219) (lf 1044932977064927282) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910037) (lf 123158389325848) (lf 8560136020396645777450) (lf 1677910037)) (node (lf 4094074901) (lf 1080987063388209176) (lf 4094074901) (lf 4094074901)) (node (lf 104576584825608357357895706) (lf 105015306608690) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 114356457824336) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826959) (lf 131954482479176) (lf 9002956961756329164850) (lf 1826959)) (node (lf 4094124077) (lf 837761894499958824) (lf 4094124077) (lf 4094124077)) (node (lf 15101305041) (lf 936830092729516052) (lf 15101305041) (lf 15101305041)) (node (lf 1056889) (lf 9002758780282980319240) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 7748434233061047418900) (lf 4764803079)) (node (lf 3288670217) (lf 138546787024912) (lf 3288670217) (lf 3288670217)) (node (lf 893021) (lf 8855446057362144362542) (lf 893021) (lf 893021)) (node (lf 7315742763) (lf 945860936517435434) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035244966473436872712) (lf 3342709) (lf 9002857874867945439268) (lf 10035244966473436872712)) (node (lf 1071961176664260750) (lf 1008900880973791256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206032956583854226) (lf 9298239979323086733370) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867109) (lf 1044940129527726140) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14698111123) (lf 94568939159596) (lf 1098976173398310960) (lf 14698111123)) (node (lf 135801968320663) (lf 9297942725255005323292) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555817045) (lf 105012487651336) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 120953527591004) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 319523) (lf 92361661284368) (lf 936852083834486844) (lf 319523)) (node (lf 139100906021021) (lf 9150593959243499175976) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876163) (lf 1004393987374891044) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 6936777487219280986120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 8117477200926966628372) (lf 40133852274697)) (node (lf 58827026571307) (lf 963883575726948368) (lf 58827026571307) (lf 58827026571307)) (node (lf 8781650092566125297862) (lf 1080966172666970164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 122608834625584) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 92369915805712) (lf 9002947946860493013028) (lf 14161207443)) (node (lf 3288670225) (lf 119852807651352) (lf 3288670225) (lf 3288670225)) (node (lf 121510330785941) (lf 1080983764853276744) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641205973) (lf 990900782491205702) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12684861595) (lf 119857706909748) (lf 945866977925742640) (lf 12684861595)) (node (lf 434201) (lf 1080949679992668188) (lf 434201) (lf 434201)) (node (lf 105181121531399715726983196) (lf 945830694914506760) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1139548161054572732) (lf 6567707497755597504520) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 125905424130181) (lf 783712100156669968) (lf 9002947965552190685254) (lf 125905424130181)) (node (lf 1728707) (lf 927836086473228332) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 945860936114782244) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 7674755336560062316552) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 6567779561946705330196) (lf 1335429)) (node (lf 127005338443943) (lf 94562832187408) (lf 1098989367538319434) (lf 127005338443943)) (node (lf 7047028807) (lf 8855392013067104190508) (lf 7047028807) (lf 7047028807)) (node (lf 16040911015) (lf 891803992060379174) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3318163) (lf 765702099828031524) (lf 11476787339)) (node (lf 1417261) (lf 756690501989793816) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 1008923970718318644) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991998988336) (lf 134155384815664) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 116558702747794) (lf 107213658325016) (lf 846767996659007526) (lf 116558702747794)) (node (lf 8929061901273685835922) (lf 138546787188760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711868629) (lf 8855446079352376918102) (lf 16711868629) (lf 16711868629)) (node (lf 9150697582724241866934) (lf 111063493083210) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319067) (lf 927848738104918074) (lf 8117414167024857743410) (lf 1319067)) (node (lf 138001394393259) (lf 8855220874082240544808) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 81370236190740) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 738665112927502344) (lf 2023647) (lf 2023647)))) (node (node (node (lf 172037) (lf 3178809) (lf 801722100888240148) (lf 172037)) (node (lf 3288670247) (lf 1080959575597105168) (lf 3288670247) (lf 3288670247)) (node (lf 1053962173398212802) (lf 7822239238048180518958) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803301) (lf 122606687453222) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301739535) (lf 3244397) (lf 6936777502612443775012) (lf 5301739535)) (node (lf 103365704237220) (lf 92363808899096) (lf 103365704237220) (lf 103365704237220)) (node (lf 12470512453668972429395) (lf 1116992771199664182) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16577896691) (lf 1099000916571226162) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330320810210796666888) (lf 89620667072540) (lf 8560181056392919564330) (lf 10330320810210796666888)) (node (lf 7852171285) (lf 1135043453861691416) (lf 7852171285) (lf 7852171285)) (node (lf 121510733373595) (lf 12818677855) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 990907373118521426) (lf 16980599019) (lf 16980599019))) (node (node (lf 270365) (lf 1080977171206242382) (lf 1098976173398786098) (lf 270365)) (node (lf 68723570860085) (lf 1080956277062434856) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821457) (lf 1004418175557320724) (lf 17248821457) (lf 17248821457)) (node (lf 17249050873) (lf 8560054936911655288840) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 7305757411287486660628) (lf 11208302727)) (node (lf 92919941079177) (lf 1116992771199516688) (lf 92919941079177) (lf 92919941079177)) (node (lf 100948774286038799349235726) (lf 837769590141796404) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250187) (lf 1044928579018416170) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 8117459195324550135844) (lf 82209907429036952849072136)) (node (lf 26941189365777) (lf 95661001654296) (lf 26941189365777) (lf 26941189365777)) (node (lf 51132995624981) (lf 1080977167783411784) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329169461) (lf 1098983325056270396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8043618171440365453450) (lf 95668450787374) (lf 945859281344233520) (lf 8043618171440365453450)) (node (lf 1107989974220062870) (lf 927827290380206108) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389369947) (lf 801715506838388744) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792886373586534460) (lf 1099000919389798492) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368227) (lf 100059182202896) (lf 8560280145480326545468) (lf 1368227)) (node (lf 138551150198940) (lf 783720896652492844) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892547) (lf 860285396368900132) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 7453331357280361742344) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 8117504222524730900500) (lf 79791760605869319544422404)) (node (lf 58827831894059) (lf 1080980466318344208) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 116553870278708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 114362027737136) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 10939170832) (lf 990882085223497764) (lf 7748434236364146507923)) (node (lf 1466419) (lf 138546787024920) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 7896161339924160348238) (lf 16443416725) (lf 16443416725)) (node (lf 1135043461982863572) (lf 1044943972181205062) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12684894365) (lf 131952334995508) (lf 1098989367538040880) (lf 12684894365)) (node (lf 8120606745) (lf 8855392004271011168284) (lf 8120606745) (lf 8120606745)) (node (lf 139103053766869) (lf 1044940126038065160) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 7748299118475156291592) (lf 1007735) (lf 1007735))) (node (node (lf 8412490009117514285188) (lf 1080949679992307728) (lf 990900776921169990) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 1080958476085526572) (lf 47834058006599) (lf 47834058006599)) (node (lf 958565) (lf 990882084351082532) (lf 958565) (lf 958565)) (node (lf 3375389) (lf 9002920909869565952008) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 7674584206371291693076) (lf 1335431)) (node (lf 100617059360903) (lf 1080958476085461008) (lf 9003002014245277368400) (lf 100617059360903)) (node (lf 5436416009) (lf 9298239971626505338924) (lf 5436416009) (lf 5436416009)) (node (lf 9076870068535266164902) (lf 936839988334166054) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3473761) (lf 8117333094534983532580) (lf 13624500363)) (node (lf 33538124898341) (lf 837755296490422296) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843385361) (lf 1080983764853276724) (lf 62127843385361) (lf 62127843385361)) (node (lf 1153054011731804368) (lf 1004411580500721714) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1237015) (lf 107214061027352) (lf 1044926380263669798) (lf 1237015)) (node (lf 7852171315) (lf 1080977167783411736) (lf 7852171315) (lf 7852171315)) (node (lf 15034138836) (lf 9298167939321234718810) (lf 15034138836) (lf 15034138836)) (node (lf 16712130805) (lf 1098989367538212938) (lf 16712130805) (lf 16712130805))) (node (node (lf 1269911) (lf 113260637044808) (lf 891810590002561074) (lf 1269911)) (node (lf 138001260044443) (lf 954855485616848936) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 860290892853379092) (lf 1827031) (lf 1827031)) (node (lf 1827007) (lf 6936723444023752441864) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 945837291111579668) (lf 11074084997)) (node (lf 7046766631) (lf 102258474123280) (lf 7046766631) (lf 7046766631)) (node (lf 8634058124478159274122) (lf 8855274920576303972398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465828) (lf 860285396771553322) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301985295) (lf 3375473) (lf 801730900873592868) (lf 5301985295)) (node (lf 11142049619144025096206) (lf 1008898681950502936) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 12470512453668972421138) (lf 9298113876334496874550) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16577880275) (lf 909832140706365500) (lf 16577880275) (lf 16577880275))) (node (node (lf 6107127827) (lf 783718705078321192) (lf 990885383758381098) (lf 6107127827)) (node (lf 64324987297813) (lf 7822176177757792567324) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855771) (lf 1004384089891045384) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 115455969452114) (lf 16846315707) (lf 16846315707))) (node (node (lf 6509830169) (lf 1008923975214694486) (lf 8560181066288524214332) (lf 6509830169)) (node (lf 8389107765) (lf 8265069178910537269288) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 1044940126843371540) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 891787497708060680) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 8560136008302017871892) (lf 11208417415)) (node (lf 92919873962120) (lf 113254932742160) (lf 92919873962120) (lf 92919873962120)) (node (lf 131405666967755) (lf 1008906378532012084) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584194667) (lf 1098983323848310826) (lf 7584194667) (lf 7584194667))) (node (node (lf 5570207763) (lf 3506557) (lf 7748542328248197529636) (lf 5570207763)) (node (lf 3288719377) (lf 1080959575597105176) (lf 3288719377) (lf 3288719377)) (node (lf 7852499029) (lf 1080980466318344264) (lf 7852499029) (lf 7852499029)) (node (lf 112434528969722038816768052) (lf 909835982755938374) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 51131384569877) (lf 107214597963828) (lf 1098981670956531760) (lf 51131384569877)) (node (lf 3691421721) (lf 1080949679992504348) (lf 3691421721) (lf 3691421721)) (node (lf 53332555767837) (lf 1004411577682149384) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 1099005865245966440) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 55528357437477) (lf 116553869885456) (lf 9003056046445689634876) (lf 55528357437477)) (node (lf 1564855) (lf 7822203208151649861676) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 891817740586237988) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 8560136001704948105224) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9195012228) (lf 3227987) (lf 8117513229723985657876) (lf 9195012228)) (node (lf 102816082665643) (lf 1008923970718318608) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965263) (lf 136347495497780) (lf 7583965263) (lf 7583965263)) (node (lf 16040943823) (lf 115455096930352) (lf 16040943823) (lf 16040943823))) (node (node (lf 46732801155093) (lf 107214866432016) (lf 765703199339659302) (lf 46732801155093)) (node (lf 92484965266054652776169490) (lf 1008906378532012056) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12617996332616565440534) (lf 9150566958536455831630) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 1098987173548294214) (lf 2023543) (lf 2023543))) (node (node (lf 14832345237) (lf 138549404860468) (lf 114356457701424) (lf 14832345237)) (node (lf 11511308763640348606488) (lf 9298239962830412316700) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 123709890928797) (lf 122604674187272) (lf 123709890928797) (lf 123709890928797)) (node (lf 909407) (lf 9002677715489687502856) (lf 909407) (lf 909407))) (node (node (lf 30239724216359) (lf 92362466721808) (lf 7748569370736682729546) (lf 30239724216359)) (node (lf 12027736546106405347334) (lf 7822239236948668891180) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15638241445) (lf 90167202013220) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 9002947931467330224136) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 990866692060708872) (lf 90119)) (node (lf 56628540203047) (lf 1080956277062172688) (lf 8117513259410799607882) (lf 56628540203047)) (node (lf 127007486173319) (lf 8264979109117012951084) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047274535) (lf 1004396186532397094) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3424599) (lf 9003056024455457079316) (lf 1138699)) (node (lf 129204227498123) (lf 1080983764853276688) (lf 129204227498123) (lf 129204227498123)) (node (lf 62128917192783) (lf 1080977167783411764) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 127556167467056) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980840614172431630340) (lf 117658683621392) (lf 936839987327270950) (lf 83418980840614172431630340)) (node (lf 133603213631667) (lf 1135009369000722456) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134423) (lf 8265123246295321624660) (lf 14430134423) (lf 14430134423)) (node (lf 16712130775) (lf 945866978798223434) (lf 16712130775) (lf 16712130775))) (node (node (lf 778273) (lf 963877534855512118) (lf 1044956066809086000) (lf 778273)) (node (lf 67623924949035) (lf 8855211866882985787432) (lf 67623924949035) (lf 67623924949035)) (node (lf 9298167940976811344028) (lf 738671709124853780) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105567) (lf 6936714436824497684488) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3359023) (lf 747678905225494548) (lf 1597587)) (node (lf 8486322021408760414342) (lf 837765192095219728) (lf 1098993765584830546) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 927837185984856110) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205487820840) (lf 990883183862710310) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11543855236) (lf 3195235) (lf 909817289648767012) (lf 11543855236)) (node (lf 59927477755949) (lf 1008892084880637976) (lf 59927477755949) (lf 59927477755949)) (node (lf 16107839694) (lf 1135030259721961524) (lf 16107839694) (lf 16107839694)) (node (lf 140753663492304) (lf 990896933328093234) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 14429642887) (lf 13086818328) (lf 990885382684278826) (lf 14429642887)) (node (lf 64324987412517) (lf 1135023662652096536) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 9298276029010826690656) (lf 1794139) (lf 1794139)) (node (lf 17249018089) (lf 1044949475577888848) (lf 17249018089) (lf 17249018089))) (node (node (lf 1564823) (lf 119859854393416) (lf 936846586276347954) (lf 1564823)) (node (lf 9224227823600260169882) (lf 1134999473396023336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 909832138022010900) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 8117315064743311228936) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 6936777493816350752788) (lf 1006706695)) (node (lf 2751766537) (lf 123151745187856) (lf 2751766537) (lf 2751766537)) (node (lf 7315628107) (lf 9150539919346505515054) (lf 7315628107) (lf 7315628107)) (node (lf 1117024664621449384) (lf 909832139498405930) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13892968591) (lf 3178869) (lf 8117414159328276348964) (lf 13892968591)) (node (lf 131403384938639) (lf 94561490010136) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056162730178) (lf 8265096210403906191418) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 990896933999181884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550643867) (lf 1008898686447255592) (lf 945853783786012720) (lf 12550643867)) (node (lf 65424633258023) (lf 6862963500321660567580) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 1004393985495842824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1044956072647655516) (lf 2072701) (lf 2072701))) (node (node (lf 15033704604) (lf 1117015863829921888) (lf 909830486070214716) (lf 15033704604)) (node (lf 95509714816837451367415836) (lf 8265123222106065813544) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892581) (lf 1098983322371915796) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 1044909887320358920) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271623) (lf 3162443) (lf 891794097328144404) (lf 13745036271623)) (node (lf 127554691563656) (lf 136347495497744) (lf 127554691563656) (lf 127554691563656)) (node (lf 113813078204559) (lf 954865381221548084) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389500973) (lf 105015977410608) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013707411) (lf 13086654499) (lf 8117504231320823922724) (lf 12013707411)) (node (lf 3288702993) (lf 4832264216) (lf 3288702993) (lf 3288702993)) (node (lf 16443416787) (lf 1117010363385823304) (lf 16443416787) (lf 16443416787)) (node (lf 139104664576213) (lf 945864786217418822) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537361557) (lf 116561319460916) (lf 108858899480624) (lf 10537361557)) (node (lf 3691323417) (lf 9297996768450533867548) (lf 3691323417) (lf 3691323417)) (node (lf 6241820701) (lf 936823495659749384) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606975676) (lf 6051198663690790535176) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88255274414894044026257412) (lf 136347495104528) (lf 8117504250012521594950) (lf 88255274414894044026257412)) (node (lf 1441222253529661472) (lf 819749693805723692) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7315726437) (lf 936853736860024868) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 8560181037701221892104) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1098953083654602760) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 94561490010128) (lf 8560280153176907939914) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 1116987273641525292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1004400584578973734) (lf 15638257863) (lf 15638257863))) (node (node (lf 1269899) (lf 3473755) (lf 7674593222366639472676) (lf 1269899)) (node (lf 8633859947400709554314) (lf 1135030259721961488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965257) (lf 1080980466318344244) (lf 7583965257) (lf 7583965257)) (node (lf 62129722695729) (lf 14966161456) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108525670533) (lf 136350381572112) (lf 8560090982201348735014) (lf 117108525670533)) (node (lf 1089973376620322978) (lf 123151745351704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116164807) (lf 8265123247394833252438) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 1044946177043005514) (lf 16577781975) (lf 16577781975))) (node (node (lf 188431) (lf 1080963977066709046) (lf 134148204101680) (lf 188431)) (node (lf 103916399648923) (lf 783718698971414568) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 1004393986301149204) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 7748371176069194350600) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 6936741465019331723284) (lf 2483101701)) (node (lf 2751782949) (lf 963865983540641808) (lf 2751782949) (lf 2751782949)) (node (lf 12175328519692063694858) (lf 1080959575597154350) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136905372803303) (lf 1044957720237375526) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3211625) (lf 1044925280483147812) (lf 1171471)) (node (lf 11611234469) (lf 783718697226534936) (lf 11611234469) (lf 11611234469)) (node (lf 50033618231379) (lf 7822257256844736544822) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896947) (lf 105015306715186) (lf 7986896947) (lf 7986896947))) (node (node (lf 1677910025) (lf 131952334995480) (lf 846770195682263082) (lf 1677910025)) (node (lf 7852236853) (lf 1117015860944044056) (lf 7852236853) (lf 7852236853)) (node (lf 121510733439179) (lf 105015977697340) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 1098992666073096272) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627507527822) (lf 138549404860488) (lf 990889781804892210) (lf 8191210140627507527822)) (node (lf 4094124061) (lf 927833887450136616) (lf 4094124061) (lf 4094124061)) (node (lf 17248821469) (lf 1004417076045676564) (lf 17248821469) (lf 17248821469)) (node (lf 8657969249) (lf 765686706665242632) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 8560090972305744085012) (lf 4765048839)) (node (lf 7046832169) (lf 100060390408208) (lf 7046832169) (lf 7046832169)) (node (lf 1495254456089575498) (lf 9298167915131978907694) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 7181262891) (lf 945849386612178986) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389081661512728584) (lf 3252619) (lf 7453376408669798318116) (lf 10035389081661512728584)) (node (lf 1071961176664227982) (lf 1080958476085461016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 954876376337989704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 105015977803836) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550627467) (lf 107213926858796) (lf 891816085010481200) (lf 12550627467)) (node (lf 855784546461073558) (lf 819740897712701468) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321755) (lf 74773166424072) (lf 6510321755) (lf 6510321755)) (node (lf 68726792364093) (lf 122610311331932) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 352291) (lf 94560952975376) (lf 9002947960054632546364) (lf 352291)) (node (lf 139100905906333) (lf 9298167911833444024360) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876131) (lf 860280998322323492) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 801715507710803976) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 8560199058696801173524) (lf 40134926016521)) (node (lf 32438613270539) (lf 1008919572671741968) (lf 32438613270539) (lf 32438613270539)) (node (lf 8191291231262545068174) (lf 1116994970222805044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 111063492804656) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 94568939094032) (lf 8117513238520078680100) (lf 12013756563)) (node (lf 7583703081) (lf 123151745187864) (lf 7583703081) (lf 7583703081)) (node (lf 134704470319253) (lf 1117012562409111624) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 990900776048754758) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14832345243) (lf 119859854393396) (lf 990902974870536240) (lf 14832345243)) (node (lf 991285) (lf 7822347314543632957468) (lf 991285) (lf 991285)) (node (lf 123709890978005) (lf 1004418174752014344) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153060609204125884) (lf 6936642379230459625480) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 125905692565637) (lf 85765396856848) (lf 8117513257211776352326) (lf 125905692565637)) (node (lf 696393) (lf 954857684640104492) (lf 696393) (lf 696393)) (node (lf 7852630117) (lf 945846088077295652) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 7748542312855034740744) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 6936714443421567451156) (lf 1597573)) (node (lf 100616656707719) (lf 927836086473162768) (lf 8117513262709334491216) (lf 100616656707719)) (node (lf 4899528713) (lf 8265105209906579554348) (lf 4899528713) (lf 4899528713)) (node (lf 16577781959) (lf 1004411579695415334) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3375457) (lf 6936741473815424745508) (lf 13624270987)) (node (lf 26941055131685) (lf 774704900767711256) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965201) (lf 1080981565829988404) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991730552880) (lf 860290894866645042) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 116558232961156) (lf 94568939094040) (lf 8560226090190170095654) (lf 116558232961156)) (node (lf 4094074931) (lf 954876376337989656) (lf 4094074931) (lf 4094074931)) (node (lf 16711950551) (lf 9298167937122211463254) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 111057922941002) (lf 2039929) (lf 2039929))) (node (node (lf 1319063) (lf 1008908582051905594) (lf 8560136024794692288562) (lf 1319063)) (node (lf 102816351084699) (lf 819747494782468136) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 122605479002132) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 9002749773083725561864) (lf 2023615) (lf 2023615)))) (node (node (node (lf 303109) (lf 3211577) (lf 846758097833033748) (lf 303109)) (node (lf 26940786663433) (lf 1116988373152940048) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982089117834) (lf 8855256906177794457646) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132506789388457) (lf 1098983323579875366) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3154239499) (lf 3260781) (lf 7305712384087305895972) (lf 3154239499)) (node (lf 1433647) (lf 927833887449874456) (lf 1433647) (lf 1433647)) (node (lf 12470404365078758055954) (lf 8265069186607118663734) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16846332147) (lf 891817742196850748) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269787) (lf 107212853116956) (lf 909820590465564714) (lf 1269787)) (node (lf 33538661720085) (lf 756690502795198492) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139035) (lf 134153237332063) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599003) (lf 1044950575089516626) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509830173) (lf 1008922875703066708) (lf 7674737350748855124028) (lf 6509830173)) (node (lf 68723570860061) (lf 1116985074618269736) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101206689) (lf 990896931314827284) (lf 15101206689) (lf 15101206689)) (node (lf 17249050865) (lf 765686710691774472) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 7453331363877431509012) (lf 13355786375)) (node (lf 128104447402149) (lf 954865381221548048) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465358) (lf 100060390408244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 105014769844266) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090458612408328) (lf 3375485) (lf 891802893421166628) (lf 10035389090458612408328)) (node (lf 3288719401) (lf 837765192095219736) (lf 3288719401) (lf 3288719401)) (node (lf 7852433491) (lf 963886874261880904) (lf 7852433491) (lf 7852433491)) (node (lf 112434676557187077582389332) (lf 1098981670956818492) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1286173) (lf 107214061076526) (lf 990895278289027120) (lf 1286173)) (node (lf 9076653868811560468630) (lf 954848888547082268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 860290892048072712) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 127556167499880) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1400995) (lf 102258473893904) (lf 990895279363031100) (lf 1400995)) (node (lf 1135011022429847708) (lf 6715398563727063498796) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892515) (lf 1004400584444756004) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 7674692286165279014920) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014209030) (lf 3490127) (lf 8560226080294565445652) (lf 79791760605869320014209030)) (node (lf 90068884532267570048622626) (lf 1117009263874179088) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1712209) (lf 119852807815220) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 114355585286192) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 13086654480) (lf 9003001990056021557284) (lf 1220629)) (node (lf 32439284441139) (lf 100060390408216) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206549) (lf 8265096221399022469198) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117027414004498644) (lf 108864469827654) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14832378013) (lf 131954482479156) (lf 945870276460675120) (lf 14832378013)) (node (lf 335897) (lf 9298113862040845713436) (lf 335897) (lf 335897)) (node (lf 121510733455517) (lf 1044909887320743944) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007727) (lf 8117233999950018412552) (lf 1007727) (lf 1007727))) (node (node (lf 1026913085091496068) (lf 1134992876326060048) (lf 9003002008747719229510) (lf 1026913085091496068)) (node (lf 56630687899719) (lf 1116987273641361452) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852564517) (lf 1044940127917113380) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 8117504215927661133832) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 7748371182666264117268) (lf 1597575)) (node (lf 127005875364007) (lf 1116987273641295888) (lf 9003056057440805912656) (lf 127005875364007)) (node (lf 7047028745) (lf 9298276000423524368428) (lf 7047028745) (lf 7047028745)) (node (lf 1908841) (lf 1004417077253636134) (lf 1908841) (lf 1908841))) (node (node (lf 11611119755) (lf 3490145) (lf 765702103854563364) (lf 11611119755)) (node (lf 59926403964965) (lf 85766739034136) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192721) (lf 1117012562409111604) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 909832140035276850) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5838675991) (lf 10939170840) (lf 9003056034351061729318) (lf 5838675991)) (node (lf 33538661834789) (lf 981901273039798296) (lf 33538661834789) (lf 33538661834789)) (node (lf 136354475983060) (lf 9150666044325327929434) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130793) (lf 945870283775557712) (lf 16712130793) (lf 16712130793))) (node (node (lf 1269903) (lf 113262784528456) (lf 9002902918560800620594) (lf 1269903)) (node (lf 7010609527555859234970) (lf 963862685005807656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 1004406080929234964) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 7305658325498614562824) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1220741) (lf 3506491) (lf 990873288056373268) (lf 1220741)) (node (lf 57727112241161) (lf 4832264208) (lf 57727112241161) (lf 57727112241161)) (node (lf 663627) (lf 9297996778346138517550) (lf 663627) (lf 663627)) (node (lf 9150666052579048063144) (lf 860290894329774122) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745222795) (lf 3457393) (lf 9002812838871671652388) (lf 11745222795)) (node (lf 11142328842871013457934) (lf 1080956277062172696) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 120410953392339) (lf 8265123229802647207990) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 909830485197799484) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107127819) (lf 92369915904040) (lf 1044928579286925354) (lf 6107127819)) (node (lf 1499191) (lf 8043537106642709839900) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 860277697908342792) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 122609640243282) (lf 16846250203) (lf 16846250203))) (node (node (lf 270353) (lf 1008923977362178134) (lf 891816087560699964) (lf 270353)) (node (lf 4094009373) (lf 8855364989270316662824) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 1044916484390510612) (lf 876647) (lf 876647)) (node (lf 17248952545) (lf 909801896485978120) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 846758101054357524) (lf 13355901063)) (node (lf 127554691580068) (lf 116553870278672) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912858300559) (lf 1080963973643681844) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501035) (lf 1098971775352168490) (lf 8389501035) (lf 8389501035))) (node (node (lf 3422740499) (lf 3539325) (lf 8117477209723059650596) (lf 3422740499)) (node (lf 7583703087) (lf 1116988373152940056) (lf 7583703087) (lf 7583703087)) (node (lf 6241820693) (lf 1117009263874179144) (lf 6241820693) (lf 6241820693)) (node (lf 112434676543674628493180980) (lf 1004413780866187334) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10478020867438799962132) (lf 102265520603188) (lf 936857579513495600) (lf 10478020867438799962132)) (node (lf 8120623157) (lf 1116978477548339228) (lf 8120623157) (lf 8120623157)) (node (lf 8389402717) (lf 909832137216704520) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719037) (lf 1099005860212703327) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88253503491431971867082756) (lf 117653515730960) (lf 1098981670956924988) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 8264925065921484406828) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 891802892548751396) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 846751503984590856) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92368171745412) (lf 3277139) (lf 945837292856688660) (lf 92368171745412)) (node (lf 96218878664843) (lf 1080981565829988368) (lf 96218878664843) (lf 96218878664843)) (node (lf 5436465169) (lf 138546787188788) (lf 5436465169) (lf 5436465169)) (node (lf 16040943791) (lf 122609640030256) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801187861) (lf 10939334672) (lf 8560054953404329705510) (lf 46732801187861)) (node (lf 92487031319406406334308386) (lf 1080963973643681816) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104422856248672278) (lf 9150593980134220103758) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 1098987168514957382) (lf 8121147479) (lf 8121147479))) (node (node (lf 121508719730837) (lf 138551552344116) (lf 1098992666072973360) (lf 121508719730837)) (node (lf 1531963) (lf 6420241649148895789096) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 1098983321566609416) (lf 139103322218653) (lf 139103322218653)) (node (lf 14093889000144529899614) (lf 6125057697579801018376) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 56628003282983) (lf 92363808899088) (lf 8117504252211544850506) (lf 56628003282983)) (node (lf 12027736550504451858438) (lf 8855256905078282829868) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16443547813) (lf 122606553235492) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 8117513223126915891208) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 9003001974662858768392) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1116985074618007568) (lf 8560235117180634153034) (lf 88858040197222780681601030)) (node (lf 1035945575865442498) (lf 9297996777246626889772) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6912794663) (lf 105014500917286) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885902347) (lf 3490135) (lf 1098959680724369428) (lf 2885902347)) (node (lf 102816082649227) (lf 1117012562409111568) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412305) (lf 1117005965339246644) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 127550328922160) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840616371454885892) (lf 117660831105040) (lf 1044926379994775590) (lf 83418980840616371454885892)) (node (lf 133602945163411) (lf 116553870278680) (lf 133602945163411) (lf 133602945163411)) (node (lf 16577650887) (lf 9150566961834990714964) (lf 16577650887) (lf 16577650887)) (node (lf 16712130743) (lf 990902981514461258) (lf 16712130743) (lf 16712130743))) (node (node (lf 221207) (lf 981891933365026870) (lf 120953527566384) (lf 221207)) (node (lf 11584825526706189451290) (lf 9150359772062875484200) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1135030266232520860) (lf 1004392886789505044) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105535) (lf 7305649318299359805448) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 6936723450620822208532) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 95662343831568) (lf 1098999263142969436) (lf 8486322024707295297670)) (node (lf 7181295691) (lf 954858784151732270) (lf 7181295691) (lf 7181295691)) (node (lf 108807456308923179341512744) (lf 1004423674323501094) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11544002698) (lf 3309923) (lf 936838887815643172) (lf 11544002698)) (node (lf 59927477723173) (lf 1080949679992307736) (lf 59927477723173) (lf 59927477723173)) (node (lf 131956429430990) (lf 1117024657037197364) (lf 131956429430990) (lf 131956429430990)) (node (lf 1990771) (lf 990889780932476978) (lf 1990771) (lf 1990771))) (node (node (lf 14429905047) (lf 113262784528408) (lf 93465736511530) (lf 14429905047)) (node (lf 64324987412501) (lf 1008923970718318616) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 9298276037806919712880) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 1044949469739343952) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1826967) (lf 123156241842248) (lf 9002947954557074407474) (lf 1826967)) (node (lf 1548349) (lf 819747495990444072) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 909808494965243924) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056893) (lf 8560036922513145774088) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 7305712375291212873748) (lf 1543577607)) (node (lf 7046766629) (lf 131948911951888) (lf 7046766629) (lf 7046766629)) (node (lf 761937) (lf 8855401021365870575662) (lf 761937) (lf 761937)) (node (lf 1925227) (lf 909820589593149482) (lf 1925227) (lf 1925227))) (node (node (lf 927837190347636870) (lf 3277173) (lf 8560136017098110894116) (lf 927837190347636870)) (node (lf 855780147877691534) (lf 819749693805658136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8043744303020015894674) (lf 9298113878533520130106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 990895278490615868) (lf 2007157) (lf 2007157))) (node (node (lf 14698127515) (lf 1080956280485314600) (lf 990889780730806320) (lf 14698127515)) (node (lf 100617327796375) (lf 783712100559470620) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 860280996443275272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 1044956066809110620) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1335331) (lf 1135030262339436640) (lf 8117504244514963456060) (lf 1335331)) (node (lf 103916399599773) (lf 8855419032465845207080) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925349) (lf 1099000914557960212) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 74774038839304) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 9002902902068126203924) (lf 13745036271621)) (node (lf 1400875) (lf 138546787188752) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 981886979388424244) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824881924623630630956) (lf 108864469516336) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161191059) (lf 10938941456) (lf 8560226089090658467876) (lf 14161191059)) (node (lf 7583703085) (lf 113254932578328) (lf 7583703085) (lf 7583703085)) (node (lf 14295916693) (lf 1135024762163740744) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028069) (lf 945864779774967878) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 103914386186389) (lf 117658683621428) (lf 1098987168514752560) (lf 103914386186389)) (node (lf 8120623129) (lf 954848888547246108) (lf 8120623129) (lf 8120623129)) (node (lf 68725718556701) (lf 1004417075240370184) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345000124) (lf 6124985639985762959368) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 95119098552453) (lf 138546786795536) (lf 8560226107782356140102) (lf 95119098552453)) (node (lf 1630403) (lf 837764092583641132) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 936838888822538276) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 891787500258377736) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 6272631656766815633428) (lf 1138821)) (node (lf 100617059377319) (lf 819749693805658128) (lf 9003002010946742485066) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 8265069181109560524844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 860290894061338662) (lf 15638257831) (lf 15638257831))) (node (node (lf 1400971) (lf 3490139) (lf 8560036937906308562980) (lf 1400971)) (node (lf 8633913990596238000266) (lf 1117024657037197328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436416017) (lf 1117009263874179124) (lf 5436416017) (lf 5436416017)) (node (lf 62129722499121) (lf 134153237332016) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 85771907383428) (lf 138549404860432) (lf 9002812839971183280166) (lf 85771907383428)) (node (lf 1089971177395601554) (lf 131948912115736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 8855419057754612645974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 1044946171204460618) (lf 16577781943) (lf 16577781943))) (node (node (lf 778255) (lf 107214866546746) (lf 7674692309255023198258) (lf 778255)) (node (lf 138001394393267) (lf 7600842277067709333544) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 860280997248581652) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 8117306057544056471560) (lf 2056383) (lf 2056383)))) (node (node (node (lf 73733) (lf 3309875) (lf 765693307761541140) (lf 73733)) (node (lf 22542605918217) (lf 981880382318559248) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 1116988373152989230) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789404841) (lf 105014501408806) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1140973579) (lf 3309929) (lf 90167201628196) (lf 1140973579)) (node (lf 12684992683) (lf 92362466721816) (lf 12684992683) (lf 12684992683)) (node (lf 63227757764691) (lf 954863182198407222) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255332403) (lf 122607492759602) (lf 8255332403) (lf 8255332403))) (node (node (lf 1677893641) (lf 131954482479128) (lf 9002857878166480322602) (lf 1677893641)) (node (lf 3557072917) (lf 1117024657037197336) (lf 3557072917) (lf 3557072917)) (node (lf 138003542139091) (lf 115461539487826) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 1099000918584492112) (lf 8255135803) (lf 8255135803))) (node (node (lf 2214830105) (lf 963883583041880142) (lf 9003001997752602951730) (lf 2214830105)) (node (lf 8389107771) (lf 963862685005971496) (lf 8389107771) (lf 8389107771)) (node (lf 15101304993) (lf 945860935041040404) (lf 15101304993) (lf 15101304993)) (node (lf 1056881) (lf 7305676339897124077576) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 801722104780570644) (lf 9597689991)) (node (lf 57727649128457) (lf 954863182198259728) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 9150666020136072118318) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 990896932791222314) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750792) (lf 3449251) (lf 7674737337554715590692) (lf 10035389090457605750792)) (node (lf 8781505959233624260750) (lf 1116987273641295896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 963883575726948424) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 103361341546556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14698111115) (lf 837764099630121004) (lf 909830483788398640) (lf 14698111115)) (node (lf 1107989974220161190) (lf 837755296490618908) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332555816989) (lf 122604673695752) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 1098999268176199772) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 417827) (lf 95660598820880) (lf 8560235109484052758588) (lf 417827)) (node (lf 103916332482716) (lf 9150666016837537234984) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925351) (lf 105014366699556) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 9002812823478508863496) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926082057) (lf 3408207) (lf 909808495837659156) (lf 40134926082057)) (node (lf 58827831877675) (lf 1080977167783411728) (lf 58827831877675) (lf 58827831877675)) (node (lf 8781650092566125297806) (lf 1135009369000722484) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927727) (lf 111057050353712) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 107213926793232) (lf 945846088949710884) (lf 14161240211)) (node (lf 62125695639569) (lf 131948911951896) (lf 62125695639569) (lf 62125695639569)) (node (lf 16443482325) (lf 1080987063388209224) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040563618513108) (lf 1004423676470984774) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10805813397) (lf 123156241842228) (lf 1044946171204288560) (lf 10805813397)) (node (lf 3557105689) (lf 8043735265026314502172) (lf 3557105689) (lf 3557105689)) (node (lf 139103322218715) (lf 990896930509520904) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 7453151213295266594824) (lf 1056879) (lf 1056879))) (node (node (lf 774711505958748292) (lf 85766739034128) (lf 945864780647383110) (lf 774711505958748292)) (node (lf 1459221260487163908) (lf 981879282806980652) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 893029) (lf 1004418176631062564) (lf 893029) (lf 893029)) (node (lf 3408153) (lf 8117477194329896861704) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 7305649324896429572116) (lf 1138823)) (node (lf 127005875314855) (lf 954857684640038928) (lf 945870278205522000) (lf 127005875314855)) (node (lf 57729259986953) (lf 8265123224305089069100) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 909818390569893926) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3408225) (lf 7305676355290286866468) (lf 11476885643)) (node (lf 33538393350187) (lf 783712100156669976) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192777) (lf 1117010363385823284) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 1004406082942500914) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954848892909928580) (lf 107213926793240) (lf 8117513239619590307878) (lf 954848892909928580)) (node (lf 3557187621) (lf 981897974504865816) (lf 3557187621) (lf 3557187621)) (node (lf 16711950549) (lf 8855446081551400173658) (lf 16711950549) (lf 16711950549)) (node (lf 8121131113) (lf 122609103372362) (lf 8121131113) (lf 8121131113))) (node (node (lf 1319055) (lf 1080966176089964602) (lf 846774593728774194) (lf 1319055)) (node (lf 138001260109995) (lf 837761893560385576) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 860285395295158292) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 6272640657369000624136) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1122437) (lf 3277113) (lf 909808493555744788) (lf 1122437)) (node (lf 57727649128487) (lf 1135002771930857488) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053955576127045770) (lf 9150404811357684154414) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835899561) (lf 1099000915765919782) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5301723147) (lf 3309933) (lf 7674647265562168016932) (lf 5301723147)) (node (lf 26941189349415) (lf 954855485616750616) (lf 26941189349415) (lf 26941189349415)) (node (lf 12470512451469814947858) (lf 8265096208204882935862) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16443662547) (lf 891816086688284732) (lf 16443662547) (lf 16443662547))) (node (node (lf 3959660571) (lf 878301993364799516) (lf 8117504234619358806058) (lf 3959660571)) (node (lf 64325524299813) (lf 6862945485923151052828) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407855819) (lf 860268901815189512) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 1044950569250971730) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214797329) (lf 1008922877850550356) (lf 7748524327043827548220) (lf 2214797329)) (node (lf 4094074925) (lf 1134999473396187176) (lf 4094074925) (lf 4094074925)) (node (lf 9445746397716005126304) (lf 990873288258060308) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050849) (lf 801715503818473480) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 7674692292762348781588) (lf 11208351879)) (node (lf 128104447402121) (lf 1080966172666970128) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 954863182198259764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 93465736896554) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3391869) (lf 9002902910864219226148) (lf 1204243)) (node (lf 26941189333009) (lf 95662343831576) (lf 26941189333009) (lf 26941189333009)) (node (lf 5704933397) (lf 981901273039798344) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187077582389300) (lf 1099000917242314812) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 33537051025429) (lf 107214061240366) (lf 1044938474622779440) (lf 33537051025429)) (node (lf 450613) (lf 981870486713958428) (lf 450613) (lf 450613)) (node (lf 68725718605853) (lf 891817738707189768) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 127550597431391) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1466531) (lf 4832034832) (lf 9003002003250161090620) (lf 1466531)) (node (lf 138551150084252) (lf 6862972516317008347180) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990891) (lf 860290893927120932) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 7748479262460251439112) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79791760605869320014209028) (lf 3162451) (lf 936830093601931284) (lf 79791760605869320014209028)) (node (lf 90068884478223274941366282) (lf 1135023662652096528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465225) (lf 123151745351732) (lf 5436465225) (lf 5436465225)) (node (lf 16175194319) (lf 122609505796144) (lf 16175194319) (lf 16175194319))) (node (node (lf 29139004497941) (lf 100066497314832) (lf 1044925280752042020) (lf 29139004497941)) (node (lf 32439284424723) (lf 954863182198259736) (lf 32439284424723) (lf 32439284424723)) (node (lf 1098999269653364884) (lf 8043744299713359953998) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513980628) (lf 108858899685446) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121508719763613) (lf 136350381572148) (lf 990906273405468720) (lf 121508719763613)) (node (lf 991273) (lf 8265105201110486532124) (lf 991273) (lf 991273)) (node (lf 139103053766813) (lf 105012488142856) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 8559955857719852957704) (lf 1007711) (lf 1007711))) (node (node (lf 1026915284114751620) (lf 774711497837576208) (lf 1044943972449714246) (lf 1026915284114751620)) (node (lf 12027736550504854519879) (lf 1135001672419278892) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 827429) (lf 1044925280483532836) (lf 827429) (lf 827429)) (node (lf 3473693) (lf 8560226073697495678984) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3309867) (lf 8117306064141126238228) (lf 1204363)) (node (lf 6715398561535624495238) (lf 1135001672419213328) (lf 1098992666073202768) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 819750793317351470) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 945860936248999974) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11611119749) (lf 3514795) (lf 801730896981262372) (lf 11611119749)) (node (lf 59927477723179) (lf 927827290380009496) (lf 59927477723179) (lf 59927477723179)) (node (lf 132506252353743) (lf 1135026961187029044) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507124957392) (lf 936853737799548978) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12282159251) (lf 13086654488) (lf 1098969576329019430) (lf 12282159251)) (node (lf 33538661834773) (lf 1008922871206674456) (lf 33538661834773) (lf 33538661834773)) (node (lf 16644751572) (lf 9298239996915272777818) (lf 16644751572) (lf 16644751572)) (node (lf 141303956283625) (lf 945870277333106768) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1564827) (lf 116559171977288) (lf 909824988512075826) (lf 1564827)) (node (lf 9224227824150620029098) (lf 1008898681950601256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 891817739512496148) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 7453232278088559411208) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1351813) (lf 3277117) (lf 1044916484390125588) (lf 1351813)) (node (lf 3288670245) (lf 113254932578320) (lf 3288670245) (lf 3288670245)) (node (lf 7315529803) (lf 1008901980485648430) (lf 7315529803) (lf 7315529803)) (node (lf 1080992019110461608) (lf 891817740988891178) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13892706443) (lf 3482023) (lf 7305757420083579682852) (lf 13892706443)) (node (lf 11142328842871013425166) (lf 1116985074618007576) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 133605361361107) (lf 9298239977124063477814) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 936853738470637628) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107389979) (lf 107213658423336) (lf 1098971775352274986) (lf 6107389979)) (node (lf 3691405351) (lf 8264898035527627112476) (lf 3691405351) (lf 3691405351)) (node (lf 9224371956933029675210) (lf 738665112055087112) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 1098993770618060882) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509830161) (lf 1080981571400237142) (lf 7674755365147364638780) (lf 6509830161)) (node (lf 8389107757) (lf 8265096200508301541416) (lf 8389107757) (lf 8389107757)) (node (lf 942183) (lf 105013293449236) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 936823494652854280) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 9002857866071852417044) (lf 13356032135)) (node (lf 1044928033423917192) (lf 119852807815184) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405666967751) (lf 1116992771199516724) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194661) (lf 105015306240048) (lf 7584194661) (lf 7584194661))) (node (node (lf 5570453523) (lf 3359103) (lf 8560199067492894195748) (lf 5570453523)) (node (lf 62125695688721) (lf 1135002771930857496) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327672045589) (lf 1135023662652096584) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187076642734132) (lf 936857586962661446) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10478164982626875818004) (lf 10939334708) (lf 945864778902454320) (lf 10478164982626875818004)) (node (lf 450601) (lf 1134992876326256668) (lf 450601) (lf 450601)) (node (lf 6510321693) (lf 909801897895477256) (lf 6510321693) (lf 6510321693)) (node (lf 141304224522429) (lf 134153237332076) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88255274414894044227608610) (lf 119852807421968) (lf 7748542346939895201862) (lf 88255274414894044227608610)) (node (lf 499761) (lf 8855220876281263800364) (lf 499761) (lf 499761)) (node (lf 1990819) (lf 1004411579561197604) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 9002857859474782650376) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92368171745412) (lf 3293523) (lf 9002956945263654748180) (lf 92368171745412)) (node (lf 129204361732267) (lf 1117010363385823248) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750412361) (lf 954876376337989684) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 120959097602096) (lf 16040911055) (lf 16040911055))) (node (node (lf 83417800140907063963435012) (lf 13086818320) (lf 801731996492890150) (lf 83417800140907063963435012)) (node (lf 92487031301390908245950482) (lf 1116992771199516696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248573974) (lf 9298167932724164952142) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986798679) (lf 1099000917913403462) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832607389) (lf 878304194132918326) (lf 990907372917112880) (lf 14832607389)) (node (lf 33539064487979) (lf 774711498374479912) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717661) (lf 1098953083654496264) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105595) (lf 6272631650169745866760) (lf 2105595) (lf 2105595))) (node (node (lf 30239321546759) (lf 927833887449874448) (lf 8560226109981379395658) (lf 30239321546759)) (node (lf 12027736550504854511622) (lf 9150404810258172526636) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 134155989721252) (lf 1098983323445657636) (lf 134155989721252) (lf 134155989721252)) (node (lf 3473695) (lf 945830695786921992) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p36659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132a2a3c5990a8d150e2cc85428a8316642a045458b321512920c3e9248116de2cb85b6a6bb0f9c9ae533187d64cc298bc1d5262d4df62fe92dca54b075c952527b87b649ea972c0d905fe4b9408347f1919e1fc2165c21f044a184c165537b81ce045a9bcc03307dd4dde5d48106a6eb13cc37953738ba21bc29b8c26918d9221e44f8886a6df015c0d6536d8cf21a729b5c27b07394da610f8221001a17140fa53678db60fbc42b88c8a6cb03649a3536389e2044a9b0c7e911914d7e02b93230445185e30b860f0e4d0b163ce82c503594d7602f8619081d4c8e06080bd004d2e9e9918ab306c22e9a991c375264513261f584c8a6b7074401d93330b8a02aa9acc1b3075a04dc0b05357836a22840b087fb909e1fea9a0c1c126814d5639b839e8b53163c2d453538c1e19029a8c6750ce617829a7c141004d4d361bb837906c62ac29a5c60f0c79488e84184d724454d263c087890ec54d1e019810517534bcc1f744c98d86132257fcba915fd4d163da8764a687410c26b9182899303c426453418b1e1ec42d292b107c94cfe1f486570bc10e861ec83a0a67b00ec0298078904321044104ba986ea0d845d44aff95fe0d7c55f533b81ce132a99cc01900f14cde2cd85970a394cd63c18768a667014c11253318b32166c262532f8c2e184c3ce532d84f60e7a17fc1cf05fd4cae1f580e709914ca639b83a0a64f4c9c80e84d1203d4c9e26e84d721d94aa63da92a8a64b0fac264532386be2bd2990c603009618a4039931f915e1f4e44987d2a63b0f9c306840a90cb074c3078220904b1a544328824a63702c415f43a387b20e8a98cc3d90e6e0e8a98bc65701360a3a98ac57d09550b361ee82cc83ef07442fe81f6a62717a4314531185924c3e340867d0bc14c3620e85e907dd4c2e601930b06c20de462f530b98062bc41b18ae0a61301040874fa99f523f1c11b9008a60f0f6435a86b9073d4c160e6808904f14c0e0e882b125f1215e4498856a60317f437852ff81b600c419d84d924ee4bf693881048fd3224c3f452fb807e07ba97cc03f03ed4bde3b092f589de1bca979c8590fd721043f552478c32491a978c0fd02c14bbe24e81bf01621f7644d88bf0fba0342976c66d05be02c415e52eb877e0f92974c58f0f5a12742d352e7813a1db402b8026a52f17b40169296a5cb20b43f152e3a58a1ecc3ce52e187ce16742cd840ea5bf022413b482d91a220b296ec1d1008207d296dc0f109994b663e78852a5af17ec05552d587ce0164062840e860f009c926830706a14b4e15692d1807e02aa967c09108694b360a3814308694b2e4708824a593163c2d3815f258f225c3fac8d90fe94b1639987310bc107ce8539105045e3efa055c1d103e5029e053800f0155088e0e98222a587024421b524783a6491a960d17b088645a295fc653086e10cc01087390bc13fae7fc84431fd54af60c480d0a5771cd42bb8768a57304e429542d98cda0b6434a446f8b3a031423752b7812210e295ac57725670f343b552b19096227644f889ca55f00f49318026a55b1cbc09f8388a5570f6439f92a98ce61e72953c59907b21d043ce52a58d8603c418752a38d66178438186f4a5430c9c27080d9020d4a7e2f581e2a53b181c02683fca537201c3e7c8d30f9d4a6633c86a0a52f072419b82a703c94a560e4880510a222ac0f183ef0da218a2949c7370f394a460bf80a8a51f1ed43b1528d84920782945c7c110a14a26121829503c14a1e0aa8106a50b02840b2816f03594a0e1c881ac91672334459528182e6028293fc33724fb1d2436e527b8e22049c1a8527989b2036c08352778bea0cec0f25275836a06442d287fd11c22252939c10724e3202c3f3c8b90fcd49be38c871f0f3949b633b86a0a4d719e416641f18e6a150a08cc5fb03e1044e08c80110225020e04780a08103020c0068080a4d318ec933c71d0e4a1e72932c3e924c91a96931810e8d3f1a7c3c186a4a4cb195c04d8436a4c7038c07081aca4c320b446888c490fb18a4408c87d102111be341846ea4870f74165522d8b3a1a0c239509b853e426a3b6c16502de02740d680e124591dae3b5877f0ed948b60e980a3004e05940b7922c9177075c92148178b3a11ba3e5c7cb102d217e449885e90cb238445d485b91a221923e0c7c110b5497e42d887d91a222aa40cc8d11031219e42e88668f8f1f1c43e525d8c060fea456c6290f8b1f14456525b8c5216fc36a485d8f8a2172409c8d310250b1e1ee82c6a4b32344408525783a207da92ac0e709ce045a929c89b24a322fc3ee524f82420494013524d8246047c013524b8e6a051c2a1524981620b6c069444d8cca1132923c05f0449235641c88e111a91be6072830e8de71be42e486f2980b0db41ab83691751300e1b6835706d62bfa2a5c3b70752300c602854b180149162258ff4a487039435c830ea483050c0a38438a47f074c00e85d3044d07860e481e0a47b074c2e88305044d48e691e923921960c5c8cc523d865a0c5419490bca4770cb419490b0a4730c6c19890b2a46f039401385dd062148d616e8a2585e22892347d2350d1e1a2c8ab5235a2b21a448ec5231a46229b4919ccef0926298a536c48b091e11dc536493186d60db44985231891a124423d8cd0a45f015c916c05b035948ae01e8116a4530a7c15282a72125) (ReplayFast.packedGroup 6 0x1fdc92893e515e1503639784250a55502e9fe934d0f6a4b1c651940b16ba0f24636813703660e9c9d780d10ee21f5c3ec87c90fea05740958af0a81702cc0588c87185e127c94c52c789264d341e48c6d16ba157c963540984fe1962963c7b116ba04dc0d983a7258e169aa03d30b041e0b1c166827d0f2250169268352a807212ca00c7f902c54ffe05d8456a7fb329c1d38a4927fa126c63d53fd96ba0bc49db884b0fbe06cc57893e701a94e5617893b710961f7c0d9939518f64fce0358af0a69b4d341eb53cd8e82151a9a6d3cd194e2d74655934d19461e940da938d074e29241e9849327ee4fca9fdc1370ac206d496353cd96ba32ac9a693cd19454fd624e82f1274d4f362b087a5036a0e9c24886610b4e225c44d88a911721d443ba869305e229229d2c66b27494d361eb934d0f7a2d7465593cd074e0f4c3d381b314924fd49fb93f9a53230ba9fbc2db01624eba9facb5d271a29240d987a7074e127c64380b3275e0b6c9f9cc2f0cf24fc613d93ef85924fb6107930aa7d700f405153af87ca4ebc06853e98e76052418483a4a7cf01ac63d53e5893e31ec643806b016603329f0c66d05ba4f829f1c27b24854d366538cab0cc21e8c5ae8569279a0e9c52482f1276e4f84422877526994f869db884d0d254f7e0a8854491bb1d443fdc7fb11b94f762478c7aa79b4f0c9e68ca6a7b704fc397838aa7074e0c06853d9891631ea9ebc2eb14914f560298222a6d74dac2d352bda57a058a9e9c60f04454f469d783e4a79f070c2be85b6a79b1ef49e5c47518f611dc9368c86a793051c2a253c78c3210329e2c72b0a554f0e2468c7aa78319ac64353bf82a21d042a253bd81f205829ddc26724854ee60da85a6a76f06cc9d853b5a756212c44e85a8a76706d42af93a6a7631ebc1f253af8fbe212a9d6cc7b03821ec41f2884b113a122c2d453ab8f620f929d4c03b03e94b1e9638162a74f1ec41f292b10b4d4e960598454a74717e432053a191721a529cfc09101514e7639a8544918719ac1f98456909b2134461539b80764c42210c3f308414e66986807ca72f12b4294539588ea03529c9c89d11814e463f080d2a71f21b43eb538d97460dd4578538b8cf2490a9c4c68324854e1e15892faa70b034c3f08694a70749443fb53818f8e21529b5c7511152225a9afd25301a54d364548750a65b215c40048219042200a990c041262317ec0fa530d809e01440d652ff80162002973c1910ef94b7e06886930fc31f8446152c9802e01e295fc5f326cd4ae633b86a2a55300ec0f745a58f4a15842d252a18cf20b2294fc0f10d860c4294ac00d0032045a944c03d25cd4a162f99294858b0f741625281807a4a12183c3db060d49d62c79274a4b7179c92d42cb83a60b2a93fc3dd262149de20b9320a49306d4964523783a64d7a57fc5f524fd238e0eb923691c30f649b548df805e4c3246cc7332551235e1ee932c91a74d3457f48d183924bfa467c64d25bd23362c892b8918f00c493b48bf83924a7a45ec0372501227e1f492be912700cc950488f8bd64a2217dc1cf05f507760e481dc84eb073413a4279839a09e213bc1cd04ed213e0de92488b4f163c2d3420d83960832104c1cb0411082e0e5820a840f072c10341e38392078a0efc1c903bd07960e481e48603073c18042fd839e0bf2295c5910a5511562ca84548ffb213c3fe484d909e21323f0c84f0fc1064644f81908ff3227c3fc4875913e21d2420c89f111d1f7e44f87de901f210440747d590821f52418c8411061002e449800a90ff224c43f48b9917e22f2439c8bf10e520a645f8828910b233c44248a991b2235a445c8d9111521ae46c886a9077236441d482391b2208a452c8e111491f2647087c891132384444488391c2220a436c8e110d920e64708838914f22e4463483f917220fa41bc8b9106d21a64668868906b234c41a48a391a2228a3dfc8d10f7d21de46888768efb238c3be48a591be1df22e1c8a50b85228e45185c2900722a42e14801914e170a0c8c80103211ffe3ff81908ffb200c0c847c98ffa0642005c7c900151f0e3e1800a8f7f1efc00545298b2214a227ec59309f913ee2c984fa89ff164c27f44538b2a114a22bc59508ad16962c785a48b43163c2d045a38b1e168a9adc25326b54d561ec935483e316640f8537f84a64cf299ac78b26694cce0e99332a67f075499f532987b24ca299dc3eb26754be60e892f8a5f7074497d52e9837e4ba2982c64d26094b361f492cca59f0fa496752db8d864b6a95bc3e9256d04660e88118a5870fa4961526b87ba49aa925c57724950b261ee82c8859f0f7416741f583a207d20f7c1d103dd11ce2ce847285130754144428d83aa0a32145c1d5051514fe2cc853e88770fa421d443587d210d2219c3e908651be60eb86f888db1674236446b8b3a11aa238c59d08e10d3e1ed834e86a70f6c1a9435587b60d52262c3eb09890e961ec83a4873f0f641cf439d87b20e72112c1d3044908860e98220844f074c113428f83aa0a3a185c1d706150c3e0eb830e899b0fac26644c787d6131a10fc1d3043d10361f3840c8a1f166c287434d87b60d321a8c3db06a10c4e0eb8312861b075c186431183ae0c42148c1d50521103e1f3840e88170f9c205440787ce101a204c3e7081110de1f4843688730fa421c44cb87d6)) (q (ReplayFast.packedGroup 6 0x15f464e8cab084a1132154cc5f17ea14a435e82d9038629240de8ca728621ebc9f8866315e24f0465587b705520eac636814526521cdc0c080e50ece00f4411c4f302290aa60de83e5275e21140598823190e0aa434193baa8931edca2553f1994e2fd4294857d1956198c9e0c3bf22b1317e29486bd05b2070c52481bd12f225dc62f87bd093e31ec64380b3013e03443eb886d2782512461788e118da513465593f125762e8c64e92cf00da10940408fbca89b1e9c1d793ae91c3051447093e7030203949915449838614a4338943f08aa327421181470a820604a07c0e709ce04529e0d40f18f5317e35e82d90386165c52481bd194e50c49e08cab0f6e15f452493c1195606f4294876925761e2c64e8c5f015a03140688c870fae19ac212886d08a9317e04e809f07ba14a44bc8977059a1db40c08141004e084410d8ba306be317a9e0c7af037a14a43308af127ce31b41d7915895e302b406293c125bd1af616c8529194612ac5788bf50d7a512465587b5289a153495d8c9ca89b1ed42949155075631b4a25c7370ed151262ae83bf22a91af65248bf50a521ec40de854902da169c9d3889b07560efc9288c6d19560344a0f83d90e6e4ca43da9319015a02cc617808f24d6321c33c80a50b3a1e7400883490d7a0c3a578cca305b212ac3d88a49037a25e404f809d288e512473f8e830b4e226c92880d101aa507c0568c2f24d61db481e812f15e15126294855d0a9a32ac64e87b52575511e3d8897912ee15240b681750b4e226c92880d1283e02b40598c2f190e0f742ce81ad249a4c2aa22c25526a5510e12a937ca8831c243ce543f884a50f63388454a8771cec1d094398d7a1e72a1bc671057950d60209256a8671f1440353e7828a4f9aa18ca49185e02c465387af28622fd4068834127ee1f5c14f92cb25d950c66538529185e12ac3d782d90cda2924058897912ee03441a087d70fbe4b2c46092ed26361a5413381f90c3a08ec1598ba3013e07a4131866119561edc2be87690f121e2c962861b285f015403d542d8caa0a42a14c73f07454e5639a856f0ed10d06058866d25bd0b6616c8b5d149214a44bc8977272a329c24f8c8728560bac16d8ba3185e4fc4655856906814fc633c83dd0f7a165c9b686350c5e4b143b493450f3a15e435986f4868329245ae82d9272a329c24f8c8728560b6c617867905ca2fd41758ba3016616540d8834127e231b21a0c3c1026e1cb4a1487f310721f241c4838b0682099c62f820f059150ae52480b30a522d740d880d10fae1f64928886d0fea2124a158c6d075a50a41f2876f08aa11148ac542b836214a405980d124a22124a138cab0fae21b49ef876f0cd219c49d78c2f077a2fd413d93e3033a4c62a14c137075a058aa13c3c10f4e0f929cad395284230bc29482f103620ef41d683c117ea31b4655827b263206749f186690d06321c05993df284b4e3c06854218a520bc43d781b10cda4fdca0f83bd075a0f043eb87df17ea31b465592cb11821cdc3db92ed26361a543b4876504ce08ec2bc930705662e8c0f486f485b32d74651855f149206c4a128ba305b20bac3d894210b4e19e444d8c2f24a2507a9fdc3b527f50b66a128ba316ba328c2af8a490362329c25382ef0f5a4ba416c8c2f0d065082a12cb5d1946157c52481b10a5225e44bb84ab0f62169c44d9251283e30bc1ee867928420b945fa942319561ed49b686350c5e4b1425193450b3a03143ce92430d6609fc2f0542397ea225c3fa81b10a520f049fd816318da04d409c827b193a1d041d1542183621ec42d3889b24a2507c61793a701a20ef41d680ad17ea4f8c636541f81620b6c06854198ac21e942d353f984f61dfc3c183a3033a4f8a16cc89b1172494444a92cb05de02c433682d9263608f406952ef85be4bba9f3c27b27c64f763c583a2a75b1cb41c5538d8f7a16da97bc1c10f6216a2294ca4927ba14a23fbc7a727f114a652493e70fee0e9c9d687bd038606f49c685b7279e15242b8817d0af64bdc6558c9d191e1e9c395852917ea0b9433293f987ca1d4445488448a531cac3d381bd27ce1fdc1d383c718da04fc29482db27f114a681c83e522fa136442588410a514e360de93e70fee127c64380b328324e343b787a719560f345fa82e501a21f5c436845527e7108c2128c9d0e6a4f229c6c3a727ce127c64380b3283a2fd49c68c7b12f225dc9f982db185e19e4985820f28260b24387870b055609fc2f0863504b94fce0de93f307c950760de82e5275d506e388820f06a94fce42587df016606f49f980d2a83331ec3fb940f8af60fb464753ad9492328c9d682e517ea4f9c16d8c2f0cf24e344bc89772616083ca0982c90f021c3c385827f281e4db2a0bd299282b1e049859413841e0d4c0d1926aa75b0e9c9d653e7994e4f0c5248ca705e22bc49f381bd074e329c9d8884b0fbe0352a08c06b01a5503e31a85e0a7bf1cdc9ef540b858e0b3433e828ea7bf11542118425193a15bc9ef47f78fee029a9fec80f10b14f9603580d5269b494c2d452c7a5961f5a3fbca49269a4ff43da93cb258e328c2cb934d27fa1ed45ae81b3079231b49c683a712f225dca0582db185e0f7433c929926da18d431792c50f3a1fdc2a485650aaa1d8c6478c9d0d66178413f92430592067410781f1097a1c4a3fbc13702c6) (q (ReplayFast.packedGroup 6 0x38a270fc3db18ab31541b08ae49b1300d471a83db261652b46c48e292946382c35585f50e2a08a40f1880b114e1b6c26794af0072045426a80e71c3d52be0ec825b1c5152b61ed930b1c52528c70586ab0bea1c54114803103c6202c45394a589c21b6aa51ce2904520f641ed830d254a505435c8e1f1b1238d426c833b006217d40f1880b114e52bca50c7152615527e0f294998db638be453880a9c5338a46e494a507b6528c5ca83dd293d38a6a5183db07ba5284a5a8e0b1c5e528c71a8e291b1252b401984e129321aaca5bc2ff105e20b43f488c5020a0de436d54b587b20f6c186830b0b9252ce00881f4a93352641938e0a9c5338d41ec83db282a38a418d8e0a9c5f38bc2f98e349c5f52cc7178dc8a967528c1ed83dd294352845ca949fa93e307a717c5f11c5d52c635586daa95f0f641ed830d0d4e1ae436d8e34a95b0f641ed80d701b20c2c70554a3a94652aaa3bd25328ed52ae1af8361155d38a671a804103ea17ec71494a729531c5c15454a78f0e1e5439354a5a9320c5c70554a3a932382ca5183171b91528ea4c8e0b29420c6c71a54a1a932382c9be83191b11527e16a8e06a93b00eca4dc5fd03e952661ec83db061a0c2ca0a85c90d7200446c481f51c6a0cec6e4549787b60f74029821ea84b19b4a1248a58e5a2292a4ac3bb075e318a9d7c7af037a0bc49d753fda7fa0782a49c5d10816130aa48c1d503a60b22261c4c30a1d523e3dc86390d3950e636094388ea31cb43a85389804e4c8c9c441dd80620772a46c1b102c5522e37286ed261d522692182cd04fe084c2f054878cda126c16f8694a87b02eca1e54858f021e4434e5417837e02cca0b85a8a90700b412285f506625206039929b03c551fe0a887410a8551f61e49318a8f71ec4a3b5479837e121c2945477837e12642d446fd823a1bf427e5475a1923f741209158a8e7203c4015471882a458aa37d18b2012090487b546d848a42b2a35c5f707dd23761da88dca55f023c0ea92ae871706d41c55469824e143a075c0ef01d606b2a33c4bd0a4151962ae855f0ab22dd2a31c00f2591518631a869ea8bf0f640a281aca8bb15c42db545b828a0e8aa2cc77f0d41515e34180c508e14f6e1d5826927b51af61e586bca75707049d5545588f2124c2458a5aa74f0514994483d8d721bd2322c72f274d0e2e09b872f0a9e0e2c41e81628c87190c2e28644a57b06c43ef87f92579514e13d83a292f31eb40df8978a8a3030410d82cc8edf1dbc068544f837e4d34069544d806e0282a10d42102960c2aa25c0490419511e25293f18d064fc2a1dcca3094950c616381a306a950869529421061950ae32a828e8e571cac3a8542585be1a4aa11c3251f9150863608542a83700e403d5419a61a01eaa0bc45510e6226aa0ac0e50615501e26684f6a6d71e949b55403a6460b329f9c3eb07d215029f8c0c505994e9e13492ed274e0e2a9f3c019021d4f660a581aca7af4e3c06953cb8efe1e0c9e1c545033a205a9e0c7810f064a4a41ec7f910794e9e41d882691bb04dc39688dd02c51fee3fd874ea71b00f4050538984fa490a653c20f05920b1c3c88ca6a527083c1668ca783460d4a651c0c5271131b603181f90c3a098a154cc6d194e4a4c65187bd27960aa2949d3d9055132ae3c78768993b070c9c64c97a4c60452647c3d92875321e01c930d004d31b69e182a8985f07049d34bf581ca04525aec5c70bae1bd2578c28115e12926a12845492ef41dc270921e9117222c44b48e1a8060f92294c0b301a10aa652482a90a5223845fa82e522a20ef41df83ab16ba32ac63681452632023c4bb828d269e0aa44708bf514920b94653866322f52e8e9fe83ee92f319ac05992de92ef171c97c917b054e429a470ca49192e23849eb82f105b62e8c6538c2f0552505a470c2a90a5225e44bb9151013e4f0465181c326e232ac1d78c6d191e30bc47093e70ae2031464e8c87259e4a4a647c2a926e232ac3d381c3037a4f3c65387bd0b6e05ec2bd9039191e1bcc9efc4e122f94f3e3308340a783027404f81bd0552511c9ddd17b275b112c8bb53718f6e4f3a64bc293149206f41548b5d192e0bc416d8ca7185e4d3c655937119461ef494c5371a8321584a11534f8f6a4a6264bcb5d055214a48a883c1075a32ac6368c97185e09ec98c819d02a205349218c9d0cfa1a0c21d8c87252710948b44c9794922d7429482a922a20f0465581bd283e494444d8c9719461edca108ca70d4219dca158c86992f1ec42af85a698f71e2c9f14c5f84362bc6181802691c716ac7e1486f826e21ba0a1c1410286009a437c3b5275921ae35b932a8edf49443ff476d911621ba311c62300da4e1235ec1452631114e0a0810b03010b663c087890ed10aa616c8a490a5225e44bb82a908a6165c0e182eb05e20b9416d8ba3194e2fd461785ab013e027447086bd033a068c06093230302238c085930b2836147a35ec09d013e0f74935876d04224d3c0c0445385b2292415482e517ea0bac5d182db185e027c4bc897709460314a03444da82a4db2154ca49037a0b6435e859718be2fd415487bd093e31ec64380b301a21f5c3ec92cb10da21ac2268af119564dc461783dd0cf24fcc229845507e61dbc64b941d07564c2c636871125254dc6338943727be4dc2578c7a7077e5072226c5490ae2) (ReplayFast.packedGroup 6 0x3941488d831b9a00cc0e6864b265a0fba76fc41307b20f6c1ee8043002e006402983131a7a175c46f829110a237340e695108d930f641ed83dd043e088400c95048cb700d40e484130c06078c942880d100e215c3e283ef2972189c364865b11451ab63568edf1e523c92a7ec04b025e01caa7dd4f907b60f7474c8dd31d5a00d4344821f0452546445f4f25a9f20f641ed83dd1e4a545c6e98ead006a53f42e78689043e08a4a8c81e105260a74a7d55198452180c40387c50c4e1a3472f4689a9fa173c01a83d907ba005c02982911aa238ec1248689053a0782a7ec03507b20f6c1ee8221044e08a400b80531aa21a240f08293053a53f2a8bc3d907b60f74a8ac30d0616174400c82269e4b0f641ed8f24aa1f0a441594f29a9f20f641ed84131e4b3a64a678efa9dbf0f641ed8f5b299e3aa2356c6ad110d3b6604782909ccf05fc15948879eaa1e643c3869d089611247a28f2510d716ac25546ad8d5a21aca7c83db07ba00d44438d771ebe3bd4a4b8053082608a411383170b8a174445f880d100e215c3e283ef2972133c6aec7150de9221e01a951329f2110c3be8e0b110e191c3258e671a8e525c71c868d062e38fc20982292a1e0792443c4430efa170c35386b1110d1df601a951329f2357476c8edf292e104c114877c910f0f6c1ee88870452087c1109497002e173c6b484390a5a112c6b748879c1600d4a7c83db07ba221c6ab8d471ad2104c14e81e1101a215c1f7844b099e3ca46b74887806a544ca7c83db07ba014c11385c50b9e399c0f08809100e22cc3e288870d1a39e422594eb1cfd221e31386250cce104c38a87451df63b9427286ee8b87110c01a9513039e170c401885d101e54541148886aa2b53e41ed83dd043e0884a4b8043002e173c6ab8d5d086e104c227925caa2753e41ed83dd0c02180c11380531aad3b7e3c783d90f320f6c1ee82931cce173c32c8227002e0a22733c3d907ba0a4c151829d051638e2435c6ad29f20f6c1ee8d3d1bb637fc6fc8413292e014c30182291b9e089c34685d10c4e22ac43584431bc121ae0e78e0b1b9a192ca8988a28d5b073ca7c83d907b60f7435682290492087c1108ddb1bfe37e402180170b9e1744300841d0522373432584431bc210dc227925d10ba544c2e146ada9f21ab44358ddb1dea37266e484431db1372620e803529f2382c71f829d03c22034404880710ae22cc3e283ef0892112c76f8eeb1b921a347334dc9899e53e47058e3f0c9606943ca862b0cce1c543a285ab0a3a1604296850e90d721ac6fc84431bc237242248de49b93180c0e78e0b1b9a192c6e488010d4e544e3588deb07b60f742258df109d23ca62968091099610e400c85cf044d37267058dcd0c9600bc30184170096073c42f885724ba0ff41f7844f09f2133c22594f51be214b42d58deb0a3a1ac438a88a3115652e2344c02f0892110c3444a49805a21644078887862e22fa435c02d0c06105c025886b11be214442c88530f821f5440787c524ba01cc03881e10c4e18a40db847d01661ea4331866b05d24b7a435c02d082e012c1ec84cf110e21ac22484430d1222fc0f08323063a0a4c14e8d8f1b9238f2344c603082e012c402880d100e1f043e987c524ba01cc0388627036e02cc3468689149121ae267802d0c06105c0258f190f8249741fe84f92a26203440387d30f8a01c4314847d0e2a3ca428e85ab1e9213742688dbf10d63ce2a89c3d9117e0784191831d052636fc6e48ecc9e3300b4301841700961f3440288ab00e622fc1b98628910f180c0e783d907b60f7444394d7011e0a4c14881e10c8e173c2eb8805044e1f04451801907fa1ac427c93251e71382e1ec83dd0d5d221e221808f07b20f7414882890cae0a4c3bec1e1100e39b43e286fd8d1a189a356c3d907ba3bec69a8dff1ebe00d420e86ad1cb6110c78c86af8122382a356c6030096073c325829d03c2201440688070f82228c3e987c524ba0ff435886af0d5a01cc31386290cd61bf43d488870ef9544630187c111464974326864b089e10dc789550fa866189aa86c64b1145542e3f48106aa131efc40281e2aa0f173c21b55058ba20c4aa81c0db0d5212da94dd29b00e5540694d81e08f8721743e154ff86c6274aa7ec2891c7553ee1458e3aa8ab21fc4064a6da8aa29b4668847d14c153e61ed83dd29ef186402f8226a98300c4197812f298153d61ed83dd086610d42e78017044d53ce03d94f1802e028aa77c45924c953b630183f6a9d714b495b54e98a02539e02a840ca9cb1a3433354e39016229c36b54e18d6e1bbaa6fc3d907b6537607886c30625536e2d58522a9b322cc33354d787b20f74a6154d186c22ffaa5bc6ab01b252dc707c36306c2381e08293610db537260bc83ce9b13381c7078d891b9253443c783d90f0e0ac498183cf0bfa53560bf8762a9a70b6c61654d19b1237241ec82b107a1533e35c830ca99b0eb46374e0f87be383aa51c01f0229382e32b82909b13528c70583171b115266a4c81e2a99717e437a54c9807238d2a63c17b245553165a783af16bd530e0478288a983041493888bea97f105c30194bd80960ff2a5dc031020a49c40f154b98826180c989532b8a024caaa5ac501295f18342064e298d62037c25b4d8987b64c2c6c487231c5152b62768e3581ce0452714c1d904ba)))) (q (q (ReplayFast.packedGroup 6 0x107446f885110b2214c92c880f0f8a083445f835d26255416a678dc4a9eb0f641ed830b1df70064772c03700f5223e01a80ab0462537c44788bf101a202c42b88a71df6138446f83ef082653d46b48ee529f300dca1754f58d524da638b86da9df700d40558231117e20343f48efb26d20f641ed83dd011e0a442eb830ca6d3537c1ec83db1c96396c06d84d70d72041c18992d982aa48fe008801f01453bee01a80ab046222fc055860507b20f6c18686a70d723bea447c035015618141ec83db07ba0cec185830d003e1a9c2eb86b90522396c77d888f1d1d3bee05581cb100a228c3258f5e9de311642524e998d22189a6c4c6030c4d35de029941a9aaf1adc9924d558d4218ea0d2c361141d02ae6c483db07ba02ac432825504ae06946ab8d55006a00bc69e4d5587b60f7430782270032003443282551aaa373c6ff8d7707be375a6aac3db07ba183c1138019001a355419483172a2e3a547588d7782f213cc08b4cb386c20de46594d558bee0f6c1ee88650452078c406885707b60f7430782270032003443282571aaa208c6be4d5587b60f74307822700320034a7c8d771df610546aa83ee9aef0f6c1ee860f044e006400688229aaf06946ab4d6f8e4618ea6b1c0db25b1355e1ed83dd10ca095c3078227002e010c006822929f23bc46ab8e991b89355e01a85f7065e078c40687e910ae48fc1f79369025e355c6be84110e46358c6bb844b1ade520627794daa5b30f641ed94df06261ae479f523f8bee0cbc91f83ed0ef948fe1ed8e991af93bc61ed83dd10ca09546ff8e998e464c2a0d2c3db07ba183c113801700860034432822904ae0954a7c8e990be606946ed8d3d1b061054017812f09c2221c70fd2d907dd06962f98331006a078c406880b10ae229c91f81a5025e367c20a8e1e834b17cc0d287951aae34dc2708ef107de10446b185ab2902143c6b485210d521c5436d54819a6e537ca5b8d50a47f17cc01a833103c620343e987e9247e34dc270936982124a160aa80a2a47f01cc20a80a31b3e055427081089d330f6c1ee860f044e006400b800d10ca08a412b825529f23a646aa85f31de200bc91f83ef10b2203c94253658662078a942c0a501460a4c0bc81e124ef375c1ef8dcea47f1054775844b1de93bc66b7844b1aed3a661ed83dd0c1e089c00c800d02f613c408b4e3f805e0fbc96c80709aab133c08a45c38e46536a055cd890156170a410c4e526491b263268821260902ae0e983db07ba02ac9b443fd84a200bc42c88530faa1f140398367262502aea7c928501565204a82951707fa354415882ad1a8e1b246aa43fdaa0a545ca7c9285015652041fe8e9905620ab471f86c91d690ff6a82951707fa397c15883df1d290ff69b29285015654140f4951305620ab41fe8ef0884f1bd438a931287fb073c01794f9290208a4a8c83ef099e012c30195171e321c54a5c9277115604bc3e083fb07fa113c27c84270dee53d491f8085003e1efc08a932501be36ba91fc7870f1e1da41ed83dd247e074c0d2819f004e028c0bd92bb098a03caa7ac3db07ba48fc0e9878f0f321e6c00b80190432028c99285e1249653d432c44278c061f041fd844f07b60f742e886a70bae089c45192c3002e109ca888e44aa33180c1ed88530f8a5284989551387b60f7400681e7043d541677894fb8bfa4be2a55ca0d292f0b6c5e94ef18f0e0f6c3ca8ef0a903104c20e8d569de31c9c9854ecb9ebe136c7a440aba6ca4a14a7c83db07ba3bc46b9802f082a520405587d525f221642e285fd07de08847ad84db09c213540f58f451b763cd47428ecb24a902ae3c38795015617f43938f18815753e477892851ae61054025802f015608a4039812f286a36ea765c17f07be3b2a055c3db07ba087c00680aaa903520472894f91de24a146b9841505623b2ca8b86c91d5152067058f0d08863d529b2c5e90bde3d52364c3150d914a1612994968b87170c2f485f71be9170e2e18d8896fb0b6c5be4f3989f2147a794c52d09892e56a558b949e330f6c9854dc989c24d92524c0351492078a443c04b00e51df6018812f048a5202364c3d906fe318a356c5d70de11a2635b80e709da4c9232ec00d003204522e1c6ad0b86545c32e8df5064a3aa232ed5170cba0c6c6e9465daa2e53e41ed83dd064a00d474c8ead08261a2410f82292a3207841518e5e8cb750cc31245c38d5a53e432e86ab110e196c6ed8ef50b8609246e445c3a9f23bd422185c30efa192c7058e3e8cb7221c32d8df9006a1b246bb94970452078c38b8a49900e1f14a5c46c9806a104c30186ab039e012c1248f1914921f0445183ef07f6136c26a844f084e3d2479c8f130a5a53d232dc8870826196c36387990f0e1e5434e8dcf0e4e1a3438b8cf08cb71aac1ec83db07ba196c1148249043e0884a4b85c3002e173c32582911a8d197635694f90cba3bc46fa8f551d5200d4a6f86c91e6a08a435484d503c620344058857114e0fbc57f84150896110c7658d731e8a3c3401b80911dbf05fc051465da9f23b7c6ed8e991dea072401a94df0d923b9411486a909aa078c402880d1016215c45388df0dba544c32e88a29dbf104ca7d94df0d9208a476f8df91e7200d426a8f259746078a76fc6c90452537c209860307b20f6c1ee865b1bd61aa426a8edf044e173c2e88313003e) (q (ReplayFast.packedGroup 6 0x30ce6f28c331bf211046da4c33811202ac1ee84431d5a0c8c06c8eb517f6309c101c5f7006a072c0fd82032a112fee1ec83db07ba32b4619826917f537966f285f7006a3a746d283231e260a747074de59c9636fc75685f7006a0c8c6f281e5052a3a2275ac5f7006a3a7e1498e0e9c970a747258d971d3e201443b844b1b6a05fc3b085890a4a14b46d78deb81be37aa74fc5f7006a0c5c0f24e4b853a17dc01a8df91bfe0c8c707c1e51bcb37944024dff88963a926fcc3d902fe1d841e94df5856e39fa6f8c17f0ec216242c585250a5a37c406d8deb0b563a7a6f8c5ab1e3937ae35884b898c70f8c1028c631d2a366c01a85f7064637844028ecd1bd6110c75d8e0b1bca38f26f5cd9b09c23b4c26b8ec30d6e13747628ecd006a17dc74a83231bc220143e080ab08863aec22483ed0a5a3afc96784c508b213e494e8eb49bcb02ac0e583d907b60f7462b8c65184e0be4a884de18156078c1158e649bb72f9c1d68b4298c70f8c1028c629baf0cfc1bd4dd380120c026c1c0ab03c6079411582930536535c71c4d63856e3642631c3d918c6360c6cb831d18ca0dfc6b14d838bee00d41ec8199033e0f7419a8c65184e0eac1d683af03ca2d54648880d030215f43f488571482322c08483ef05b606f424987b127c9318e6318d9709c23ac426e8ea5066a17dc01a80ab045a078c404880711661f146c1829b1ba61d146e6cead0c96199c2248dcc9ba702ac37987150e463aa475686050c4a1a2c6e6c68710d63a7a6c1ce3b1c163ab42218e9c98c717dc01a80ab07b206640cf83db07ba0c746318d6301b20cfc1168c1f18a623240f183df075a0ebc1f08181101a31843f4857d01fe28e462d812f0162124ca274d639b1e34f67058da5088636fa631c31d06fe0f641f68c6287c708141f14c3786021b5e418880287c70f641f18c3724ee1b5c6f584d71b0605e41e946d7a4ee30dc1ec86d707a605fc6f84c37a4ee374c61b8deb01560cfc1ec83db07ba1b5c6f8876102fe37fc1e7831b055e307c7078dcc8daf13746c1803d0dad30de26a84d11bfe1d846f848c987b20f6c62983ad16991b5e0bc925487c70f8c2f78df887c7374c055833f07b60f8c6c186d718ae374c1f18d830dae13cc6ff88c909ce37aa464c6ab01560cfc1ed80df05fe20b446294a10db51b5e055833f07b20f6c1ee83150636375c6ff817907a60f3c1578dcd1b9e0adc619836d0dd230da1f1cdd30dae37ac18c803301b202ac19f8dcf046634f401b83e31bca23246f0804300aa376c208860707de0834527c7cb10b123269a38419082237d46ed88358c1a53a21f1c0ab067e34f401b8dcf04661b5c6f58319006603641ed84751192378408287e30fca4964416883505fe0dec2df86ab0f560f7c1f182091bfe4fdc2728a4e919334f401b80ab1b9e08cc0198043002e01546ed8607041a20543f488c89a7b02ac6e7823303f20f6c69e825b025e2ac2447c5bf05fd1b5e18c803301b202ac19f86b105fe20bc3f48107020a055409795211a7908164478d63040a1b5a6f0c12f00f634f2464d285020d22de01981068daf537c6f583d907b60f741859415061a035c00f8d830ba21a9c2eb85c90d720a446ff8dcd0dae23241e983d102fe22dc6f887471bf123266ff8deb1b061e3c1ec87870e8a22dca6a83ce916f135c1498df90c96378405581cb116e232440086670daa181434387150c7637d26f0c4d710fe12e42928443256e378236bc3d90bae0f741488dcd1bfe37ac6c184d70156375c19c86d71c1f0adc6e746d787b20f746138c2109ee0ebc1d68c310afe2d1a102c3d907b6546418685c9040a4c0c76983df1d1d08161ec83db061a172498195132a323c641ed83d9061a17242eb83dd0616007c1488f5b0d4e035c6b194df0f1e1e1c3b282051c963cfc71e4205866602ac32582050e921b5c15b8e648daf1384019833307b60f747078c1e840b02ac0e583db07ba30c4630820506c6228c46286d69eb702ac3c7878707ba363c98187651b3636441968749056e30c279fc4e100660f6419c874924fa31bc46483ad2a1535ce0978d729e6b0ab4a6b4f1987b20f6c18685c926063b341ef8e889afb49641054d73883a4d1a6b1c5f307b20f6c2f794cf1ebd223e2fb888f2a26537c055951d1ac63cd46be8d7304563a126b9c33b09ae036c01a81e3101a1fa40828107025e0554a908d729afb54647ad4d6381563c6438a92871afa358c11595169afb0f641ed83350616546491f8ed302fe53d47af4d63a9be3cfc6b1803507b20f6c0f1880d0fd204140838155247e548418986b9025e35f2943c03507b20f6c270833b2a3e078c406880b0fd2229c36d86a70626035c943923e9e7f135c3918f3eaa47005c0525521806e53caa8fc22d01555476a8e8d9b07be3642a8ed4df07b20f6ca6780ab045a36bc01a8dc50662135435481e3100a202c40c9259114e1b6c6c880ab045a0f74a8e94d7014e363c0bf82b7052a13dc5ed551d81560a4c1578d8f1b7e0adc325827706c600141034d6381ae358aa8dc41b1c7d54661ec83db299d545e1ec83db299e3a3a93ec4d90d5249f2a89c3d907b65052a88c20504e6228aa82c22d03c553d62258f4e911f0f641ed9415111d34de26a86da911f537c1ec83db111e36bc69b84d52a0934de01a80ab0c0a08c4a7a8d370092) (ReplayFast.packedGroup 6 0x167496784451b5134862a68d20aa67139474e4c3781be1ac461b553189d23a72a97c01f022d54b62cd859d0c0a180ca8e552b81ca043aa94c4f1289d549e0be8582aa4b1814024823d04154a362f5928caa3f17ac0f042f78d620bdaa8ecef926ba38ca942c17d0b2e166427a928487fb10741fe4d67883a104c20c8ee326c2359aa8cc6050c06372c9ae8ddeaa2f166c2ce86050c0636349ae8da2aa27166c2ce86050c0638649ae8edcaa2317a420e82490c51542e2cd859d1c6e4d7477f4eb58b36166475a55098b36167430286031c4e4d7477755058d7253d60728310871717dc1c54f598ec216023dfc7bf1eb153963548f3f24f1537e3cb87850b2e167434e84a0a9ab133c28d54a1899e513e2cb94378b36146a9e3c7270a4149560aa9254a7430ac4a7d539389ce393a970c05525c14d862cd859d1bfd4bfe2eb84cc98930b7462452878b32167404d865708754a163b08584a4ef1ae418852558e8a161a788c4ef0ec91efe78e84431e2102de05b80b90f7d3dae2cd85991c953d6e2cb859b0a413cfe9b086dc9e7302eca1b4f31808207da78ec5990b3a4b3a78cc3cd0ed13b0e9c986949d7f4e844244ebb856e082a75ac0e709993a8e38a851c9c9f166c2cc8e4e9d3f03949844e9d8d6e4cc2727c0e7098d392e1f592da9c770cec0f14e0f8e2a14826ffc055081137e63a08151074537d60e981d104b937c602f93c6904303ac4104de5849e1bf26f0c37d051d3736026820a9b7f51fc2a1814707a536ee6dd8325064e3d926ddcf6b06763e0a6dac87f105d36be39a853e9b4b1c342f04d9fa4e607926cbc6570871363e2d584a09b07148c6568d698f721e726b1c581028e162a69ec5810b1634d60a38546995b148c382851a98c70cf41874c398e2a148a619c5150b010fee301841700960fea5fdc6db0e2a1aa406d8f39096d2f6e302944a91c307244408877101e231446386650db9232638a851e9143026404d83a290071c44a3447fd802e10da1c5c03503c90be6140814d073909be01e811704db007c0544203845607820ffc1e3041a204c40340b587c608140ff826d016a09bc101831d0646366a101c26f0bee00d426782031b36378406c8805101a21dc3f48107099e13942778ec318663b12101c26f01560cfc101426f8bee00d46cb8e95066a360c40687e918c6056c656420387b206640cf83db04dd02d62fb803507b206640cf83db100602d474a8d83101a1fa4101826f9192314c0c0857f075e3182101ce951b2e133c101826f06c20422137cd9701b63a8c0ad88e084070d8408240b58bee00d426780ab07b20f741378dc51da634d406c8d83101a1fa442b810707de05540ad815902ae23247a78343075a30841e0820318de02d42bc87fd18d2228424585a284df02ac1ec83dd04de366c69e8d8f06fe358c610426f8d5617dc01a80ab01b209bc5ed8de084df036435585f7006a360c402880d101620b43f488a70602224c1da86dc84db07fc1f1820505f2200c1d38035099e02ac1ec8201187220343f4826d0a9205fc1e783d305261d142bc857304de0e2c6df8de51ebd0e2e0558449067e02ac1ec83db07ba314c5a68c1f18b6316461782b7071509be2fb8c39101222cc6e68e3a84db1e3c1ec878704da1d8c1e9815504de041a17ccbfb1bf20be25fdcbfb1bf209b25fdcc3917f63ab42258cad89de3a92631c4cf020e036c2728ea2987317dc01a950501552fee06c8035099e02ac402880d24b220b43f48107067e08b45fd82fe986715546f54bfb8d6216fc055820d0092055427295211ad123862718ea4900732b46cb833b1d610be617c8dbf06463ab217cc26d064637fa137c0d91bfe3ab2136cdb5089636fa118c01f014908262fa86ab03c60bfc416880483ff318c1f1820503fe08246cb84dd09c23a946fc8eb0841307fc13682090462137426d84d11b76371413a8dae846307fc13682090462135c270826f1e9e3d1479882758bf21adc39186f484df1384191826d1bf202ac1ed83dd067e307c15b8e8e846302ac6da8df9195a3714118822b1b2108c626a8daf0bee00d405581e3046220142de86010c0e216c6cf8501080e10342278019098e14942968da5011210b2104c26f041108c62fb80350156072c355832509aa078c6d788051146191c32694eb1b4908260558605046217dc01a833f062e078c40292591ac60822137c0ab046217dc01a832309ba13840f1880524b209bc0bf80ab0c0a0cfc6fa820884df02ac11885f7006a078c40488b3100a496440c880f07b209bc1e7427183662382137c0ab0c0a072c149826f1ebe3a3c32582b7100609d417c820884df0f646fc83d31e9239fc3a2864b29c909b61008d8f09ba13847278df91cb507fe10081ff1b1e080471d832304da0f746138bed05a238e2136c2011c76036419185f7006a02ac14981e51caa201441688770886112c2248e451c9e09b46f88e5a84db1aac17b4201855e535a0ffc1ff015630cc6cb8eb106760f7472f82b7184d07fe6198271195a07fc6198cad0bee00d470782951d1d07fe06c85f7006a02ac0e583d907ba1aac6f288c703c60a4c5fd81ff040207ec61c826d04de4bfa6f2c6ab01b22f6e402882d05ef0cfc17f4271995a17dc01a8e9f04e20a546c8427197f602ac1ec83dd18022f6c17b8271040532b619283231b89))) (q (ReplayFast.packedGroup 6 0x214c3e281a70f260dbc99b871529720d4c1b28c5686df3824a50842b082618745e385e907de214c3e293370e2a0dbca5c4d5ba94210ac209861d178e17a41f788511c0a38642218e328b033824a50842b082618745e385e907de21544538d5b1c46165c2cd86a90b021d1475186d48b0338242cb85990b3a16046d48e269c1338cc6ad8e23294210ac209861d178e17a41f788511c12389c2778e370d5238142218e189c0b02dc9438e05189238ca704c5990b3a36a622092cf1c31356ea50842b0c3a17a45e384130b3616641f592db1c1a165c6ad84e51c6e0c9c3558e0f26cd356e2cd859907d64b6c70685970a323a7499887151c6e1a9c19393669a8b166c2cc80db01b2388c7258e0c978f00cc01a8d251b95192613d947c8c573a8c52445b990be2032293c02b29f910ae2f485270b3a166c2dc935d289e133c2158d4511be214c3e2841d016e379470445b9a89e133c2158d4511be214c3e2841d016e149c6f28e6a8a4f166c2ce951c89db191c3248da91c3110ae9b0842b1dc612c62cb859d094510ae9b085271d7239ac348878508ea18743cb86a31c2a356c74c85cf016e17046ef85eb04860a846d48edd085610fc01883350c5510ae0e4859b0b32167427693330652321464a8c9b03be10ac25894728a4f4d8473586910f0a11d430e87970d4638546ad8e990b9e16642e08ddf0486390c21f84ed250a36a49998eef1dba149c5e38c9b042e22ec18b85b89c874d846ad8e150b82377c3c284750c3a1e5c3518e6b00620cbc315c691016e165c2ce8c85194211fc3154db982f24e326adce990ba6542c6dc93611ab536e62cd85990d521aac99992db0b71356e77c8ddf03923854029950b0bce3a642ea85d30b9e02dc30e927525c210fc6ad8039066236a476e88a30c9a390c047802701ae03947358db90b714b8677c8ddf2a160cec01885e71cd6090c0f1880b114e3d6c38a94a4a4eb20142f38d5b06623d8e01a81e29df3385474c85c504a64ea274dc33329513a6697085970b3216749678edd087a128c7714de189b21b6a6dcc1cf011e36e4157882d039e228c18086471bc136e69438edd1d720a840ef88051146192477c4d5b848639aa315c5eb0486349ca1981e2816f187430086050c0602dc6a292e10c5610fc7b18e9b09e6542a315c6050c0602dc6a28d5b1c2a0cbc74c85c10666542a2e0c253293916e62cd859d1b7102de30186051ab6069c2cd87930b3a18747b1950b016e349421f8e9909e60c5c74d935d06a6040645d8e0c816f180c3028f632a16107401785b90b7e04bc05b84cf09de13941f795092666214442c80db10ee1fac25c8555020102de09786030c0a3d8ca858251083a00bc2dc85c10b2e16642ce8e9d266e4ccc38a84d701b60fbc58f8b15163a214442c8853016e1fac3ea87c5020201cc31581390a9e011c3d692749d37356c301861d1a4a10fc74c831706523a6c72c8eb89ec7356c30e833106663d8a9bac24903c538be71781e29ec7349474c4f3d8f9e1f926dcce9b26ba38326adc6050c06165c2cd8d5b1ed636e46a28f3d2666036c7b153338b361674711935d1dd13cf630e8f3d087d36e63c285970b361e4c30e93c71ab63dac30193611dd23cf4a8b84d70066036c2df85970b3636e4402880d10ee1fa425c81070aaa146c27795089b733dac30193611dd2135c01980db0c0a180c9b08e1500a616e42cb859b0a42146c37586e909de54246dc810702b63ae401b930300fe3a6411481e29b7316fc3f18877097215342a98ca49ab718143018d5b1c2a069c3c983510c0236e474c937504a64cca9bacf3d2a2e180c3028d5b1d3603642cb859b1a8a3d8e28d85b9099e35ca6adc6011ab536e63008d5b0c0a180c1238f3d2a2e069c3c983510b2e166c74d80d91b723514a6a94c09b7318143018e150c021e5c0d58053044e490c94395130f0a165c2cd87930c3a148428d872709de36e27a9c2650449356e2cd859d080d35162cd859d1ab64d746a24f3d8b2e166c79e84f30a353cf630e87850b2e166c3c993c69d9349643e64eb5806a3c9274cc59b0b3a5462741c179021d39c6047828c9cb303940bc922a9c9f0c5c1948e969b871f544304db988825422276c4ed1c9d10fe21f8dc29a4f17ac1218e98887f16642ce8d27087e537c6d64da98b3216742194d27a59e36a2692c4451b8611142ce8599259e110c6d44d238b2e166468fc4f10b051116222817b0b2e16642c184f1088931260e685e52a1911163c68785088a1d8c9d08768888b36e422287930f0a312468f87271a4313cca274c49808207dc6248d229a3f0ac468f93751a41348e68f8d219ec63d4c3a68ed69a3f34843a3874b1a3e3b42690cf4d0e923b2468fc2b1189305e41eb46c9861e0e92222cdb90f7e1e5c3c6878503421a74690844518921b247a682b1055a1a3476483a319960ea46544c498f2e06ac2cc8d1f055a490c62446c9888a0a4c2cd85991a461a34a9682b1055a3c747688e591e2e3cf40e683eb25b63ad475786a706fe17a43644d238b2e348a222c5990b3a3a347418445259e39c2690c7970f0a1a7402087bf0b2e1e4c2cc81f70e4e349ca9a8e930e2e34846925535aa6a1a347b1871705ce3072a9acd270b2e166468f8d238a9a348a693cf4d1d063d4c34687171a4d3cf678b85271e7936e66dc8dc30b32) (q (ReplayFast.packedGroup 6 0x550622f805f081554fe046953d82d602a2a9dd2c321c154e60e281acaa6f1444203553585e2284aa3ec00f28f9433e22190cc90c73e5420a90d689ff1054867442187e6108427f888310c554ce1b18ac6aa370324a8d552d86da2b12a8ec36b0551546604782c6aa2f065c0b98083058d544e1f984feaa1b0bc44e6550b85520de4562550982f2044aa7ec2f1141953961788a16a63f4c7c038549d8af21d8a364c51709510b163c58783041e0b0c162876302fe0f3c36480a8a8e71a0c253508ba1160bc41b68a0ca1170bc450e46c9803e023436442c585861e2c3cb87830f220f441eb814502e6422c162519782f209b4087508ba8e60e927d4c2dd05e2282a60ec17f014d287e1788a1e971303ac266445b849e3ea20f5c1eb293a2e241528c1d218e0b9c22d86372951116e1528299212a171c047828d0586422c119845a983b1e0c3c885fd0bf61c9c17394a8971307aca4e94e517120f7c8638c1d170a18dc8cb4c1d86d22fca5c4c3df0f061e2c86385f90eca19845c48637183953963c1878b0f2217f42fd87650e4e53948cbd197183153962fe87910f0617ec3938661183b30741b68bf6a9ab13bc29150dd8886112c86e54c180aa4c725c4c2ed171152de17882ed13ed447688e8235201552760f583df23b217ec86441eb8b8e18740f5868d293a0a9414c94b70bfa4254047824d051a0b0c12e845aa96f07ac30e87910f061c9c34694a9a94a0db41b58b2ea94b0aa41bc8aeea93b1a34a49cbf306d62b32a1fc2db17bd465e1b68bf283d707ac2fe949c83d7524ca4e87830f161d94a1f81eaa27f44fc19694a883d718743c887830e4e172c2e4878b23ba1c5c12694a503d60aa418d8333232e417407294f5061e3a8c013814d07460a1c17382d1189d52961738bcea927524ca4ec3df2191524e3c1861d0f2217f439383df292551b6a368c0787760ea46035493a3ba1c5c154836b159d522604780a4a8fb005c03d547381d20c3aa36cbf7075e2f9a22dc5c7170a0a9414c9095088611246e590c108b6430a764c02f083a0124a928ec900e151a67c988a1806e029222dc78b08b6228421b545d88b64b0aa1fc2e7287d516602a840a86031aac06c8300a87f0efc1db8ca8a84f01040f7541f81b232ba944c1d3251135ce2f48d72904354cc4105417866652da9c4d491271150369879488a7ef1e2ca2c4c5f83ae317a1a0c2df06814f960db93e4860f177418353698bce4da293ec33924f9082619282089bcb17946f253f584a253029f0c487282d29262f48a488efb0cbc3be4979891225e29ecc7af27c14f1e0de93f68fbb06fc3ee41638a9e058a9bac5eb26e90d960188364978f17a45e3539b817650fa9c9c13f28194d9e0de941e918712044615333837e4fd2943c257250d3a8e0918ea29c671c44719528d805a4a325edc23d17b5130e38484c2a657139c995524b83865172467c1b3284d231e0e688ce839307244634fe180763f82222c0f5088938b62cc924a820304047164d2189b23482998c23f049a3e42974c64b04ed4b862968438822f01040be8116a5b7498c08b52d780720452943c5f90e464d4a93ac6090c161e726ebc22d062e375a939c25b0bf6098a8f3c08f2383022c9214fe5803e00440ba80a29fc3096496b4f25828e150a77cc32f06663e52777c05d08113b7600c812129253b46308840a9d7301640d64eaf8916123c2468a8a9d4708541a94e9984960944a364e8d9d1a106c74c420b8c0a082a74ece9d064a0c8c8334e9da08e0cec8ce4e99883a10548f34e8d9d1a3fdc2098fe09d1b10642088fe49cd709649cd4e59a8720c42721c1d307ce18649624e3389ca51a2713c1b3037a06e44e44e238896110c8e04e1f87520eb45ac4e198cae026c2bb84389c2b19ec2f04e098b6e064c0cb85450f16205a3eec2df016212743ee92e89c0b02cc244866b08ad37f635c86ee9ba3026429984389b97023c1474da98f061e2c3b14d5b8b324f620b1c13902c535160da816082c706d40b14d2180620ceca724caf8d560bfa5e3c41326f118ae0bc808f055e4e322c0c6b90de113b6018927303c510fe70f94fc86df0aac92140b78856187405b836f09da10fc2798dfd048e160418b83291d5e396476844ed86de02dc31584ed1bf918ae21584130bd200cca5083ef10b2203c1b28dfc8b0317a42cb859b0c3a10fc279862b1bf913b61218e8c86df02dc21584130bd2040430e8d25294200cc1f788590faa00fc2fe85c103ea08a4a7e8d7a816f040405b824704a209346e885c11a9d02de21584130bd2040405b861d06de349401f94a100660fbc42c88530faa1f14313868d29fa353c029825300f90dbe21584130bd202dc30e94a11a4210fc01983ef10b2214c40787c50c4e1a346e88365865e078a080c0b7034e1e4c30e83651a4a10fc6e59393039217ac711810106de16041a98247117638343588bc703c638cc40284ed1145160626a8e3686df18741b2843f1a4a372c08085eb0856091c2098bc71e49040601e81011c6e0c9419b8e0d1c2203947414101834e1e4c1a9831702010d9621594a11a8a17a42098e090b0238dc6ad86a706ca4d1c1b787150dea17f41978dca86df35142f494a10856104c1b293471c1218745e383ef10a61f14a5c81a70f260d4c1ac8cae86cb3824a50842b082618745e385e907de) (ReplayFast.packedGroup 6 0xde448f4b6587520ee41dd8b64ab3741a42219076ab330de41b68ae4ab2f07a42ff55958dda36a2ac9cb47078230c25bdcb7b05ba56461dc83bb16952dee1dc83bb16f555363cc878b0f2e1e0caa6558f8c9e10da980c6b926015636046808b0359562e249847913fd562602c840a9f6b3ed47c955878ca20a32aa6d32f044d4236151912c8153059405442d1870e55bc846954d070e0b44ab6c36d15a555361688adcaa7b2a9407e8aeca957193c9615431833a0e9246ac2e52ad91d4646a8750a8170b441728a34a01f403c14c90208517194414553ff802e0304a05509581f22e6a846d0950cf20e1c84684fca12b19e41c383792a7a42361738386a05f0a6484a4ac385460a5481744bf8aea12fa442c1d503a6075ca1844fb80d613ea1c3c38715860daca5548719f42090484644fb87e604749ff88710fe2221409984d709f55526304863eaa6b074c0e8825aaa5b06fc24385a88d0b17442eb8684a9cb2fac2128beea5e355bca968ace9bb71b943b24b459bb60ee41d48b44a16b0d441a781230445422e0a6828c9c2b54b45f04ac3958627320e7c1cf186d2f7609b83b125e12e163728762959700f40874a1983a6075c1a74a158ca239c2508c78b0f061d92476c6090c751a0633f8e14870f0e1c33c9492870f0e1c845851729ca0fb4a9a44bf897e3c921c3c38715960dac5f84387aa1a1a0c1789549056a2f740e090b50f221a045c28679095207ac33e88ed112a20e4436838706c255321c3ca15041e56141a78ca7080e286417986b9060a099c1f988c323d62844a7e8189065a0e1aac2c20f23ed560e107826291db0bc447654d186f2534248bc1d707d61b0c2f04915922a245c2f04b858cf22e12abfc03700fd23be3b086f291db23bc47685e0a663092c998555585a255fa5f0ca1d05b62f825eccbd905b6284a89cd1392aa9550e3c1878b2a85045e07284f1022d560606381acaaff0b94513557d90064c2a3b6d3930eda4e6aabdc5470336143aabcc0fb167544e61519138aaef03ec07c8b46a27344e414a90e8aaeb07e412e47538ac61b4c3a9556f86f25472a96c3792a59525e06d84ec83d755d40f58679292e55bc168836b14413ed614a8fb4aaeb525c0f586792ade0dac506549785ca07ac33c8ac306d6525aab9c05300f555c6376949caadf2734ab6c2d1139d525e0f58679292d557633b955caad315dc9e44ac385b62b0aab1ca3f08f22912aafc67709455576251869e96fb007c00c80c693ef2df44fb82e105aa282a4fbcb7d13ee0b444fc4b7d85d60b945be5559824e0d52aabc54709c6162a5b9d55716e62d6aaabc0f701f232325b9c0fb16e54d5e9ab85a6aaa7083c12e4dbb9b76556242fc85f1b9913f617289e2895b12b427e4c09823a32525eec49117ba30243418481181d3fde7fb824f04863e2a7fbd0e704823fda85ac7ad0b513a7674e90b49f5315bc2a24a1ba5063ea450d4bff97fe3fe21cac3950359536607681ac97cb0dac1b08be4a8cf519c29141eb8b9a07aa1ffc60707fd513615b88c6a87f05440a484caa83322ac92c8dcc943750fc50d51f7824e0d4a6becd7d100928561788a14a3d3291c2418c849833402420a91f697bf0f2c3b4440fa9b220220f5c1eb2ad62f7c8f4840f18324a0a207c29505460a840ec92830d06129494186832a9e554c20751e985ce2f7a207c5c51ff2472c89c82c304be103c5ffc41523d12f7eab58bff2832286c16d8c1917bd50665ff956b18323ea26e6c6071b99306601b85c90f161e44a0c807b28fa006402782111d465134a058145061e0e825ffd56b03d607645ff8a1b05b62f7c132825b0c6e083c60c8bfd06ce2b325ffcfa92ad607ac0ec826504b618dc1078bff29f955361788a0eaa8f03ac2654dbb83b236ec7bd83231f9d52de01881e0970b52dc5c282eb14354b569ae92d5058d550620580c1058d54eea8b805f0d063b42a7fc4f90a410b16291852109c6143a0f5c1eb28320b12529ca5329fe0d9c1b98a3894a7294c154835b13c9313e50289ff0943121450142c5aa8e07ac2e385c52ad649cc16285fb189e5504250955f1ce25572250c5fb0b8e1a0c25092c30b564372627c5fb0b8e555cab185c70d06112421e953a858b1e443c182650bfa1c9c01f92730b920b14173954d05a20db4627528385ce4a0aaaed55d082a55a2ab5d5452a8d43de87b841d1f2542d686b9017064e42d2ab4d09705324352aa7c2e72a9d559e04880a4aa7b0b945475419a8fa00dca9e947d0f321e5c01b88bd28315596028850eaa8b0b9caa255638b8e39c4aae95550836557e173955eaac33e4c20d90e8aabf0b44620552582a20e9286ed0dd21c21104879551780be088a207c6832a2e103aa8cc0bd2a31204630295251022189aaaecf932ab70a647bf55599b763e52aabd555058639c2aaad0e905324262aa9c2e508ee29ba27fc4ff1f15545e98e800d2a2d52763c587832939554602e85090819553e1728a62aa9b0b44616528385ca0b44519440fa506103aaa2c2e505c22812207c6830f321e5c20792d5002e5512941c6830f321e5c2848ed1002e0304941554ba10a1a348435547aa8e524a0ddc1bb0b512ffe1b6835717fd55265f48ac986d62b22aa3d4fd06d65432527ca4f178d465e01e9196aa8b0174941d40b25060b1a42fc81510be4a72aa1c5ab0ec5))))) (q (q (q (ReplayFast.packedGroup 6 0x29a35dc6bf0d761e72b45c7090f3a1afc287568989aa43b2b43c33b09d90a3e05e828ead0b4c74306958900be49aab41c6b50d661e72b40c6f10a2e1bdab3fc5fd0ded59f639b83a4a5d706f4975567b8f724a62380c7030e0217823f0c49b0f5e213c3f09486a70b06f405987af0cd612249c25679834611c2b3bc49f0cee1ef435155e18f5a5782b3ac7b30ec557860df849d0b513cfe010843880ef1ed4350407580ee000403a4b938be6224c3558f3e93f327e45c982db1409310e62195e0ace7101cad196718c2a1e72b37d2750c7556be2e385d72b5d312eb2e86428f5352543d44c479896311a4fcc2f105ba27e2b36cdf1059a1a0cad155af8e6656bab35c2f112e959a6a4880272646014c1664bcf940e0bc45e7566783a60b3a8f4d1e92cce28f42408a3eaccf126c2448c70a3d347a463c566592e625d49875663837a1a4ab20c0590811330e0de83e48f530ea466146218f521882a7ec671287a590415f52718062078c93880fea7a353f45f940cb837a4f4406556618d6e1312b2fd17709ba40e2b2ec25b0c1e18eab2dc5d10c75595eb02860d0c75304eb2b82f105ca304a509d54f14260bc46055659acb22fb41d48c00acb30edc1d58c64acaf29cc1738a16acab1744ac4562dac5a4624270903caca701f4027805508e1594624493aeac9f45fc26b903c83ff0dac1b081feac9b15fc3b5564b8f161dfc34e56498f161dfcb1f869cac8f3b6415956458c6618b496256439e7250f4b20c875105558fe3178635258902de05b87beac7b18e43dc86a2821317dc26b80db2975040e0848003020558ee306863eac73062422a56378c1235bab1ac4e1174556168c2841322c134862fa8d20a4fb17b493e537b82f64dea7d4c7351f5155a638395849dbb1c2476e5375805a4dd225fc739097d545e39a9568a3ef1c448fb545d8c32545a261c64f28b9048609084c2a74f0f2c9d346238936188a9e7c495279d559602a9564aa77184ca9d4ed188be3b42b19c64f086558c65d98491176158be009801b00fd587e02a8ed0ac33123468455fd80a6588a80ed01d2c3e408a80ec4d509c240729a1d6192bfa4d0ab16c4dd09b6410ab15c61304412ed65da837915652e1e5558379170d21367e38249215d1a4e9d8884d0d2558a60ea81d105652e8e1c585f7006a2e8a847c2451f313e4606d84d7268d08ee84796271f2208ec7be5627848e08b47d3508f84a208e4122908eac4b3fac21e84491fe1438621e844921c1588e3098222ac43463427090409d9308f47644f73ac423dcc26a8f7aac43138426b9000ac3f135c878561d8d561b729bdc03d09d64deab0dcfc5048e3e02b0cc4e1268540de81b8441207909b6008826cac2f1aa436e5605ac0a106c2088fbaac0b58147df5615a2f60a748915613ac263efc20e9178ac27106420d8fc4a8e351c47e284131f7551c620e9470aa670eb4a995611891612344e1560f88363ddab06d60d1fb610647ea560d883a106c8e455878586561ab05c6a92c1300cc27092beabaf1b0caeb56078be2078a61bc1cd06fe30dab02c41522b9580e8b284151f8d58069149600a2c7580c20c841122c5580e8ae841322f148a69149127053642bab00d12122b20a748504ebf8f5e3afc9db5533826e09c2a68d4d12a662b3a9cdc47b273518863108694aa8f1e643cb9546abff135483d46938f5e1a4aafec4d5207557ee0dc8132abf307049dac7b127694ca695893aaa1174d548459328abef09ec0a283c7074557d613d83c9056557ce07386c498470b6c61155f1879a4aeaadbc7990f2e194414895b7012606b2af1c2f12bc557be2b98762abdb01ec12f53bda53e200a61ac04d041921be2b393bc8ea31d444374a23986a288aaf5c571279155c601b80a2970b15e4ab88b8526a157a619a9078abcf023c15955e58af21da2621c2f11885578e16d8c5098870b6c62155e194e60b7451555df838216a2aeec6b909de1bd2ad4c78b0f060ac43b24c3585e230d29b7c7990f2e56a49b78226abb7099412e9573806e55caaecc0e51595571691f8acaaadb0b744f5551daba654741bc82db2ad95476a8e95c4ab93572459755d781e2132aaeac56f0ec5574eae7836b2ba30db44f255cf85520de44e855c9ab92312aae6c4ff066247ae8f584151ff5572e59795c986e6570aac9d5890a1d0ffe02683fe94a30adc42f4a2394462942ac8d5912b2527d64fa83bb078227b24fac9f50772292aae3c1930b6d570616d8956a9a70b744854c3585b630d2511c2dd1445311e6238a2098970bc4a694c4785ba291a620ca3705ba2a4253ec2f1188128b66238a7d14592a2e6258a8a988f0b6c6234c4b85e2312a623c2f1188d2a2eae08a8a94fb0b7453e55c585b62b72625c2db18955406a808072ab87570c17882dd139d570e4f182db15b5570616e8a30ab7f004c01080a2a9e30034a7855bda47e0c42620c2db18812e163c58783170955ee3c587912af556ee2098d889e331e2c3c1857d1e3156e61298352ab6f025cad355b5824e1482ad9d1a7063a43aa8c7d0c3231e0c948e655b189ca150aad7c6f50ec54dae330936aab5b1ae418755ab8c063792ad4c05b2a99569e3288290ab4b17e447655a38c22101a597c2a906d62cbc16e8adcab432bbc16e8ad29bb71e2c3c18ddaab3f3a8c985559d9d460c1a498c9310552) (ReplayFast.packedGroup 6 0x16442c78a7514f634142898d190d9e3262672c58f0b22369253dca6b14ea5aac2ca858f14f633d42898cfd0d9e320a53dc4750bc61b145358a750b1e29ec23583e72702269e4d3848f121129ee2f186c514ea13ac2c687830f161e6433b8a7b0a2659bc78784431ead29ee33b8a6b0b1e342253ac5930b1e29ec535c59314ea29ac28b967314e12a0623a8a7f0b26339c2478a8094ff1edc7d44a79887a3c3a535ca750b2629ac53c856f0ada29c453f96ab0d9a34a253fc59319ca123c53f4d29ad56164c673848f2a7129e62c8859319c2164c2c88a7894d729d42c885931a521b1423a8a6b27963822535ca6b14eb59cc53a4fa98ade571c7d456738d8a5aac22384d5087a5b629c0c46b102e1404200819d0e72151a66ed57b08d529d628a851114ea337239cc7390e7a178253ac5110a2a29d4247837913b529d62478a749ad319dc40b4cdd99ba0de458346c5888e1b14b684d07899e16442c984750a3e1eec2db81c307da33845b484310aca4fac6db48c9899e2322535c5950b26333c2c98595091e29aa58ec5110b22341c1bc8b1c9a0710447794cf38be64e02362c6c50b22164c6818cf31a53338453cc48f14f1340e2c9858f14f7338c2478a7a99e71b142ca85930ada340c67983ed199d340e3628d290a5a15b46b496ab0a6216b42b785932ce619dcb728cd5091a340ab39c58d0b2611d423881a90f3a1c745389539091e339c3668ce4aa732a043668a7e94e333542478a709ad313acb5585931e6e3bcc26a841119a934a636283e90b2a164c2c795390a5a14c4b45967319f2338c2318d291ad212346894d698b26163c4dd85e30b1a14843808d689a5313acb5587872d86539c69456738a6614c429686c509d65aac2c685af0b5a59cc23284632d865544a7381ad1a5359e40178d28ad87163430686151a621e72b39c58d080e59cc3068d30ad17173c2178406aa731b142ca85910b26163c23a8cf71a1a338423185ad091a1a846874d17891a345a6d2c373193135563c884630a1d30e6284846503591b163628d55256d1b166aa84eb2d5614b429885330be65b7c2188c390a2216bc2d685150ae21b1479b96c309d63cdc69883e90bc61634b6e9539249e06b423284670a1e5a2c6d25539ad5617cc275802900724e04384c41b1ae91b161f485e32d561634a9c96dd0e121b1401480392cf259bc33b879cacf317cc6978d2908364e02362d6dd0e12493c088850f01ca18343625539ad5617cc1f485e30b1a1124a9c967909c200cc1f7848f1a6659bc33b879d12061c22a9cc85110ee54e4b658db0aa73214443b84e12d8a3cea61ccc3909e254e4b3cc4491b8154e6b7383e91aaa5aac2f196df187213c428996e32cf215d42f9853308ea00cc9c08411083654e4a908d58aa7318343209539016a096469455398a0e1634a9c56e7ad5630e4b71857509e213ac2f996c39b7a00cc9c0841b2d7e35d2b3cc4eb0bc6163c23a96112d8618ec47687092cf15b8e29696e2acf31834b3c4c39ad5614b461c96e589aa5b8e2248f3a987311242968f3b2d561124b6288810fd630e42c5815502fe05ec7678dc100660ce493c4c39ad8a21dc46286a90be61d1461c86d4adc3163c66c4d099a12123466c56df9aaa4b0a362c6c50bc15b760098023022154be007952eac2358444d355398cee59e428484652a711c2630587090bc159e6b3c82c49aab173c6aa852d085e112427596ab0b2a164c7ab8f3b0be61354b62887910ba5b749c08001005e0fe46bc94591ded5b76208841b1dee53046bc4d558c9e16442c784491aaa1444b6d4d558bc613ac7ab85cf2d5611d46aa85910b1e34142c184e102f637026aac5ad0a2a3552275c44909d55b6e67496c7891e2a0a66dc50109c614b497085d7098913ae20c96ab0bce187423a84eb09aa4e040198dc11d161a7c22386911e9613c466d44eb89d64cee21e8f1489d7111c2118f3b1e965b1c29685d709d64cec6e056d989c23c24782937b1b4d19362ca859101121934216536986664da2b6bc5011e095b5601f80a2a6cb091c9b256d382f257622f1c5e32d915b462248f4aad9311242238f4aad6f055405345e3ad565adc2f196c9270200bc0198449087a37046bc8f1502f65afab64c5492d915b3e91f8110ad9b138419d8102a6771384271859119ad13ae275933aad971354b62538189aa4e02b64c449087a5b229c0c3ef27025b12b64c5c72d8f3d2c78a94eb1e755b162c885930d5212cab61c4491ead5b066ba94f91de55afe01b96bd8122028a9b1c17b26c55aee0488026ad73023c01356b788361044b5b54c989ce5322b5bc4492d6b3bdca7c8d78ad67022c0488816a9db16542c994ecad634e04b57c5910b26036c25a56ad80960fe2b55c4491ec15aa635882fe840717dc10143fd8c0a012442883fd24b2512a2b0c56107824ccab53c7ad0b4d53f63a485ed0ccd4f5605d94fca7534ea42e293d4ad4b1b843738680ad470f6c383879ca5d70b949754d978136365ab4ac05f2d295a86319862d0bc15a7e3828726ad3b1ef433b85b7032e11c2118c01104615a6e0098021014948be9178226ad3327ec0358aaead2f2b940348a3cad2b1864205569380de01b44e84393872650aa147c67924d60a3c16456918b9e171c320549f8bea527a837d081088241bab47c017017a0894935568d855e)) (q (ReplayFast.packedGroup 6 0x135c8d548c9903209da3fdcd7d03c11d3ea2e80c52d291bae0a381c30ae206022b3d3a7028a0604275c03d17e912fe058876e83e31bac37185e082d3164c2c8859502d212fc0f88cf70a2a2c5c1bc8cfa85ef183420341f1ad9212fc0b484eb0b2a164c0f885150e46333c53a8dff0acd07c625f856f0ada0bda0a7c56f03e1052e0a7814a8b1b00dcb5d450d8e46148a25fc4bf02d2163c2ca96950b2633e48fb8b19196a0d6c64144bf8b1e05a42ca859319f213ac58c84bf19fa148c7198367196912fe2c781690b2a3344275872314e905a60b496c888631eec3db86f282d313ac2778168833311ac53d881682d305a427587210b5a148a0c5c9b708e105a627596c909de13ac0c5819902d2163c21886771a11118e07b8c8a88631ae42c6858f2d060f6c0558d2b067e32da0c5d6c9031606640b484eb0b1e11d423184bf09de26d42868681270210bc2f0870d086229e2286c58f033205a427596c909de11d42fc92b91a1112fe1f583e907ce3372231d6c9033205a427585910b1e13bc682418b833205a427585910b26163c23a8d0d137a26ec680818b08c6345437287350dda1a049e1842f0bc212fc23896c30832338a25fc58f0b2606640b48d0109d6118c68a85911a1a062c39a819d2b61118e0cc858f0b2612fc689858f0b26118a25fc18b02d206642c785931a02164468684eb08ea14345bb89bd137619dc3fd84bf028e1d3c3a286f10c5a1a8a3a7c7390bc210bc2a2450d8e8a062c0cc858f0b2605543a7850d07a615a4763477783ba00c406c92fc8a1b163c2c984eb0332164468687450cee055428684750ff6062c4dd89bd277e4a9c21787010de1062e0b481990b1e164c68085911a1a15cc2ba8d1516ee062c3a7c3c31925062e275819902d2163c2c98d010b2234342b9857516ee34542a486c70eee062c0c287710e9e500446d450d8b26163c5bb8d150b2234342c686b32d06324c95383c307a634b20ccc4eb2d9213bc2c9816914e25b2427584ef02d2066428a8b1c83331454b64850d09d505a60cc8169119121be267851e86bb05443a083a0833306640b485930b1e0d745934463891a338a1aec19902d2164c2c7836b192506660b4847506ba492c231816909d6133c23a858d0a3e1c6c3918a750ace539c2e285d10cfe1bdc39a856f0f3a06642db446389d61b1c3bb818b030a1dc42c98b69161203e42318a8119ce15bc68344638782118a384c60d29cd0d760b485910b263444670859102d2164c23a84eb0e464ae42468d0e82d316441ae81690e1214545358cec8e1316442c796da82d3163c2c8835d02d233a41ae81690e111fee2fc869a8e1316442c796c682d31c240b4835d01861fec20d84111dca35623fdc591150d1c260b4819708ea16dc38a835d0352133c27585910b1a11a428396830f3a1d5437785f90d36297a2b3c4190e110d760b48197099e13ac23a835d0a2a16dc286c56f0de50d761ae847502d210c4286846b085e0fa438681a90b1a13acb4184eb0b1e11d44d385e10bf229d434d8a61092a33ba286c7890a1a29ea218c1a90346163423a879d0862119454244318a1e14dc235435d82d2119c542416986ba05a42758a8510de1c6c218858d088e1fec3ce85312da110c621883e90b1e19dcb0884470892159a437c4cf06ba148a3fdc4491a65159e7a5852d1aaa493c79d84d7007a37021aec515099e13ac1ae86f288c7159c3fd886e86bb0d740b4851508ea15bc53f85b7032607c428084712d3a118c585849506f22c3a585c37913ad0d760b4851508ea2c2c1ae856f0b6e064c0f8850108e25a742318cf1092a29921aec51506b92c2e28a847514fe0d7626782f78de613aa0b4ca8507d20bdc23a84cf09d616442c781690996140401184710d0217e453a8ce90a2a2c2a0b4c59106ba05a4585cced150f2a1c5854af98bf21bba543c37318e929e633f840108e105a61ae847508c611c4200816888c713ac33b84632b4a29d620c8d0282d3106423a84710a0e29e426782f706ba13ac2c6841b150e1e7453a8f371aea135c2688dbd1e8e00e42d78c3924c605a40884a758ca60fa42fc8a74950f34c42fc926d0c7529e6267852306bb13ac2c8858f08ea14543918b2919d20d7434d8d1686bb118c4018cbd06b6326217bc4eb0b22163c35c8a7905ee145464c927b16520d6c65e42f78b1e16442758a870b1a0d7457c82f72d052be62c88677091a34721aec59109d61adc35c858d05ee5a0c231880306ba0d9c1b98c5885ef1adc35c86a70b22164c1ed80ab1a5e34ac06f84bb110220c460182f686bb49ec57c835d15d52a1e35c8a8694f313ac35c85910b1e11d440b867714f22a1e6748515161633b41b3927b196129e627585c92c6e106453c4a8588924cea0a5c14b004d29ee0ce84650a8d29d679f85e094d7123c5434a5f94d6297c6754a6b891e12345424a5f892a297a4dbc1a30a1d1b160ce85468bc705449e644ebace629ac36285950b26163c53d8ce509d633e467a8cff097a15cc6d744eb94ea339453586c50bc6163c4db851309d526de23a89b519b226dc9c086772c3113ae23a85e30d8a29ac6728a7b0b1e148ca3384eb102e11ac0ce83e70a824e042b989c689d71b1427585e30b1a1e0c3c587990cee59bc53c4ce594d616442c9858f1a1a34142898b2919ca346253dca6b2d56) (q (ReplayFast.packedGroup 6 0x1c1c15e8139027604f449a800b1e7220ac965889d10ea210ca968cc312e20e9c0e18517129a15f42b3400b86fa24c4012801d002a0fac13386bd0016226ca9687a512e1002e4be867111ca4944439894d12e24f843118487260a213c40f806500ce002a4a6c9310f7659e4393863912c2230c4ba42bd8ce20b6c1f581b91262009400e80150f921ffc44a8843105254b466182bd12e20e9c13393190f4b145cb3c8965022a01ec4b0806b1ee51bfe09a819b0ffe5b7c41481f9057d11b605c836b06ea1bfc49f83eb07d2178c1f38803137206e44aa896912c604743d28135033a1f2423687d712991e96498910303465b7c0fc82db07d2007400a87a510561f7c4a68cfb12ea01ec4b0849500d63faa4a6c47512991e96498801d002a0f9c15f866d12ea18e403d87a4a2070b6c1f383e9227611cc4ba86690f161ebc881882b10960af46618267074e0e8a881c3e907ce11b423a87df129b213c03589608dff58644b140b9817210861b081ff86d6256a05cc9310e0e0f9c1f5880306ea0dacb719619031a17742e5801512d224fc4b18ca7041e4a4ca0980b904f6599492b894d04ba096c173861d00c625841f984810842440c85186ff006a17dc0ff56e391ea02c44aa56df8e0e0d4ab1cc4992c715b6e39b83c926895b661f596d1a31213548bf56cba30e5b26221916cad8f1e243b356c392ea19ac4b144799c46471422091d48307153423c8182abcb1edcaf24e2990ee38a2b5dc98100d623e2b5cc7b50d394cb62f48bc70c064cb2b1cc49311fd4fce699869ca56315fc27b49278cda19ac48d9619124d1e96a3889608c471e9497592b12a590bbe1778622a78b15d49f9484190ea210423d84252c724f12b55c7d7019926e62c985911371241e1f383eb120d5aa63d782dd0d2909c617282709ec706843ce4d378bee3d8a418c5f30d5632d441888cb1a6d5a9e383834ead1705141ce4e338b26164425d4dd78e2a375a5b2ce3316c959e62ee85cb2d0159ce188827b194d599e2fb81e0986b181c61a56518e4e56c63c4876499f70f9c1f495b099eb33ec67a563182aa161a483c8f91006241a8fec44323f915c62b893f2ac331a0c1f383e9018a11cab08c19b032a0602ae3c2eb268544ee1f383e90cee11ca84dd13b213643ca89dc29b054e44eaad8c67708d54fce0a393f2ab0346e420a8fd8a45b031491655438f661a7caa1869caab317142e8862d162d54e6383834f0c2e42d2a66c6bf0989339e3de936c96cb339c5b294cca9b343ac19491cca98b2af41b58ba0a8833abcb185425a0ba432419d91dca803500419b8cf4a803500481183212025500618f833921794ff63ce853727ad1d461da8750a7af1aec2654b8d85b62e329e6c50109ed4f2e30a871129cd4f0e0da854f26ad4ef63d987270dd2146a9d1c55d0ab22f0a9c9c0552afd4e0623f8ca09287250c2ac8944a67749dc1aa493b91d60b6c49d52fdab1a5602953c9fb05b62e2a785c5f71e152f3e50682eb16fd2a465488bcea0970bb48254bcf979e291a548c2ed05e227ea50ec2eb1521281e50382e114390e561a38394a0a32dcc55380fd15dd3b0e8288abc97934fc4ac78ec28d5b171c3564bbd977a121c5e44b4993e60b6c5a44ec3a4ca0b2257ecafd06c23b0a828c2eb13c5412e4e582f115793ea635b84ca9e9b1b8437385e09e1700d47854f3f9942124c5234f0ba7fa0fba761c35715dd2f3e1758ba0951f2f3c17682eb151d2f0653982eb17813ad69f892649c670f046734c5d8f160b2257ecc5d06d62bf2717c7612cfd382614682890caa0e82105c2990415381e0ea805507ce00dcb5c420b856e192c105800504ed29d653a95c29ba71c1c1aa4a2b85aa0bac5154d138bae344a6d7c2ed05aa0bac5194da588fa2eea6bec7b50d45355604e952e9a6719e4a8e4d3186fe374c13c4d2f847e34b62fb8eb49a5701ec01d825c8b4f06d42a785a69a531254a124ba99752040a68ec3870d39346638895589a2f452c19190429a2b14b4aeb4d1384fe49fa298c6530a6210e2688c4592d29343e6cb8ca30869025604a845d086934262e885c90c75341e112886500ae490a03fc05304ae01fa681c459081533fe3e083fa99fb14b42654cfb864a0cdc19d904499eb33d41918335233133d682f831d20a133c610782cc904b19b424a882525d933be9de927a99db32341788a4099d70bb41788a0899cf2d94a624ce59e6a02d25eec2b1273d22362cd94408e5f17442e486408a57133c089962c871b15945ee4183884a1cbc09f93930a5622340c1887308a90c4e35480db1c0d03561c68312819f033c0c180d499c31e9c09c855704e133760599650911706f417880b327ae3812295c5a7111614aa66cc7150b3e148a668c32721610bf6355837f05f9333e33687ad2bc212747614cbd8b9e175c18890b4996f575c4014cb581be5aa2658c6390d3d316631886370bc130e62ea85cd0c792dde2e785c70c752da60ea9666964f0f743de86790f392c761ed811f29b22c663838350962f4d4434e4b0b87b60f745e982f517a92c2622c94c0950f007c007810e950b1c8c9d14a81837206f44f04a7f89ee146a53ccf4d1e3a110c7854a7586b6288a538c59b0b3a0bda535c08f1141297e2fa8e2f2c2d26f624896a69377036c26c89b58d5212e24d3c9a720a2135482549a789c2) (ReplayFast.packedGroup 6 0x47024c9ccd1213d26460e881d3047608a4b1745d38d56174a4c7c78b0d45262e0cf8f62930f17342ea8640930b075c0e98dd292431e8c49049838cda5aa24c0c0371dbd25fe1d3940092fb0f0467042fd86420bf21fec23907f925e639a95ee92ef17ac9b24203806a080a4bac5f92c6d25c61229626923f177c48f43078bbe0c1a4b6c0352ccd25a633c8cf081ab03b406a496583822a024b1c253275125862cb8b2692b7127cb4e4015811e00524abc1691b5525560b48e7492a705a46b2494f82d23c9a4a6c1691e4524fe0b48e1a927305a4750493782d2392249ac1691bcd24c60b48f2a925f05a4780492d82d23c7a495c1691e5924a60b48ee0924f002c15a80ad264524962d58976924706d49ab492185be4f3a48fc70b2b39208635b8820923712649f243078e160c1a48cc61326dd245665192d480cb019484482391f01244eb0a90a6921f157461748ff91ca0f340eb93a711fe0da4483c0ad12ba09a44a548ff8452006c0e881d303aa004c84990fb00fb08bc03e8fac8c8b388c8ac413f827e1912474c0ad05b6534c05648e5ac525a6a445c49f26e1221624a866325bd00963d6802490eb1edc9ca477983ae074cb53438582d23b021a2c8fd00d2248a1a1d021063242ea056c0ad0ef2222c43a88fb094d02b63bc80ad068623a41a2848711f6242a1a1c779068652443c8888511ee0d5c4794343815a06fc3bc838505e24ed43bc8343070a0bc40eb81d5074b450c1bf9122870b23eca488791110a26341b0892c86871de4056834303ae074c0ea949125420b1c3c59431132d0d1644581d303aa4a844d94343837e0bc49da888b03a207541d388e513220d0c159894e868707440ea8979053e0a9c84c40ad90ea1de444589b111f6270c335859503ae074c0ea9491058e242447487910f1602b40ce8885074a26244ca81d703a6075417887af037a450c891910507060e141a1834525cd23ee0e981d5254123e6b3e83ce91eb1e9c97548e990ea1de444588f511d2242247ac8750ef2222c24e8489136123c685b8319203523a6242890091cf01b403788e691cb075c0ea839d073e06743c58b689187177c2e69680911703143418b6890eb1de40e993f103aa4a84a4882c7032e56fc3c184a503a207542db8e672d3521ce14a908c906340bc864481fa3ae431419291928fdb075c0ea83c72d151de648c836b12a5172e0a885ca88af0fcc436888308ae1de4a8947a58026006c03d473f8d06563a381c5011be11bfe38d87210f391a560bd867181224faa30dc7030c35188e4a0836912bd1776005873b0e7e5a822ecc949121e01b44d645d3864a527a2e5c1d703aa1d041d245719b5e27e227dc5470a821cd42c5442188420eec1dc8b74884332441e08b5487d7049c38882c487cf2f0417882ed14010e4e8258ec28683125423d89d8857b10542098fda826317cc1f74025837e12741a0401d8f724db200ac2af0725002e01281311262007400a83e70842002c31c807b28e1002e00e801500f6009409883e72c0a24c41f587230c3a002c49789270f5e009423a8695057a230427d889d2bbe24aa27dc025001624c428b85ab12521344b6c44218016244c1b4891e87d7009409883e728e10af6012813107ce0fac0ffcfc1082a457a012c2bd004a002c1758912804b07fc005802505ca23a2012c00b0bba172c2ec85d3004a245215ec00b11d107fe005891b00160b6c474413b8f7218e49b64025801624c42ee8025123e0d5c490820f2ce65a9a098c00b124903363dc86390e4d02e6b4f851a80cf29248534065845a423a005c00b06ea0dac49f400b801624c42ee802502620d841b5806501725aea032c01d002a01ec1f383eb00ca241c033880312b5019eb0c8931130a26bc3839413137e0bc49c2861d2b05019603396191262019447d897f13261c1ca09848307e6222c4cc406580ce06e4b0c813b130623e4059848300ca033209dc9310bba009405cc20f0171019e0dc961912620f9c1f5898f130223fc4ce88030e0e504c2ca80b3134607fc4d5811d0f920bc424480668263002c1f383eb0842200c09882bd131e23fc4ab89a303fe06dc0588593023a1f243f687d7026613ec4d496390276034a27dc9310a2e268407d8960857b04c4210801d002a01ec15e84fb12621c8c19e800b0e2a177401283eb062204ec7db8fc11f920c6c41844fb857a007400a807b07ce51c409dc2db027511b642792c726350fa6994947a857b0dac4aa4131826223c40358956826304c4035813a827b1074899413b86d623d2098c13b03f204b409883e707d61084401800b131e23fc4d180b10b2604f44d581ff032220acae08931057e19a4a4741ff827e04dc4d28939278a15c428d413d81620b7c33682bf105622740c895e1027e04dc4d489a50ae224e209dc9310842002c2ee802501730c44b5340678fae034a032c1b912621f5c928889b28f6262c28a89850b2604743e4813f026e261c2b8893680170d840ff836b11ea02e41b5837508da002c22789310e0e0f9c1f58803003a00544b4893f282625d4b3596c30f5e122403288c10d2a187403d958280cb21d44618960801711b405c836b06ea0f9c1f58803037224c44aa8969127e19c400587b112e2145c4b08965090613ea005c93103720fac1f485e307ce200c4dc82db0ce225a408e86ff12da)))) (q (q (ReplayFast.packedGroup 6 0x110478b411b836e115a06ec9bf1a2501f601b939880f334ac04040698d5617b43a4864b0dba231440c882d1a610196199812f0625008606d84d7096d006e2ae85531931004e0ea81d303a202b403280210ef20b5c03e894b002625640fd90fb21120a74884401383ae074c68c806500fa252c01080ad0ef20b5c11485df03ae008c00d81d103a607540098079123a01a47db8f811f5a3e640ed890704d209ac0fe81cf0b9613347e0407d80ca0d144bd8021015a1de416b88e5074e06f43d38cc31096210c1ac895d06be01941a2897b004202b43bc82d7016208a40eb801b03a6004c4ac8d1912ce164c06e807d0572229437d83550236064403c891d070601a47db407d804202b43bc82d70452006c0e881d5002601f484940dd83a6075c4ac8d1912ce164c965897b015a02c42ef85cd038e075487d90ff263609cc1c1866f0f92046c06e898505521bc488586ab195e1b2c36b43598b961fb44b5897d12650d1603288f3004202b416b88c300ca23fc499402180ca23cc1a28065104e23f41ac897b11ca006c01085db0baa17643d787ab0f6225cc154896f0cee222c24f83cf11ee172c21c45d9929602b405888e5074e075c0ea8cc31096210c3fc92cb0bb224cc1e7941d0b9659f423a896b026a064c0b1827112de15243db85b68bb3252c05680b111ca0e9c1e5890725da25cc445896f092650721acc065068a25ec47283cd2b7d0d16486806511e60d140328359091e257a1acc82700ca17641ac86772c7a0aa43d0894686b30d6424a89728bb3209c23a87790bb2127c03288e5074e242c4b745d980ca0d664b9874500ca25421a2c93d00cb209c0e881d311d219dc4a18065068a261cb1786a2868b01944a181d703a61e041a78c0480cb250cb17806503ae008c0e880130bb20d146dd8359022a240c28b8908868b188c47383448c4723ac4a0806b122117664a1962f00ca23940eb81d10042004cb4d80a302f20f346dd85d91276239c311493b91ca0e9c05682b511d624ec48546a384761a8c23a849f128a250c0e881d3047623ac47283a7120657e24a1c01b00262622485c493121d24163d186611a5123a6474806511ca075c01181d100262414858909f064e3a0c8084905920a3a0c68b4905864a0cec741903286b3075c0e8899a80cb242c482890b00ca02b41ac82d511d5242e03288fd85b602b2032c82711ca0e9c0568065121619dc4a1835911fa252424f8909138a1eac9e3494980ca3d324a1c369104e242c03288eb12863cb44a44947815a23941d393c6928719dc47283a70eba1a74936849f128a261c61786e91285242e03288e5074e02b4485898d128e23ac4c8c7af278d263648585cd0baa18fc4c8498980f654d2485c3590b9a175431d8df4920306fc06847a58aea10e21acc01b03a2074c00987232bd9019623a88270bbe006c0e885cd03a61754009806506b21e9437a8511081a18ec03d94710476097c4a047a5803607440e985d50a2a1c8c3d2840d047637d48b1894091ef11ac28a840c86b319dc3de88fd0e461a8a032c475104e01941ac86772c7a23f21acc3591216124c4e14359892a1244484406583ae074c0328901132230e438c834f06b2263447b849d131124064a388eb093a2512032c475104e07440e980130cee594c480806511d612644a0490186d2251247ec5df0b9a01dc3784827904e240447e499b9f02508c7db490188fa123c4cd48fd9202209c23b88fc932b157c3ee4951815a0b7c33688e5074e25ec330966291870554adf483ba08640cc1929010904f56fc48688c311ca0e9c41395f91211209e47280ad1e5a3d344e389b107960f344ca895104d2590c79c8423104e545c41d93db13813d364728e9d874e57e2486c0ad05b61de6479835711ee1de4482c36d1219230e46195be920702b415a82d71275230e472801b0baa5a6c1e688c31e9a2404479840b11fa05e40eb81d11d3a0fb41f989030a2224127a6c0ad0bb6008421b88e5079a230c0eb81d105b63cb44bd817f02f243741988d169e5b02b447283a70f4e4f1a030c1a703560182795c5f90ded3ae602e8eb89e4f1eb49dc428d8136195c1464f23875657e278fc4390ca61da2780c31124713b860fc932f0c1e02da76fd0cb064e42ca761c0c3004d3b061de8c2e9d430b944fe4e75813e02744cc4e49a8ba11bcb4a44a189121282000c001000e0412711c035048a4a6c69b44b981b612e270dc7350ec902a604680a89bcf374c34e45e3a586178a420c5530cd62102395c7a30cc21caa6e9c7910f061c9a6d7c5e111b218ea22bc0b3023a01ac22b96aa8c4306dc03593910c4136ae30781d30bf21c7c93796830caa1782308c6112ce1002e0058f4c9acb002caac4d138016500a67dc00b1a2531660058c5883e3002c0f8458d8016163239cc00b0e712c5e0058b168297002c0a54cf1801659a2670c00b2c91050e005814299a3002cb1f4c8780165912380c00b0e01317e00594049783002cb524b8580165a825b4c00b17092bc60058af08d03002c3404b278016522a540c00b27112926005940c93f3002c95749bf80164c3a4dcc00b18bd26ce0058c86935f002c91b49ad80164d424d5c00b24fd26a60059288934b002c97149a380164a8a4d0c00b25892676005924c9333002c92740278016009a2f0c00b0bc1265e9328d0f2c66) (q (ReplayFast.packedGroup 6 0x1844d946a580c2323a31ec0612619172e03092808b3b018446c459b80c24cba2ccc0611351165e03089a489630184937442980c24aaa1fac06124d109ce030926283fb01843ce41ad80c206b20edce992662586a0d5c0610d762e220d3c06102ca1a920c8c0611d72102a030c061089210f478e8f1680c318f4258819100c236b20c8c1a7096206ac13982931fc237a411f8e7680c3064453c944f09c612c479080db099e00cc0d581a704e60a4c7f08de903fa3cbc0308a5f0e8a076a0d3c1a70f7e537c6b342738c7a16742cd81ab034e37fc030819114f2165c2cc84b11dc636b40fe80331e5e17cc270944f09c63c8435480db0a421c54a4f86db1bd2231401d825910ee01fca318021136a38741fa81cb114610d42148f0283b717dc030819114f2165c2cc963109d9069e7ad85cb0e2a064453c87850b2e166c3c987270a36133c27884e30f1a069c2588dac834f06ac03081a70f2600cc3cb960903b62e9c6978353267a09ca3cbc1ab00c2069c3c981db174e34bc1a9933d1c051e360d58061045209646968def1b0e582c7014623893a2eea1b7c5d10b9218fa0d5c5cb032229e4a94836f035636042fa8061032229e42cb859b1a76146c290878d09c61c546b686a90db6232c4078d37047e353a1b7c1ab00c2064453c87850b2e166c3c9802d048a172c311944f099e138c29087150e4e29c41b785f529321aa420a8ee88c47165ca1b81ab048a01842678d2c835706ac6a08f5b0f2e04bc38a80610c461efc53887231bbe380c20a82732c111e5e0d5863d1b0d1e360c88a7909c2135c6c095311ad918f60c8952914f1188e030819114f217a420e8f911bde54c47b58e03062637522efc8070f8a36222ecc139278517362e4863c83b7166c2cc8e930c461aac35481da862717cc2ef41aba89e133c2e5819114f21e143c9878d09c613c42e68f5b0e4e29c40d5824b1d261c5403083131b66368c3548415257d0c4e38a824b0be6019473e41ab8b961e4c3c28f5b0e4e29c4a2787150bb2064453c84f10b9a138c0d584cf00c2166c2ce8ab9156a2acc1b783f31b463ba42f983128ef317cc9a345d9a89e064453c84f10b9a138c3c684cf0b9601842cb859b025e17646928db314e21aa43bc8da28f1b35ec2218f1d1ac11de620a8e0f257d09a6355833f283e49849b441ab8b961e5c0d587850f261de439380cd04aa0b341344779832229e4a2784e3099e172c03081a70f260aa4985835304aa1efc69287171b023d0c06d8d7284d3018462382688df73cf408245cb8b2e166c2e5851a8daf0ab473885c725f11b2e15692fa8d471aa4624466f8ba21bd2311c061257e3a4a2edca4f1869172e0c884ef14f116160168049045e01ca155c4ef0ded073eae180fb188505f60bf8586820300349f340b7808213d45fa406180c202dc0d3879302fa0d4408041a186ae274a0bec06102fa02dc2fd879b0f2e1e340d5878503423b8412a92d103ea0034008822327c649da0d0c061016e069c3c9835302031c8c601406182fa02dc2fd810103f2073c155858506360cb498180410f26069c1a98e6b03a21e340d080611d2d16160be80b70bf60aac02081cf0f26069c08081f906a639ac0e8878d03424c0c76b83151d660186072941507460a040138a7100c111161ab8ab0855705f405b85fb055610ae01f81f486df360420a8efe8557069c0be80b71cd61e4c08081f906a61e5c0d585970b3608a41668c03019a29c428d84cf05560dbc6c085d91dfe10541ab8af486df05f405b8e6b066634ec6d185f3082a012453e8e3e855736541998e92839f05f405b85fb25f104060be80b70bf6040408c943504aa38dc1998d8c820305f405b819114f20404199831b065a073c2ed8e0d022e38420e7c5fb0f2e06ac6c68d9d04aa183c15581f524860034111410182fa02dc2fd8797035638dc2ed82550c1e371c0fa832b001a3b5c1b78222816f05f43df84451a4a0ccc1958585016e0404a50842b1dae0ac40d3879308262f1c42c87d5039e4d6cadc92a8839f17640e78d808b0b16143c987850e4e069c0fc8353180516160be8d2506320cac2fe81f9032229e42cb859909de16142e58f591d2d172e0c88a7909de17f43c981a706a607443cb878d03421ae4b3f830f061a1d8400883a324ae07d4141800b04c64d8430d4585832229e447786f50d723a5a0fec19103fa29e225bc723107905f60c88a790b2e166425b86230b0a380c1968dd902fa347a2c2c4b70c460cc41948ed7032229e40be8d22896f12dc0c88a79016e07f627781fc896f12dc2e5819114f2188c3b085970b3213bc0bf85848c47188c70183331b0d188e19783311b8d12de3c981a703f20d4c0c88a790b2e166431184f1096e0cc419495271dad12de31184b7032229e46ea80e5298d188e0c88a7911764a147278dd5062a37622efc3271b91073e128802b00e6149c0e745d98bb2371a2edc5fb04aa4b722ecc12f1b011736019802f1a75172e2e5832f065236722e5cd870656376225bc31b062e380a22bc2352a3509a62cb859d095209a21c1c36906d62aca1acc60f0c7d0d1697f843a85af00cc5d442b98bea0c94b0e42738d521aac6f78f6b1ba9076e0ed8e6284d70c9c5c94269a46239da0fec723266d07ee44d92511201076e7258e7c839f012421541c7801a548a0c8cf1d0896) (ReplayFast.packedGroup 6 0x97c9f8841521aa5a14306931d09525624aa8800d27fe16d43c680a084bf228487b407185120b4c9f88831052a01c4152844324ca4302038c29305120b4c9f88a13192e20c404788a104be5a141708295056a42447c9802f009243546e688150fa60b9403842d381920a5452682e321921a9403f82d31f091a9614a82e3149a55cc58e42e3949a0a4c14483dd10620b043c288110586032414a88e5054a2994307807f1f26105486a87032aa237c4877850709ae2ea434c81fd014e19546e581450d4a0e5c3c685e102ea18d42fc82e294cb0a54526957321ed293614a83df05260a2441882c3149a553c06486990c1e432464b8635014e110c8608657262e4904352933e949b0a4c418808f192e228413244519f26105486a42d3882a42fc688844321810326418808f0526228406442a1803233c2064ca651062023c14a8289052629349f88cf50cf21a7c9fb86a1195e325cb4287b528c218bc15082d31f0a11440648a5a99eb096caa24a65852a430c15290e8949b20c414a8289058633d4350967b0f6a32bc17082a11f0a430c0648a6513fa083c1b18a4c85430a947c990e901920a82657c295195d33d614a954f195f55841528f850836430a4a2c5131be124360ce88fd832e0602437c7890efe1c9a42fc17502da06b2169c65708760b4c29c8657262e0b4c48b83a085c70a5499384f712fe29041718b9a90230a5481082a520291e1604787852719178e280935c8b97271480d42d3811e195c98b85e308750a861df8a66852b0b4c15182a1052a44b414482931022172c9f88a6b1fba105420d91bd2396183420596852aa2562400693ff0952020c2da878c8b970f74160807f1fba51d4307808f0bee10548de87032aa247442e5905d09ae036c0538155065e13b2408c2d305460a8414a912d05120ad4149881127e2444c1158035142619e4b4291bd1b9a217c64b881509f2523c42b886f28d520461ee82c10586183c03f94751022251469684cf014e08c43c2905d121a137426b88fd0bf21acc8ea91d10c761ed42bb88ea928b023c68b878519e9204616082c300fe51d41ee91cb011e10f422380a7238a47543c28657256e4c5c92085311c3224342ba83a111fa17e46fe407f806e01fa169c2a10546476414a912d011e0a4c40882a305422514889828923b20ad46578fdd05a60ba4764494585460a848ec8945082610748de8fdd00be3b924a2c2a305420a4c14a912d05120b048ec824307ba32bc7ee91d9014e1e1482e890d065e00b445f8d2d100a137426b87c123aa47440ba894510412436486905c8f0b023c2e5816f00b61e1268bd38d19eb0cbc82e4caf85260a8c150829514d644b264bc2e11d41323e06d9686989346ec20e8fd098070f74161860f18050c2618485e0930f261c8e64c39a36a10547ea4c0581823b92601c63b17771c042cb42cd85a20b325d4cc130a2212aa5c9c63d00f511468608451217d2e262848408963b431c20e8f8485a70124302824f005e17a41694811883a22847ee42d39022189c169931e85130a4c41883df17122c74132825b1752023c1448e711f0a286caaa841b21861a642148415172642fa5d4c2a31fba0a4c04782891ce2286caaa841b23961a642148415237a2e4e2838df097130a4c535883090e70ccc865483187be20c41ef887296bf22940524b1d852627da55cc0e5004d26ce3a3874d22b5264e4d98992956b2ad455c89d101fa272255cc0f901f627b255ac9db148203dc4f84ab3a4ee0c3408f89c295631ecc53ec9a10ec529e619783332161261639c898494e30cbc8534a4f9332143a29fc7390a7d271e009899d06a6271c4fcc7810f221a824e9c15b0e9a2d7a4e3c9c300a201ea4e2c32f066643aa4e1d6df06a6182c31d49c18e9a1d2c90f49b38676345a4d8d0ab224a0a748c349a98a26143c3c087890f221e5435088c2934b17d40188e3a933751fc357498d8f7a1a82489d1391225262651382d513f9261e19d905688ff2fa45f8847f17d512163c9830e890312144c384812701261e2428c85092e320a4c2c653087514ee29d898a92fb1ce42a2497b87360a424b9c3d90bba07f24b7d29f277e392a4b5c335066e410a4b3c1fd0ec60f641e9495f865e0c5c824495d865640424acc329062e4502242cc7918e2121463b414d829a25460a48026929719dcaa44949a2c6587cb094947a582112421e91708e7b33d476f90148d8b10bc39e86c508e50a1e143814d27ba490a4a2c4f90a0252fc8de494380b6015c0d64941833a4b34920867b08e124f620e82491a5924ee15694fa92671aa4010491d8096094420b812f005601ca488c8af006a215ca35490da3ba50942708d2c921717cc9bc490989c2224c9798130920f1e74481c165035913d627a94c691ff23fc26884db20fd23feaff90828d6b0cecb1a4437886e10d432985428d671bbc47f86b30d6a1a5c34c81fc91ff596c377406180c23ae203ec06100f923f60308daa8c23018430848f780c236ba37fc0610dfd23ce03092fc91df01849fe48eb80c24f5a1cac061072923a60308c9691cf018493348d980c22c72465c0611cb1230e030966e914b0184ac646bb80c21aea413c0612d051fb6030922e8f7f0184b51479d80c24b6a3cdc06124e91e5e0308d828f270184a1c478d80c2517a3c2c06113f103ae03080ea8db7))) (q (ReplayFast.packedGroup 6 0x42e26f5cdeb06d60da455d4deb95da0dd45cf43839d920e0c1ba8ae49b6b37ac6da8cb49c770d4450c899c83d707ac0e9834c9c3b00fc9884dcf9c3a38ec1b58dce9daf0f7ca384bcb97960de455d4ec987062e6262fca1918bd3ae61b6836b16452c461b58b1098ab47d420a900695f73154576835715f531561b0836b18b52bd662a835706d62bd2184c8e506120e8a759c0ed03593a8605582390466352a74cd1fd24313a5e23c832921b9387e35c967e98d31ee43934b6396c6387c1dc8c6896c7387c5b14e939a66251a685c5650ad2342a1d0c30b1dba0c32184c28306120e8229ac5350b0d3a0e15693072cfd37664d68dd89beb025c1484c0daaae161a5fccc0d06c62fe26b2ccd103f91e1631c8df50f6a1e14a428d6505c61674005470d8e1a07f273ec7b91ac9264e07a89929cef19e4b154e719286088a567c827299523e6643872326890f5e47c83d686ef0ddc1ba8ace8b3702ac2cd4e638c22348a72cc37506ee2c42727c14b0a812cf62a6855f167938ee5578e3786f20aa25a7c55d1c6d1d061d583bd169d12161d18149090a0e7a2a2c7410a8915662af855916751eae3d59532978b2f142aa8b3e8ddf209c3774e378ad22cfa70ec36906ee0aa22a2c5450a8e138c9924e118cf257f2707c8e500161d923cec03d0f39346626e8d1887d70fac2904e0d8b8a1744377406580560192704c3311a59380e0bf939e9bff0a9c8bd4dfd87b6178460c8793216937be32a81fc9bd319546e54ddf802e087a5c4c061171206b26e7caaf06da2afa6dcc41d1f8d36768ab841d1f7136360388e391d120a746e74d898c161c4a67ad27b261532ce31a92f894d740d419d915a94273e0420a90a2938b4564221914e91ab42b420990a28b9732cc588836315e90e468a8843d229d0b9633a8cf485a31a8433982a3a586251a14ac9f906a10a262e589c5066241e20f5cc1906a104f601b92c903d501c614a83dd0512004c09e8071052655ac33c82e50c6618b43dc871d0b2e36720f5c8bd03d50a5614989f7051337a46f7829300e204f414a83dd11aa096c1088ddf051236346c4931d072236e40bc952f0a2e12a491882930546284a14acdef05260b446f48ddf052a29ac12d4def852604f47f0807104aa368a6f4cddf2505379e31c930a89fb209c27e4ddf827a18e41724dd98cb217826eac7ed04b537267e684152335371eabb8a9701fa2b4a6ddc5f30bee17bc87c4db38bf21d5c4614daf8bf2209c3784dad812211ca6d5c5fb2869368e939930304b51fb630787ec9b3b22341e840a9807a02a26cac12f0211363600a808f2b0e239a6c4c3dd19461a0c00a88e684df05e41374d878bf64c0a561c2c304b50e461c8812f1585360e83284151ef122361ec81fd085310a444642a397fe0a8c27f4d8181220d3c6a7c7891a9d04f61498d7b0279235601b953f28fa23547724d7b806e51f40524d6d8202506a6b3c5211ac347dc9854d4f8cb2306246ac8bd0c7911363a0952483d700dca9f807c827b113403882931a9e04f43dc869d03d64c0a09ec13d28160de446a42e585ca574a6a7c13d052609944fb4d418a26044a69dd27b1be134c635d932487ab0f542424d2f8f72379a4c7c77f131d2dce5b99051164134aea1a85c929e9348e030840c992f250c10f444d827a4a0a1eac34904c50e467da82a32ab50a863ac83d4827b113409e8d230cf20a84abf413d889a348c64b839125420e446519695027934963c4838f06a1281e02b82248543005c1504391852601c4691936d0f6a0e4404787b9089a228469293872d1a05cc695823b140d34ae691936d0f7a1ee41ee82c12b6a06b2692cd23089a4db43dc88d29a470a4c226956a84db09b45654a0785260b944e58379140d347e2cd82249a33138491348ff89ba23fa68bc8ff09c2488a446c73b0bc10a8600682a08e1b223438685e0947327441b08a38817302e429144fb995a13dc2818520889b13ec09d844d09f513f635d84f6853300fc052413d827a0a6427e4cf58016374a58ec03f291113ee58e8cf5007613ea67ac293163a0ad4056925703d60a54689801900f613ea678c51b0f665a7a657c6bb0ebf03ac99243d58ebe07f20bbc1770b5e07121c8c39102d60f52624c611081530e683184151ee93066387870b0bc129ae53582c895872b0c8074ba98ca607f258ec29504b929962488a448a1703cc49342978a161482038c07105260a5c97d48319872106c2088fd089f7098c14ac20f05290a5e038829325f253ec2e385fb03d620c47388a4d052e13eca05871723ba0a6489742a5a4f6148214bc297054a44fc89e4a4da91e286a418c29300e24be40f5803f23ce029240acc7906d62c3a408ccd10ed1024e04980c68f0b1e1c3cc869c8d4b05d40e18521279a148a27ecc19083a104c7f3413d89fa04f47d744fd882610547d942bd857a312227dd12b05324762173c08f1c110b8e6e9948e85c3523c98542d38e0e1c9a166c7b50d3a07ac16889ad0dc2374a14ac2e715f90a2617384fc84bf13ec2c140c983f202ac0d6899d0fd902863d9876480e30a4c14a8831011e0284152807111423e12038c29305120a54418808f01920b4c03880a1054a097c9f88415217e5a1430684070952562428a82cc84bf228458e40a1852620c4047829528d20a4c14482951062023c06482d300e2) (q (ReplayFast.packedGroup 6 0x37e494f481f9d92207a80dc4db09a243c27accf592b653b2676490f5063a46ba79fc7890f221e543864987a036261a532ca651e7d406e85b90eb0672406a329c653258547560b78b5ea3a305d40b688f2a3832e5c1d68b349a3b34745cf51bf8e72151a65cc63926210d8e1b1836d06ae32e260cc42f1831303633b964b0d3a1ed4606436385520d8c62b51bd89e6532a0c8c4610321424e8498a84a3773f0c20a9160a36b127c2034f9d93421d927c3c061035a064405f802697b301c45ec4d818f6a20425eac36317a9359e208841b1f0d2c8e07288ca94572c8c1b68ae88343068451c47fd880e10242e787fc911b22341318a2a9a4714542044a2b9a46359c24f8d81111a1ef434e936d1f3a51c46e7851707da28aa7ced5a30c2a14544694d81911a098c1c14d678d3e2236446871d1b021a5c6b34d819a46223431c85150f7a59ec350926d2b460e0cb028f9d155a0dac9534d678c720d7c1ed96a72dbe047c8c9488d911a353e6a7930a9023004c4084d4fa3ee147a659ccd1251d23be28188ee911b32cc6b386971a46127c3de80131b9e18d4317825b0562079c58e930b111a36042bd809d225a26746a7834d259a4a7c21b4d8187b6004c91f80a311963602659cdcf1966096a6b3cd230f7a1a8493692990a225474ad196051621348e6918d670f72466eaae869ca2bf11740d64da58eae1bfa172c0130ce60b920ddc06b037e4d7c0dd41a5834a27323a1c3970e85348e6b386390c5a457c1ed96a72dbe1c1c8fb8723033606540d1811f1a4649ac8c986770d2e466c4c491b51f3a4a9c6d293872b9946d634b83df1061466e6b3915f07b65a9c38396df023e464c34b862d032a066c8fb8d230c7258141c151938f72004c4b988caa2bf359c31c835ea27f2e945cb8b9f0b4a2cd289ed15b22b21d1c8aa4fa197524ada7ced605049608cc7d084111f3944ee28095a2a26746fc22191ca9fd310447f4510b8a2613f4a03488d802644cc446878922152c46acc8b11055136b60458dac86bb3efc853893d22f1026e04d835c9bdf05ec9f54a03a9ae37bc6e5448b891e122c5014b2da2760dac59643cf8e6e0f3a89dc2a906f22bb2596c36d165944e6afc8b82a267004c446878928b5261632b809b130a1c32897c6e50dda17825c7c5a324a62404a3c80b1171d44b604f809d18bd44ae45280a2971b5a9c1af4aad955a272a4c4c9891719444e35d84c49f07444c198831b1f05444e7e783171f29442e60c8b95850a028a5c6cb8d13f92ab616d8aac850b02441428658888b08fc1258f8a86bf0d7c2228b949b4b562c6d28a02881f103c0f05109888245c23a1c6550e85440e0bd80a68c2b5a5430a50ff8c1a348a807d23b201e456a2d2d3fb0b49030e23880c327a543ee85382451f7d3bbe3cd85e08c2b47dc2038eef0c2a0d4a873c68321cd43de4fe84931761439e06282ce9a0f183c6834b8798320d3a36fd0b510c91b6636f85bb0db12b865c3935c888b0dac222435f86d20dd41af8ae09e57250c9e94cbda7a6006465e471f8e3e1c642cb88271e55432e18d909ea01f0cc485040e981d20c427b1d00f06d23d8a532c49514c94316277858a998b2dc41d68cc48f5352543d48c7ca183337c1e08b66a16f0cdcaf44987930e430a311c62307820eb466350b388f61254534497f84fe306239ec97f0e79428e0a58546a13323940bc96dca1271d5c3cd508f866a0e2a846d15122fa450c891806922f542260b9816b035941963c88d4ea0c717149b95051a06a456c19391409ed73dac808504b840a03a2759c03326ed03a60748eb2924306f44904d178a2e373a47fc8ff1a2d41261b58ab6a07701c41218f0a88672ea4219502f89a240ea807cac506ea2dfa803c3c12bf13f9e5d484389fc30cd419191409f9b1ecc3934fb595d20dd45cd4faf865e0c6484f4f75960e31cc07b8b669753193c5d44ba193f62e8424e8b9e9e47563c7914f738a5a131a53cca7920220cc48214f6b867242c27b1c36b15553d6e126823f21cd3d661908337216d3d3653890389e87429c8be86b520713cf63df8d1e94d729ac8504f2f8dce165a4c9d039067645f241dc99310751fde3ba87f69e5b1164a83945886bb2f241ae4f23913e07f2790cca3262e48b278ed27b1a2a200a72cc5cf0b8e18fa6fac1451be9313e81c84df22f90d766cb835d0d5d2ef68ad84e1206917362e885cc8c472d841d78b748943313c5de8c4f0942188a5dace5917693c5e484909e9e07306462f4eff80224ce248ad45d0c3224524b9c7b912e50b8e31c82e2936301c44d84269866609a222bc04908ad342e1de941c80cb13640324069864201a208dc48302352d162af8d0a8e832d141db87409a3b01c4791490980662422395c5530e55344ea488d1299f701c468e4ce18b8e33ea47dc8fb19c109ae270826a9dd301c49144ee380e25802524c013149126ae00989aa963b0ab458e45a5836a1692362c67b0d890a1e05e82869dc300d4a35488589124e92101c0710405166e0fc859a85d30ba444245678796159a76fc2db08d909c61de8270872b0f6c1ca4edd899e4142412c2df10492bc60eb8af09bb31394a704b8788de51721c3c071070d2de6685856316f10ddea328d0b16e10c261bb8b86829305241844b9180263762515ca2b14020b6c5c8498985d62622764c3370642) (ReplayFast.packedGroup 6 0x1c145274209867e08228fec44b23f939ce73984491d114d6e34b935789622b3a9a8c7b905ca1a724e5c9fb06d6272a681c60d1a054d1e53a8c46a5834b0403d533d84aa0964446533b805a5402359c5ab09450c9e39186b286030c9c1805009809e031a56bcad705b6275a801c19d2249377e9408ddf08713e6e923821f11de143a0afc1b102bd116e22d900895132a2412782371f353d668018f5900354ce620a91e4a66f3e2c28f53318a22575a997c5ab2c5925be27b850112dd1416282875ea6531d2c4d9918ca64f461c3a491888e871e4c3a181fca64718141064c1998324192627c723189d17362e694ca928331f43308c7890e32504438503f8e6e1edc3b246118c221032627cd09299514f623980990a7a262a4bdd03f189e3da204bc097131619544bd51f9a01a10548fc4f83ab9a106c7c14cb7996e49ea6eacdd504c93b5e76b82bc87370e6c4c5531f8eb61d544c5439b8736280a1e7c763079e1daa98bc7230c8514f629e84388cdf17143374923978236922adc55b12454c3e9a08ca0a61b3cfc2875305a50a4a02788cf1126761daa97fc32723b53c463c087891e220b627dbcfb71f8d40268c59009046a446a655c78719554bf681f841d1ed133fe67f88dea5e737c416790e72b450d1607780990a720d12975d0f321020c8c8d652df9a5a42ba892c1a301e63b0a846d1552312461c8a3806922490a7e8bd915122460a7c84652a785060aca8dec1792b892f9e95391bc88ff11fc5f351a383562df426644bf836e12fa89bc53908692e3e0df8b8e9f6f3eb47dc8fc900d23eda801d1c7243648648d18069226d3e96801824f046e3e928eac44b088641aa5f0c07117c1019e8bc806722b90c7618e9032a1f7083c9f8495f9076257a7f0c38714360f740fe4bef846204525f5d0351fc242825f3cbeb17a62fbc3b68be69eb7029c01e91d492bf34b44af90b08a8310dc2a04f1789b613448c14e29a716281c1644cf98116031a652d2df09ed257e6968f17202123c64af88f0993f13e4714401b803632925e6c58f0b26165467c4445888a43ea5bccf5b22f2091c8534b4f974257e25a0c6792c45045601e81148a9b166c1134149803e0524148401b8036153464f4a8d969e2f345a04a899fb608d48884951873a0be44a8455395122a0c2a98a8c86ef0ddca328b78979b157c5e652e782161662953c2eb254d46f64fd82d514413abe75782a8951315742a68a889e3f0b6c61840938582024a634c70118d13a0e3e9800700e52c5658a8b210912276a6b3ce8329f5069e0cf81a6841708dc10544ff9ace13fa68dc55f1a3539f639191bc80d30a7c0344c07876e301a670c5d51cf92ae60098ce083af075c55c43d58f020f52559c6b91565300e0e98c029d070ac474148f991ca23e26d9c75d1b6503260e980c8920f00f448346b38bf21aca0d3c193034d188624d86209c1f024478f4c1b8f66383a2a2c1510a89287e50f8c1aa5c721cca959238821b04340858026a5bf06040a0814709994b761c382c9143503b6187830d01da4c6296dc07127a14b5610791f68e17174438590b4a0bf249c4df9242874b0e948a8459983f202ac2cc5025a04a0aa267fccff10a121ce82f92d510e6405296ac32d0656408a79fc7811e7d4b4659684932ba5430ea6c832d0662430a366c6cd151d417e19783290662417a964d2c920860cac8ad52c9865a0ccc81a502586f22b4a757c3791531346e2b48d1a9a4334848ba4ceba3ce490c48680a2989f08f4812421fa48e48b410f4bd1989e45da530ceaf14c128766758a1d17a14b1e8bf903d09b246220b8c2111501059e0b881670c794b16adb8472a37346e420991d2a583559428f4a6f891a11dc2478a6ea55f3b0c23851bfa37e291c24c8ca0a37f126c24b8a448297052c8df52ab84fa48ca0efd4e303bd4a8e8b384151f914a6e9308b64a513494ca7b518f89b65602805d18f0832106c8054c41abc63102929cca324a54a16b3680c1018a102288cc9ab27d248ca83ad075083a3dc2801d003046a4462929d2532d2a1714aa0528389d253827c5c511280d346e2aa8d1a928308d41158f8a91fb11c44a088fc9d6b3ad43575233924e0b1a7d5c237049e3eaa530d233092a124453045a1a4a651720fdc1fb0b412ece2d588fe96f72dec6234a6397660bac1768a62a503328c6cb922ca4ff1374b275275805e00cc7b2526f83aa084c1618bbaa4d30bc46505267813a027c0134bb393fa0bc45d9526398f20bc451e509f863e3f8484f5261807a2b2ca9580e307392cde1d48b36a4a7328cb4a89ab2caa0b1a927c04117e949362108b65073e23fa1aace9f261203841aa450b858e06740d1850aa4830b244d582c70f221e2c49380e52be53fde7fb90a722f209247df523b924e490a90ed22f022a26740728354960b0ea41dd8b04843f517410f962b00ae11ca761c0bf1d85463e90e841d1ff52f1659e8bc4a2bf1e04b634dd19ba2457a7accf59231d48de63c8495147948be00794a2940b12342478a04a45327c41d68a548c4737e4311522386f22ba28fad4150df2475e360945a873306b41cc80e8a1eb2d542aa8c88a16f1cd4a66501ba03642da878cfd9083a474a875c5650ac62d0285bd68921e9331e1dd83a9198d2b8e57183af15e50e7e6fc95d7073e0e7435f943e994b006c6524ec9abae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc2fc863b0c1e182c896930a92d31b8462c4923867e314a47ec8fd25851c6603b93170e31222e3c095b08e330f3450880770e32222c15985710bf60d64164488ba56a01dc04b8e5909564adc4a34719879a1dac0bd92b500ee025c1568d97095629844c38a91128d10163258c36872b1d6c3aa88271ddd01de3da95f1012e101425183950c7201dcb198e92872b1c644468e6b07291c6604b840509464d3c9e9800d26220e5233ad3f72689101620286218bf64cf4215457da56e11ca202c4050afa15fc33b87b5079a02d4310935726891886202857d016a05d40b6809d0cee0f3447287370e6614c431081ad08e639d487f4621818a543a117c049045e4cea2bec6770f6a57c41e688e50ed61da42fc89a11c1e18344868472880b0e5499e9320873717e43378640872b0f341cd87990cf24cd433a839502ea05b4738807d11190e561e688e5142219cc33a800b266a15fc33b86790566579c148817502da4e9c35c94cb04ca0974804839512310e6e3da83cd11ca0e6c03b869d102233440bd80b50afe4d6c9a2439b879a239404b96b9073615fc202829b190e18b404080a1111a1c6479744058c66148a1cdd6b90f6a0f34472876b0ed217e4643829ba6a604a6040888c812f1edc0948013012e0a6c39186e7059f1b8458b429b825215f43db8763012e05060098115990e592a04bc57d26e216d408a8129012e1dac1e687b70ec61cc4118888b0f1e1cd46d48141038e05ac4798f8b11d623fc1b18127266d060614d8478812f04a404b81c71dca060428f857d04620504009888b0f6e19bc84d840b2586545c7d48803044e22320c0c181012e08c40a0862129860e6c9858129111604542be84e51c5a4b3c376801316d218843db906503fa1d5c4d09611042e3c420c0c1290dda004c5b487b7010222349a9869c812f4dc40948141022a16d43db857d079a3c640c0876905b2025cb2588110bf20a3e21582b2828304a40099371022a16d43db857d051e0f3404f936d03021dac40885f9150a1cbc307814101b90a3e2be9371022a04a411886790f6e0f7416788271116188400986870e8a10140e394fb051e08a447d892312c2312434e91e7033a249c30586352996228401485e1099e1394323843716be01c44b48443089645b24b4d60312d24b7a5afd0dd081e542c4b4d0dd20de0c8c9758441233d103e2f8840e851f0b3c09486790c421edc34e85f92d224d4c147492392c219e41ee882712d21a749ad85111b1118863db857d0e6e2f7a167c7b70afa1dac3b183cb0e620b3c202c23106210b3e2be876b079604a41ee93490b3a44d433c9371080a0b3c0ce915f111910162be876b079604a41ee93490b3a44d43db876311f619e4921869d03460d446834129a6e24acc00981150b6a1edc2be813f073604a4af883cd1e32027c0c087691c1e06740a1873308e61014201800b225e147a1cdc57d1e2e32aa094d2b326e204542da87b70afa04a4375961103020b6499a8e0f16be06741cd803f08e6248c288851725e61882491c57d02524cd4959811526e21edc2da818105b20e6c6518231022a04a4375857d0f6e1da439884cb1c1e04549b885b50afa06040a289228c4341bc23c90dd05360cd43104923943640dc322927f2cb104a69b892b3027e004c0b5892322be36cc094838708be304ea388b1082534dc4959813f0026248c6d9816b22be08c41e5927727421d5c0e385b50f6e07f46098e631f4213943768e2d224a02548448129069609745c65125802648b450d94c328e2419457a4fa1827e1d5c3db81fd1cc64acc00989230a3d398e3db93710b6a4acc0b5813f0eae304c00989230a0655f2609c5071cc504fe9599371022a1edc2be876b1b524d243b183a7079a0f2c78b816b14061cd439882311f423e2c46588eb11fe304c8928461211255442e29303027d4496609801308e6449401f813ea3ab1dac3b4866f0bfa268289ac3cd1b95426e2e785c716ba29f2837d1d520dd257eb16895e8537437484d829b054e110489a52b3894a4dc28afc5b5006e2e4a7a9c76326e61ccc3988c589e2f04543db857d0f1e02d49d08762827f20ec6518bed1482309c6448c8d027e3192282c5050359045608a87b70afa05e443a8e0e91a73c5cb684115a6e24dbc04e8165007a04541e688e50b6a1edc2be8f1919561dac3b482d909e619bc56788270e6e2684a7a85fd1c76457c46989431ea5457e9b783cd0afa1dac2798c979df64b5a469c26111a5186e986851e8acf097404041158afa1edc9b783cd0ed24acc373915f1956239478c859726e216d428b85670e4648bc32e81151c86186ca478213042e3b949a3947115e9186ea82803d02ca38ec10f8c9726da129208ac5170cba16d430d8d2308c209cc08a52b38afa4acc9b7537784ca2e628afc71b22bd4dbe9b7851717dd4dce4378762a6df05e43db857d0ed61da499a8cab09e61cdc5918cf50a3d185630a8802a6d308a404081da8c430aa45628bf317d22f4c3108a0c8ddf17e40fe8cd10ddd4d96952947f284121c624f926c83e721c40f9536182724e5a526c38714993cbe0fc80ab03a63cba033cb791e9a019a3cec17b0f39221621287d710da22125a1c70725251886058866d05be188254aca9506d62d0a9afca19069e1ae42f0535d8c9609e25c6cb8d1b9d077e2fa81de949f) (ReplayFast.packedGroup 6 0xc54196800881832544060824c84e71884139803d2b8a0274a428e3b2616571404e816f02ca09cc01e87b905b25214697801d0d3a38ec48c84f3192e223216cc03d197109ce00980e5004a4c240b2816f013a166436d888c833f067c0728c47055a0ac498491f50b3230dcae5420785b24cd42cb419f8026009401e95c502ca05bc04e819f04e606b40138123268d067e0d18c4714ea2c64ae5413f8f021e243c8864e822348fca634025804a044c2788787103e0f8c0cf81110f1e1d9c0128f35040a10141ec83dd027e310417e8b6514b104fe7328e8f1cbe39fc71c8e8909b601a2012c17b103e0f8c08880250102506c12c8055294e383a012c405004a044409f817b103e0f8c0cf8f35040a259c17e83d7040e1d2c6a58d511c06351a1ebcf3501563a3c6248e5b056e0dfc1eb42fd903e0f8c0cf8205080a04441ee8e7f187a311a103c9671b1a10140128111027e207c1f18f35040a0f743a582071882397a103c74b09b602ac02483210d561b744629259105a0cfc05583db05fa081c65f82dd1c71259e40f83e3033e081420280ab07b60f7474a8e65067e288a40fc1d9004a081405581f907b600f49858b8d0a2e096c32e807a804b4d8c0128e7f08963a22012c02502f204443c787990f0e1e544b34025822233240128405040a207c1ee8c4699931e1c088878f0ece10141ee8a8b0aba3102012c205080a04443c7878707ba3cd40cf8767004a2a2c6208c470aba30f67a78ea506423b1252cced30e8e3b32012c7870f1e1d9c1ec83dd1d1e397c73f8e391cca136c3a5837f00d2332452c8ccb004a30f20cfc2050562067a701c0ab07b20f7415b837f1879363611480811d4110163cc87870d3a101405581f90251101699e8e0329ae08a401e8d8d07c625b440280a52206206404884051c15380e114933d05260f8c4b688051032380c70585490809382e0558e0b08863d247448def011e513472a4e0b81563c4c7838e6d1bde02140478e45056e4ba2701c6711c1628960bc82b2880b0f8c4b6880b114e0444102844b1ebe3ab476582b90e9611047668f1302f219c2088c7990f0e04449be8405267a1a72202c111080a3cc49d081d10f0e13cc39186f323aa01dc91f84f4880b044449d93a1007a0f6c45d94ad144a02ac1ed83dd268e3a1472f8e391d1239e42f48605062a1012512c3db07ba4d1c73243d787b20f745128c3a822304441ed835e8223380c39184f30bf202ac0fc8795007a096c08892c10a46025ca70419fa9ae067c0bc83d69cb302447964111807a3bec0884e0f87b639642258ef51c1e3d5272cc3db1dd63d14707c4130b95380eaba80aa95874efca1693c890fb08f443e8bda858709f416187911586079c62f4de19dca36ce0298566980f113c96149039df63b94291922b00a2013c0e1890297ef138ca6d43bfab4a17e435b89ac8757301c1df8bf7075631ba1dfc745077e51b26cac14523ea0e7236ec5f30db931ee0a6931891af235cabc8b3491af03dc84a41eb8caa55442cb87390e8607aa126cc7b11ad092e126824b1fb535be3548de09a4f18bc132490b89c2242a1acc25506b133fe093928898b309141978d948ff7106469344bb8bf235ba1a7c0db0fce04bc08242778c864d4c446422d8bea00b4198824503c508ae9e5834e801300248d384492365005611683648013452c00a910f18b242f400488050405002667f91a11b66316485e91b30be20054887822b00e2206492c88771b9a4674a778459225200d43258277000a002496787fb0a4a1ff42df84f9097614048d54db3802a443c15b9129056a33fc8d0809b055e0a3267fc4432365269e10785ca802b00548d8914b134e1a348d949a7a366316485e914b002a46c412185eb00e225b440387c5088656ec8d0919d089234448d3401599fe31248a580152366316485e824100e23c2c221844b099e46848d7817f0d2a48fc4d38cfd0bae53aa00ac415233a017c307840d2d2a31248a580711d6249eca7b92890d060054157927b11ce534267fc07f1f9d177e2f58249251a105c2ef4cab8e0e3f3262ccc490562312401f91b30896110c8d78e03234131268cc83df22952f866f8927b25112f565ea8be0834f0404027800d034e05bc31e419182e606448444c059f564472535c7b52ad50e8694f8803074125ae535896b1ed52f7e2fc872309de0e5457c4adda3163f1c67f9164934746147e18cff22c1193e0fe86ff16ba268a10ec4f325ad02f603b83cd043a4c2c3d99651043a4c2c56e873306be02f404b878526164d1c524864f095639cc37f4add843a0d7c98580bd0f6657c43c28097256e4d1c524c4ab128d02f637086e7149202f41e688e5137e1eccaf880771a1e16a42f08213180a098a2d4c733281108761e688e5012e0f6c10e857f2c9a1bb416c86e91b9e2cb48968217225e26842ce87690f3e259496885a91136494410795d3051e02c4ae480d0851f40941b6836b15b9087604b852300ee0f3447287b30e0e1c9c3738bdf0e6e1ccc4d08c37042e08741474c378e0e44b2147c3cd1db20a3a5efc0770f661c1c39386e10dce57c41ed83cd11ca025c0fe8681277a32dc89d8614945728ac75c8e368e331ae49d34077879a1c6403b8bdf0c6323943d986310c6e3e725efc3cd00ee59345b4c0970a452d7e4b280d0930f073c62340778e46)) (q (ReplayFast.packedGroup 6 0x164225886b21050fd622c86b286b317ec1ac42e393420fd211ec45928b1083628b864280b301648388443210d016684380592046083434f8b1d2062192c0e684c30d3a1ef404890850bca08f47bd9043049e1a1c017841d0896420c17190672b7619f430188ab115e113c45187c110ae10d4a5f83ef0a5a12bc83f42e388b2128a106c059204608f42fd933d25a608342d0888c841b016481185fb267a0244843823d1ef6112483c869909864b4c8218dc520ce105422590830a621e6c32089890f7e38a202cc23d1ef607648438dc50892110c83c9071041a107420a908520ce183468194ef2aa201640e394f121120aca106cdc5208601c4843823d1ef6090422190710122112483c844b210614c42618f0b041a421434c81fd099e16ac656420da08601c411e8f7b0d0e177c1068d1120cd08f611e94f920cd08f61719023047a421434390430dbb00d42f580710486547ca1995ba8cfb17a412783fb24be56ea171c08105c6094c11e867d20ce015403c467d847a104c84242e38cfa4aa4821867d070e01c411e86dd18160b8c34e8bd927822fe236ed043047a552a33ed043010208a4129902b210e08f484286050bca1a3431388ab1032496410582ad20610d9e1148080847b421c11e844920f108f61b380810452096412b9023208640ac101880524b208f48338dcd186a0ad419e934686cf01fc34c86972086421c11e906720560204303804d00e2371411482590c5e18d4811896d088620148389259186a3aec19f903100121e4c99f423da10e2c242219070845f00dcab3420da05619f411e8605009200b4a8f880524b2083440387c50bd61074a888367045d1aae18b80088cfb01c482146458cee1e5a310d57b1a6a11cc3c489b68bff1ef49f94547875e151a2d4cf1f1495151e61082db147512fe5828ae289073b94a90804f00a2217a229c1f9015653c402b805b10bd10ee380852087c71ba488543e1aac6120c24c8c8287af18e429143558e4636ba1a6c1a306a2281a103cdf121ce59049794181814e00f4052947d012213c400984e7038e393c0128f5b034652240bc820709e6133c060964d030232746b48a6d1eb247d41a3888c830305e401e80a50122522427880c1069a145c0c0434d89e605e4b26803d014a0244278801309ce071c727820701822984861801b1d310bf69e9888c840f465c10342cba7160b2c6938226853f401420a91f284e744c420a8fb0840f09cc047803d2ace081c27880c1030306049784273807a0292103c5130a2e081c0128f5b038e12ac25181a3295e1a5c239420789e2465c136816f08a613cc0608013007a17fc14f8dd310de522413986591d86081a14fc26d02de05942898517004a01842068ce1095509ce0098dd310de11cc32c820798d21b220cfd13d26524c9a096c12306990436225910881832c740608f311b5650d42e4812d033e4bec939820729ea004c01e940f021a0b8c6e980a5025a05e40608f31245e479c2678517143612ac530829e840f00940b2816f128605e401e968b1b2a516c0eb834701160e62086c02502ca05bc4a1817b02f21dac98592f100e2234c515810d012222941a384792d160eaa0cfc12d02de0594012803d172504b606080a681c7450418d915a8183030401e96cf09e6038a060c19f025a027407180c104e6004c01e80bd040e541417e8c2118d628ec4908c6e85fb0ebc579837906c20aa4630899d1631081e09680e3055a0ac4103419f81c604b40cf84f3017a00f4a56817b17ea359c18a8cc7228e13448a24207ad16081c6b3412d82f6067c158915908964552071c0c1033e09cc15880e322b2456c0969141063657140bd876b22aa26cc5258ca918620b2624a8990825b0b640f482ad0562004c01e84eb025a039416c803d282a0c4448f809d150d038e01e80e317ea038c15882072c9a3a7a103c0e505b200f4103941506222d9404e891e840f0b640f482ad0562004c01e812d9d3e059404e91f525ce50a478140e3855a0ac4071968b24c1038e15882ad05b2067c12680c104e6004c01280e3099e081c5b2817b02ca05bc04e92e708a6423436d82631f6e1874096874d0e964632096cc6f149632a46188af307c2209424a812d06fe0e0473084be840f5934ae240e3856209340718c65075e0eb46488b55022305ec3b540e3833e00f40718b6502f638d446940e385621dac0bd811081830ac415680c107ae5712060c2ad19460ad40cf82d903d208a41588293007a03049208ab9135648cca8c86b70ba2038c1f1843b040e44848a79101118e206c4098dcd24a64532103c0c1055a0b640f4803d13561744920911905620b241038b6505fa0d52164c03d24820b24a8c86f31bde4cd2060c2d9055a328c0cf82b1002600f412a825317ea044c71a8d55018205ec0b280bd086e191492994710f51081e00980251342081c60d8695080b19f42d443e380261ce42a386950a85067e1568273033e328c158803d2b8a05ec0b2809d07ae38d421b83df08f10f5e0b7817b007a4b9c229923286ab098c919810b0e461bca17ec2d9004a4dfc0d3825900f10b661af8dcf26424df43838fcd05fa0b64896835485fb00f45fa8d551c750b66267932101024df413982ad05624b9c984929b01ce144c48a82bd14c63ee48ab915922b644848a6915311be180c3518850849b) (q (ReplayFast.packedGroup 6 0x1e6c34c85b309550a3680a828d206a08cc101880524b230d419f9045009a181c75d902d004a4174451841120ae21ac35986770d32110c3c9933f20a90a364fb905c829303247b69027206a08cc32290150406201492c867d20ba1c249c9860d23ee1cec15b902d149a052414688b48e7703247b693930e76293631b930a8e77183481a80c91eda4e4c0388149149a2f520a4c0c91eda417415995e71c0e052432b88b4829323942f082910e76052233ed027056a4fc46e694c120a519160648e6b1ed9032647280630c8a40540648415083a106c829905b20ae1834aa885fb05c222344e1863b206a4d1c9f892850a2a12a2170c0250bf6183412a83592a7637c43a79353248e517434c8507271607ac47340c9a0ba40d452c844320aa024403180c904c629ca064c02511ca191480a903514b2417482d844b20b2110c82a844920ae00fc2618091014605b40ba8b1d0d1a114c53b82e10cfa085c4ce80c908ba474233ed03520ba296482d844b20b2114c22190550d1a53dc11390530b9e301c33e42e1841e0b8457e4a77885617142e38b0d0445296681a8645202a41742218a5920a929ce5e4888d0ae129660488e1d04aa1e665e488a28c8b417422490570c8a1e6443590588f33112c82e4645a0ba40d4224905700e209044b688050f82191422190550f3227de22590588f3340d41c380710b560fd42519053089e105402583f9170213e4a4785208c8b00940ec905d052640d4af382b30892090482b879920a6105478584430896133c82a905924ca16ac43585310c89248e2249056916b110c82a48b184aa4d2a43ec5fd08551e6682e844b088641641fa90548f2b50644b34483804a120a3c7c27b223110c621885b68f0f1aa426c8bfa85030a0c1408f028dab0f2481f46a394ee1984539461f8c0a21f2108c21124650f76b5f8946849b579cab840e3849a038a1edd17922fa3a6c81c43d9a2f2180c8ae437f8be217ac8c542058cf251ca100d55f095502d654980fd155d02ae2fa833b14b1009605583d907b6080405a82050c3e397c01288b1067e364471c831908023a3c9d08e6506fe314a05ac2010c3a1e3c3cc87870f2a1a8c01280b5040a080430e87990f0e0f6c1ee82b10d3a288c1ef80ab067e3a52100c20101560f641ed86d5004a22c41028d911c72397c18f837f12451b561ef8201840202ac1ed83dd1cca009445882051b3638f474a82b70da922c60128ce48dab0cfc18c8c1e8403009405a82010daa1e3c3c3879507ba0ac44fb933d1fc11b560128d910066081405a8e5f27423a3c2f984e1282d1a8e34e8fe084033a1403880ab07b20f741028ea9004a080405a8e5105620adc5858bd68c3f009405a440189c209a205cc5ab01710bde35b932a8357140417b4147833a051c0d5425f8b5613bc28d86b308be0fd42d584ef0a02141c200861f29aa1c8c12f86ff2c9612aa12fc4ef29aa097c3c78d3d0ec202f460d94d70cb1187e98f8d628bcf22d445388b10bce1aa4351861f0da92fe63aa875b0b351b7e30786de97ef074c4d686790e1639da5ecc5011aad2e5618d94b08ef304bc3bc4b938d321a5c6d74a878a022a1a586cca325852c2604884590146128c3758434960b11649614083807e0ab40414ae38096181c11a8eba95af16ac2c34ab389c60252543c4e31ee6007c66d4a7589f21ac4010441f8e96420220cd0752c1e41d420f841892b3403c8508959065e541481a4a638cda0afa4d9c5ab02fe26ca4dbc9a10ed11b361f386cd143907962f8888110ee203c46289b703c9296601889a529763a0c4064a078146579c05349b78cca585a4c8c443132126ae2bf85772bad16c62d8875b0b15264622491ff0896483478689910b5626ac90884ef218a1d543598645095526ae22491ff089648344c880a705264d8c83689b7238626ac86f803f014602342d586b3181a12aa4dbc44b241a11248ff89910b56029c9b1906d1e1a0ac486f86b30956521433b82a11312161c27185250bda481a4d9c761218926ae847880b114e0cd4270874924fa1b64903871517ed2646225920d02fe470c1ef916e931326242c585830a4632b43d982a11c35262627790c50eb61d5465681fc91c3069ca0d45ed867617b435484d911c226ea483c025120d26164728c7a834f00940d349678bd256ea2a8c55126c1256e22491fc87331e3c1cc48118f6e2042438c7bd10e1026604c91368127015c0494951874e4932490cb95014d07560ea89848e3f17e438f4919997a21921eac79107a91a960b786a4922b17e4559490187ba49ba477d099243923364778d30890b1d74849447187b21212235c01320bd0e66360839883530e9c84f40bf893e19dc3de846b08e2256c0d480bf0d763f9c27185031e511de61998778918f125423e8cd2915f1ba4b3a48118e6a57521cac63507b20f24b6d8811254e0e52451c8a306d62b5a451cc2314791fce3da919a890f31dc638848714791dd60598139084a057c3f9886d111211543ba88cc904b592c00987b50ec61b9458b481fa36a14623ced01d0f3a406a3d4d3311c951e5e9a08c768ecf5974132474da47a178410b830e88773cfc21d441988323dda2efcb0d13ae127458741bf837e4d345af44af893251dc480407980f2098a04ad4eb0a5a175c04a84cb1fca03aa02cc05920f211248434059a10e) (ReplayFast.packedGroup 6 0x110c462892f24fa02441c282b125210ffe498844b12990d162ca859307fd0186280845908122f341a285b500c1325e2c9858f19e65b5c67148ad8be604c495f88530b7e22b2646c413083a3bb472c8d7098f714040f74c71882604c4637d28b29d922464078890848f091c69f82511bed091e12382451ae926069bd89569257136c2708db68dfb104ca76429d853a3d822f2c5e500d21bf214ec29d1c02110c6378f1a853b0a7474845f18b2a164c025841507f10a7649584431e360a742f885b91dfa112c1fa8f5083c301c412081e0853b35fc01b892b053a110c78d809108963d444c08def15663b5402c8f41211e135c40288772d5d0a76149829d291239722dcc071006a16542c98241009610540f085b907f11b7634686dc98df0244495844b1ea231bc6bf8f2d1dfa030402c8ab31e82135cb5787c710aa2f1c7358f5c98df112c7a8803f0bde0244051802f125605ec02c8ab31e82135cb5787c710aa0fd41f784151df90e663c4839906a131a601f8c0c98a70dd458945cd8b9a1bca624ccc718ca0ebc64849778f16130caf5465b8e2e196c4bb41cba45a072a622c7bd0d392dc669986a0964301c47604b1f96420dac6464463963e118c5b84c27956e0dac5cd4af7984e2bdc1ab8ae8984f0dac1b08c5695b331141bc8ad896df2b641b58c268b9b17343bbc7b5159d137e1918776828f4b1c0a3902e87134ab41c4813716dd051e96384d309be460a012c025028d025601280948f3b00943ce4989804a26225c9c02517252ace0128ab283d700940f5413f804a04fa1aac02506a90f8e01283e2859700941654903804a240a171c02505c5059e0128166832300940c8464f804a193a03ec02500f92f7e0128bde8ddf0094377413d804a04f2193c025064d18460128610987b00947cd4c23804a4d6a3a1c0250e8530860128dd4983f00947384c1b804a468a606c0252255233601288cc981700946e84c07804a464a591c025164530160128da497f700948894acf804a2b3a242c0250909217e012885e97af00947c341d5804a07525eac0251e551c7e012871e977700946984ba9804a3f9a3afc0250ebd2e260129088970300947914b0d804a2ea2219c02508652c2e0128f3c8e1b009438642a1804a0a8227ec02509f90f5601283d48fdb00943f64b05804a347a57cc0251775250e012894280c3009403048f7804a23da37fc0250dfd23ce01288f291d7009447548e9804a23a2465c0251195230e01288c2914b009445246bb804a1aea413c025104d2a260128d5a8f3700943cd4821804a20823c9c0250f2503ae01280ea8db7009436d463d804a18f22cec0250b39165e01285968963009425841fd804a07f20d6c025035929de0128cae94e70bc424e95f88a0b00942824a59804a1ed439a879a93ef0094009928f0b3a44ba17ed311001a0bf24c5c72f15f11a1601286850d7525ee07e895b8da20162491c317065e4134209904691cf0c5c197904c916b0cc402c43b187620132403c1a32b251ff60db94108ff716ac8c340ed81da4d523cacfc7025e4102190c31f06420162357c02511cd10a63c48428801f003c357473ba1f6128a365c5ab23711abe00f92aa8d135a541ac8e8c82e305c4689467d8512533c47846459946128a2f3c513196d15cea4284f5804a1ed46b2869c88b700441818e3a872f1cdc50142d99f8e112c7e1423d960e0dac639423b9f7e11247e342379ed21a247e04235804a130c22c81ef0946194c5c485070b66262a0f7c4590ff9072e35792c480d308a4040806881d30cf49524069839608ec114806901d207bc11b84e1007e526c60241ef81d201a40e5823b045200fca4d8c05018213847bb40e980d2072c11d8229049e08d401f949b180a0304270902880d3072c11d822900d207bc54480e9046e08f47bb4237839608ec1148237047a3d9a0f7c23b04524e1a074c069039601c411d822901d208dc01f86cb0856116ca4d8f970b8e1a34221844b180a192ca7e8f9f1f4a1d242f3809125c23e8a074c069039608ec1148fa7007e116ca4d899108963014365842b01223e943a483391f66171c5e482b7256e30c42b98c2680d300940e5823b0452093c11a803f270e444488d81f529361b2c2e385c9180a43f4034910d089244544c8844b25864adc7d2845d1bf203a47f283108397072c1288239220d072e11d8229039621f47e441cb84760b644bd803f045208ec7cc8fc509c2072c0fa81ef0b8e3f1c1568fad0c961124221844b1f7e3ef47e194eb160a3f047dd86a926590b66114823b047b0b64a13423389c633f2105caf1042a0a02101c0e509e905264ad920108824862061c67728ae030a026d05d124603247b6804d26fe405481a814920b601340648f6d20ba1a3436e90530c3208f445a414981923db403f804da04e417481a814920b618140269053046640541018443100a201c82a881924b21f1410587fb205a53bc82b428d903249641054233a06a03247b690270292416c0269053007650ba026d05d0d1a08dc209804d0f2a259c15b88ab205a1f0492e8443089e499482a4149a06a409c0648f6d0466191480a8203100a496433e814920a630d419e833f208a0e5c14685c9149a3bfc1874397804a417481a901504062014829804d0c0e08cc224905724b23aec8168c35067e41142e78ed9072e)))) (q (q (ReplayFast.packedGroup 6 0x180c37e87c1115608bc37a821d0e2a091c314422f8dfa1f0445586030216005427286b7017e0fc401b83670026259c98986870e2a12ac25294e1012e1a046d680a2843b005437a842b0e2a08a431441e583ca3c3a085c01509ca02fc10e86fd10ce042a10ec0150bf23d5c4c8844b03cb02547a3410b802a17f405f86fd10c2203c0f28dfb043a042c78a421d802a11043268f4b1cae26cc9b1808f1d9e3704847833505264dd44508d7883cb1bf4430880f002a17f405f84430896042c7848de313664d8c75e8da7054e423a085c0150b8e139435b80bf09864adc96185370a72117437f85050b6a148a05fc003125a02fc2e38931088624bc22594eb129902fe001892d017e254c0858413043a253a085c0bf12a607943e088ab000624b410e894f0c060d9c9898715002a1394a708931002a139435b84430215087600a84e50e4653844988443179a24bc03b822e817f0054001892d09ca0fc42c8858f082a08744a7872329c224c4221892f089602444a687550eb614b44618ce9017e10d210ec5f10f8222ac20a8015000624b427286b70c06094421341e5802a0d1437e874a821724bc2258091129a14b41358f288007000c26884d7099e042c14e888110f2203c42e83648217042c0f2821d0be21f0430188ab082a37046f28d9282eb1b140ba8621181602444cc421d807a4d8c5fa8ea68407005449c8203129907960f29363002a3d1c75385f9096d079600a89571b7a170c6db410b83ca042c77d821c83cb34e49b18d708217120c6db40038006214442c87c110ee203cb578364800700542c8859303ca5abc25a84b30006035c2dd86a707de104c20a810b1a7239f46ba410b843a120c085421d843a00520f2c88110f2203c42e81e506cb1bf41a2801506ca1b6c39192871b1613cc48146db9b7a35dc7154365868a17c46a18d3906ca35d4209808286cb005427985f90e46510c9a9883d1af234fc1148d53006a0c5cb0341e590f221741a285f11102203c00a81e50db635d46a185f90e46183c9a98d790c7608a499e85ef06ca34fa3a5c93f250e253a36dc1e510f221741a28881101e1b6c715937f1bee02042fb822906c91b6e1a2807f1c62112c24180150be20d146b892871c4915ae28181fc8717104c7ab4337812e044a192c5950b22164c2c78d0d093e33da170c5f90d3212c43cd8640810753b40418d74853b1ac406f8e3284d7140c3ad8ba883cb104c6378bc68393097c00a40838b2a164cb5640158392133c00a808303ca0a7426d84d512563d2c79980c11be60b8440287c10be2110c13542e1a52e542476341c98106072406086db05c2112c4c4803d053a16442c795670ce20a4c0aa81791d9e1d2c19b856b11220e2a170c083002a072406086db007a0a747a584431e12559c338829302f23b1c94b8337100a2e8c43b841505c107260418015053a042c0e4832510ee0b864c096c503ca0b842258f3b18f626262208f1485c307947a58f33088631ec78441c981060054017829d0be6018c00981e50fc6201442888df07de10540e486db13022f747a58f4708860b844c48f0897bb0054031801303ca112c2208f571e2a0b844c4c88d1de12606776890b88963bda36dc9811be5072619d89a5039201bc14996b70205042e4c48db6802b020c14e801509b613544958d7129923cca00ac01301060a7400a8f4b1ae2242c6db80c11be6110c78480910ce205e40b2816f0ed63b1c36d8749066e042c648490b81063d2c0f2829d0066110c7848091045e3cb41498eed18e23d1c03f8e25068a218440781c91cd637ca00ac90b089635e414e844b17ba3d5c03f8e31006e17cca178ef7068a218440780151cd637ea5eec037053a00cc2258c71285e3bda559c0611b4d26262258dc09303112c6fd490b889637044708d7890d300f4a074325882a17c4945890a84d73c240308eec846735c42258d7881074d8c0f2826b0906020c04883f50a6208cc69c84151b4108ce0f284c30b560a742c884e104660c9420984151aea35e46b586af137617b443c8d3f10ba17ec1a294451a850c960f283f5053a164477b8325137617b443b8ddd118a00fc93e8eb702fe2f72041c48304d607942d5829d0b22020c2218d5f1b4e105420e84e11db63c3c30688691e0a26ec2f688771bc623140e885fb05c249f44468ebd1b4618fa434c5930b1e138c2808d008107120c0f2826b0d6616ac14e85911b823c546bc8415083a3bdc7ab846108be1834aa8885f13123a2c27180711e7626ec440887b101e21a40e4864d1bf6020c72b43ff9d7a0f7c737426b890607942d5829d0b26163c1358cf307fe0c941fa8ce3192e1404204c4431e750ffe14e826b19e607942d583ff08122acc6d8440989c2242c119840910a10ffe14e826b19e607942d583ff09c2242cb70885109c610263e085f11ad50ffe6e084431b4d0c960f285ab053a36847738ef709c208cc2218eda84d700bc0198d38846716442c784e30a5a34120f2c29d07fe079426a892d09c226020f2c3ff053a24c4204893503ca24b41358443125e53ac2eb923f0465079601a85912d8a17b40f28957064a0cdc49c96d3070910261ff8931053a32bc496840926c6255a657c26b007e110cb5e892e84d705540bd817f12ae0e143a4826b1272138c68a8443125d2f3622196bf125d102601f96c510ee) (q (ReplayFast.packedGroup 6 0x9c4399811900e229e41e580971b962994255891284e3004c08a8dce84d705fc123413d827a1ecc6e7413d848e02f413592fb027a076a135c24900e202f497d8097048e05fc53c83a7173e36a434e8b4e849302f4124956b14d633ec05e82492ad60e1c009830904c304543574249848e092413093871075098612383cb253e4d0c04b80bd048e0e9c1e5929f049209ac421883925620982135d3ab06d22e0a130c3cb18020e9c179929f255a38b46084249848e0e9c05e8097141a2fc49d5884b113a025c5f8849325ed091e3b585772c9a02f497d8231048e0c2450887b3014223ac398873706221cf45f68a0d2b8e2dfa123d2fb111628447718dcf0f660e5c050423399e2148a117d0a7207234848be421da4fe40bcb27411182f20442101c9ab2685079623081ac8393044c04b8cf50a39064633c870b2c5622320c7cd0b031209c20c2c7b90dce004c167417589ca355a0b4c18117dd052e39c955110be161a085c85f29e102fe90792052a0641aa041c501103d01862fc88270bc100560b581908007000c00a81c900c1005605f8083000600542fc860d0e4618ec4aa894d16e21ed497a40bf8a920184225893080c3020c00180150bf21834391863b0026018434c8697104e178405f853f0e72340c792800d124102fe0418003002a17e430687230c762a1434b8699002616442c783250a0e1bbc28894f919d22ca4541806b0465000e00180831252005439180bf29023bb205fc0031215020e085800302d23774779814b083a02fc6d0803d26c63bb4a078082817f000c0b48ef3029602fc7738981000605a400a84e5030a24a2041c0831dcd05a60a5810b02ea24d44a7841d02d2063c496808389a2020a0c7c01505ee063c4ab80d709ba4fd20b4c175129e052c08589350bd6018c0b48ff7002a253427781e5125a140417b818f0992255c06b88f1025e4b6493841e5817e255c10183171a6e515414e417582ea052c031810b002a16540e481e5043a3d1c79b824718b213446de84f308823c3c22c8d1104c22ee210ec1e5039205d40a580630216165420e8249045e087478484431e950876124841d005e16442c9821d09a2237c49e885110b2214c43b87d50f8a12d425980070b7e01cc1b99312845f11646888261175908762208f0483cb07240ba814b021600542ca85910b2637dc6f68df3083a02fc2688d85007a13cc666899f19aa335c20184591c9d05d60a580630216164c0ba8df70a021c0c20e825103c905d6085814b00c608bc0ba859303921404381821d1e8d08be3818970843b10740f2c261175d05d600a8175031f13945ec41758296039c078818f1a6e05d4405841d106e36f4755870300c204bc6eb8e2a831f0cbc18b8d9882eb34b426e8441156503be197812f01b6134ca5d40618392005435b84e50a022f6403084c5003203bc9ce8e0d0819052e0a58953000635640e4823282973784085c10b000600540ba80c1029613bc0c7892912ae02fc49686b70a023ca449784431261063e00a84ef000607246d080bf1dce061604a8edb08863bda0a5c10b00c603040ba841d002a4e840018593030a052c7408db71dda093c05f8f330a021c0c1318bae830b0e144a68957083a17a40c2414b821605d420e85e9002a4e8400180c10296368475b8185825e0cac26e815b05ad052e0a58b1d24a5052e085806302ea107400a85fd0296098c215414b802a17f49d0803f03a216442c787030c3237c402f8d11044e052c93d8ce90d7216cc28a89b70de105d60018ef3129e07247a3844b1ead042e00196c10006042c0ba8d5912a6350c6888d5f088635e20bac10b26fe000c709893f1c6239642218e16821700540ba893b021505d60018e6929f23532085c003021624dc7208e571a9239642218e468217000cb5a82b703f201a430285e9002a4e84146868d088622ac2f2862507fe1c541f6844b01222f2456c84ef191a253205fc4d72d62237a02ec01700264fac02e8019007a05940b78bd6810717a401783ef10a61f1442c880f10a221dc3bd8591030a063c3b88593049240ec9468e7b096a12cc00385bf1c7e0ba43134005807a039c9f585990149000e00a80bf000a000c27281750bf21c8c1938415010608cc00a803728fa029408580a28107005427286b70b5626cc35987550eb61464472808282eb00141c5800502ea104c4c84175800600140ba81e5082610546ba41e5802a139413a4175817e024400a800309ca0014b5f88a102160e2c05f80911142005400184e52d7e042c21180050826112c0f24003800a000c20a821c800b001400181751bda39ec2fb85b9043b35ac2418f3308963cea0bac003000a39ec03880bf07e200540e8803f0bfa0874782809109863cec2258f330b5614c437f8175055a39342418d6b0be221843e087cb11562b8cad58e211e6e09dc99e88b082eb16542c885930b1e4e7c60b8c0f02ea305210ec003000a1022041c6810ad5001600a84e5017e020c01b947d1142028c1498005021701dc1934005843a020c05f8367021637dc00a84e50b2a16442c9896d1e1620143e0885b068a0fe41fb86db000a16f426e842d03c9042e2c9937f163a38ac7298a511d0d020e10e810b002a139435b86f50e46020c6ba88610faa08bc2938dbd007a38d2117c2290856091a10ec10b002a139435b861d0bd2) (ReplayFast.packedGroup 6 0x1acc1c881530d760d2401485e082a718e431a888d015201c469986990d6618bc99e8391094616d40098de7041e085430a851f09fa13dc2f080290a7e3854142923f0696054c66883548697004c1ca8354850b083c04f809d05090d2635084a30b6a1aec1a44285802608544ce814311e5054e0fe82850696054c47943498c7234cc98586350c5e004c107834903fa1ce43d4927b18350d26107863500264194281834b011e024c60d8a8910422b0c2a28cb32d1a02665b284788053175c32384a30b6a5a541148091113e49945c092cf0052140c04c87131286083c1a588f28053149404886870a863c940ce80a729e2028c16582b300520cf438883490a3e133c1db8dc9062e36d41e5cfff082a47ba1dbc40f0e8a36fa1cdc41518b247b21c8c9a711450e2e34b84f30c721a6456740a984aa18e412b8391071600f40c085230a3e21c4b4a839b2c0a1a5c054439b8f7a00f46998b71015316d41cb80a90462522491d8c208717095431c95c502f24b9c04e838b05650e5e01e8215024e49ec45281d6872318e4588438b807a004c291851f10e2266404993eb0386241a1c2c3e1090d0a6e6bd829b048e0e142778d8104b213cc27287230bf20accaf395712c223bec7038b93193a26a42904247a8fa091cab8422f806e51f4a9f88bd045d0a6e2fc872305350e16391839b06ca0e1428688712982004c2fc813f0f7a18bc00987230bf223dc2ce86ef0d6e1a5c21881950c350e1628688710f7a096400987230bf216ac3508b7113f24a6433989ad06ca1ae405987610ade0934219908b0e820e421b2c6390de50d163bb86f2864f1c8c4ba8b771a122f7a192c2f12ad90c8e623827b25b50c768e083b9166d0c3607b83b900990a4600f830305210c261a4825a85ef4cf458b42f38b6a0712173caa906da2a62166c0b3059a0f2405342cd8d7202ccade42a58b36088a145d21721d241dc62c8ff8837f02c40df4111802626b2056c2b5015a26fa059c2a5016602f40888013012e0b9c1e582f305ee0a2c2548dcf17823012145c2cd05ee02040ed8dcf074e004c37386e1180a2f044df84a10516244c89c42f7ad720b946e742f3822202cc24282e6859b004cab5848505990b9e08880b3017a004c173956b059a23e42fc829a85cf02cc6e78111017a004c3d986e90dce1b8417387370d7a193c4df8a1485cf02cc0408111054a1c8c0ed86e10f66004c3738b17017a025c1738b7f172e2e8468e42e78166020408882a50e46076c37087b300261b9c58b92bb0dd202f404b89590a960b9c3aa94410c9e2f0425380b685cf0ca485542d7a0224104153804c856f452485783232081000e001876e8433000c3ff412580061f22059c2d7056e086408881250dd21ec498595d31622126448d84af2bf202c405983b7051e43ec57342d782220494374809716590b3e3ae875703f90ade08881250dd202f49784219817a01c408881250dd24bc2092cb69054a044409280130e6625a437389a104ba099410c8ee4824b044409286fe854b02f4a7d8110840b410426e9186835343cc26e902082e740e41ec8fbf22ba52f46e18526824b05cc1248609022217e43c587830f22049437489f7118504960888173024a09243c58783012e06a405e8387027906a661184a682e7049408882490bf202f41c387830f22025c2a485770ec210cca7d817b046205cc35e8ee324ee06a44a3820508fd05ce05e8111002628543288dcb0e3226fa092c2cf0b920a940928179056d0496152817302d6004c08880bd29f619fc33d912f0d060b5c5c4954701d61d7ca8b8127024a163461042d78222004c33f867b225e02f4233951704623ea215bc013022202f433f867b225e2f041c382a502fe0ada167c013022202f433f867b225e2f041c386810d6e0a940bf8179056f087451542a58026044405e94fb0d0628545e08ee325e1092605e811129f6576a123c16b02e608be31e8ee483532fac0d4831d2021080e060890c827b04648bd8447230d046622493ac816f0ca418a832b214e450c05b9038822302f4088817b022205fc124813d1436025c964888b14ca08bc04b8119049204442bf813d1436091c964861d0c620aa41528ee302da0b9c1019222854b2fc45e98a0d199e2fca123c13d012e092450d92c914ca222c97c85fb045f3f3425583da827b04643c281110afe2da2088c1190026025c3b5826b079604f4088929f054904469a48119056e044412480131b521dac1238a1b14f2025c3a2815514ca12ac117413d8492004c08c8da90ed64d2412383cb04d60adc09e9515061a342412e413d856e04441248013023236a43b59349048e025c50d8a79045204f215bc11900260adc135930a856f0444124811900261dac9a48da904d60f2c1238a1b2c5a4be42e4803f056e49ec1a88e3b1456047c04884f72a2e133215bd29f256228aa14ec1d71c750a3602a826284eb09746bb8264849309246d48275049204649a4929284eb4c2c124811904e3004c135c7b31ea50926124934f049209ac23780bd02fe15dc04b923104e200fc1188b1d124e28449214271a1864b6c8b49151214e37fca72426b8aee38646518996849305fc08c931511f64d12123c2a119665ae2101c2032c5904f60aa895f237e12ac9dd4119822204f408c87b50f66190a08cc0bd048e092409e826b0ec6))) (q (ReplayFast.packedGroup 6 0x1b0c078933d004a18e400987bd0a223e2c39c81fd061236220ffc013019232cc01286390a42519c27d85010aa62ffc0358699161a3fc2081c229099e3c2c06480f509ee25b440687e9002632cc012810303fe144428084bd1a360a7a0ffc22912da20343f484cf02063c2c06480131966009431c862f03fe0a7c1ca852083ff15a457941e389fa148a0d6c0132976040c06b8b4503471ef41a541998166029a0c5c0130d0e1d148978647081d05f60098dd909ca02cc91f834a8297039c1a5410fa4ca0accab3410b804a02a444640c9804a0d54278814b0452043c267933d0192062c785810b07ea360c2d584a308ba00d434b86990c6a18e40098687012214c40fe81990345042e1aa84cf0452043c99e84f10296062c012810b02f9062e1498071183a0b5a0becf0b02fa110c6c1417d9ede1054830414b821e03242d5835509de138c27884cf267a0094114818b00e23c2c0a5817d021647e422191e3082a3fca0bec02506aa133c27184ef0192043c01a8229267a13c42d5818b00e23c2c251896d029605f440288770d2e1a6431a86390c5e004c34383f508ba47e4048853103fa068c292842f09721a9c2f041a3812208a421c8647081e1d142c3829710bd05f68009225082a110c8f884592415052e0878229004a4cf41aa84cf09e2138c27780c90b56062c03884a30d2e1a6431a817d021703242d584a308c218bc34b86990c6a004c0a5810a82fb00d44b6880510ee20343f481ad1e1605f40d184151fda110c7ff41a3a3de110c8ef417d806a25b44028877101a1fa40d6880911663c2c0098687034610548f780910a6207f40cc92b70c8e103ca7e874502fa46da0d1c03512da201443b880d0fd206b440488b300261a1c7ff80910a6207f421d86470d8a103ca7e874502fa3f5a0c5c0351b76062c402880d101621dc3f4885707de128c0d18459254607fc0d6c33b0d5212e452f92790a4a49520d1c03503460cec0d684431f8e0d3c8c041ad9f7a0d3c8b541a3a31a110c8b9418b806a25b40f18293183a25aa087c0c9267a0d5427784e309e2133c012810f215e404485890a901b6062c22190a483173e041fa8a130ef1043e06485ab267a0d542778dbb09e2133c0128639021e0fd4251844f0316405c7b2804b005e068a0c5c6390c6a009499e835501921a6434b810f0b56128c22783f509de36ec27184cf045200cc0d6818b21a23e3402581a3882a0fbc42887c129fe0fe20c5c0710b56062c0d141ad8066218c7ca843f21ad068ea7f8932831700cc2d584a307ea36ec009868710f61f1c43b887f1166215446283ef10c61144354927d031642fc60e82af02fe024484b85310c9607f433387450b0e0666217843a8317004c34384151f0a024460e82af02fe14c47bf8ca329e207f40e6864b1002199c30387451efa161c60c854c821f03242d584a3267a1a5c34c835509de36ec27184f1099e009431a862f021e110c7c490db21c640640c5810b219e48b420a88a2821716ac08584a2831700ac2d584a3002613e449987c710aa0fbc20a90cd08c2052e28381fd09ea052a087c0c90b56128c99e835509de36ec27884cf004a18bc8108033021e1f1c42a83ef08a25544230885f019216ac25184610c5e554434b86990c72004c290850705e607f427a85350359043e1aa84f1267a408427190ef01b613bc87c80c90b56128c26780250c5e26d4499852509f24c14451845102175544230810b295d0326317818b2aa218e41db8b710f7a1ed4699807127ee0d5427784e309e2133c0128229058a25b4402880b10ee043c1f0844303320f5c0648feb1ee2068c29289ba87af133c90180590346036c2928575096a53c41ff40c9914e1aa457f83d720d203240d1817f0a4a53c425983ff89f252ba1ebc03507ad0666271819923f50f8601a92171ff241dc90f83d786760d3a087c0711e16112420d8f791ffe043c80642c58c5e062caa88639076e2dc43de87b51a664fdc1aa933d07ae0b1487043d78c5e062caa88639076e2dc43de87b51a664fdc99e835521d2110c86c82c589c606660d1857529e2066498e41a38122161c1f08434821f043c468418ba67a00941eb84ff076e18e45b887bd1a6627e41aa84e30a420fac162818b033606540d18c2102a649aa1ebc025111a18e41c883b793f20d5427784e309e24cf40128639076e58144a383d70cee21c40c5852087af27e41eb8a6d24ca244c7a143d78f7a15b421943b793f20d5427783b70f6a25e49368433128d0ede3178355076e55441eb894707c3119442f43d789c64fdcaa883950cee161c0ccc575033229ec0e2853303590ede3179551263a5624085439590e254da1aac3d70b5618e43de88710509059e0188166869723345dd88eb12fa140c29d4167934a20343f4880510ee0cec52f89bb0aae49e2087c9a51016229c19d85f506f235ba012c02504ae18d431c947d006e271c98540398072506c0b3810e8693143c230880685a3013c5c440258d2e1a6414d8639006e120c7728051034e0b44290851f0b6a13dc60680250c790b4612b86391ac10b2e19788b4850b2dc4168415380e24cf431a86390c5e095cb4a802913f22dc43de85230a4229b40a989a90c2a201c02d82cb29a2172c1ef82af1061054e29184e328ce4b3c0a440298c7234cc038888d267a18d431780130d32) (q (ReplayFast.packedGroup 6 0x42c01480c90c7218bc1148d81059a02fc0388d3303160d1205fc317206502a6012810b01924cf405f80a90896407a05fc63900524cf401280c917260172054c02900424cf401280c91b020b34225831921710096010810b00524cf431a8639015217dc01480d509ca133c010810b0192009411480c700e23c2c19780bf21010356010810b0052032499e8639068a1bcc6998d81059a0ada063d181230e3f1c07790408153408418c832b21764324041c2cd0b010176225844921c90086010810b267a02a481080251f2604bc06481a921e649d431c805d010634cc44680290c6a18bc114844721ba43a434c8d1102fa435422890ef110e036c37d40a9804218e4085805d010634cc012888d0052032499e86350c5e17bc2258f8f203e04bc22490dd21ca1a64688817d21a643b420a8f908043008422580210c72042c02e80831a6600a406486350c5e02a4063907d1bb21ed40be40c7821608a42688f0b017f111c06a40a980420094446810b267a111c22080a90e065a5414584591fe2316490440a98042017422084470452137478585f70c72020c6998025111a00a406486350c5e004c5ff869900c205f41e580ef01b63fc427681530abe1554438842f19310086085805d045225b440687d3006a009444680c9004242048028c59025e4884381829f110e47ca010c10b00ba08a44b68809116617dc31c80831a6600944468029019218bc22180a906ca133c7858449004230e48398d1120d50086114810b00ba18e40418d33005218bc2fb896d101222cc0548365099e0094064888d088618d46ec8f0b017e201443b815310e2148427c80210d4e1bc205fd20520f63ff422492151a220e6a054c0130d0e02fa041c025111a042c01480c9267a18d431c862f0452004c34380830bee25b440488b301523f0c8c3903d18b245fc6ec83bf017f1d143da80610c8e199a054c10b01920094114844b027a04341028d112c063c2a041c1032155017604180710052032499e862f00261a6434b806100ba040c114933d019200a41c5862f00261a5c34c806100ba01c4012814b0896081202ec0711362461c32b96c88053032499e8025045200a4038805d136242ac8c39189054e4554315962d207a0cec6968443027a46eca77916c80bb00a403880c9004a18d431c862f0452017405f8697018e052cb1680a911a5052e03882931a5a112c0869603038e340a063d33d005201c4149816914f102fe014808380e2032409e405d805201c499e81028053020c31c933d005202fc0818d33019218d431780130896111c86e805d21d1020e012933d005202fc0818dbb019221c404183f10896437487c8f9308a2499426d802f213a0fbc428925915c6031c8484103889642ba041c8710f7a032499e86350c5e112c86e808321a902fe01480c9267a18d431780bf0f7a21c486e810321a6020e041840682074cf406490ab21ba02440128f8f082a031c3cc90aa818f18e41c840bfa67a00a40648639215634cc87986350c5e004c22490dd21ca017634c810b03c6178427d8b0c805308a4081896d00ba3c2c085844b0886201443b92590192009431a86390c5e00a427b85230a3e1ef443884f9017e49940418c3918aa46ec139893302a6445c7fe8ae323d9020e283931d002e2e02014c05d0452040c2248f0b089603240128639005204f45b88ff50f7a1054290850123c900a6114810300ba3c2c22584430192009431a86390c5e004c34c86970d76178406380830a4221c41ca80292375020e2808503161a020a063c0130c5e18d434b86990d76178406480250c72148c28f834b10e216d42808503003e006407591bb018e07f2081c10b019218d431c862f0026133cb1688ff1a66148c28f87bd10e2140c5b8834b0d7607f42da801f003203ac2f080c78caa031c0a992a081073fbc20a91e080bb0324041805d0216420202ec0830452017426d8f0b088e042c06ac0c9004a18d4317906f1b0641dc04881ef08b21a6414b40a98026139c07381a30a450176041933d1b76032401286350c7218bc1148013231a016469980a9223e017426784d10a4648943de814a80bb4034785845723f2110490f805d1a06484a041c22912da202c453880d0fd20324012862f1a323c2c04180d5088e110408191f9243e484c22c8c7b012210dc0c981ac8207110422381670206467c8d291a918f63722081c8930ad20ae206ac96d1016229c40687e9100a20b401a9227235a224c2e982b90602137c0d787a111b9020e114896d1016229c4028877267a36ec06486350c7218bc08185230f7a0354041922724420cec3c340d5802603c448b86730695020e11480c91a32110431c81030106148c43887bd0a3e3c2c99e80250c6a18bc00982850d2e16d43c985e1035a059c7ff920900d602440ea8437161a285c159871101a906b68fc92132b1208d2041c1030452032468c8f0b12da20343f4933d1b76004c65980250c6a18e43178083088e11040d681ff23f2487c909881f08b21a6404882978a0e2e020ffc1672d9a3ffc0aa8b45082a53c4438840b23dd06b648b84c90ce614040d6833b23f1020e14f9005244e106c468921901064882081c0f5019218d43178229099e13dc7858917052e07fc165810283ff032401286390a42140414f8447088207fa14bc6350c5e032427b89170ce6) (ReplayFast.packedGroup 6 0x45ea100c5ab0401061e65b8e4923ed03360668f748257061c0958d44852f4bbcaf0428d8f021e243c8945b11950a2e67f8df0850b2ad41788b7284e7183c0c542498c1e074c38f85cc847f02b492142358dd64b3a118d03906663d3418c917d2602450a110c5cf0b8e075201ac03523d5046e5778e37148e2bbc96a8c950e0e4a4c3418c85023631e210fc2db1985086e3d9897883ff5a4cb4c41f18026428c69a94f0839f310c5978c47039e256a0f7c30b23ae0c3a0f5c1fd071e232a0f2c06b16a1078e24590f683bb0cc435541d58c82008431d41c7a9124b720d6c341163611f44f141a9809a1d2420f41a7a3961d1c8e341a39be2096a0ced259105a223ca25419795de198457941959582198455e40d38162034c9c7943c832718340c5400f801e2f220c5c4bb00422a120b5c02105c1059e36980588297059c038814a82cf01c417583751399052e555836b179d04ee0ce853c81ab0b2c77c8f64819b033406a8a9c81c7377c10f403588363fa2013c0e3013a02cc063813b02ce09940a5803501c64c2c93d930104c6085ca428ea3024e079c0c58013004e0c0c0788cef06921a948254167818e52140a5816b027500d60a5813b018e00d40b394850bfe304c0b5d59f1dc9059e0a58520806b37c401a40e3818e02cc0a5816702d6038a0bed18d0e2e462a071d2f107a20eac038915b22ae3a6c38b804d0552038c695900e82d705f409d80c7290a3a8c03c821703f2064c0a5817d018e4bc403895d302765214a09828f031611d4132806302d619a42364193829605f406392f100e204eca4294130316258c0c98b1128e2554400a419382fa031cb25813b290a504c36b945a8317031c34f417d82964c2a0b3d4fb02964c2c0b3813b018e0974132955303f20a3c0b5d5d30162018c97880710d3e1a7462284750f3e259406987d724a24b2c42482bb04ce3ba41f241678cf2052c14795d3027634cc33480c729f602c412e826503f2018c15f882b0fbe1a7c23a80ce82a70d5c563414b818e042a09dc0c71b9e042e012869e819348643a4921a818f00846e78021010222343078013018e1c740a980c70c660084040888d019204ec5fb40c980421c7431987b901022234307801312e60324063813b0042031c38e801312e61ee43df8081111a183c1a68de92485031e0b3817d018e18cc0108081111a183c33c86732c46307c0068df503ea05ac15940c78c66042c0108081111a183c00981950386052c0b38b1902fa19e433996232a7626b448b800d002e1ae418280c72b4e07d4733417d8f721efc01293f682cf00841af414b80420204446860f00261c740a58153844239dc683968f0d5e25cca15414b832a2c6409dc0210102223409d8df107063d8c03880252c0904ee3dc802102761e4c18286772a760e8209dc6330f72183c0108013135a2e143df87390caa16842f3410b821600846e7410b821600841af865d245e1c1c01e829c82170084040888d25ce0602081c11d095903ce01096b92b2a2092077c0210d3d035e26491f72549035607c80fd15c9033607c80fb16a102fe8bc82511f7d026611f832f03b9024e7df903918b245d202bc2a104d5009602b8d7b004a0084a4280be80af0094a4780cd004219dca55878b00ae128c77286b30b6a1e140498265163a31a40cd83a30131024e0108092819b004c02b9267004a00840668efb04c90336012801300ae027404f87b903d20bdca47802102760c1caa6807880af0094010801929e2523c33b94ab049203bc02b807d00a2069c02784a30906145c2da80d70f1a11e462483df0439015e0128021038e03bca478677002604ec3dc8093019a07a417b80d500ae098a06bc51712ee131a02bd4f10f162c74a2d80c1049252ac02b84531ba62084371847920de3124195821d0a8e16a206ad4f103860802066c0250153008413240938562099203ed4f100a20b4202dd2cd086d0096012801d0f7211d40098ce1290a1a74339867729561c9c17281f10102223473b962300ae42d400c845329e2016c35c9277171259fc3c693690386272c6f58e9727462f9c5c7402580fa0094079407d9c3a1a5c319862d00fa0a4c3dc80130e3e36ec357871d004a04542ee86530e72128c35980810b6a14544468bfb019a024c1598d0707a646f410d815524ce2ecc86e906f01ae0b2c0188d9e8127004c157809306be236410d9267013101f66bd81c7111a2d043dc869d1af608c43dc80130c5a18cc34b86af0e3a22342ee80d5180e03341a6938a804b02a434b8dad0c6633843dc80130d5e1c7439c8025250211cc0ce819700fa2f5444640f38a2e128a077c7b90a2a466a06ac0130f1210a450140cd8442032648c8dfc818f293c53f405780ae33e205fc021019a53ec13240a98152238405f816f02ca22346f896950a12079205fd5c5015302a428b8513040237c4a478128815302fc00c923f29f23b44a4787b9003202a40fe80130022050c67080b30d3a554431994b50e72223407987430b4102fe05f87b900263b4405481fd29f2031c010862d0c664c74a579551111a30f40f585a0818f1ee405f8ed10d3902fe02a805f111902a63c487050c2100d6010828d00f100a655c8f02804b07f439c8ba8804302a4010832f004a00840858029267a18d431c80351726160422488f0806b02a401a80250042))))) (q (q (q (ReplayFast.packedGroup 6 0xd72049c4f1277501263638007099e006c000917900ca40e4278813c800f45d400d8fbf000e45f43548049214e00b42fa80932072264c06d84d9016e2014406880b10ee1fa445384b9020e585c29281550aae1d142c49176816f024c81c8049214e001c8be801b134a01947fb409380363efc02490a7005a001c8be917509d6450c06f8093220a07cc1044093803645d4003917d009213ac8a184d5214e3efc2228e09045a58144028c9f1be1012602480c1207101260038065000e45f48ba84d9003600048bc4007a2ea001c04980c10091024e8ba801b214e111404287230bf220f48a183171a6e20144168cb5067e09cc882404989ae40e2003c00700363efc22280bf04721c8c88280490d72532a024c2290bfa4d2c5fb8248800f012481c80750e4639f435c80068093012403a872329961ae418c914280eb006c8bc8001010901268ba80db00363efc015812f020a1f943e780491ae645e2024c01b032601160228fbe808f064cb02401b80ea40e4023808522f2006c8a1804922fa10049bf9104809301d481c801b008e02142fe803b03ea1704024401b80ea40e4023801b010b01d4033cb7920723d340334073928e2a1c09e400783921bca000cfbf03a2187446f88511032000481c8041000e450c07280bf07fa4414039917d1e624df42fe86b911765414149820b07aa11ac10a829d06fa1d3489180850c8e09e2039c8df10a61f1442a88a7083a00bc05b4007800240e47df841d0c3a00bc05f800718e6024c279917c800f0c6c18a80d722f900067df80012286036418c8d72800303d47df88df10b21f543f5841d0c3a00bc05f812f07fa2474039910522ba001c0008df10ef20cac8be91510d720b3411885132cfd03a6277813c816f17a438b88ad24b62e54196829f2286454408b91768037006c040404980924412049c717115901d69b1813c80cb45d40238fbf22fa17cc032917509ae036c7df80f501261de485396050bf618340ea40658e2a0192023c04700ea02048be85f3066645d426b822904b2429ca4b815507b901d6009829b064e04f2023c0470536139462740479cd60d9c853917d066620d48ae8d37008e20143079259220a056c61a80e92285011e853818b22fa34dc402887700ea457405b917524b201fc0408efb220a011c61a86c318c502de27085f7191e0554a9040758e1220d427c893322e9019e8538d37101a02dc03a8066816f45e43e990a701ea3efc13280932c260d74097891d0b0a597c8ae91050a022a1c5704067a14e34dc40588a7016e45f440287c101ea019c07f84cf2cbe135c8ba94e90d6e45748b183d9128e3ca4296809109f210d422783f681ff34b48b194e922ea0de40844067a14e34dc40588a7016e45f440288770bee03d403394e92aa2539c8ba84f90a0e036c26b84b509da14940aa855522ee13bc2c18589128e16bc3db88a5175102de8bc90a70bee03d438b8d6f09c2019c8ba94e906b901d68bc90a71a6e202c45385f70066180403a917d0e2e196c27086d90cc245ea03ac0750c32159a03ad179214e34dc406885701ea019c8ae8715178e133c3374047a14e450c07a8229009234dc882880d04ae215c8bc80470c32019c8ae87150e2e2f1c8be84cf2cbe2fe47064047a2f2429c69b880510ee014c07a807500ce1c5c023917c80eb53a46f88a7522e9011e8bc90a71a6e203442b80f522ba2f1c267965f09ae45d435b89471e5214b40488f1d1a1e089a001c049220a450c18c80d904523efc097800304ca429c010860f0bee52ec27084bb22f90116b02888722b9000e1148049220a09548bc8fbf025e450c18c80d901ea584c6b9831309ae133cb2f917d22ea1adc001833d008a05cc27c8f29128d01162f1850129ee3ca42374003a2860c6406c8d73099e03d4b2f812f062645f426b91750d6e38bc8a884dd0056000c07f87e3105a0bec58e83a4800704bc015831901b205640ab80030f9a1f44416883705f61eac1bd400380e601d40228047000501268a1831901b208a40fc833f016e098c7df9273004200ac0978049033a1f34419807306f61c54b2b40b7a28607e411480b704ba429c0adc33f063234dc4029259105a30d465a915d106a45d205bc25922f2450c05b840122f902de30e81f904c609740ad80b722860cfc18c822909de176c8ae822b18ad056e2fe8253220a0964114803b099e135c8ba86b71aba45e42f49143067e18140ad88ab056e18a20add2592646010c03d40b781ea597c12c917904a644148a180b70bfa45dc19f831903a2056c13496a718ae318428b855d18b509a68829143067e036418c86ad0de22e1c35386b718c20bfc8ba882f1b6a1fa42ab88b682b744148a1833f0632056c019826909ca45d43588db50aaa4b92134c66f06c62d7409f935e82b75a9c3748c56816f03d48be8bd104d1006e05b825904a600ec8bb82a70572006c19580d7a742454200dc1f70d7245dc06b967f0a2e4e848bb815b186e4d9400d415ba2a2274c8bd40d781660b34374915101ae056c8ba84d316a90a9e07a83db260202cc16691510656056c75740b781ea096405b83db0bfa577205bc25904a60a9c8ba84d703a20ae42fe86b909de0aac717875522a21bfc05b8bc1129231ca15cc25922f200cc38a8229007645f419984e1115a0adea179162854f138c06b429f8e8e) (ReplayFast.packedGroup 6 0x1c9a793d3002618cc2298ab0800f004c00580070ce60a9a15dc021029604a415187b50d420084708953b2c090a6e14d888c854f004c64384b08017002c00342a3854604a60108128854702cc053860f03165b6c01080b30d2e1ed4a78923f044a4f4c465927b05465a3470d876b260a1aca151d24319460d3435993488503004c13042518ba2175c2e48af90e5d091e0358c72800717f4001421984264fc20fbca610001055e06a82cb10c60ccc20a9016824b1ecc3189650810f1ebc1788361024a2124661811d037a02c410c8381010d049605887af05e21254928882911721ff44278a631a52260c32f861e810f021c3ed8124810f1ebc17887f1024a49443ef88491182021c6614125892a4d9a043c1bd016204741b581f7024a021c17892cb14c60d8424a87af0cda0ba4694890513064d7440e881b107e204c1e28bdb02ae04ca0fbc4950fae4d9a0e8d2c300f9072e0e5806f00da276a0e5ca0100d62ada09fc5fd03a2387c00181f7027e56b493b8ea3050226120e3c021001d068e5328250828b1c240d1407d821a5b2a007c00f006e01fc6bd947d0146070c04084831dca18f412c805100aa013c03e814505663ad40e584a50b6e05243c087bb0416317c529408f894a0a8a007c03714c212ac04785fb0bf200040408257038e238412394f3051200040078ca7188d091e47082890002311c9f882a6811f01fc2558a61000200dc0e3808f1cd6091c159400f856600047338149001e0f1c33e8c46811f00dc2558a610002071c04782af2ae20aec11088e103aa23b4306848311fa052215dc08f006e12ac5308001038e02142418149001e4d1a15cc7070a3d07260e49162856f0c945a442aba46a30ec16d8a5683930adc1558e8d009e014c58e82c70d3e01f400c803728fa028c2b881c9025a4d1a15bcee51d190aae6d98e8c854f120c932814880e716b42d781fd0a5e01ca13ed29312fe329a061c02128ba030a0cec19d0932126c595419d93c6125c4f040399df600e20c8c071292500a6653827d005102d646b80b480eb0644198819c80e701cc03a429f9b8e2dba146c0211a6615ca13cd133089210f48e2415982b202cc13c856307da2eda13ccc271a2e09e4560836b174909e62ae8dea82b309e40ac90eb167615a45e1427982b22a34146827915250a360ac8a8d0ad209e45604159851a05642b2829f178a2efc0f08bca853f05642b28d17184d09e628b827882b3056459d83ed1671056614f815906f22a4a14fc28d0a2e2cfa146c5490abe2cf42ac8735152622bc13cc37902b1040e2a88773020509ce391824f8316418c3058609059d090e426824f04863e4a134c99b1b2d086e1dd821a834f069c8e64251988e0002124d29927a508e623084a484630ce4819422d86424142115c22b232a0ce4004422b863e4bfa10dc3af18d5085601380a68187008406142118efe10a2006c00d042107be23e81ee8417123c46341e18dd2086a04cc071013100b601681e08413007c22d41ffa8b60514360839c83e707448ea41ef8aaa1dd20eec7b326e5037600980dc839307bc1468ea2833b0c6c19990128323016418c800882e719842b1816b8fee1a4a0adc55d26d50566ab78abe826307fcb4b8b98813f027c973816f11d1048624d88491172210c965884b0fbe1ebc336931b290e31b4427411787e64792084d56f16660db457941078d2e05aa082c36118c103fe1b58aa881eb34ecb5340eb83ba432c85840e98f760b4a073cc4706d6570a06fc7070c6e165a06bc7891a4a2c8c1a840bf8042020205bc7b92cee466a049d3d32c461a6a042c70718bd01d634284ca80e72df40754017802e003445e953f0c7901963d983e2808b0114507404980e254345664047a0c6001a022c2f117f900ae01085fe804701c450f401b82960002003c5f903a9000e35c82cd0ded00060238023000e04f427190390002006c00184c90a02457427c8fbf025e00ac11480452c0a1f340b987c104aa4a74882402380363efc003813d09c640e40008003099214048ae804b025e429c7a696051c4500060008007099e0124011806522fa138481c803d0002001c2678049004601948be84e1281e40e2032c7230316262c7d48a590c85008e00380730002133c02480650046039c090903900ea0884b2f84e122fa0efc5ef4073800e0004267807301ce147c03ac0490e4601d2039c001099e001c264804900364c9435f872f06de064435740658c1a1404a5a840700324c942e486bf0e5e252c3574049809201cc0034049809245e400d8fbf00ea09440324075a0724f7c00040658092019400d8fbf22f2457420b80070bfa05cc27c94b302e9019600d8fbf22f2457420b804b2072429c2f5877c809302140038041281d00060009039008f21a4003400180363efc097801b1f7e00ac02387e70002429c07a80491326041406c9143000e019428084c909c64eea032d0a7003658142228d2c8093001c2728001003629c42228b9a8003006c0008e1d22f1011e0248855214e01948be801b1f7e237c770804722f1019685388551016006c7df802b000e26940f981310e065812024c85500363efc015804922fa001c00d8001026245e4b0285fb0e062234b1d40498bfa006c03a872304ed001e003804901d245f2024c049214e1b1c00384cf0036024c81c899300ca)) (q (ReplayFast.packedGroup 6 0x1b7a08ac4491fa903ce079808f022903ce07981230252127c3594129822a008405994f101021ed49a780931119048e08a80211c3a04540cc80b3024619d41268025023e2232091c0b30f6a5a3409186452531048e08a800702461ed407980b3022a1d64a78802127a65a34094879b172202fc01080130cee0942094d4f1247e004c2c6888c824700843198bb4822b1a7c3f980f32cee1aca079c0f30ed64cd404796b881e7045401081230f6a03ccb5c95af0cee34cc0e84115810202cca7880a7111a1ed408a875702520a9208ac013251e592c08a811e8253023c9b64123804a06144c7967481b700848cd409981322c42066c113019a013204cc021021501e615880a6808b559c03e40178562011400b92fb04a6361c03c40458562029c158821525f601140bf8099012201f204cc2b1053101166d1807114364b6c024820f06b60112041c0832dbe56b2019c9ef093a2daa016c02d23b211248e4402da3b2264422591d3005a0fd40d3402da2ae476422591d3132202446f7804d006617bc03880db23b6048c8e784d707de21644078099005a431c0598129004a055206dc0db0d6a431a016d57101463f6c01f802d218d055637986ad0f4904a68e980911bde00fc8ab84ab16121b2c00e40dba3b22c74060804d007e2644225809123a6028c298945b066602440518155009a13842f988e50252116422e885f133a069c4848eb3232a036ca6e91ce834f120c15e4129846a128a05fca6d0946006a02ec0272a41006e05f8277088a1a7c047801b0d3e0174094802713f24fdc07794f1247e020444693d30cf2258494c967b15024fe4397803f1e0244fa094c69f00ba023c33a405d834e006c07782af00020174120844b017e04a400e841523ca494ca2e888c84830004077921902b209040408ff880bb069c13b805d21d1069e05f801b055e05fca7889f927ee1a7c077888d0c1e4f4c11289612cf6328cb4283ea819303240d340bf817e1a7a13bc2770d3d006e00d869e84ef39ac13b82bb80420bf213bce6b0bf60084b3d8276853b071c040426183660eb41f2401b8042006a108c02104c506760ce85de83cf4dfc344401d83ce00745da81e711461ee49b688a303ce0a7433c801d002618b431986af04c2084415d802705a20afc16242d193fa0dd44eb42c585d62ec215fc1e7003a0bac59c85a517550a760f3801d114619e400987bd057e145428b823d19ce18b4319808f0d5e1c74130873917f619e40138ba70b12514447f803d2a5e0a7215fc1e7003a2ed215dc1e7003a2edc1758a6680ef023c03b42a384f63174afb41e7a4c60dac151402983ce07a41078028803b228c010801d0d3e00ac39d88a3004200742e542a3961e0bc44eb429b87a62d94026426b86be1e4485a86131719037e0ee9349143247dc13580de827704ec2314291928a51c2121c24328dd03264e080c884e7192c46442278166044a0fbc0270145077e23e852883a72d943c78b7a81ff2cb4a5480ff051e2654ae941c595820eec55741938e6e0f24050418b865e0c5c82740fb81f6059a0a7c27b089905267da8369209103ae53c96d301d503fe75782e706e603fa06ec5810d5a037209dd53d01f203ec5ac40dd970e4c2a047c2730316174473e81df031618242ea8723044217445ef8193038a04ec4c686090c1e17542e882210bf2003c321808f007e096a047d23f014603749578091011e052453788a2827707140ef818b0c121c8c110860b032616cc0e984a50276029c00787230bf2312c321818b0c12175411085d117be183c0c981e7189e418c272814f28922454801857c838b07140e984aa838b077c0c586090baa1c8c11085d117be183c0c985f903a629840a480a7247e07149f892af007e0acc134809b09ca20f20efc18b0e4602cc83141d38316183c14d41c5a4624b0c0a441a3a59e09e2094d2451ff1048e2748094823f183c03b81d481bf183c31f807780ee002c1c18637162101de0d180df041e18dc01085fb0b92171c03b861d10d6048c9a4927b06a2147c290811f10222b2c7c540df82520abc0e280252876037a0e2c2a30c85068e1518129055e183c03b94f1094a328c1134129825217ec2e381a30c6e0acc9f68ed88347068c3b58383000e21aa0d1c00b070504a62fd95f502521b54b6d88a302ef12ac0fb41298daa5b6c255800a8247048c1e4886b0ed5048e23a8311253e53d414882b3074e21ac47f84f718862dbc58f8a790cda3afc5aa40df8b921ecc31b93d310ca54e400c83110e6e0f243b240358e0e2192005c00b01be083c003803524a609fc5268c0281bf00d4b4a8df10016183c003835903a601dca7b927b02460f2494f812901be09ac28a8d410a2611a40d1817714f2310c165879c82530f2493d929f000e3424a7a951d14f24d0c0d185111455048e6f894f724f6017c1ac81250566088476c86d515e200f443981a2806b002c01a82572c0a001c1ac8123188d00d600593ed0016001c1ac8257006a13fc11481d305261d1438a86310c6e1c7402b80ad0d4e0cc40ef400b800e003c00386430f6601dc0058df1248e1d3c02f953b1616145409381c50731002e0038359006a13fc0059604824700d419884fe80170cc454840078252008430782a3000e0aec9a7800b0e5e21949e9812300325b6c18882948017008409482a30c1e) (q (ReplayFast.packedGroup 6 0x4d42408a450b46225443684550846129cacd4135947e15bcb198a4323d210942d59068820706bc0b080f90dc21b9c0c28111015a04fc2a481030ade07f4058818905be04d4640813923d24e0c0af41358dce1b840c2813f015a058407c856f03fa04440c487550ec2152416f81ef01ae1f5c3ec92cb0fea4bb40af8267026a04dc1d18c66831332140f78c9a820706bc37086e7030a0444056813f0a9212040818ca1185a168c058889b24a2311c5af41038dce1b840c2813f0222058405986e9015a1d8424080f90a92311c0c48c8318562d8c08187d701ad040e965886d110622249768e0504ce0fc46fc839f01da32644018103192506263d6818883fb30a40f78c24830b1d5437f416184c21bfc374818502c20dac4ed41618dd205842a486e70dc209843d98769074e044458f80ad05922dba0b0c28303fa1ba437086e7015a04446218b1f16de04fc05981b3276e212c42187f925960b0c5348f3904ce044c55a804d02c24d6416681352cfa2952161c28303fa1ba437086e702222c7c0568c43276e212c09f8185257a0dac58a428383fa1ba437086e702222c7c09f80b313e233745b641fd8dd2061405981fd06d62a820fec3b9030b098437486e10dce02cc3d98b5514820b0c1d383bd075a2fb46328185027e044463f8b1f19da1da42a482cf10ea322444280d6830b1efc0fe847105060612167cc8b148204fc056811109022dbc58f92ef1e4d0a9e37086e700270444153801285871ba4161807b0f0a33b2161c6e901662d541618247963e4edc42587df15d2290424a8247019d0b0e13086e10dce044437f42618dd202cc39b873505862d545208c6501e62c7c67687af04c2212c3fc90f5075a04dca4642c3859e20e442187370eae1ba405980f30226389c58f82c30f5e013414283e4859f1cd439b87570e521ba4059811305860134167831907110b3e58180f716c10b0e1d483b916c109865aa826118c9077e10785211686329c0df8387018e0b0a02bc2cf00ad06c69348a4481af06c40ef40198efe035a006c01900190b1603d8a8e857f4d8c492412185ba048215ec01d0f2d038e92380e282b712440ad40d78f16035a15dc39723ed0a9603d86cc853f402c20c83392c190a662eb86ad19490a56107802904b50a36142804c84fb2c7c24d8a4084bb3b7424d8ab4841729bc105881480ab0154a0d4249809e09920fdc5170cb9007e25281c880231c3c008801f03ea085c62f4189a49206240fd423f8d0655320d0ca3906d606820dfc25d0076098a09dcab502760a7c3d882db037d07b64dc830503da08fa112c07b0c8503865f380e105d6038403d822506e228d2112c2d501c1088673582ba830f01ec6e741018202531203dc07b07260dac548410185e227a203dc0250f72006c94c926d003a01ec16a82eb08ee28a203dc01b00f60072070c36b1559031e00d800e81870084040801b111a038439280c702024a6428b80c314d904060109295049103860c3802101022234307803d03024b9c565952b0202038414a8224830f0084040888d0c1e088428f85230f7a48bc089865d2496089421c818684ef03f4026420b841611ec52d415582aa311a12cc37f296d0946247848d148d078e00e9289094a3a3203dc1e3140a11dc247887113fd004e009807a8253004c0944029802600a2126c01304f9015e00980568483004c9334061802601820eac013136d0536009814c83a3004c17141a7802629f20ccc0132145062e009870c8287004c0a1418580261c020bfc013178104fe0098680825b004c59340dd80262672042c0130bc1020e0c5834280f71ee458b405180763782027c0370076020403d8053011e097201dc085033205fc02e803b00f63bec9bf813f02ee17f40278051002616d428b930b01ba0e6409680832bc904fe040817f007601ec0ea8efb010a208c9bf813f025a061410e8af6830b4dfc01d807b010a3bec040813f025a05d40d38515261502160cc81a7010a05fc04082590b564614225918a810b06140bf803b00f60154040825928fa4dfc0e89167048202140ea958509b6069c28b8af6848305fc02e8177007601ec02a81d102fe07548b091670332013c02885b30b6a459498583990e8e1d8c08441d5833205fc02e85ab02ed07462098185807651f49bf81851621069e0bf805d02ed06660408259007601ec02a81c91622020412c803b00f601540e4947d26fe06160428af482ff00ec03d80550102096400e81c900ba4dfca23805d007601ec9bf9347188e0144b6f95ca82ab0adc62182ab01fa0ec2094c7850519045600b876b002e4b240cf8c90820f1c246f8825c808301040168115020e3e147ee8fb902523f6436e84431fa20fd47e941079fba041c2218fd2820f00fc0838041005a02447dc80a30d1a009ca54412988963f72020c041020f04a4012811480830454094804100423ee40a595e71fba08847c2844b08863f647e9853129d637bc95b81071fae013429285ed1fbd04a67ee8115089604a2020ce1d1f7201040478fdf01820134199930b0bf60754305802111da4a4c623412990d63f62020ce1d1f7200740108255022a023c38e8fdf025201040aa93f1188e0c6c7e584ab0a2e493a0aac4a90d9216ac32e8d2311de463c57b4129804201341999447188d045608a8fdc8247026440a4035806a) (ReplayFast.packedGroup 6 0x16ac102807d178e3cb48b2402b890604f2013c00f23150096149822e804300f404886710d2a029451294ef0279007e00f80212316023c06096208043007c010801b099e00bc0608b1d20825884102912709ae4e842d5825f039a46042539165012a3b24227804b22e245241fd808901b21f0a010c4cf128e04f4060803f20825884b5e84d70bfa02cc8c086b70a5a4a0c6198f28803f018c00f80c10f29007e031801f003605dc25287fb0b56113c086809108b200fc02280a32c062b7415880b3011e067c589401f803600044a3813d083600fcb5e8a610af62c1a00dc0210102009c01287b90d4200ac013802500b6030c047801b004201ec33c8221003d016e08580268057009c28a8517004201ec01287b9111a37c4015929901264a5402d808f006a13249a196050479016e0138025004207241c1402b804e00943dc8021193a114cb3d8092800b0244002867100b6117404f40279b9e00860138021016a0ac410a4021804202a401b8a068043026401d803f042a0ab4077805d004a03cc010964b014602e4046802b07460ddc2c58b6521e1017602e80c10152238402ec05d016e009c05cc0a9042a0ac401f82ad01e60084b2580a32d7a02341d18b65138902de07780b7004a34cc01580f30042592c10880a9042a2c7401f81e9194602e422c94f70c322f8405080852602245c48f896f03e202742c340b9815200fc6d681f6816f03bc012802b017d02d602e80a8814319ec32c40578122343a019c64904f60234b6a82b2803f19dc53c8384800f007c0598013002202d42478007006602dc30e871d001e02e42d580a10a56123c0598013074e2a8458f8ebf0cd2015c0e582d88173123c1f6807915d102de05a801119560fb457b400780221ecc003801b01720772050c01104e201ea019c0b5003e004c1d380110066146c65682330c3a02dc2a482a10cd2028459582f11d7d028600f8013074e30bc99995c301422bf205bc0b300221ecc13883cf01be0d7a05ac517015a02cc0098011091e01e425580071a5d01e6ae280790511007e05b801f0372034c05d80d708ea145c03580b300260e9c1b080cd108e212c3f887df0ffa213c0c6836b2bf62d545a68b4706ea02d487d84a4819b4ec406640d781a602ec28b8515016e007c0dc8013074e0dac06b80f9048d035e03580d70fb649443f888492bf64ec460440d788ea033e03580ce81a70dac05640bb803e123c00040b7800e4d4200fc01100f6007c0038cb1016e550c251401f803e0bc40c8401f81a602ec03581b900260e9c1e4801f188e0aac54580f7026e1454516811d02661fbc3fa815c803f02ec03580ed003e48c406b8afa803f036c28a9285003d03b603d801127e2328c13f89010c6e565a06dc011102201ec25281c7132e5892069c0b300f61e1406940d780f60044655829521f609c46c780c681a70bc4066c36b16b502ee05d84991d3a004a05dc59f0066167c056807b093201ac0dc80f700260e9c00882710a92168c44c88970fe21fd409581328143004403d82712ad22d0c10081de806702ec05680b300260e9c00880d3019a57e49a08475093200cc2a48da9014103360598013074e033403d40d381660dac4e440cd94e60dac0948aa6817702cc056836b154902b600983a70f6602cc05680710176034c06695f916b103363d980bb01a6004414980b3079e15240388013074e03349878007164232ac57d40cd964229143d7818e815b02b40668dea81a711d45328385000e4ae2066c013017602cc03d83a70022034c06696750a924d02066c735019a153c9a040d3874e0fa44f640cd87d2290a05dc0b300260e9c00887b3057a2d4463b85490a9e1d8c39a8c74815b004c1d380ad0176048c51e8a7318ed02ee0088271019a02ec009875905421abc38281bf1be212ac0e440cd802202ec2558dd3002600440e3800b1b4502ee3d980da815b004c1d38be917e2283424c95f925b60e1ca4740138026004409240a1850235f2009c01300221dac2d58675002602cc28b811300f600442d58001259202040899237026209f412e8f68802701ec00880a1028205da008c08f0022013c13280130dc21b9c3d980bb0ed21bfc16680ad04d502ee008804f04ca076c05d81610dd202cc3ab8737063a02d40264011a742004c3d987690f161ecc39b86e72742004c37081d501661ba40b0804f054e00fc0fa925701761cd4066801115ea098c7218ed6819b05c42658155043902ee374822680271b84373801301761d54252817f0dfd02ee3aa86ff01761d840b086e10dce1ba4059813f015a044c066804d04ba034c2b781a281a702cc374813a8177034c1b580ba81a702ec05980d307722722069c0bb0dc21b9c0c28111027e034c2b781ad07721b843738111015a04fc3c887610a9202cc5538a97153e2a8c16f876d084a2a6cb2193d504ce07e4076931903360d4a069c6e10dce061408880ad0a9202cc0698aa5154e1f7454b40d3877202ee37086e7030a0444056813f0a9202cc05d8a9913a256845778ad315ce034c3ee8aec81a727442b78aeb01ae4e3c9cd40bb8dc21b9c0c28111015a04fc05980bb13da2d6c5a38b53036e0b7c244810316b215bc5ab842503ca034a081c0b3052e27b205dc0b30dd2044c37086e7030a0444056813f0cd215240b080f9035e040c51f8a210176)))) (q (q (ReplayFast.packedGroup 6 0x2e7c4ca8b8a8097526c3b54049808200240598025007e5af4024857900f9012600d82b1007e0094004804103d202ccb5e80a3011600c40009231102e376c09f40418036002405982ad007e0ac4060923f29e2261401695c3188e0adc15580f7076100b60048025055a00fc91d812d2b51002600d802d0096039c00d804900120094156803f0562328c00680412d7a1b2413c40418036009401f82b1013a145c1208143094e01040d1404b805a002498580292a3901261ef802c808b0bc452540418aea13042a04031803612aa016c03f005a5af403e8031005d00b601282b1003603040bb857b0a2e070c375807d256e144414c4009805a038443e8025055a00fc15880c1001210ac70e80430b8a010427b80c100760384651801d0d660a7a020c0f1253e4a9491989af050e07b2004c01b008200b443e82b101823874548801b00120164115831f23ba1a34a6280810495010601680410087006c5484041803600b416286cf143900b600d887d056200940168041056200fc012887d005a003c22480010086027456b40438036028c2bd8176808315b40bb402d818213dc00d803b001e133c01f80c1005a01f408c844b2d7a31ec4d1844f046a129a016c01b041a00ba013d051045a08c40044025855a00fc15880c1004a009c016809d2936006c0598e1f2d1659fc35b891f0082328c022850a8083006c62082ab1886311c51183b305ea013426b9190805b006c0138025055a00fc15880a3247e00b40208013008654746519233041e0116129825503c5010e43e80248083387c17c8b64805b00fcb5e80250bfa0ab4158827908f216ac01640278036009c0bb402d8036162c2c185b10eaa129c91f94f1033202846ab86b7027e062a013c025011e010c15882ad007e0304149803b005a009cb0994710b562c2403e4027808233040138e1f2d164302020c3af075a337c0598b66805b006c58f800f22423674020868f005a29749d788df016202bc1398850804f004c2fe8026808700c415880250182087402185152cc205d4375923e8087009415885fd1bb202cc99a87b710ea48fc47540318b560004224800e805f006c0bb4025803600940bb8025001e0304017932f08920002017c01b005e02cc012800f163e1a8c24a8031000100be01782b1055a00940218045033e2c945ba80c1061a3242022c2b1055a00940178043007e5af42c486231389010e01f876b142248fcb5e94f1247626144a389c516de16ac00d8549163e33143ee9228805f006c01282ad007e0ac4060802f0ed62844445923f01465af491d8a4900364d0c99796b300e500be060802505622ef41568b65073e37e42c48146804b006c156803f05620304012802f03d20114024804b050a010c026829b001a074c0a6825510de0e8a025c01b0092030415882ad004a00bc01f804b001a4fbc142878b05360534a29404b803603040e740498036030415882ad005e284400993ef039d011602280131455011600d828508420132017c0250182006c16283e715221b4402c80fd005e006c17682eb13e500be00d81008057006c15b8c43165e25ec6234025803602cc06080251886261c6208167188d0096012807b055a329c57b83ed0039009600d80b3004a0ab415880c10a461bac022804903d200ac0e7816d1946015c01781a32b36312427082bf0886480a024c01b018202041c982a500b204bc7fd40458a4600c62d5802a805f07fc151942904260212012c01b005e0ac406080250166004c0188c47056e25ec59740438036311c5bd8277056d009600d802f055a03040128ca31882311c07d95c280630ab401f82b10166284491f923a805f006c58f82ad1886328c859402b818200acb16811480570ac43b582ad018200ac00d801d05620ab401f80c1013a080c01789870036328c16384a503cd00be00d876b20de01640d48c410e7e33aa015c01b12a20a32013d3070de9008e00d804906d64b6a00fc023027a007c011c02b004600740608027055e4d8c017825b2da62f82017c02f088e106c2088fe2805f2ffc22593391fe9009e013802b80360892013c0c10046579c01e8027005605bc0b2825b12861fb497381d705760ae471d402b818200f450340278182008c12d82b3007a0b0404f8a068047006c00e80710182023c0a58191030209bc136825b016605ec0118a1b0192083c24d81a4804b006c1054005807a4d8c022813d00fa02443388005179205e40b78165144a043c04d826908ba139c36185048043006c435401f8d2a251a007c025231a007c7e3800f011e008413a8080804b006c00f8fc7004e1b1c30e817d003e3f1c0078081045201548b28021215e00948c08413297213544884025803e3f1ca64800e8043007c01d8fc6803f007c01080630486003c9b1826502b2461a010c021001e007c857808f231a4d8c8c3824509b63822010c0630836580c000801b001e21ac060802100f9003e00d8025001e3f1c82096031b72106c8c58001005642bc62c91810e0606ac28081770472096c22f85b5041a16cc53b4025804a00ae007801f1f8d0096820800f1f8e42bc197824526ee003c7e38245208204bc047918d290602ac26c804300964604a5a9164801f006c0078081045241048c5803b215e00c40158859101e096445f8335004a4562015c01b28fa462c820802b02ee) (q (ReplayFast.packedGroup 6 0x45a031c9d707da276a030c05b1392022c05586610ad21a0c062808b0f46016c4e48ca327c6099c3a889d48053022c248805b1392401c2cf80290125016e05989e70087010c00d80e113c200041dd890e8087006c0708093011a01c44e680298052068200dc0010036276c01fc5172ba100b607889cc804f0eec000401b87da275a00cc4cf19b1000602d80430016006c00c82a9004e30c401f8061174a0bc4016800f000203cc87d8058804f009c01f405b803600fc17880ee80330de401f801b05e2006200dc0bf00c2035c00d80b50129006e021800b00b6006c04483c1007e03b4032806b0f4e021404880b10195006e01f80ed00ca01ac021800b00b61e9c03080d70036025405a8707010a3a8c4279251109223d410f80c901ee0332030c375007e0bac00c403f93a200fc1ba89fa807f010cae789d1037201cc016800b1496198401f89ed13ea15a40b5851700c100fe03980430016292c330800f0086002c52595cf0146024403c8a43007e018a03cc7bb2496016487d81a080c7010c04880730016292c39588db0342210487d8a3e80c3010c048800b016e044c043829a807f0e9c1d7803f04f628ea021c043013500a6014820f2aa6096c01880c6808702740318a4b012201e44f6804300c1018e04e80ad2ba5018604e8a4b00c601844f681b514761cb41da815a80870274031802d00c2401c0218091010f02bc65381a080f3027403c80a9147501e603c8086815302740308087038202f45258063075e1cb40ad409d80c60bc4017409b80c600b4018800080ef01dc12d4097853a096a043c06101e22b140318a0d05e21eb448d8be880f30f1c13d803e80c7026c03140778946031a031c06500c20dd406b87b100e6025405a8085012202c40dd80ec80c302740174035874e004a016c495003628f2013c027036e1c5405882df0cda00bc005800f0f5e02ec035849b0ffa0bbc76f87e10fae07e430e92cb0a2a06fc97680871739009e16f8019805e002c06f800e8017002c2d580fb0032512401387b70ed21ccc0164027803221d400c80131b9e006403187b7004e004c0f9402781f6015c202801900161edc02c82190d061dac0308248803301dc03187b70032004428a8271004e052200cc01900c6353a00cc035003209c43db809700f2047c1e74079806a006403c85c504e2025c02880d880ef018c19b4019803200449854035803200d43ab87b7160a025ca7840358f6e1d8c39988110032038c075401980c6002c3db8019024e0d1c28f8df1002259d40ee82710c2e00d46d48737015201dc790805880f31edc04b81a72b2e0f3a00cc07906a20b343db87630032018c40895d701a20d4416688ff0291034603c8351059a09c43db8217034e025c068811f014d034604b9597014d01e638387110a3e018e07d800b00b201e404780111b9e1bb4372813f2616093414795d301860b7c05880971c4e11d406887d72596018a07dc097014d01e62bc876b237a025c91f807881d7016400540278ec642dc47f400b81f6025c0058517014e48fc01395c500f21bb406cc0a7004a034a03cc5790f6e2044a4e84f70d763e2a005c07900162c4203cc3ed1456002e04b80110026002c053802500f200740758c7280f303640098011000e123403c8a408017025c08980111022145407d80130022029c91f8025098e4d0c03d801d1b46002c13240fb812e548207cc0fd0ab503ce06f866102090106348804081e30a4c0538071001e1994038805481d3167c00e802e80c7018c531405580aa00ba031c1f9037d0156059810901660114027cb1306d631f2022c045001e013c03180f3016603a402a8af306ae2c0407887071d4602cc4f381bd00aa011414a8adf02424ec425f80f784120902078c66315a103a6059806b06d6292a027c04501ee013c07880f90a2a16ac7e180e909ba134411b40f98a2e02cc1b58c9081d33f2426d88e2809f03cc28b8045016603ec02780f906c232ec14e80e881f700ec28a829d020e072207cc04f265e07eca0d40f78166145c1f68b2481e702cc07980f706d22bcc079837501ef020402280f101662b04504806b0b5605647e140f38166314c5db4045816603cc1b5804481e7015417889e6808b011402d40f18002106c11d40ef8cc2003a00dc01b04a1039e00d80e681db006c40a40e18036067206fc01b032d036e00d80fe81b3006c58f40d780365312069c01b0ecd033600d821a8193006ca4940c3803652a205fc01b294902ee00d89408173006c0ca40b780360a1205ac01b023502be00d83228157006c0d640a980360742052c01b1a11028e00d92da8143006cae5409f8036310204ec01b0361026e00d8a648133006c4e1409580362bf2049c01b0725024600d8c46811b006cae1408b8036278a044c01b16b5021600d8c2c80fb006c56d40738036291a032c01b15dd017600d8a3280b7006c65440598036129202ac01b1661012e00d8c5080831a2c007401794f2005c96440278082009c0128dcf00f600440754041808200446e74041804e46f40138dcf079a48fc0208579015901060f08da900c900fe01282b2805b0094b2340278026373a012c2b1007e00940048049009615e400482b1007e0124a4d82ad016653c44c2923f005a010400d94f1247e03042158e1d0b8a1724111831100d2009ca628b3513f6) (ReplayFast.packedGroup 5 0x10e000803d003a5a9c07a8257124500f60008317065e40ca01bcefb006256b4166947d06ce006401b805101ba011c03f8637013100c601c802d85960002013c3290059007e03480198086373c00c83a70026007a00cc09301ae00640138abb093a056461740278016007e04981c5003206f456080d70172056424a816a800f0a3c01e8027000e007c00083bb06d64ccc00c401f804e1574003c0070166010c56f4007804e007c0038031008a012c2ae8b4a8097009c2af8045808a00041b58018808b001c013803d003e00c4ac89332800f0114013803d01e2282c54a80070ac22f8a018c0110325007e01e8027008a125c3d7801f0062004c3d98011000e0e9c4f58137000203e45b78979145e17642d3889510720c64956404581d2009e0138a31144e145c1f68b6e804f00f4178802f008a00f424a82f1037a145c5b7802702e50116025803d008a28dc04f804f037a4ec424d884b15be1f7c067404b801628c40038c3e808b0e9c0098c4d074e004c0278045074e004cac84031803e00c404f804b00aa2d2a025c04b146e12741d693b28063007c396803100ba07041d7815a806300c401ec04300f900c600f849d075e0bc4afc401f80020dac56a400d803600160b480c1007a015c000800d011e0014470825b0c5648e497180e50b3100360608274800b03040028a2502250016006803100090036060801f144a35b2002c001000a02840528005003a023c00080570182003465392531946506c37c80591f0500c628b803080af061c002404d847e209a002c0c10009010e1b58000807f1984027403580da01bc00c40338002039c53c402d865e0132014c0750001006e43980008033016c053804313ce022c00d89e10f5a00644ef805b005a00a402b846f13b219ac0c189d5079200ca014c05b0036036c02189e700b6272400d81b30052022c4f089bd112e1fd400c89df00260e9c0b1402d803600c2014c01913be016c4e4854f0aae278400589e6803300b4045803500c2016c4e4801913ce00041e1808b0f4600a401f89db011a233c330884511521d4a01fc03f0001018624889e0806b000402d89c90032279c1e1808b0052273c33093d88033022c00589e1092201844ed802900b627240468019006a4eca00cc01913c900a601489e700c6275402d89c9001606cc4f0808b0abe26f4030889713b600043fa838c80c70544324406183c2574a014c05b1392022c3a2802913c20184330856900c627540a7827b13ea389c0b5809319465764653805920ee4d942b68ab480c7275c02d89c90ad2022c3308061005227843d1875104ce018c288856d13ba081c65189d900b2))) (q (ReplayFast.packedGroup 4 0xc4007802f15921c6c39080531df60104033802d00723b440f54009800e2f940a940078012373c00280068017367419592fc800f0124aed808f0002001c1448a79003a002c20d80d4800f576c047800b0012576c069825b0052006c2e282af000229e400e80451a220a2c0038015001200844b7802a80170a74aed40098016004c0478013001201ec008803b28e2003400f401180f60042009c0050002002403d802514f1004600c8081004d003639080111be2017cb4a89451c3e59fc93d804c8013002c0198013001200cc006803e80670ac40198001007e00d401b8043012d00de04a81a1093600dc03f8045055e001a01bc03700ed00d61578034808701fc021804480670ac40194045800a023c0ab4033807e00140478032808714540a2403f807e576c0098008807f0ac4aed403d811e005a017cfaf005d007e0df801e80670ad4019400f801e2572015c2b5005500e600788d4800f494c0034037a7e2001a01acca7000d00c600790ac805f003c808402d801e4282013c00f1f01006601a8018801b023c006400f800a00b4047802703b209940ed801880170074076802f001e002c01f4027800a00c40138000806300e401b803d03b2000404180310086093c473868d0185010e14e83670032010c0ec8001010600f4473868d0129) (q (ReplayFast.packedGroup 1 0x400180050079000e00380f125e200140df8001001a001c01d80f1159200240058291002e51c400180f4801b001c0008005037e03c40648a7904ca) (ReplayFast.packedGroup 0 0x80f1000e3d8a000c0070046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36659 : (runProg 6 (evenMask 217) (s36659,get4 s36659 0) p36659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h28 h32 h34 h38 h70 h72 h76 h88 h90 h96 h98 h100 h102 h108 h118
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36659 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,Z6873,(R u1 Z3 1)⟩,⟨Z926,(R Z4777 u72 72),(R Z7801 u118 118),Z926⟩,⟨Z1808,Z5356,Z1808,Z1808⟩,⟨Z2594,Z6231,Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3706,(R Z7168 u118 118),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1057,(R Z4893 u72 72),Z1057,Z1057⟩,⟨Z2036,(R Z5561 u90 90),Z2036,Z2036⟩,⟨(R u127 Z2850 127),(R Z6387 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z481,(R Z4018 u72 72),(R Z7309 u88 88),Z481⟩,⟨Z1260,(R Z4990 u76 76),Z1260,Z1260⟩,⟨(R u108 Z2217 108),Z5839,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3045 127),Z6603,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z720,(R Z4432 u100 100),(R (R Z7555 u88 88) u118 118),Z720⟩,⟨Z1455,(R Z5198 u100 100),Z1455,Z1455⟩,⟨(R Z2395 u102 102),Z6028,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3249 127),(R Z6750 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,(R Z7051 u118 118),(R u65 Z29 65)⟩,⟨Z965,(R (R Z4799 u72 72) u90 90),(R Z7838 u118 118),Z965⟩,⟨(R Z1843 u44 44),(R Z5419 u90 90),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2664,Z6271,Z2664,Z2664⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),Z3764,(R Z7204 u88 88),(R (R u70 Z294 70) u72 72)⟩,⟨Z1087,(R Z4914 u76 76),Z1087,Z1087⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5581 u90 90),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6423,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4072 u76 76),(R Z7400 u88 88),(R u79 Z551 79)⟩,⟨Z1295,(R Z5039 u76 76),Z1295,Z1295⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5868,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u108 Z3109 108),Z6632,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4564 u100 100),Z7611,(R u79 Z750 79)⟩,⟨Z1496,(R Z5232 u90 90),Z1496,Z1496⟩,⟨(R Z2475 u44 44),Z6135,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3265 63),Z6772,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R (R Z7093 u88 88) u118 118),(R u65 Z69 65)⟩,⟨Z982,(R (R Z4819 u72 72) u90 90),Z982,Z982⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z5470 u100 100),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R Z2697 u100 100),Z6315,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,Z7240,(R u79 Z343 79)⟩,⟨Z1167,(R Z4936 u76 76),Z1167,Z1167⟩,⟨Z2116,(R Z5665 u100 100),Z2116,Z2116⟩,⟨(R u113 Z2956 113),Z6507,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4214 u100 100),(R Z7490 u88 88),(R u79 Z645 79)⟩,⟨(R u28 Z1344 28),Z5072,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2343,Z5964,Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z6671,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4694,Z7708,(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1516 32),Z5295,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2517 49),(R Z6163 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3318,(R Z6800 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3651,Z7137,Z139⟩,⟨(R Z1020 u92 92),(R (R Z4864 u72 72) u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2010,(R Z5520 u90 90),Z2010,Z2010⟩,⟨(R u38 Z2767 38),(R Z6351 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R Z7270 u118 118),(R u65 Z434 65)⟩,⟨(R u32 Z1193 32),(R (R Z4966 u76 76) u90 90),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u34 Z2156 34),(R Z5774 u100 100),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2992,Z6575,Z2992,Z2992⟩⟩,⟨⟨Z694,(R (R Z4384 u90 90) u100 100),(R Z7535 u88 88),Z694⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5131,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2364,Z6000,Z2364,Z2364⟩,⟨Z3222,(R Z6711 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z887,(R (R Z4747 u72 72) u76 76),Z7772,Z887⟩,⟨(R u32 (R u28 Z1619 28) 32),Z5325,(R u32 (R u28 Z1619 28) 32),(R u32 (R u28 Z1619 28) 32)⟩,⟨(R u113 Z2540 113),Z6202,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3399,Z6849,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z6881 u118 118),(R u1 Z12 1)⟩,⟨Z939,(R Z4783 u72 72),(R Z7806 u118 118),Z939⟩,⟨(R Z1813 u100 100),(R Z5378 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6240 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3733,(R Z7174 u88 88),(R u1 Z213 1)⟩,⟨Z1070,(R Z4897 u72 72),Z1070,Z1070⟩,⟨Z2040,(R Z5567 u90 90),Z2040,Z2040⟩,⟨Z2860,(R (R Z6394 u88 88) u118 118),Z2860,Z2860⟩⟩,⟨⟨Z485,(R Z4034 u72 72),(R (R Z7318 u88 88) u118 118),Z485⟩,⟨Z1280,(R (R Z5015 u76 76) u100 100),Z1280,Z1280⟩,⟨(R u108 Z2224 108),Z5847,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3056 127),Z6615,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4454,(R Z7563 u88 88),(R u15 Z732 15)⟩,⟨(R Z1470 u31 31),Z5207,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2399 u102 102),Z6106,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3253 127),Z6756,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z7065,Z35⟩,⟨Z970,(R Z4805 u72 72),Z970,Z970⟩,⟨(R u38 Z1879 38),(R Z5426 u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2671,Z6282,Z2671,Z2671⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z3774,(R Z7209 u88 88),(R (R u70 Z298 70) u102 102)⟩,⟨(R Z1100 u6 6),(R Z4919 u76 76),(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z5585 u90 90),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u49 Z2920 49),Z6438,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4096 u76 76),Z7422,(R Z562 u76 76)⟩,⟨(R u28 Z1299 28),(R Z5047 u76 76),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2318,Z5875,Z2318,Z2318⟩,⟨Z3124,(R Z6646 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z754 79),(R Z4576 u100 100),(R Z7621 u118 118),(R u79 Z754 79)⟩,⟨(R u32 Z1501 32),Z5245,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2479 u44 44),Z6140,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3269 63),(R Z6777 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,Z7100,(R u1 Z91 1)⟩,⟨Z986,(R (R Z4824 u72 72) u90 90),Z986,Z986⟩,⟨(R u38 (R u34 Z1936 34) 38),Z5502,(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u49 Z2706 49),Z6323,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z372,Z3848,(R Z7246 u118 118),Z372⟩,⟨(R Z1177 u88 88),(R (R Z4942 u76 76) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2133,Z5704,Z2133,Z2133⟩,⟨Z2968,Z6520,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z656 79),Z4250,(R (R Z7499 u88 88) u118 118),(R u79 Z656 79)⟩,⟨Z1382,Z5099,Z1382,Z1382⟩,⟨Z2348,Z5971,Z2348,Z2348⟩,⟨Z3195,(R Z6694 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4733 u72 72) u76 76),Z7715,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1535,Z5307,Z1535,Z1535⟩,⟨(R u113 Z2527 113),Z6170,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R Z6805 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z158,Z3665,Z7145,Z158⟩,⟨Z1025,(R Z4876 u72 72),Z1025,Z1025⟩,⟨Z2022,(R Z5528 u90 90),Z2022,Z2022⟩,⟨Z2806,(R Z6367 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3976 u72 72) u76 76),(R Z7276 u118 118),(R u65 Z446 65)⟩,⟨Z1198,(R (R Z4972 u76 76) u90 90),Z1198,Z1198⟩,⟨Z2168,(R Z5779 u100 100),Z2168,Z2168⟩,⟨Z3003,Z6580,Z3003,Z3003⟩⟩,⟨⟨Z704,(R Z4400 u90 90),(R Z7539 u88 88),Z704⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5151 u100 100),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u38 Z2368 38),Z6006,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3227 u118 118),(R Z6734 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z903,(R Z4751 u72 72),(R Z7780 u118 118),Z903⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5330 u90 90) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6208,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3418,Z6855,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z7039 u88 88),(R u65 Z21 65)⟩,⟨Z949,(R Z4787 u72 72),Z7816,Z949⟩,⟨(R u34 Z1819 34),Z5398,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2632 113),Z6252,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3749,(R Z7186 u118 118),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1075,(R Z4902 u72 72),Z1075,Z1075⟩,⟨(R u38 Z2044 38),(R Z5571 u90 90),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2878,(R Z6399 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R Z507 u76 76),(R Z4054 u76 76),Z7350,(R Z507 u76 76)⟩,⟨(R Z1286 u90 90),(R (R Z5019 u76 76) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2269 108),Z5855,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3063 127),Z6620,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4482,Z7582,(R (R u15 Z741 15) u31 31)⟩,⟨Z1481,Z5215,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6114 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z6761,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,Z7081,(R u1 Z43 1)⟩,⟨Z974,(R Z4809 u72 72),Z974,Z974⟩,⟨Z1912,(R Z5430 u90 90),Z1912,Z1912⟩,⟨Z2682,(R Z6287 u118 118),Z2682,Z2682⟩⟩,⟨⟨(R u15 Z308 15),Z3810,(R Z7214 u88 88),(R u15 Z308 15)⟩,⟨(R u70 Z1119 70),(R Z4924 u76 76),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2095,(R Z5612 u100 100),Z2095,Z2095⟩,⟨(R u49 Z2932 49),Z6446,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u28 Z582 28),(R Z4116 u76 76),Z7457,(R u28 Z582 28)⟩,⟨(R u28 Z1303 28),(R Z5055 u76 76),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2329,Z5943,Z2329,Z2329⟩,⟨(R u127 Z3151 127),Z6658,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4634,Z7631,(R u15 Z760 15)⟩,⟨Z1506,(R Z5273 u100 100),Z1506,Z1506⟩,⟨Z2494,Z6147,Z2494,Z2494⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6789,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z7106,(R u65 Z116 65)⟩,⟨(R u28 Z990 28),(R Z4835 u72 72),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1978,Z5507,Z1978,Z1978⟩,⟨(R u113 Z2739 113),Z6338,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z377 u6 6),Z3866,Z7259,(R Z377 u6 6)⟩,⟨(R u32 Z1184 32),(R Z4951 u76 76),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u34 Z2141 34),(R Z5764 u100 100),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2981,(R Z6528 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z660 79),Z4298,(R Z7515 u88 88),(R u79 Z660 79)⟩,⟨(R Z1390 u92 92),(R (R Z5105 u90 90) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2355,Z5978,Z2355,Z2355⟩,⟨Z3201,Z6699,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4737 u72 72) u76 76) u90 90),(R Z7721 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5311,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),(R Z6180 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,Z6830,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z164,Z3683,Z7151,Z164⟩,⟨Z1037,(R Z4883 u72 72),Z1037,Z1037⟩,⟨Z2028,(R (R Z5543 u90 90) u100 100),Z2028,Z2028⟩,⟨(R u63 Z2826 63),(R Z6372 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3992 u72 72),Z7282,(R u65 Z452 65)⟩,⟨(R u32 Z1202 32),(R (R Z4977 u76 76) u90 90),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u108 Z2175 108),(R Z5786 u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3013 u90 90),Z6590,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z709,(R Z4408 u90 90),(R (R Z7544 u88 88) u118 118),Z709⟩,⟨(R u28 Z1409 28),Z5174,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2378,Z6015,Z2378,Z2378⟩,⟨(R u63 Z3235 63),Z6741,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4761 u72 72),Z7786,(R Z912 u90 90)⟩,⟨Z1765,(R Z5336 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2548 49),Z6218,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R Z6861 u118 118),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,Z7045,(R u65 Z25 65)⟩,⟨Z953,(R Z4793 u72 72),(R Z7828 u118 118),Z953⟩,⟨(R u34 Z1830 34),Z5415,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2636 113),Z6264,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3760,Z7195,(R u65 Z238 65)⟩,⟨Z1080,(R (R Z4907 u76 76) u90 90),Z1080,Z1080⟩,⟨Z2048,(R Z5577 u90 90),Z2048,Z2048⟩,⟨Z2902,Z6414,Z2902,Z2902⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4062 u76 76),Z7392,(R (R Z511 u76 76) u90 90)⟩,⟨(R u28 Z1291 28),(R Z5032 u76 76),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5864,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3099,Z6626,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z745 79),Z4504,Z7587,(R u79 Z745 79)⟩,⟨Z1492,(R (R Z5225 u90 90) u100 100),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6119,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6765 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R Z7088 u88 88),(R u65 Z63 65)⟩,⟨(R u28 Z978 28),(R (R Z4813 u72 72) u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1922 u102 102),Z5447,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2691,(R Z6294 u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u15 Z318 15),Z3823,Z7223,(R u15 Z318 15)⟩,⟨Z1142,(R Z4931 u76 76),Z1142,Z1142⟩,⟨(R Z2108 u33 33),Z5636,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2947 113),Z6500,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4152 u100 100),(R Z7472 u118 118),(R u15 Z622 15)⟩,⟨Z1307,(R Z5063 u100 100),Z1307,Z1307⟩,⟨Z2339,Z5959,Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R Z6666 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4676,Z7701,(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1512 32),Z5285,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2509 49),Z6156,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),(R Z6795 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z7124,(R u65 Z127 65)⟩,⟨Z1012,(R Z4848 u72 72),Z1012,Z1012⟩,⟨Z2004,(R Z5516 u90 90),Z2004,Z2004⟩,⟨(R Z2750 u118 118),(R Z6344 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,Z7265,(R u1 Z414 1)⟩,⟨Z1189,(R Z4959 u76 76),Z1189,Z1189⟩,⟨Z2146,(R Z5770 u100 100),Z2146,Z2146⟩,⟨Z2988,Z6570,Z2988,Z2988⟩⟩,⟨⟨Z683,(R Z4370 u90 90),(R (R Z7520 u88 88) u118 118),Z683⟩,⟨(R u28 Z1396 28),(R Z5111 u90 90),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u38 Z2359 38),Z5995,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3213,(R Z6704 u118 118),Z3213,Z3213⟩⟩,⟨⟨Z864,(R (R Z4743 u72 72) u76 76),(R Z7730 u118 118),Z864⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5317 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6192,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,Z6835,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3699,Z7157,(R (R Z188 u72 72) u76 76)⟩,⟨Z1048,(R Z4889 u72 72),Z1048,Z1048⟩,⟨(R u38 Z2032 38),(R (R Z5548 u90 90) u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2841 127),(R Z6378 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z472,(R Z4000 u72 72),(R Z7292 u118 118),Z472⟩,⟨Z1248,(R Z4986 u76 76),Z1248,Z1248⟩,⟨Z2189,Z5824,Z2189,Z2189⟩,⟨(R Z3017 u90 90),(R Z6596 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4416 u90 90),(R Z7549 u88 88),(R u70 Z714 70)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5189,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2386,(R Z6023 u118 118),Z2386,Z2386⟩,⟨(R u63 Z3241 63),(R Z6746 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z917,(R Z4769 u72 72),(R Z7796 u118 118),Z917⟩,⟨(R Z1787 u33 33),(R Z5342 u100 100),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2569 113),(R Z6226 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3456,(R Z6867 u118 118),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,Z6878,(R u1 Z5 1)⟩,⟨Z934,(R Z4780 u72 72),Z7802,Z934⟩,⟨Z1809,Z5358,Z1809,Z1809⟩,⟨(R u49 Z2597 49),Z6232,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3716,Z7169,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1058,(R Z4894 u72 72),Z1058,Z1058⟩,⟨Z2037,(R Z5562 u90 90),Z2037,Z2037⟩,⟨(R u127 Z2852 127),(R Z6388 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z482,(R Z4022 u72 72),(R Z7311 u88 88),Z482⟩,⟨Z1273,(R Z4995 u76 76),Z1273,Z1273⟩,⟨(R u108 Z2218 108),Z5840,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3049 127),Z6604,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4440,(R Z7556 u88 88),(R u15 Z728 15)⟩,⟨Z1464,Z5204,Z1464,Z1464⟩,⟨(R Z2396 u102 102),Z6102,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3250 127),Z6751,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,Z7052,(R u65 Z31 65)⟩,⟨Z966,(R Z4800 u72 72),Z7839,Z966⟩,⟨Z1871,(R (R Z5421 u90 90) u100 100),Z1871,Z1871⟩,⟨Z2666,Z6272,Z2666,Z2666⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),Z3765,(R Z7206 u88 88),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1089,(R Z4916 u76 76),Z1089,Z1089⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z5582 u90 90),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R Z2910 u88 88),Z6426,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4082 u76 76) u100 100),(R Z7404 u88 88),(R u79 Z555 79)⟩,⟨Z1296,(R Z5040 u76 76),Z1296,Z1296⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5870,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u108 Z3111 108),Z6639,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4568 u100 100),Z7614,(R u79 Z751 79)⟩,⟨Z1497,(R Z5233 u90 90),Z1497,Z1497⟩,⟨(R Z2476 u44 44),Z6136,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3266 63),Z6773,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7094 u88 88),Z88⟩,⟨Z983,(R (R Z4821 u72 72) u90 90),Z983,Z983⟩,⟨(R u38 (R u34 Z1930 34) 38),Z5491,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R Z2698 u100 100),Z6316,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,Z7241,(R u79 Z344 79)⟩,⟨Z1168,(R Z4937 u76 76),Z1168,Z1168⟩,⟨Z2125,(R Z5671 u100 100),Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6510,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4226,(R Z7494 u88 88),(R u79 Z646 79)⟩,⟨Z1355,(R Z5074 u90 90),Z1355,Z1355⟩,⟨Z2344,Z5967,Z2344,Z2344⟩,⟨Z3175,Z6672,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z788 79),Z4710,Z7709,(R u79 Z788 79)⟩,⟨Z1519,Z5297,Z1519,Z1519⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6164 u118 118),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3319,(R Z6802 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3652,Z7141,Z141⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4865 u72 72) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2015,(R (R Z5522 u90 90) u100 100),Z2015,Z2015⟩,⟨(R u38 Z2769 38),(R Z6352 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,Z7271,(R u65 Z437 65)⟩,⟨Z1194,(R (R Z4967 u76 76) u90 90),Z1194,Z1194⟩,⟨(R u108 Z2163 108),(R Z5775 u100 100),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2994,Z6576,Z2994,Z2994⟩⟩,⟨⟨(R Z695 u6 6),(R Z4392 u90 90),(R Z7536 u88 88),(R Z695 u6 6)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5134,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u38 Z2365 38),Z6002,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3224 u118 118),(R Z6712 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z888,(R (R Z4748 u72 72) u76 76),Z7775,Z888⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5326,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2541,Z6203,Z2541,Z2541⟩,⟨Z3412,Z6852,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3493,Z6882,(R (R u1 Z18 1) u33 33)⟩,⟨Z940,(R Z4784 u72 72),Z7807,Z940⟩,⟨(R Z1814 u100 100),(R Z5379 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2622 113),Z6242,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3735,Z7177,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1071,(R Z4898 u72 72),Z1071,Z1071⟩,⟨(R u38 Z2041 38),(R Z5568 u90 90),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2871,(R (R Z6395 u88 88) u118 118),Z2871,Z2871⟩⟩,⟨⟨Z492,(R Z4038 u72 72),(R Z7319 u88 88),Z492⟩,⟨(R Z1282 u90 90),(R (R Z5016 u76 76) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2225 108),Z5849,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3057 127),Z6616,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4456,(R (R Z7564 u88 88) u118 118),(R u15 Z734 15)⟩,⟨(R Z1471 u31 31),(R Z5208 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2400 u102 102),Z6107,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3254 127),Z6757,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,Z7067,(R u1 Z37 1)⟩,⟨Z971,(R Z4806 u72 72),Z971,Z971⟩,⟨Z1885,(R Z5427 u90 90),Z1885,Z1885⟩,⟨Z2673,Z6283,Z2673,Z2673⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),Z3793,(R Z7211 u88 88),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨Z1107,(R Z4921 u76 76),Z1107,Z1107⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z5586 u90 90),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u49 Z2921 49),Z6439,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u28 Z568 28),(R Z4108 u76 76),Z7441,(R u28 Z568 28)⟩,⟨(R u28 Z1300 28),(R Z5051 u76 76),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2319,Z5903,Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R Z6647 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4580 u100 100),Z7622,(R u79 Z755 79)⟩,⟨(R u32 Z1502 32),(R Z5248 u100 100),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u108 Z2491 108),Z6143,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6778,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,Z7101,(R u1 Z92 1)⟩,⟨(R u28 Z987 28),(R (R Z4825 u72 72) u90 90),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u38 (R u34 Z1941 34) 38),Z5503,(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u49 Z2707 49),Z6326,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z374 u6 6),Z3849,Z7247,(R Z374 u6 6)⟩,⟨(R Z1179 u88 88),(R Z4948 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2134,Z5706,Z2134,Z2134⟩,⟨Z2976,Z6522,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z657 79),(R Z4258 u90 90),(R Z7500 u88 88),(R u79 Z657 79)⟩,⟨Z1387,Z5101,Z1387,Z1387⟩,⟨Z2349,(R Z5974 u88 88),Z2349,Z2349⟩,⟨Z3196,(R Z6695 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4734 u72 72) u76 76),(R Z7716 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1536,Z5308,Z1536,Z1536⟩,⟨(R u113 Z2528 113),Z6172,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,Z6807,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z159,Z3672,Z7148,Z159⟩,⟨Z1027,(R Z4877 u72 72),Z1027,Z1027⟩,⟨Z2024,(R Z5529 u90 90),Z2024,Z2024⟩,⟨(R u63 Z2814 63),(R Z6368 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3982 u72 72),Z7277,(R u65 Z447 65)⟩,⟨(R u32 Z1199 32),(R (R Z4974 u76 76) u90 90),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2169,(R Z5780 u100 100),Z2169,Z2169⟩,⟨Z3005,Z6586,Z3005,Z3005⟩⟩,⟨⟨(R u70 Z705 70),(R Z4402 u90 90),(R Z7540 u88 88),(R u70 Z705 70)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5154 u100 100),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2371,Z6007,Z2371,Z2371⟩,⟨(R Z3228 u118 118),Z6735,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z906,(R Z4753 u72 72),Z7781,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5332 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),Z6210,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,Z6856,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z7040,(R u65 Z22 65)⟩,⟨Z950,(R (R Z4789 u72 72) u100 100),(R Z7817 u118 118),Z950⟩,⟨(R u34 Z1821 34),Z5400,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2633 113),Z6259,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R Z7188 u88 88),(R u65 Z232 65)⟩,⟨Z1076,(R Z4904 u76 76),Z1076,Z1076⟩,⟨(R u38 Z2045 38),(R Z5573 u90 90),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2883,(R Z6400 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4056 u76 76),(R Z7351 u118 118),(R (R Z508 u76 76) u90 90)⟩,⟨Z1287,(R (R Z5020 u76 76) u100 100),Z1287,Z1287⟩,⟨(R u108 Z2271 108),Z5857,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3068,(R Z6622 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z742 79),Z4484,Z7584,(R u79 Z742 79)⟩,⟨Z1482,Z5219,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6115 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6762 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3581,(R Z7082 u88 88),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u28 Z975 28),(R Z4810 u72 72),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1918 u102 102),Z5436,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2684,(R Z6288 u118 118),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z309 15),Z3813,Z7216,(R u15 Z309 15)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z4927 u76 76) u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2104 u33 33),(R Z5615 u100 100),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2940 113),Z6448,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4134 u90 90),Z7458,(R Z587 u44 44)⟩,⟨(R u28 Z1304 28),(R Z5056 u76 76),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2330,(R Z5947 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3152 127),Z6659,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4638,(R Z7632 u118 118),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1507,(R Z5274 u100 100),Z1507,Z1507⟩,⟨(R u108 Z2497 108),Z6148,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3291 127),Z6790,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,Z7119,(R u65 Z117 65)⟩,⟨Z999,(R Z4836 u72 72),Z999,Z999⟩,⟨Z1999,(R Z5509 u90 90),Z1999,Z1999⟩,⟨(R u113 Z2743 113),Z6339,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z378,Z3868,Z7261,Z378⟩,⟨Z1185,(R (R Z4952 u76 76) u90 90),Z1185,Z1185⟩,⟨Z2143,(R Z5765 u100 100),Z2143,Z2143⟩,⟨Z2984,Z6530,Z2984,Z2984⟩⟩,⟨⟨Z669,(R Z4314 u90 90),(R Z7516 u88 88),Z669⟩,⟨(R Z1392 u92 92),(R Z5107 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u38 Z2356 38),Z5979,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3203,Z6700,Z3203,Z3203⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4738 u72 72) u76 76),Z7727,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5313 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),Z6182,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,Z6831,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z165,Z3684,Z7154,Z165⟩,⟨Z1038,(R Z4886 u72 72),Z1038,Z1038⟩,⟨Z2029,(R (R Z5544 u90 90) u100 100),Z2029,Z2029⟩,⟨(R u127 Z2834 127),(R Z6374 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,(R (R Z3994 u72 72) u90 90),(R Z7288 u118 118),Z455⟩,⟨Z1235,(R (R Z4978 u76 76) u90 90),Z1235,Z1235⟩,⟨(R u108 Z2178 108),Z5817,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3014 u90 90),Z6591,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4410 u90 90),(R Z7545 u88 88),(R u70 Z711 70)⟩,⟨(R u28 Z1410 28),Z5175,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2380,Z6018,Z2380,Z2380⟩,⟨(R u63 Z3237 63),Z6742,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z913,(R Z4765 u72 72),(R Z7792 u118 118),Z913⟩,⟨Z1770,(R Z5337 u90 90),Z1770,Z1770⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6219,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3451,Z6862,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,Z7046,(R u65 Z26 65)⟩,⟨Z960,(R Z4796 u72 72),Z7829,Z960⟩,⟨(R u34 Z1831 34),Z5416,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2645,Z6267,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z239 65),Z3761,Z7198,(R u65 Z239 65)⟩,⟨Z1081,(R Z4909 u76 76),Z1081,Z1081⟩,⟨Z2049,(R Z5578 u90 90),Z2049,Z2049⟩,⟨(R Z2906 u118 118),Z6416,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z512,(R Z4064 u76 76),(R Z7395 u118 118),Z512⟩,⟨(R u28 Z1292 28),(R Z5033 u76 76),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5865,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u108 Z3100 108),Z6627,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4558 u100 100),(R Z7603 u118 118),(R u79 Z747 79)⟩,⟨Z1493,(R Z5228 u90 90),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6126,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3262 127),Z6768,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R Z7089 u88 88),(R u65 Z64 65)⟩,⟨(R u28 Z979 28),(R (R Z4814 u72 72) u90 90),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1923,Z5451,Z1923,Z1923⟩,⟨(R Z2694 u100 100),Z6298,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3826,(R Z7225 u118 118),(R u15 Z320 15)⟩,⟨(R Z1150 u31 31),(R Z4933 u76 76),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2109 u33 33),Z5637,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2952 113),Z6502,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z631 15),Z4194,(R Z7484 u118 118),(R u15 Z631 15)⟩,⟨Z1308,Z5066,Z1308,Z1308⟩,⟨Z2340,Z5960,Z2340,Z2340⟩,⟨(R u127 Z3163 127),(R Z6667 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4678,Z7702,(R u15 Z765 15)⟩,⟨(R u32 Z1513 32),Z5288,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2511 49),Z6158,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3296 127),(R Z6797 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z7125,(R u65 Z128 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z4860 u72 72) u100 100),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2006,(R Z5517 u90 90),Z2006,Z2006⟩,⟨(R u38 Z2756 38),Z6346,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z415 1),Z3878,Z7266,(R u1 Z415 1)⟩,⟨(R u32 Z1190 32),(R Z4963 u76 76),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u34 Z2153 34),(R Z5771 u100 100),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2989,Z6571,Z2989,Z2989⟩⟩,⟨⟨Z690,(R Z4372 u90 90),(R Z7521 u88 88),Z690⟩,⟨(R u28 Z1397 28),(R Z5112 u90 90),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2361,Z5996,Z2361,Z2361⟩,⟨Z3215,Z6706,Z3215,Z3215⟩⟩,⟨⟨Z877,(R (R Z4744 u72 72) u76 76),Z7731,Z877⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5320,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6198,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,Z6836,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3701,Z7159,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1051,(R Z4890 u72 72),Z1051,Z1051⟩,⟨(R u38 Z2033 38),(R (R Z5549 u90 90) u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2846 127),(R Z6379 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z475,(R Z4004 u72 72),(R Z7293 u88 88),Z475⟩,⟨Z1256,(R Z4987 u76 76),Z1256,Z1256⟩,⟨(R Z2211 u44 44),Z5830,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3018,Z6598,Z3018,Z3018⟩⟩,⟨⟨(R u70 Z715 70),(R Z4418 u90 90),(R (R Z7550 u88 88) u118 118),(R u70 Z715 70)⟩,⟨(R u28 Z1418 28),Z5191,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2387,(R Z6024 u118 118),Z2387,Z2387⟩,⟨(R u63 Z3244 63),Z6747,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z922,(R (R Z4770 u72 72) u90 90),Z7797,Z922⟩,⟨(R Z1788 u33 33),Z5345,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2571 113),(R Z6227 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3458,Z6868,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R Z6879 u118 118),(R u1 Z8 1)⟩,⟨Z935,(R Z4781 u72 72),Z7804,Z935⟩,⟨Z1810,Z5359,Z1810,Z1810⟩,⟨(R u49 Z2598 49),Z6236,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z194,Z3719,Z7171,Z194⟩,⟨Z1059,(R Z4895 u72 72),Z1059,Z1059⟩,⟨Z2038,(R Z5563 u90 90),Z2038,Z2038⟩,⟨Z2855,(R Z6390 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z483,(R Z4026 u72 72),(R Z7313 u88 88),Z483⟩,⟨Z1274,(R Z5001 u76 76),Z1274,Z1274⟩,⟨(R u108 Z2219 108),Z5843,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3050 127),Z6607,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4448,(R Z7561 u88 88),(R u15 Z730 15)⟩,⟨Z1465,Z5205,Z1465,Z1465⟩,⟨Z2397,Z6103,Z2397,Z2397⟩,⟨(R u127 Z3251 127),Z6753,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R Z7054 u88 88),(R u65 Z32 65)⟩,⟨Z967,(R Z4801 u72 72),(R Z7842 u118 118),Z967⟩,⟨(R u38 Z1873 38),(R Z5423 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2669,Z6279,Z2669,Z2669⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z3767,(R Z7207 u88 88),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1091,(R Z4917 u76 76),Z1091,Z1091⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5583 u90 90),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6434,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4084 u76 76) u100 100),(R Z7407 u88 88),(R u79 Z556 79)⟩,⟨Z1297,(R Z5041 u76 76),Z1297,Z1297⟩,⟨Z2295,Z5871,Z2295,Z2295⟩,⟨(R u108 Z3114 108),Z6642,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4572 u100 100),(R Z7616 u118 118),(R u79 Z752 79)⟩,⟨Z1499,(R Z5234 u90 90),Z1499,Z1499⟩,⟨(R Z2477 u44 44),Z6138,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3267 63),Z6775,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,Z7096,(R u1 Z89 1)⟩,⟨(R u28 Z984 28),(R (R Z4822 u72 72) u90 90),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u38 Z1932 38),Z5492,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2699 u100 100),Z6318,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,Z7244,(R u79 Z346 79)⟩,⟨Z1174,(R (R Z4938 u76 76) u90 90),Z1174,Z1174⟩,⟨Z2130,Z5689,Z2130,Z2130⟩,⟨Z2961,Z6518,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z647 79),Z4238,(R Z7495 u88 88),(R u79 Z647 79)⟩,⟨Z1356,Z5076,Z1356,Z1356⟩,⟨Z2345,Z5968,Z2345,Z2345⟩,⟨Z3177,Z6690,Z3177,Z3177⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z4714,(R Z7710 u118 118),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1525,Z5303,Z1525,Z1525⟩,⟨(R u113 Z2525 113),Z6166,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R Z6803 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z146,Z3661,(R Z7143 u118 118),Z146⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R Z4866 u72 72) u100 100),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2016,(R Z5525 u90 90),Z2016,Z2016⟩,⟨(R u38 Z2773 38),(R Z6358 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3918 u90 90),Z7274,(R u65 Z440 65)⟩,⟨(R u32 Z1196 32),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u108 Z2165 108),(R Z5777 u100 100),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2997,Z6578,Z2997,Z2997⟩⟩,⟨⟨(R u70 Z702 70),(R Z4396 u90 90),(R (R Z7537 u88 88) u118 118),(R u70 Z702 70)⟩,⟨(R u28 Z1402 28),Z5137,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u38 Z2366 38),Z6003,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3225 u118 118),Z6731,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z889,(R (R Z4749 u72 72) u76 76),Z7778,Z889⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5327 u90 90),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2542 49),Z6206,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3413,Z6853,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R Z6883 u118 118),(R u65 Z19 65)⟩,⟨Z941,(R (R Z4785 u72 72) u90 90),Z7812,Z941⟩,⟨(R Z1815 u100 100),(R Z5380 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2623 113),Z6244,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3738,Z7181,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1072,(R Z4900 u72 72),Z1072,Z1072⟩,⟨(R u38 Z2042 38),(R Z5569 u90 90),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2872,(R (R Z6396 u88 88) u118 118),Z2872,Z2872⟩⟩,⟨⟨Z503,(R Z4042 u72 72),Z7329,Z503⟩,⟨(R Z1283 u90 90),(R (R Z5017 u76 76) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2229,Z5853,Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z6618,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4458,(R (R Z7566 u88 88) u118 118),(R u15 Z735 15)⟩,⟨Z1479,(R Z5212 u100 100),Z1479,Z1479⟩,⟨Z2401,Z6108,Z2401,Z2401⟩,⟨(R u127 Z3255 127),Z6758,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,Z7071,(R u1 Z38 1)⟩,⟨(R u28 Z972 28),(R Z4807 u72 72),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1897 u33 33),(R Z5428 u90 90),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2678,Z6284,Z2678,Z2678⟩⟩,⟨⟨Z300,Z3794,(R Z7212 u88 88),Z300⟩,⟨(R u70 Z1108 70),(R Z4922 u76 76),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2084,Z5591,Z2084,Z2084⟩,⟨(R u49 Z2927 49),(R Z6442 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4110 u76 76),(R Z7442 u118 118),(R u28 Z573 28)⟩,⟨(R u28 Z1301 28),(R Z5052 u76 76),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2326,Z5911,Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z6651,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4586 u100 100),(R Z7628 u118 118),(R u79 Z757 79)⟩,⟨(R u32 Z1503 32),(R Z5269 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u108 Z2492 108),Z6144,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3272 63),(R Z6779 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,Z7104,(R u1 Z104 1)⟩,⟨(R u28 Z988 28),(R (R Z4828 u72 72) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u38 (R Z1948 u6 6) 38),Z5505,(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R u49 Z2719 49),Z6327,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z375 u6 6),Z3854,Z7257,(R Z375 u6 6)⟩,⟨(R Z1180 u88 88),(R Z4949 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2135,(R Z5761 u100 100),Z2135,Z2135⟩,⟨Z2977,(R Z6526 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z658 79),(R Z4260 u90 90),(R Z7513 u88 88),(R u79 Z658 79)⟩,⟨(R Z1388 u92 92),(R Z5102 u90 90),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u38 Z2350 38),(R Z5975 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3197,(R Z6696 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4735 u72 72) u76 76),Z7717,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1546,Z5309,Z1546,Z1546⟩,⟨(R u113 Z2529 113),Z6174,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,(R Z6816 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z160,Z3680,Z7149,Z160⟩,⟨Z1031,(R Z4879 u72 72),Z1031,Z1031⟩,⟨Z2025,(R Z5530 u90 90),Z2025,Z2025⟩,⟨(R u63 Z2815 63),(R Z6370 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3986 u72 72),Z7279,(R u65 Z449 65)⟩,⟨(R u32 Z1200 32),(R (R Z4975 u76 76) u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2172,(R Z5781 u100 100),Z2172,Z2172⟩,⟨Z3008,Z6587,Z3008,Z3008⟩⟩,⟨⟨(R u70 Z706 70),(R Z4404 u90 90),(R Z7542 u88 88),(R u70 Z706 70)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5165,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2375,Z6008,Z2375,Z2375⟩,⟨(R Z3229 u118 118),Z6737,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z909,(R (R Z4754 u72 72) u90 90),Z7783,Z909⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5333 u90 90),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u49 Z2546 49),Z6211,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,Z6857,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7042,(R u65 Z23 65)⟩,⟨Z951,(R Z4791 u72 72),Z7819,Z951⟩,⟨(R u34 Z1822 34),Z5404,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2634 113),Z6260,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z7191,(R u65 Z233 65)⟩,⟨Z1077,(R Z4905 u76 76),Z1077,Z1077⟩,⟨(R u38 Z2046 38),(R Z5574 u90 90),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2884,Z6406,Z2884,Z2884⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4058 u76 76),Z7380,(R (R Z509 u76 76) u90 90)⟩,⟨(R u28 Z1289 28),(R Z5029 u76 76),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u108 Z2274 108),Z5859,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3071,(R Z6623 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z743 79),Z4498,Z7585,(R u79 Z743 79)⟩,⟨Z1490,(R Z5222 u90 90),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6116 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6763,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3582,(R Z7084 u88 88),(R u34 (R u1 Z45 1) 34)⟩,⟨Z976,(R Z4811 u72 72),Z976,Z976⟩,⟨(R Z1919 u102 102),Z5440,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2686,Z6290,Z2686,Z2686⟩⟩,⟨⟨(R u15 Z314 15),Z3814,Z7218,(R u15 Z314 15)⟩,⟨Z1129,(R Z4929 u76 76),Z1129,Z1129⟩,⟨(R Z2105 u33 33),Z5628,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2943 113),Z6498,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z618,(R Z4136 u90 90),(R Z7466 u118 118),Z618⟩,⟨Z1305,(R Z5059 u90 90),Z1305,Z1305⟩,⟨Z2331,Z5951,Z2331,Z2331⟩,⟨(R u127 Z3153 127),Z6662,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4658,Z7698,(R u15 Z762 15)⟩,⟨Z1510,(R Z5275 u100 100),Z1510,Z1510⟩,⟨(R u108 Z2498 108),Z6154,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3292 127),(R Z6791 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,Z7120,(R u65 Z118 65)⟩,⟨Z1000,(R Z4842 u72 72),Z1000,Z1000⟩,⟨Z2001,(R (R Z5511 u90 90) u100 100),Z2001,Z2001⟩,⟨(R u113 Z2744 113),(R Z6342 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z379 u6 6),Z3873,(R Z7263 u118 118),(R Z379 u6 6)⟩,⟨(R u32 Z1187 32),(R Z4954 u76 76),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u34 Z2144 34),(R Z5768 u100 100),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2986,Z6531,Z2986,Z2986⟩⟩,⟨⟨Z671,(R Z4316 u90 90),(R Z7518 u88 88),Z671⟩,⟨Z1393,(R Z5108 u90 90),Z1393,Z1393⟩,⟨(R u38 Z2357 38),Z5986,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3209,(R Z6702 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4739 u72 72) u76 76),(R Z7728 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1550 u96 96),Z5314,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2533 113),Z6184,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,Z6832,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z166,Z3686,Z7155,Z166⟩,⟨Z1045,(R Z4887 u72 72),Z1045,Z1045⟩,⟨Z2030,(R (R Z5546 u90 90) u100 100),Z2030,Z2030⟩,⟨(R u127 Z2837 127),(R Z6375 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,(R (R Z3996 u72 72) u90 90),Z7289,Z459⟩,⟨Z1236,(R (R Z4981 u76 76) u100 100),Z1236,Z1236⟩,⟨Z2181,Z5819,Z2181,Z2181⟩,⟨(R Z3015 u90 90),(R Z6594 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4412 u90 90),(R Z7546 u88 88),(R u70 Z712 70)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5177,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2381,Z6019,Z2381,Z2381⟩,⟨(R u63 Z3238 63),Z6744,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4767 u72 72),Z7793,(R Z914 u90 90)⟩,⟨Z1773,(R Z5338 u90 90),Z1773,Z1773⟩,⟨(R u49 Z2550 49),Z6222,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,Z6865,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,Z7047,(R u65 Z27 65)⟩,⟨Z961,(R Z4797 u72 72),Z7831,Z961⟩,⟨(R u34 Z1834 34),Z5417,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2647,Z6268,Z2647,Z2647⟩⟩,⟨⟨(R u70 Z281 70),Z3762,(R Z7200 u118 118),(R u70 Z281 70)⟩,⟨Z1083,(R (R Z4911 u76 76) u100 100),Z1083,Z1083⟩,⟨Z2050,(R Z5579 u90 90),Z2050,Z2050⟩,⟨(R (R Z2907 u88 88) u118 118),Z6418,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4066 u76 76) u90 90),Z7396,(R u15 Z519 15)⟩,⟨Z1293,(R Z5037 u76 76),Z1293,Z1293⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5866,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3105 108),Z6630,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4560 u100 100),Z7604,(R u79 Z748 79)⟩,⟨Z1494,(R Z5229 u90 90),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6128,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z6770,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3595,(R Z7091 u88 88),(R u70 (R u65 Z66 65) 70)⟩,⟨Z980,(R (R (R Z4816 u72 72) u90 90) u100 100),Z980,Z980⟩,⟨(R u38 (R u34 Z1925 34) 38),Z5453,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨Z2695,Z6306,Z2695,Z2695⟩⟩,⟨⟨(R u79 Z340 79),Z3829,Z7226,(R u79 Z340 79)⟩,⟨(R Z1153 u31 31),(R Z4934 u76 76),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2110,Z5643,Z2110,Z2110⟩,⟨(R u113 Z2953 113),Z6503,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4198 u90 90),(R Z7486 u118 118),(R u15 Z633 15)⟩,⟨Z1341,Z5068,Z1341,Z1341⟩,⟨Z2341,Z5962,Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R Z6668 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4680,(R Z7703 u118 118),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1514 32),Z5289,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2514 49),Z6159,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3298 127),(R Z6798 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R Z7126 u118 118),(R u65 Z129 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z4861 u72 72) u100 100),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2007,(R Z5518 u90 90),Z2007,Z2007⟩,⟨(R u38 Z2761 38),Z6347,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z420 1),Z3879,Z7268,(R u1 Z420 1)⟩,⟨(R u32 Z1191 32),(R Z4964 u76 76),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u34 Z2154 34),(R Z5772 u100 100),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2990,Z6572,Z2990,Z2990⟩⟩,⟨⟨(R Z692 u6 6),(R Z4374 u90 90),(R Z7532 u88 88),(R Z692 u6 6)⟩,⟨(R u28 Z1398 28),(R Z5113 u90 90),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u38 Z2362 38),Z5998,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3216,Z6707,Z3216,Z3216⟩⟩,⟨⟨Z885,(R (R Z4745 u72 72) u76 76),(R Z7732 u118 118),Z885⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5323,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6199,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,(R Z6837 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3703,(R Z7161 u118 118),(R (R Z190 u72 72) u100 100)⟩,⟨Z1052,(R Z4891 u72 72),Z1052,Z1052⟩,⟨(R u38 Z2034 38),(R (R Z5550 u90 90) u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2847 127),(R Z6380 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z478,(R (R Z4010 u72 72) u100 100),Z7304,Z478⟩,⟨Z1257,(R Z4988 u76 76),Z1257,Z1257⟩,⟨(R Z2212 u44 44),Z5833,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),Z6599,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z716,(R Z4420 u90 90),(R Z7551 u88 88),Z716⟩,⟨Z1447,Z5193,Z1447,Z1447⟩,⟨Z2390,Z6026,Z2390,Z2390⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6748,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z924,(R (R Z4774 u72 72) u100 100),Z7799,Z924⟩,⟨(R Z1789 u33 33),Z5349,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2576 113),(R Z6228 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3460,Z6870,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z6880,(R u1 Z9 1)⟩,⟨Z938,(R Z4782 u72 72),Z7805,Z938⟩,⟨(R Z1812 u100 100),Z5362,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6238 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3722,(R Z7172 u118 118),(R u1 Z211 1)⟩,⟨Z1063,(R Z4896 u72 72),Z1063,Z1063⟩,⟨Z2039,(R Z5564 u90 90),Z2039,Z2039⟩,⟨Z2859,(R Z6391 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z484,(R Z4028 u72 72),(R Z7317 u88 88),Z484⟩,⟨Z1277,(R (R Z5014 u76 76) u100 100),Z1277,Z1277⟩,⟨(R u108 Z2223 108),Z5845,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3051 127),Z6614,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4452,(R (R Z7562 u88 88) u118 118),(R u15 Z731 15)⟩,⟨(R Z1468 u31 31),Z5206,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2398 u102 102),Z6104,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3252 127),Z6755,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,Z7057,(R u65 Z34 65)⟩,⟨Z969,(R (R Z4803 u72 72) u100 100),(R Z7851 u118 118),Z969⟩,⟨(R u38 Z1874 38),(R Z5424 u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2670,Z6280,Z2670,Z2670⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),Z3773,(R Z7208 u88 88),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨Z1094,(R Z4918 u76 76),Z1094,Z1094⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5584 u90 90),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2912,Z6435,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z557 79),(R Z4092 u76 76),(R (R Z7409 u88 88) u118 118),(R u79 Z557 79)⟩,⟨Z1298,(R Z5043 u76 76),Z1298,Z1298⟩,⟨Z2300,Z5872,Z2300,Z2300⟩,⟨(R Z3119 u92 92),Z6643,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4574 u100 100),Z7617,(R u79 Z753 79)⟩,⟨Z1500,(R Z5237 u100 100),Z1500,Z1500⟩,⟨Z2478,Z6139,Z2478,Z2478⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6776,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,Z7098,(R u1 Z90 1)⟩,⟨(R u28 Z985 28),(R (R Z4823 u72 72) u90 90),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u38 (R u34 Z1935 34) 38),Z5496,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨Z2700,Z6319,Z2700,Z2700⟩⟩,⟨⟨(R Z349 u72 72),Z3847,Z7245,(R Z349 u72 72)⟩,⟨(R Z1176 u88 88),(R Z4939 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2131,Z5692,Z2131,Z2131⟩,⟨Z2965,Z6519,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z648 79),Z4242,(R Z7497 u88 88),(R u79 Z648 79)⟩,⟨Z1381,(R Z5088 u90 90),Z1381,Z1381⟩,⟨Z2347,Z5970,Z2347,Z2347⟩,⟨Z3194,Z6691,Z3194,Z3194⟩⟩,⟨⟨Z811,Z4718,Z7714,Z811⟩,⟨Z1534,Z5304,Z1534,Z1534⟩,⟨(R u113 Z2526 113),Z6168,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R (R Z6804 u88 88) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z152,Z3663,Z7144,Z152⟩,⟨Z1023,(R (R Z4867 u72 72) u100 100),Z1023,Z1023⟩,⟨Z2019,(R Z5527 u90 90),Z2019,Z2019⟩,⟨Z2775,(R Z6366 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3974 u72 72) u76 76),Z7275,(R u65 Z441 65)⟩,⟨(R u32 Z1197 32),(R (R Z4971 u76 76) u90 90),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u108 Z2166 108),(R Z5778 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3002,Z6579,Z3002,Z3002⟩⟩,⟨⟨Z703,(R Z4398 u90 90),(R Z7538 u88 88),Z703⟩,⟨(R u28 Z1404 28),(R Z5150 u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2367,Z6004,Z2367,Z2367⟩,⟨Z3226,Z6732,Z3226,Z3226⟩⟩,⟨⟨Z902,(R (R Z4750 u72 72) u76 76),Z7779,Z902⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5328 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),Z6207,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z6854 u118 118),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,Z7038,(R u65 Z20 65)⟩,⟨Z948,(R Z4786 u72 72),Z7814,Z948⟩,⟨Z1817,Z5393,Z1817,Z1817⟩,⟨(R u113 Z2624 113),Z6250,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3739,Z7185,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1074,(R Z4901 u72 72),Z1074,Z1074⟩,⟨(R u38 Z2043 38),(R Z5570 u90 90),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2875,(R Z6398 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4046 u72 72),Z7331,(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1285 u90 90),(R (R Z5018 u76 76) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,Z5854,Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z6619,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4476 u100 100),Z7581,(R u15 Z739 15)⟩,⟨Z1480,Z5214,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6110,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z6760,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3560,(R Z7080 u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨Z973,(R Z4808 u72 72),Z973,Z973⟩,⟨Z1911,(R Z5429 u90 90),Z1911,Z1911⟩,⟨Z2680,(R Z6286 u118 118),Z2680,Z2680⟩⟩,⟨⟨(R u15 Z302 15),Z3799,(R (R Z7213 u88 88) u118 118),(R u15 Z302 15)⟩,⟨(R u70 Z1110 70),(R (R Z4923 u76 76) u90 90),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2086,(R Z5610 u100 100),Z2086,Z2086⟩,⟨(R u49 Z2930 49),(R Z6444 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4112 u76 76),Z7443,(R u28 Z579 28)⟩,⟨(R u28 Z1302 28),(R Z5054 u76 76),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2327,Z5931,Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z6652,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4628,Z7629,(R u15 Z759 15)⟩,⟨(R u32 Z1504 32),(R Z5271 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u108 Z2493 108),Z6146,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6784,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R Z7105 u118 118),(R u65 Z115 65)⟩,⟨Z989,(R Z4831 u72 72),Z989,Z989⟩,⟨Z1977,Z5506,Z1977,Z1977⟩,⟨(R u113 Z2738 113),Z6334,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z376 u6 6),Z3861,Z7258,(R Z376 u6 6)⟩,⟨Z1181,(R Z4950 u76 76),Z1181,Z1181⟩,⟨Z2136,(R Z5762 u100 100),Z2136,Z2136⟩,⟨Z2978,(R Z6527 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z659 79),Z4266,(R Z7514 u88 88),(R u79 Z659 79)⟩,⟨(R Z1389 u92 92),(R Z5103 u90 90),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2352,(R Z5976 u88 88),Z2352,Z2352⟩,⟨Z3200,Z6698,Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4736 u72 72) u76 76),Z7720,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5310,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R Z6178 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,Z6817,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z161,Z3682,(R Z7150 u118 118),Z161⟩,⟨Z1032,(R Z4880 u72 72),Z1032,Z1032⟩,⟨Z2027,(R Z5531 u90 90),Z2027,Z2027⟩,⟨(R u63 Z2824 63),(R Z6371 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3988 u72 72),(R Z7281 u118 118),(R u65 Z450 65)⟩,⟨Z1201,(R (R Z4976 u76 76) u90 90),Z1201,Z1201⟩,⟨(R u108 Z2174 108),(R Z5783 u100 100),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3012,Z6588,Z3012,Z3012⟩⟩,⟨⟨(R u70 Z708 70),(R Z4406 u90 90),(R Z7543 u88 88),(R u70 Z708 70)⟩,⟨(R u28 Z1408 28),Z5173,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2377,Z6014,Z2377,Z2377⟩,⟨(R u63 Z3234 63),Z6740,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4758 u72 72) u100 100),(R Z7785 u118 118),(R Z911 u90 90)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5335 u90 90),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6212,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3433,Z6859,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7044,(R u65 Z24 65)⟩,⟨Z952,(R Z4792 u72 72),(R Z7821 u118 118),Z952⟩,⟨Z1828,Z5408,Z1828,Z1828⟩,⟨(R u113 Z2635 113),Z6263,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,Z7193,(R u65 Z237 65)⟩,⟨Z1078,(R Z4906 u76 76),Z1078,Z1078⟩,⟨Z2047,(R Z5575 u90 90),Z2047,Z2047⟩,⟨Z2891,Z6408,Z2891,Z2891⟩⟩,⟨⟨(R Z510 u90 90),(R Z4060 u76 76),Z7384,(R Z510 u90 90)⟩,⟨(R u28 Z1290 28),(R Z5031 u76 76),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u108 Z2280 108),Z5863,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u28 Z3086 28),(R Z6624 u118 118),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u79 Z744 79),Z4502,(R Z7586 u118 118),(R u79 Z744 79)⟩,⟨Z1491,(R Z5223 u90 90),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6118,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z6764,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3585,(R Z7087 u88 88),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,(R Z4812 u72 72),Z977,Z977⟩,⟨(R Z1920 u102 102),Z5441,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2688,Z6292,Z2688,Z2688⟩⟩,⟨⟨(R u15 Z315 15),Z3816,Z7220,(R u15 Z315 15)⟩,⟨Z1130,(R Z4930 u76 76),Z1130,Z1130⟩,⟨(R Z2107 u33 33),Z5634,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2946 113),Z6499,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4140,Z7470,(R u15 Z621 15)⟩,⟨Z1306,Z5061,Z1306,Z1306⟩,⟨Z2338,Z5958,Z2338,Z2338⟩,⟨(R u127 Z3154 127),Z6663,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4660,Z7699,(R u15 Z763 15)⟩,⟨(R u32 Z1511 32),(R Z5276 u100 100),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2504,Z6155,Z2504,Z2504⟩,⟨(R u127 Z3293 127),(R Z6793 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7121,(R u65 Z126 65)⟩,⟨Z1006,(R Z4846 u72 72),Z1006,Z1006⟩,⟨Z2002,(R Z5514 u90 90),Z2002,Z2002⟩,⟨(R u113 Z2745 113),(R Z6343 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z406,Z3874,Z7264,Z406⟩,⟨Z1188,(R (R Z4956 u76 76) u100 100),Z1188,Z1188⟩,⟨(R u34 Z2145 34),(R Z5769 u100 100),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2987,Z6532,Z2987,Z2987⟩⟩,⟨⟨Z677,(R Z4332 u100 100),(R Z7519 u88 88),Z677⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5110 u90 90),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2358,Z5994,Z2358,Z2358⟩,⟨Z3210,(R Z6703 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4741 u72 72) u76 76) u100 100),Z7729,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5315,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),Z6190,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,Z6833,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z167,Z3697,(R Z7156 u118 118),Z167⟩,⟨Z1046,(R Z4888 u72 72),Z1046,Z1046⟩,⟨(R u38 Z2031 38),(R (R Z5547 u90 90) u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2840 127),(R Z6376 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z471,(R Z3998 u72 72),(R Z7290 u118 118),Z471⟩,⟨Z1247,(R Z4984 u76 76),Z1247,Z1247⟩,⟨(R Z2187 u98 98),Z5823,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3016 u90 90),(R Z6595 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z713,(R Z4414 u90 90),(R Z7548 u88 88),Z713⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5179,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2384,(R Z6022 u118 118),Z2384,Z2384⟩,⟨(R u63 Z3239 63),Z6745,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4768 u72 72),(R Z7794 u118 118),(R Z915 u90 90)⟩,⟨(R Z1786 u33 33),(R Z5339 u90 90),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6223,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3455,Z6866,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3524,Z7049,(R u65 Z28 65)⟩,⟨Z964,(R Z4798 u72 72),(R Z7832 u118 118),Z964⟩,⟨Z1837,(R Z5418 u90 90),Z1837,Z1837⟩,⟨Z2656,Z6270,Z2656,Z2656⟩⟩,⟨⟨(R u70 Z290 70),Z3763,(R Z7202 u88 88),(R u70 Z290 70)⟩,⟨Z1085,(R Z4913 u76 76),Z1085,Z1085⟩,⟨Z2064,(R Z5580 u90 90),Z2064,Z2064⟩,⟨(R (R Z2908 u88 88) u118 118),Z6422,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4068 u76 76) u90 90),(R Z7397 u118 118),(R u79 Z550 79)⟩,⟨Z1294,(R Z5038 u76 76),Z1294,Z1294⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5867,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3108,Z6631,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z749 79),(R Z4562 u100 100),(R Z7610 u118 118),(R u79 Z749 79)⟩,⟨Z1495,(R Z5231 u90 90),Z1495,Z1495⟩,⟨Z2454,Z6134,Z2454,Z2454⟩,⟨Z3264,Z6771,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3602,(R Z7092 u88 88),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u28 Z981 28),(R (R Z4818 u72 72) u90 90),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u38 Z1927 38),(R Z5469 u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2696 u100 100),Z6314,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7239,(R u79 Z341 79)⟩,⟨(R Z1154 u31 31),(R Z4935 u76 76),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2115,Z5651,Z2115,Z2115⟩,⟨(R u113 Z2955 113),Z6506,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4200 u90 90),(R Z7488 u118 118),(R u15 Z634 15)⟩,⟨(R u28 Z1343 28),Z5069,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2342,Z5963,Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6670,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4684,Z7705,(R u15 Z767 15)⟩,⟨(R u32 Z1515 32),Z5294,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2515 49),(R Z6162 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R Z6799 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,Z7127,(R u65 Z130 65)⟩,⟨(R Z1019 u88 88),(R (R Z4863 u72 72) u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2009,(R Z5519 u90 90),Z2009,Z2009⟩,⟨(R u38 Z2765 38),(R Z6350 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3880,Z7269,(R u1 Z426 1)⟩,⟨Z1192,(R Z4965 u76 76),Z1192,Z1192⟩,⟨Z2155,(R Z5773 u100 100),Z2155,Z2155⟩,⟨Z2991,Z6574,Z2991,Z2991⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4382 u90 90) u100 100),(R Z7533 u88 88),(R Z693 u6 6)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5114 u90 90),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u38 Z2363 38),Z5999,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3219,(R Z6710 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z886,(R (R Z4746 u72 72) u76 76),Z7770,Z886⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5324,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u113 Z2538 113),Z6200,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,Z6838,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3704,Z7162,(R (R Z191 u76 76) u100 100)⟩,⟨Z1053,(R Z4892 u72 72),Z1053,Z1053⟩,⟨Z2035,(R Z5559 u90 90),Z2035,Z2035⟩,⟨(R u127 Z2849 127),(R Z6386 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z480,(R (R Z4012 u72 72) u100 100),(R Z7307 u88 88),Z480⟩,⟨Z1259,(R Z4989 u76 76),Z1259,Z1259⟩,⟨(R Z2214 u44 44),Z5834,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3035 63),Z6600,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u70 Z717 70),Z4424,(R Z7553 u88 88),(R u70 Z717 70)⟩,⟨Z1452,(R Z5194 u90 90),Z1452,Z1452⟩,⟨Z2393,Z6027,Z2393,Z2393⟩,⟨(R u127 Z3248 127),Z6749,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z925,(R Z4776 u72 72),Z7800,Z925⟩,⟨(R Z1791 u33 33),Z5350,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2593 u98 98) u118 118),Z6230,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3464,(R Z6872 u118 118),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36659 ok36659)
