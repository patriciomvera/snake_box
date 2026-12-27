import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s25963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (node (lf 7046897701) (lf 7379562419573154644020) (lf 7046897701) (lf 7046897701)) (node (lf 61028197556295) (lf 122608834707526) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867061) (lf 6789167522324991524902) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624369291) (lf 13825761358) (lf 13624369291) (lf 13624369291)) (node (lf 31339638579237) (lf 13825114190) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 8707529812508821061644) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 891813888269008952) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516339626117) (lf 109955994976280) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639541) (lf 1004421473555382284) (lf 8120639541) (lf 8120639541)) (node (lf 778331) (lf 1098955282677825548) (lf 778331) (lf 778331)) (node (lf 17248952513) (lf 9003002018643323879512) (lf 17248952513) (lf 17248952513))) (node (node (lf 221207) (lf 109961632350236) (lf 221207) (lf 221207)) (node (lf 696325) (lf 1062954526426628132) (lf 696325) (lf 696325)) (node (lf 16040960235) (lf 9003074038853966594068) (lf 16040960235) (lf 16040960235)) (lf 3506497))) (node (node (node (lf 1335443) (lf 136350381572120) (lf 1335443) (lf 1335443)) (node (lf 1053944579064422562) (lf 837769591886659638) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7583965257) (lf 122609103339594) (lf 7583965257) (lf 7583965257)) (node (lf 9298276040563618513076) (lf 1062940778772955174) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301739535) (lf 14631067738) (lf 5301739535) (lf 5301739535)) (node (lf 16443154611) (lf 119861129461846) (lf 16443154611) (lf 16443154611)) (node (lf 66526426865689) (lf 7969741114352389636108) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599029) (lf 8117540271112959230008) (lf 16980599029) (lf 16980599029))) (node (node (lf 963870385950048390) (lf 837768490630152216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 32439015923739) (lf 860278798225293332) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 6567788569145960087572) (lf 1876163) (lf 1876163)) (lf 3178773)) (node (node (lf 1564823) (lf 1080962874132037676) (lf 1564823) (lf 1564823)) (node (lf 8486466157489772093634) (lf 945860936248999974) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091621) (lf 7748398213060121411620) (lf 139104396091621) (lf 139104396091621)) (lf 3195219))) (node (node (node (lf 1105927) (lf 819754099167117364) (lf 1105927) (lf 1105927)) (node (lf 11745452175) (lf 9150449853951027707962) (lf 11745452175) (lf 11745452175)) (node (lf 133605361344659) (lf 134148203995216) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 8707691958588081111082) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512728588) (lf 9664036880) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424633258023) (lf 122606552866852) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 9002812825677532119052) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 972886378143219782) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 102260219002904) (lf 10537361547) (lf 10537361547)) (node (lf 16980074677) (lf 1062930883168428052) (lf 16980074677) (lf 16980074677)) (node (lf 7047258149) (lf 7748461254658811691028) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 319523) (lf 1117002666804314156) (lf 319523) (lf 319523)) (node (lf 14497161414) (lf 105014769614890) (lf 14497161414) (lf 14497161414)) (node (lf 16040943791) (lf 828752498369429540) (lf 16040943791) (lf 16040943791)) (lf 3211625))) (node (node (node (lf 109960827551876) (lf 12483584058) (lf 109960827551876) (lf 109960827551876)) (node (lf 32439284441139) (lf 9150666030031676768320) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610133) (lf 122610311299164) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956283577) (lf 828760193340211250) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 131951059927056) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 860280996711710732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 8707773006888699510796) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023615) (lf 990910671452045392) (lf 2023615) (lf 2023615))) (node (node (lf 10537361557) (lf 136347495596056) (lf 10537361557) (lf 10537361557)) (node (lf 1564859) (lf 1004413778584485924) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 990873288056635412) (lf 16040911015) (lf 16040911015)) (lf 3162419)) (node (node (lf 1368103) (lf 6715425586424339398702) (lf 1368103) (lf 1368103)) (node (lf 761931) (lf 1004413779926663224) (lf 761931) (lf 761931)) (node (lf 8255348851) (lf 1062939679261327396) (lf 8255348851) (lf 8255348851)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1106053) (lf 1106053)) (node (lf 162734700691492) (lf 9150449850652492824628) (lf 162734700691492) (lf 162734700691492)) (node (lf 131405532717199) (lf 122608834904134) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434676557187077582258228) (lf 765703203097755686) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 24740957921293) (lf 688163) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 131955220676686) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191327264458147414166) (lf 6789140486433576091660) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250171) (lf 7969903268128231079992) (lf 16846250171) (lf 16846250171))) (node (node (lf 98966046916740) (lf 119852807585816) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524816023577) (lf 105012756545548) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 6567779561946705330196) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 1098999263142936668) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 131951865233436) (lf 778263) (lf 778263)) (node (lf 47834057990151) (lf 1098968476817285156) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 7305658340891777351716) (lf 16040943819) (lf 16040943819)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 864780749122306076) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 105565330604086) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540187664) (lf 1099000918181838922) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1135043461982748852) (lf 9002983976757023670310) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9731956875) (lf 16107724912) (lf 9731956875) (lf 9731956875)) (node (lf 12416622741) (lf 138552827412566) (lf 12416622741) (lf 12416622741)) (node (lf 103972048106303450790821912) (lf 9002758782482003574796) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141304224719085) (lf 990893080071340088) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345598996) (lf 12080021528) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824091) (lf 828743701672427540) (lf 12550824091) (lf 12550824091)) (node (lf 1892547) (lf 9002758786880050085908) (lf 1892547) (lf 1892547)) (lf 3424537)) (node (node (lf 8191210140627507527822) (lf 1116992771199516716) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 990896932522786854) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554573168874) (lf 9002776810074652622884) (lf 138554573168874) (lf 138554573168874)) (lf 3539287))) (node (node (node (lf 1237127) (lf 13087703092) (lf 1237127) (lf 1237127)) (node (lf 96218744414351) (lf 131953878499386) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970752647314) (lf 115455701016658) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440295481) (lf 990885382684540970) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1187981) (lf 819734302656217104) (lf 1187981) (lf 1187981)) (node (lf 135802102669491) (lf 122608834625599) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 7969822179145682452492) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 972888576092667978) (lf 909407) (lf 909407))) (node (node (lf 14698111123) (lf 12885426200) (lf 14698111123) (lf 14698111123)) (node (lf 16980123805) (lf 860278799299035172) (lf 16980123805) (lf 16980123805)) (node (lf 7852564517) (lf 8707691946493453205524) (lf 7852564517) (lf 7852564517)) (lf 3309861)) (node (node (lf 1368227) (lf 119852807913516) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 1004411580500721714) (lf 50033081278475) (lf 50033081278475)) (node (lf 8855513644349823500462) (lf 7969885242734605287460) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457393))) (node (node (node (lf 1138699) (lf 105564055699520) (lf 1138699) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 981894675970031688) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 129749620686943) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 9002839868166017318962) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161436819) (lf 810733698323546136) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813337) (lf 1004403881369075724) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 990868890010124300) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 1062970465587003472) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813397) (lf 16643981336) (lf 10805813397) (lf 10805813397)) (node (lf 1441187619047669792) (lf 945860936114782244) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1108016365720617126) (lf 7969939277134040809492) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359031)) (node (node (lf 6912663591) (lf 837765193840148526) (lf 6912663591) (lf 6912663591)) (node (lf 7315480589) (lf 1004418177973239864) (lf 7315480589) (lf 7315480589)) (node (lf 16577896691) (lf 9002956954059747770404) (lf 16577896691) (lf 16577896691)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 102265520603160) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 9298059832039456702516) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071978770998050958) (lf 111063492853834) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028083) (lf 7969822193439333613606) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 80999653353768227677749252) (lf 136352529055828) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325255864341) (lf 1117010363385823316) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777753) (lf 7969732107153134878732) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 990893079265935416) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 138546786959384) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 1062926485121916940) (lf 136902151184567) (lf 136902151184567)) (node (lf 876647) (lf 738671708118220820) (lf 876647) (lf 876647)) (lf 3326211)) (node (node (lf 1319055) (lf 9298275991627431346204) (lf 1319055) (lf 1319055)) (node (lf 12027736550504451858438) (lf 1004400584578973734) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15772246187) (lf 8117315080136474017828) (lf 15772246187) (lf 15772246187)) (lf 3162439))) (node (node (node (lf 172037) (lf 13087506460) (lf 172037) (lf 172037)) (node (lf 1351139264859291684) (lf 113261912113206) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 50033618214931) (lf 122610042732624) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 1098969576328986662) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 1135043458626453624) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 138553095848026) (lf 134702591025301) (lf 134702591025301)) (node (lf 16644776150) (lf 7969759128750899150860) (lf 16644776150) (lf 16644776150)) (node (lf 17249050861) (lf 1098979471933636664) (lf 17249050861) (lf 17249050861))) (node (node (lf 10330573028833030774806) (lf 864791188308672536) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16845856923) (lf 105013293219860) (lf 16845856923) (lf 16845856923)) (node (lf 1925283) (lf 801722102901522452) (lf 1925283) (lf 1925283)) (lf 3440925)) (node (node (lf 2214797329) (lf 12885426220) (lf 2214797329) (lf 2214797329)) (node (lf 7047028807) (lf 91266445205542) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 7969795170742057713700) (lf 7584211023) (lf 7584211023)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 107214598209590) (lf 13355835527) (lf 13355835527)) (node (lf 16174669969) (lf 9150485886046581620800) (lf 16174669969) (lf 16174669969)) (node (lf 6241820755) (lf 1098993765584724050) (lf 6241820755) (lf 6241820755)) (node (lf 66527500640313) (lf 972870984980430890) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1543675923) (lf 105562780467216) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 860268902083624972) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 7969885229540465754124) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 1098989367538090058) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 13422362648) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551351525532) (lf 1004400584444756004) (lf 138551351525532) (lf 138551351525532)) (node (lf 16443547813) (lf 7969885233938512265236) (lf 16443547813) (lf 16443547813)) (lf 3162411)) (node (node (lf 3557138469) (lf 138546787287084) (lf 3557138469) (lf 3557138469)) (node (lf 1053962173398212802) (lf 1004418177570586674) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 70926084153425) (lf 909817290051633188) (lf 70926084153425) (lf 70926084153425)) (lf 3277173))) (node (node (node (lf 80396297311661228071944203) (lf 12886237248) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 102816619585683) (lf 117661166649416) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 134155384815720) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410180837560) (lf 972875383026942002) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 46731190542357) (lf 1080949679992307736) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023607) (lf 909804096918732812) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369885) (lf 945832894541742092) (lf 8389369885) (lf 8389369885)) (node (lf 8658034801) (lf 1099008059235991632) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312397) (lf 810733698323677212) (lf 10537312397) (lf 10537312397)) (node (lf 1581241) (lf 1004421475165995044) (lf 1581241) (lf 1581241)) (node (lf 8121098345) (lf 9002956945263654748180) (lf 8121098345) (lf 8121098345)) (lf 3359035)) (node (node (lf 819750800901554310) (lf 119858445107246) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6241787917) (lf 105015709335608) (lf 6241787917) (lf 6241787917)) (node (lf 16577880275) (lf 9002983975657512042532) (lf 16577880275) (lf 16577880275)) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 13086916632) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 117659824472116) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965263) (lf 972888576562495562) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028021) (lf 891803992664358950) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85771571798154) (lf 14362632278) (lf 85771571798154) (lf 85771571798154)) (node (lf 101716973740181) (lf 16643981396) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106505241) (lf 9002749775282748817420) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020102025499227553884) (lf 7969939296925250109496) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429642899) (lf 11677319192) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780468) (lf 1099000914021089292) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 13060808272824844976162) (lf 738671709728833556) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3408145)) (node (node (lf 1269903) (lf 864790088797028396) (lf 1269903) (lf 1269903)) (node (lf 113812943986823) (lf 1004413778718703654) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930605) (lf 6567806592340562624548) (lf 68727060930605) (lf 68727060930605)) (lf 3178833))) (node (node (node (lf 1351813) (lf 1597484) (lf 1351813) (lf 1351813)) (node (lf 11142328850567594852390) (lf 131953610063926) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12470512453668838203410) (lf 6980100176) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16712130743) (lf 7305739408983605051434) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892968591) (lf 85771570872336) (lf 13892968591) (lf 13892968591)) (node (lf 134702322458773) (lf 138555109113976) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 6789203536828359393292) (lf 1794139) (lf 1794139)) (node (lf 16980549853) (lf 108858631127110) (lf 16980549853) (lf 16980549853))) (node (node (lf 6107144219) (lf 1080963973643681816) (lf 6107144219) (lf 6107144219)) (node (lf 12953542837) (lf 1004418175557320724) (lf 12953542837) (lf 12953542837)) (node (lf 1876069) (lf 8707664924895688933396) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 12953329821) (lf 963880277192015916) (lf 12953329821) (lf 12953329821)) (node (lf 7047094345) (lf 1098983323579875366) (lf 7047094345) (lf 7047094345)) (node (lf 16175194343) (lf 9002812838871671652388) (lf 16175194343) (lf 16175194343)) (lf 3162467))) (node (node (node (lf 13490069639) (lf 1116992774085738550) (lf 13490069639) (lf 13490069639)) (node (lf 16107552912) (lf 117660629778496) (lf 16107552912) (lf 16107552912)) (node (lf 64327135158293) (lf 122610042863704) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 9003001993354556440618) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10134659219) (lf 1134986279256752144) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 738667311078342668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 909804095912099852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 9002983996548232970314) (lf 2056431) (lf 2056431))) (node (node (lf 10478164982626875818004) (lf 13825064984) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516155) (lf 891802892548751396) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 7748542319452104507412) (lf 7047274567) (lf 7047274567)) (lf 3359023)) (node (node (lf 125356406513826) (lf 16643981356) (lf 125356406513826) (lf 125356406513826)) (node (lf 8634058124478159274122) (lf 1098983324385181746) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952557) (lf 945846087204864036) (lf 17248952557) (lf 17248952557)) (lf 3375481))) (node (node (node (lf 13624254603) (lf 13423108168) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 138551887888456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 6272559594774731063308) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255135803) (lf 1098976173398753330) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840616371656237074) (lf 98959536521240) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362543157) (lf 945832893937762316) (lf 4362543157) (lf 4362543157)) (node (lf 138553297944732) (lf 9002983962463372509196) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050865) (lf 990907373722501202) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117288054694580748428) (lf 810733700471226396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 105014367158308) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 9002983966861419020308) (lf 1925227) (lf 1925227)) (lf 3375425)) (node (node (lf 8486322024707295297670) (lf 819754093865517108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 892941) (lf 1099000916973879352) (lf 892941) (lf 892941)) (node (lf 16309182643) (lf 1062939679261524004) (lf 16309182643) (lf 16309182643)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 162731479318564) (lf 7600923348458071916596) (lf 162731479318564) (lf 162731479318564)) (node (lf 100949364644900102929465358) (lf 1004418178912763974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528305913909) (lf 7305676356389798494246) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624500363) (lf 13826023502) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 8043744299713359953998) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 6125057699778824273932) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 8707755016679445807160) (lf 16846315739) (lf 16846315739))) (node (node (lf 810733704834072708) (lf 113254932512792) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279119897) (lf 990896930777956364) (lf 66524279119897) (lf 66524279119897)) (node (lf 778327) (lf 9003074034455920082956) (lf 778327) (lf 778327)) (node (lf 1157563659344281792) (lf 1062968266563846232) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 221199) (lf 113260167282716) (lf 221199) (lf 221199)) (node (lf 1459221260487163908) (lf 1062939679261450276) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16846266603) (lf 6272640672762163413028) (lf 16846266603) (lf 16846266603)) (lf 3522881))) (node (node (node (lf 1597587) (lf 136352529055768) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 102266795671606) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436416017) (lf 1062960569982378058) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982863540) (lf 1098969576328790054) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5301723147) (lf 14631329882) (lf 5301723147) (lf 5301723147)) (node (lf 134702322573477) (lf 8855419057754612645974) (lf 134702322573477) (lf 134702322573477)) (node (lf 66526426767385) (lf 8117315066942334484492) (lf 66526426767385) (lf 66526426767385)) (node (lf 139105067180253) (lf 972878681561825336) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 31337759301653) (lf 864790088797028376) (lf 31337759301653) (lf 31337759301653)) (node (lf 11584834533905444192282) (lf 1004393986301149204) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876131) (lf 7748380189865518874644) (lf 1876131) (lf 1876131)) (lf 3293461)) (node (node (lf 1826967) (lf 864791188308672556) (lf 1826967) (lf 1826967)) (node (lf 7896134315035445444742) (lf 1004418176765280294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135039063399416036) (lf 7969759141945038684196) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277139))) (node (node (node (lf 2617368583) (lf 107214463991860) (lf 2617368583) (lf 2617368583)) (node (lf 16040452267) (lf 113262180548666) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 134155384815696) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 9002839863767970807850) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956877) (lf 1116971880478507024) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 105014367084580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 7305739392490930634764) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 9003002008747719229510) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 1080966172666970136) (lf 12550643867) (lf 12550643867)) (node (lf 16980074653) (lf 1062972117538930708) (lf 16980074653) (lf 16980074653)) (node (lf 7852630117) (lf 7969822183543728963604) (lf 7852630117) (lf 7852630117)) (lf 3178789)) (node (node (lf 352291) (lf 1135017065582231596) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1004423674591936554) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 8707691955289546227748) (lf 16040911055) (lf 16040911055)) (lf 3285391))) (node (node (node (lf 13422870660) (lf 13087752250) (lf 13422870660) (lf 13422870660)) (node (lf 92484965266054652776169490) (lf 927851480038883400) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7852499029) (lf 1062970465587028060) (lf 7852499029) (lf 7852499029)) (node (lf 136905641107641) (lf 7969822200036403380274) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161207443) (lf 136349106503696) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 860285394758287372) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 9002920912068589207564) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958111) (lf 118754235842640) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230805) (lf 14362001432) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 105014366961700) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 81370840432660) (lf 16577781959) (lf 16577781959)) (lf 3277107)) (node (node (lf 3691372583) (lf 810743596075876398) (lf 3691372583) (lf 3691372583)) (node (lf 893003) (lf 105015709139000) (lf 893003) (lf 893003)) (node (lf 7852679251) (lf 1098968476817162276) (lf 7852679251) (lf 7852679251)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 89620666875928) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 7600959377255090946100) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 1062958370959122502) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434528969722038816768052) (lf 8707628905994274553894) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1946296333) (lf 1335380) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412501) (lf 136353267253326) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571222) (lf 7305649320498383061004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846119099) (lf 8117477220718175928376) (lf 16846119099) (lf 16846119099))) (node (node (lf 810733704834072708) (lf 360472) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639513) (lf 76972794044428) (lf 8120639513) (lf 8120639513)) (node (lf 1827023) (lf 6789140490831622602772) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 9003074078436385194076) (lf 3285391) (lf 3285391))) (node (node (lf 778255) (lf 136349911810076) (lf 778255) (lf 778255)) (node (lf 12027736550504854519879) (lf 1099000915631702052) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16040943787) (lf 747687703466000420) (lf 16040943787) (lf 16040943787)) (lf 3260741))) (node (node (node (lf 2483134469) (lf 107212853379100) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 8855301946572114755638) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 115455096930384) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 990883184466690086) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 16644595832) (lf 9731956871) (lf 9731956871)) (node (lf 16443187381) (lf 9150666042126304673878) (lf 16443187381) (lf 16443187381)) (node (lf 136903762043081) (lf 6789167508031340363788) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224719069) (lf 8707854095871248138296) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330573015638421454868) (lf 1080962874132037656) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16845856947) (lf 1004411578487455764) (lf 16845856947) (lf 16845856947)) (node (lf 1892515) (lf 8707628896098669903892) (lf 1892515) (lf 1892515)) (lf 3490073)) (node (node (lf 2214830105) (lf 12482723884) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 990883183862710310) (lf 1646665) (lf 1646665)) (node (lf 138554371817700) (lf 6789203550022498926628) (lf 138554371817700) (lf 138554371817700)) (lf 3178841))) (node (node (node (lf 1368199) (lf 1135014320561684532) (lf 1368199) (lf 1368199)) (node (lf 8781505959233624260750) (lf 136351925076026) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 122609640210514) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 1062942977796210730) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10805715085) (lf 100065222246416) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 120959097626716) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 828739304229896204) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 990902974870585418) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 1080969471201902616) (lf 12550627467) (lf 12550627467)) (node (lf 16980025501) (lf 1004393987374891044) (lf 16980025501) (lf 16980025501)) (node (lf 827429) (lf 9002839851673342902292) (lf 827429) (lf 827429)) (lf 3326245)) (node (node (lf 1400995) (lf 688172) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 105015306485810) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 891802893152731172) (lf 1974385) (lf 1974385)) (lf 3482023))) (node (node (node (lf 2885787659) (lf 107215269298240) (lf 2885787659) (lf 2885787659)) (node (lf 102816619602099) (lf 13422461000) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 129757338239080) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812229816) (lf 9002902918560800620594) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7748434236364146507923) (lf 837755296490422296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 891789698409218060) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369941) (lf 76972793921548) (lf 8389369941) (lf 8389369941)) (node (lf 8658067577) (lf 1098999263142838352) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 16912449560) (lf 121506840682645) (lf 121506840682645)) (node (lf 1441222253865320504) (lf 945846088077295652) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 8121032807) (lf 8117513229723985657876) (lf 8121032807) (lf 8121032807)) (lf 3424567)) (node (node (lf 88859811120685952352403462) (lf 9150449847353957941294) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 761937) (lf 972882535221231672) (lf 761937) (lf 761937)) (node (lf 16846332147) (lf 8117540260117842952228) (lf 16846332147) (lf 16846332147)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 105564055535640) (lf 1138823) (lf 1138823)) (node (lf 32438747488267) (lf 927840484922605620) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998018190) (lf 111057050402890) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641320629) (lf 8117396146029278461990) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 702640716170477700) (lf 138551552344148) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987297813) (lf 14630469716) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426882133) (lf 8117306059743079727116) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672658419804) (lf 101162049732664) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 810743593928343576) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184565) (lf 1062972117002059788) (lf 136902151184565) (lf 136902151184565)) (node (lf 942183) (lf 7748371182666264117268) (lf 942183) (lf 942183)) (lf 3457291)) (node (node (lf 1564833) (lf 864786790262095916) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511622) (lf 860288695038050342) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9224444023324234301610) (lf 747687705076613156) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211591))) (node (node (node (lf 303109) (lf 1135014318951071772) (lf 303109) (lf 303109)) (node (lf 1351139264859291660) (lf 12214501430) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12470512453668972429395) (lf 120959097602128) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16712130803) (lf 9003074048749571244070) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706443) (lf 9663873040) (lf 13892706443) (lf 13892706443)) (node (lf 12148056213) (lf 9150666044325327929434) (lf 12148056213) (lf 12148056213)) (node (lf 136354006221000) (lf 8117333081340843999244) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249050845) (lf 9003074058645175894072) (lf 17249050845) (lf 17249050845))) (node (node (lf 10330573028833030774804) (lf 900819985864507416) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 102816351084699) (lf 81370236452884) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 7969795161945964691476) (lf 1990851) (lf 1990851)) (lf 3473693)) (node (node (lf 4362346521) (lf 1080969471201902636) (lf 4362346521) (lf 4362346521)) (node (lf 57729796874311) (lf 122606687420454) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584210991) (lf 8117369123332002562084) (lf 7584210991) (lf 7584210991)) (lf 3539291))) (node (node (node (lf 11208417415) (lf 963870386754863158) (lf 11208417415) (lf 11208417415)) (node (lf 16174817425) (lf 113262583201856) (lf 16174817425) (lf 16174817425)) (node (lf 51132995624981) (lf 1099000918718709842) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943288) (lf 8707836073776157229098) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422724115) (lf 109960827043856) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 666609717040283660) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 8117459182130410602508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 8117513259410799607882) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 1080973869248479256) (lf 1286173) (lf 1286173)) (node (lf 138551351476380) (lf 860288694903832612) (lf 138551351476380) (lf 138551351476380)) (node (lf 134156258156708) (lf 8117459186528457113620) (lf 134156258156708) (lf 134156258156708)) (lf 3375405)) (node (node (lf 3020201989) (lf 14362001452) (lf 3020201989) (lf 3020201989)) (node (lf 981897982089117834) (lf 972875382422962226) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242088) (lf 909817291662245924) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309941))) (node (node (node (lf 9597722763) (lf 13087801408) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 119860189937736) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038389123694614) (lf 1099008059235991647) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056315) (lf 8707836078174203740210) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 1116978477548142616) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655833) (lf 1004413776973873164) (lf 3825655833) (lf 3825655833)) (node (lf 139103053766813) (lf 8117540246923703418892) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 8117540285406610391122) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572181645) (lf 85767544471580) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581217) (lf 990896932388569124) (lf 1581217) (lf 1581217)) (node (lf 7584161865) (lf 8117540251321749930004) (lf 7584161865) (lf 7584161865)) (lf 3391803)) (node (node (lf 1035927981531652258) (lf 9150666020136072118318) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315529741) (lf 101162049855544) (lf 7315529741) (lf 7315529741)) (node (lf 16577880243) (lf 990882084955062308) (lf 16577880243) (lf 16577880243)) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 119857706909720) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 119858847760436) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465169) (lf 990902975072010314) (lf 5436465169) (lf 5436465169)) (node (lf 136905641205941) (lf 909818389563260966) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 85771370446980) (lf 14362894422) (lf 85771370446980) (lf 85771370446980)) (node (lf 134702591025331) (lf 16912449620) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526426882073) (lf 6272640659568023879692) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020088513050675347548) (lf 8117513249515194957880) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282159239) (lf 1080959575597105176) (lf 12282159239) (lf 12282159239)) (node (lf 136352328261814) (lf 860277698713649172) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892581) (lf 8707601874500905631764) (lf 1892581) (lf 1892581)) (lf 3440913)) (node (node (lf 1564827) (lf 900818886352863276) (lf 1564827) (lf 1564827)) (node (lf 127008023060679) (lf 105014501179430) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194605) (lf 6789167521225479897124) (lf 7584194605) (lf 7584194605)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 107214061338670) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 138550679928886) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668972421138) (lf 129749620613200) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16577880279) (lf 828755795293700138) (lf 16577880279) (lf 16577880279))) (node (node (lf 7600842263877932630150) (lf 9150287701274697891856) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002839869819446395028) (lf 9298276037806919712880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133398278219) (lf 801717704855011340) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980484317) (lf 1098987168514834502) (lf 16980484317) (lf 16980484317))) (node (node (lf 3959644171) (lf 1116992771199516696) (lf 3959644171) (lf 3959644171)) (node (lf 12953542813) (lf 972858889748545556) (lf 12953542813) (lf 12953542813)) (node (lf 7315726437) (lf 7305739396888977145876) (lf 7315726437) (lf 7315726437)) (lf 3408159)) (node (node (lf 12953329809) (lf 981894675969933356) (lf 12953329809) (lf 12953329809)) (node (lf 7047159881) (lf 1099000915765919782) (lf 7047159881) (lf 7047159881)) (node (lf 16175194319) (lf 828752496758816804) (lf 16175194319) (lf 16175194319)) (lf 3260771))) (node (node (node (lf 13490069637) (lf 864793393975787578) (lf 13490069637) (lf 13490069637)) (node (lf 131954281660560) (lf 119859653066816) (lf 131954281660560) (lf 131954281660560)) (node (lf 6241853525) (lf 1062968266563772504) (lf 6241853525) (lf 6241853525)) (node (lf 136905775554745) (lf 1062942977796407338) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 8043744265628499492880) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1004392886252634124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 7969903243938975268876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 8707854105766852788298) (lf 2056383) (lf 2056383))) (node (node (lf 10478164982626875817996) (lf 1117005965339246616) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 516151) (lf 1004411579561197604) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 8117477200926966628372) (lf 7047274535) (lf 7047274535)) (lf 3408175)) (node (node (lf 125355399856260) (lf 16912449580) (lf 125355399856260) (lf 125355399856260)) (node (lf 663627) (lf 1099000916571226162) (lf 663627) (lf 663627)) (node (lf 140753663541484) (lf 972867685371740196) (lf 140753663541484) (lf 140753663541484)) (lf 3408249))) (node (node (node (lf 11476787339) (lf 13423370312) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 9150666034429723279432) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415303) (lf 6789068428839538032652) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599027) (lf 9003074055346641010738) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980840614172431630340) (lf 100059182366744) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 1004418175020449804) (lf 35737953542169) (lf 35737953542169)) (node (lf 138553297944732) (lf 990868890815528972) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 9003002015344788996178) (lf 17249050817) (lf 17249050817))) (node (node (lf 270363) (lf 98966515908636) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 90166933577764) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 990873288862040084) (lf 7315742795) (lf 7315742795)) (lf 3408193)) (node (node (lf 3825524773) (lf 100067638165556) (lf 3825524773) (lf 3825524773)) (node (lf 7315628045) (lf 909835982755938374) (lf 7315628045) (lf 7315628045)) (node (lf 9224480056519836713138) (lf 1098968476817358884) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 107212048072720) (lf 155655) (lf 155655)) (node (lf 162734700544036) (lf 105565196386356) (lf 162734700544036) (lf 162734700544036)) (node (lf 131405532717255) (lf 1004421477447696454) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329169461) (lf 7969759143044550311974) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7453250302387237781643) (lf 117660831105108) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 117661569302606) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 6272631652368769122316) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 9002902921859335503928) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 5637505048) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543129) (lf 990868890211549196) (lf 4362543129) (lf 4362543129)) (node (lf 778319) (lf 6125057704176870785044) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 1098997064119681112) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 10469670940) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 1062972118612672548) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 6567788577942053109796) (lf 15906726091) (lf 15906726091)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 138549404860440) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 7379562420672666271798) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583965201) (lf 1062972121162809418) (lf 7583965201) (lf 7583965201)) (node (lf 1117027414004498612) (lf 9002956955159259398182) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5301723143) (lf 1135026965952036954) (lf 5301723143) (lf 5301723143)) (node (lf 134702322573461) (lf 131955757547606) (lf 134702322573461) (lf 134702322573461)) (node (lf 12691900403601495457864) (lf 747674510937079820) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16980599021) (lf 8707836081472738623544) (lf 16980599021) (lf 16980599021))) (node (node (lf 31338296188949) (lf 900818886352863256) (lf 31338296188949) (lf 31338296188949)) (node (lf 11585104751532957843482) (lf 1004396185324437524) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925351) (lf 7969741118750436147220) (lf 1925351) (lf 1925351)) (lf 3326229)) (node (node (lf 1564815) (lf 100061195714604) (lf 1564815) (lf 1564815)) (node (lf 8486430125394151096454) (lf 972868785353195558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399416036) (lf 8117333094534983532580) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293523))) (node (node (node (lf 4765048839) (lf 963877534721294388) (lf 4765048839) (lf 4765048839)) (node (lf 11745419407) (lf 981886979388637242) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 972892974609006674) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 891806191687614506) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187983) (lf 810727103401459728) (lf 1187983) (lf 1187983)) (node (lf 101717107957927) (lf 105015306608690) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 7453313345080875483148) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007711) (lf 1098987168515031110) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 1116994970222805016) (lf 14698127515) (lf 14698127515)) (node (lf 12953493661) (lf 1098959680724262932) (lf 12953493661) (lf 12953493661)) (node (lf 893029) (lf 8117396136133673811988) (lf 893029) (lf 893029)) (lf 3227941)) (node (node (lf 417827) (lf 13825065004) (lf 417827) (lf 417827)) (node (lf 6107553867) (lf 1062972119015325738) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 9002839860469435924516) (lf 16040911023) (lf 16040911023)) (lf 3375473))) (node (node (node (lf 13422952582) (lf 1116994973108994106) (lf 13422952582) (lf 13422952582)) (node (lf 92487031319406406334308386) (lf 113263120072776) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6241820693) (lf 1098999263142862940) (lf 6241820693) (lf 6241820693)) (node (lf 141303956054201) (lf 828760194950823986) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 1004400582834143244) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369947) (lf 945832893065330700) (lf 8389369947) (lf 8389369947)) (node (lf 1958079) (lf 1062968266563715152) (lf 1958079) (lf 1958079))) (node (node (lf 10537361549) (lf 14630469656) (lf 10537361549) (lf 10537361549)) (node (lf 1564847) (lf 90166329475108) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 1062930883168305172) (lf 16577781927) (lf 16577781927)) (lf 3309875)) (node (node (lf 6912598055) (lf 819750795330633774) (lf 6912598055) (lf 6912598055)) (node (lf 614413) (lf 101161445752888) (lf 614413) (lf 614413)) (node (lf 7852679219) (lf 8117513238520078680100) (lf 7852679219) (lf 7852679219)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 98966985670680) (lf 1204357) (lf 1204357)) (node (lf 58827026571307) (lf 8043681235024925491252) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978770998051014) (lf 1062972120894373958) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676543674628493180980) (lf 9002776811174164250662) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3020038157) (lf 1597524) (lf 3020038157) (lf 3020038157)) (node (lf 31339638464533) (lf 138552290541646) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 7453223273088327909388) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298289549712696230074) (lf 8707773031077955321912) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98966516703364) (lf 131948911886360) (lf 98966516703364) (lf 98966516703364)) (node (lf 106115288719541) (lf 122604942589964) (lf 106115288719541) (lf 106115288719541)) (node (lf 843877) (lf 7305649324896429572116) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 1099008059235991656) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 138548935098396) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027664488512367419398) (lf 860280998456541222) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16846250187) (lf 7748380198661611896868) (lf 16846250187) (lf 16846250187)) (lf 3293509))) (node (node (node (lf 106501) (lf 981891931620196380) (lf 106501) (lf 106501)) (node (lf 59926403964941) (lf 9150449851752004452406) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 122609640030288) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 9003001991155533185062) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745239183) (lf 16912769148) (lf 11745239183) (lf 11745239183)) (node (lf 101716973625493) (lf 131956025983066) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354006221000) (lf 7305676342096147333132) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249050869) (lf 9003002001051137835064) (lf 17249050869) (lf 17249050869))) (node (node (lf 84628054252200188107210772) (lf 1116991671687872536) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12550758555) (lf 909808494965243924) (lf 12550758555) (lf 12550758555)) (node (lf 1990891) (lf 6789203541226405904404) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 2214830097) (lf 900825483422728236) (lf 2214830097) (lf 2214830097)) (node (lf 5436416071) (lf 1004423674323501094) (lf 5436416071) (lf 5436416071)) (node (lf 138554573168868) (lf 7305712384087305895972) (lf 138554573168868) (lf 138554573168868)) (lf 3277145))) (node (node (node (lf 1630343) (lf 837769597188259894) (lf 1630343) (lf 1630343)) (node (lf 12953444497) (lf 900825484228100160) (lf 12953444497) (lf 12953444497)) (node (lf 5973385299) (lf 1062964968028889170) (lf 5973385299) (lf 5973385299)) (node (lf 66528306077753) (lf 945849387216158762) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319057) (lf 837748701165731856) (lf 1319057) (lf 1319057)) (node (lf 135802102669479) (lf 12818645087) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 8707691942095406694412) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 111057654382666) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 1116998268757737496) (lf 14698111115) (lf 14698111115)) (node (lf 105565599989916) (lf 860280998322323492) (lf 105565599989916) (lf 105565599989916)) (node (lf 16443613413) (lf 891794095449096212) (lf 16443613413) (lf 16443613413)) (lf 3162407)) (node (node (lf 1466531) (lf 131948912214060) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 97862910869554) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856913489) (lf 8707755005684329529380) (lf 62129856913489) (lf 62129856913489)) (lf 3539313))) (node (node (node (lf 2885804043) (lf 963875884313002048) (lf 2885804043) (lf 2885804043)) (node (lf 100617462112403) (lf 1135017065582329928) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426781003847) (lf 134153237332072) (lf 65426781003847) (lf 65426781003847)) (node (lf 1121531563521802424) (lf 1062947375842721842) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1220629) (lf 900805692213133336) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 1004411577950584844) (lf 4362543159) (lf 4362543159)) (node (lf 6241820701) (lf 1062926485121794060) (lf 6241820701) (lf 6241820701)) (node (lf 8658067569) (lf 129749620686928) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813389) (lf 1117024657037197336) (lf 10805813389) (lf 10805813389)) (node (lf 11806492703664705568800) (lf 1004418176631062564) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274569) (lf 945837292588253204) (lf 7047274569) (lf 7047274569)) (lf 3506487)) (node (node (lf 100617059360903) (lf 981880382318870574) (lf 100617059360903) (lf 100617059360903)) (node (lf 893009) (lf 1004421476508172344) (lf 893009) (lf 893009)) (node (lf 16443662547) (lf 972867686445547556) (lf 16443662547) (lf 16443662547)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 107215269134360) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 113261777895476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 122609103142986) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576181) (lf 8707691956389057855526) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 702640716170477700) (lf 981902377450422358) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416622771) (lf 1117012562409111636) (lf 12416622771) (lf 12416622771)) (node (lf 48934106603545) (lf 738667311682322444) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020102025499227619436) (lf 1062950674377605176) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838921751) (lf 837765192095219736) (lf 5838921751) (lf 5838921751)) (node (lf 105565532897460) (lf 1098983321835044876) (lf 105565532897460) (lf 105565532897460)) (node (lf 843811) (lf 7969732111551181389844) (lf 843811) (lf 843811)) (lf 3178765)) (node (node (lf 1826977) (lf 11677319212) (lf 1826977) (lf 1826977)) (node (lf 118211393167559) (lf 1004403883113906214) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 8707610890496253411364) (lf 1941613) (lf 1941613)) (lf 3260743))) (node (node (node (lf 1155205) (lf 13086916652) (lf 1155205) (lf 1155205)) (node (lf 1351139264859242508) (lf 117659958689846) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12470404365078758055954) (lf 120952655151184) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16712130791) (lf 801734197529428010) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222791) (lf 6641530507245635469328) (lf 11745222791) (lf 11745222791)) (node (lf 16443154597) (lf 136355548954736) (lf 16443154597) (lf 16443154597)) (node (lf 136354006221000) (lf 765688909446594572) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664527069) (lf 909835983359918150) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269787) (lf 100061195714584) (lf 1269787) (lf 1269787)) (node (lf 138001260109979) (lf 122605479264276) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 8117369114535909539860) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 4362346513) (lf 1116998268757737516) (lf 4362346513) (lf 4362346513)) (node (lf 57730333745223) (lf 1062954526560845862) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449731119) (lf 801730900605157412) (lf 7449731119) (lf 7449731119)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (node (lf 12886327440) (lf 12885590080) (lf 12886327440) (lf 12886327440)) (node (lf 7852433491) (lf 118760074444888) (lf 7852433491) (lf 7852433491)) (node (lf 113643749955258445950812216) (lf 990885383489945642) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570207763) (lf 113259361976336) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418967) (lf 1004384090159480844) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191345281055680184474) (lf 891789699013197836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 9002956974950468698186) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 1117002666804314136) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 1004403882979688484) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 9002902902068126203924) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 88255274414894044026257412) (lf 14630469676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1053955576127045770) (lf 122607492726834) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242064) (lf 8707773020082839044132) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3342709))) (node (node (node (lf 10403029131) (lf 1116999922857476160) (lf 10403029131) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 131954818023496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 1099008066416705644) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 9002983983354093436978) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801187861) (lf 1134992876326060056) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 76972189941772) (lf 8120639543) (lf 8120639543)) (node (lf 16913244378) (lf 972854492306014220) (lf 16913244378) (lf 16913244378)) (node (lf 8657969217) (lf 8707836095766389784658) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832345237) (lf 10469343260) (lf 14832345237) (lf 14832345237)) (node (lf 2105537) (lf 990882084351082532) (lf 2105537) (lf 2105537)) (node (lf 8121032777) (lf 972858890352525332) (lf 8121032777) (lf 8121032777)) (lf 3473723)) (node (node (lf 1035923583015338118) (lf 6863008549512073887796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 893021) (lf 122607895380024) (lf 893021) (lf 893021)) (node (lf 16846315731) (lf 8707854084876131860516) (lf 16846315731) (lf 16846315731)) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 1335320) (lf 1335435) (lf 1335435)) (node (lf 129204361715851) (lf 131953475846196) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434569) (lf 1004423676739420234) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104664461493) (lf 972868784883367974) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85771571798148) (lf 1117010366271782998) (lf 85771571798148) (lf 85771571798148)) (node (lf 12148170917) (lf 1117024657037197396) (lf 12148170917) (lf 12148170917)) (node (lf 66526426865737) (lf 6789149493632830849036) (lf 66526426865737) (lf 66526426865737)) (node (lf 14020102025498824900700) (lf 8707809059874974351416) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429642887) (lf 1116988373152940056) (lf 14429642887) (lf 14429642887)) (node (lf 136352328261812) (lf 738671709124853780) (lf 136352328261812) (lf 136352328261812)) (node (lf 1925349) (lf 9002749779680795328532) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 1826971) (lf 98961684070444) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 91265841102886) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389500973) (lf 7305676355290286866468) (lf 8389500973) (lf 8389500973)) (lf 3260753))) (node (node (node (lf 11074117765) (lf 11678277678) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594819598) (lf 9150666024534118629430) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361377491) (lf 129757338239056) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 7969822195638356869162) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 810727101253910544) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 105012756471820) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 7969795157547918180364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131228) (lf 9002956972751445442630) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 1135007169977434136) (lf 6107389979) (lf 6107389979)) (node (lf 16980123835) (lf 81370840555540) (lf 16980123835) (lf 16980123835)) (node (lf 7852597349) (lf 7453313349478921994260) (lf 7852597349) (lf 7852597349)) (lf 3473695)) (node (node (lf 105563922071696) (lf 13422362668) (lf 105563922071696) (lf 105563922071696)) (node (lf 57730333810761) (lf 1004403883382341674) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175194287) (lf 7969822192339821985828) (lf 16175194287) (lf 16175194287)) (lf 3309923))) (node (node (node (lf 9664774276) (lf 107214866645050) (lf 9664774276) (lf 9664774276)) (node (lf 16107700368) (lf 131954281152576) (lf 16107700368) (lf 16107700368)) (node (lf 7852466261) (lf 1099000919121363032) (lf 7852466261) (lf 7852466261)) (node (lf 136905775325369) (lf 1098971775352242218) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013707411) (lf 117657408552976) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 860278797688422412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 8117477196528920117260) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 9003002010946742485066) (lf 2023663) (lf 2023663))) (node (node (lf 10478164980977407000588) (lf 688152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516143) (lf 909832139095752740) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 9002920916466635718676) (lf 6912794663) (lf 6912794663)) (lf 3440943)) (node (node (lf 1026919682161262724) (lf 1117024657037197356) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7315529803) (lf 891813887665029176) (lf 7315529803) (lf 7315529803)) (node (lf 1990771) (lf 990882084149657636) (lf 1990771) (lf 1990771)) (lf 3424633))) (node (node (node (lf 13624270987) (lf 113262784577614) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 9298239987019668127816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441649815) (lf 7969660049559096819724) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599019) (lf 891813886658396216) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980840616371454885892) (lf 102258474057752) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023605) (lf 972882532268441612) (lf 66524816023605) (lf 66524816023605)) (node (lf 16913244316) (lf 8707854071681992327180) (lf 16913244316) (lf 16913244316)) (node (lf 17249018097) (lf 1098993765584797778) (lf 17249018097) (lf 17249018097))) (node (node (lf 270359) (lf 9150422815860589019164) (lf 270359) (lf 270359)) (node (lf 696393) (lf 122606553202724) (lf 696393) (lf 696393)) (node (lf 7315742763) (lf 9003001981259928535060) (lf 7315742763) (lf 7315742763)) (lf 3440961)) (node (node (lf 7046750245) (lf 8855256909476329340980) (lf 7046750245) (lf 7046750245)) (node (lf 44535523139655) (lf 1004413780866187334) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 9003074047650059616292) (lf 2007157) (lf 2007157)) (lf 3408255))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 10939924496) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 162734700691494) (lf 8855301945472603127860) (lf 162734700691494) (lf 162734700691494)) (node (lf 113813078204559) (lf 108858631249990) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389332) (lf 8117333095634495160358) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1155085) (lf 119859854393428) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 119860592590926) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 6567779557548658819084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250203) (lf 909828285167910968) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966516703378) (lf 117653515894808) (lf 98966516703378) (lf 98966516703378)) (node (lf 8120705081) (lf 1004423672578670604) (lf 8120705081) (lf 8120705081)) (node (lf 1827035) (lf 6272631656766815633428) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 9003074076237361938520) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 117658213859356) (lf 188431) (lf 188431)) (node (lf 56630687948871) (lf 1098983323445657636) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726059) (lf 6789149506826970382372) (lf 15906726059) (lf 15906726059)) (lf 3178821))) (node (node (node (lf 1089541) (lf 819744752848519196) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 864791189650931766) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843385361) (lf 1098989367538212938) (lf 62127843385361) (lf 62127843385361)) (node (lf 1135041812513980596) (lf 972868785957175334) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301985295) (lf 16107462768) (lf 5301985295) (lf 5301985295)) (node (lf 12416622757) (lf 136353804124246) (lf 12416622757) (lf 12416622757)) (node (lf 12691760790363645214744) (lf 8707610877302113878028) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16980599005) (lf 9002983986652628320312) (lf 16980599005) (lf 16980599005))) (node (node (lf 48932092846101) (lf 927840484519739416) (lf 48932092846101) (lf 48932092846101)) (node (lf 12550824107) (lf 1004400583371014164) (lf 12550824107) (lf 12550824107)) (node (lf 1990887) (lf 8117315071340380995604) (lf 1990887) (lf 1990887)) (lf 3375385)) (node (node (lf 1826959) (lf 12214255660) (lf 1826959) (lf 1826959)) (node (lf 8486466154191170060422) (lf 1004421475300212774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957302051044) (lf 765702103586127908) (lf 131957302051044) (lf 131957302051044)) (lf 3490135))) (node (node (node (lf 1171591) (lf 12080930868) (lf 1171591) (lf 1171591)) (node (lf 16040452263) (lf 12482936890) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 1004421478253002834) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 8707755008982864412714) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 98965710602256) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 105015709261880) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 828739302619283468) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 945866977925791818) (lf 974943) (lf 974943))) (node (node (lf 12550627475) (lf 900825483422728216) (lf 12550627475) (lf 12550627475)) (node (lf 16980123829) (lf 1099000914557960212) (lf 16980123829) (lf 16980123829)) (node (lf 958565) (lf 828743702276407316) (lf 958565) (lf 958565)) (lf 3260709)) (node (node (lf 1351843) (lf 117653516222508) (lf 1351843) (lf 1351843)) (node (lf 58829979639883) (lf 1004403883919212594) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 891802891542118436) (lf 16040714415) (lf 16040714415)) (lf 3408241))) (node (node (node (lf 13422952580) (lf 927847087293972544) (lf 13422952580) (lf 13422952580)) (node (lf 92487031301390908245950482) (lf 963880277192114248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852433429) (lf 1099000919389798492) (lf 7852433429) (lf 7852433429)) (node (lf 1153058410315284696) (lf 8707691962986127622194) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161240211) (lf 85764859985944) (lf 14161240211) (lf 14161240211)) (node (lf 3825655861) (lf 860288693293219852) (lf 3825655861) (lf 3825655861)) (node (lf 6241869853) (lf 972854491232206860) (lf 6241869853) (lf 6241869853)) (node (lf 1827007) (lf 1098997064119550032) (lf 1827007) (lf 1827007))) (node (node (lf 14832345243) (lf 16107044888) (lf 14832345243) (lf 14832345243)) (node (lf 1581121) (lf 122606553006116) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 1098959680724140052) (lf 15503777959) (lf 15503777959)) (lf 3326259)) (node (node (lf 3691307015) (lf 100067235512366) (lf 3691307015) (lf 3691307015)) (node (lf 6241738765) (lf 122607895183416) (lf 6241738765) (lf 6241738765)) (node (lf 7718199347) (lf 945846088681275428) (lf 7718199347) (lf 7718199347)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 100066497314840) (lf 1335429) (lf 1335429)) (node (lf 32438613270539) (lf 109963242962996) (lf 32438613270539) (lf 32438613270539)) (node (lf 999912930287337614) (lf 1099000917913403462) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676557187076642734132) (lf 828753596270444582) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3020136461) (lf 131954482479188) (lf 3020136461) (lf 3020136461)) (node (lf 64325255864357) (lf 14362001492) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 738667310071709708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 972878680488017976) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 136347495268376) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 1062954524816015372) (lf 136901614297269) (lf 136901614297269)) (node (lf 942181) (lf 7453223277486374420500) (lf 942181) (lf 942181)) (lf 3318163)) (node (node (lf 1319063) (lf 9150666010240467468316) (lf 1319063) (lf 1319063)) (node (lf 12027736546106405347334) (lf 860285396503117862) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16846250155) (lf 7969741127546529169444) (lf 16846250155) (lf 16846250155)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 10940022812) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 927841584434233398) (lf 59926403915789) (lf 59926403915789)) (node (lf 63228026216531) (lf 118753631862864) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 1062940778773151782) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892722831) (lf 16913031292) (lf 13892722831) (lf 13892722831)) (node (lf 134702591025317) (lf 136354072559706) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564376776) (lf 765688907835981836) (lf 14564376776) (lf 14564376776)) (node (lf 141304224653533) (lf 1062950674377801784) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330573028832560988180) (lf 1135006070465789976) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16845856939) (lf 1004413777510744084) (lf 16845856939) (lf 16845856939)) (node (lf 1925315) (lf 7305712375291212873748) (lf 1925315) (lf 1925315)) (lf 3391773)) (node (node (lf 4362346525) (lf 105558753935404) (lf 4362346525) (lf 4362346525)) (node (lf 5973286983) (lf 105014501376038) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 801730898994544676) (lf 1957999) (lf 1957999)) (lf 3391835))) (node (node (node (lf 11208351879) (lf 100066497560630) (lf 11208351879) (lf 11208351879)) (node (lf 16174817455) (lf 109964048269376) (lf 16174817455) (lf 16174817455)) (node (lf 64327403610195) (lf 1062972121699680338) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305946681) (lf 8117540263416377835562) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1204243) (lf 102264245534736) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 129755190755423) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855771) (lf 9002839847275296391180) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 1062960569982255178) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 927851479636181016) (lf 14698373275) (lf 14698373275)) (node (lf 138551351525556) (lf 860285396368900132) (lf 138551351525556) (lf 138551351525556)) (node (lf 15906676901) (lf 7748524305053594992660) (lf 15906676901) (lf 15906676901)) (lf 3424553)) (node (node (lf 1351717) (lf 136347495596076) (lf 1351717) (lf 1351717)) (node (lf 129206509461643) (lf 122607492530226) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722695761) (lf 9002902910864219226148) (lf 62129722695761) (lf 62129722695761)) (lf 3178869))) (node (node (node (lf 5033517067) (lf 981890282822516800) (lf 5033517067) (lf 5033517067)) (node (lf 133602945179827) (lf 8043744296414825070664) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215151126) (lf 134148204068959) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315055288) (lf 1098976173398556722) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 29139004497941) (lf 10469212184) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558553) (lf 909832137485139980) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 1098955282677628940) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 134148204068944) (lf 8658067521) (lf 8658067521))) (node (node (lf 14832378013) (lf 1135043453861691416) (lf 14832378013) (lf 14832378013)) (node (lf 1441222253865320480) (lf 972882533879054372) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528037642313) (lf 8707809040083765051412) (lf 66528037642313) (lf 66528037642313)) (lf 3522871)) (node (node (lf 127005875364007) (lf 11677630510) (lf 127005875364007) (lf 127005875364007)) (node (lf 663565) (lf 990896933730746424) (lf 663565) (lf 663565)) (node (lf 16443662515) (lf 8707836070477622345764) (lf 16443662515) (lf 16443662515)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 10939432984) (lf 1335431) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 12080283700) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465225) (lf 945866978798223434) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028069) (lf 9002839861568947552294) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 79174300680324) (lf 981902379597906006) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973740197) (lf 16107044948) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882121) (lf 8707601870102859120652) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020102025499227619420) (lf 1098979471933440056) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12282159251) (lf 900815587817930776) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780468) (lf 1098955282677751820) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 942187) (lf 8117306064141126238228) (lf 942187) (lf 942187)) (lf 3244301)) (node (node (lf 1269911) (lf 819754091852234796) (lf 1269911) (lf 1269911)) (node (lf 127007486189767) (lf 1004411579695415334) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389533805) (lf 9002758795676143108132) (lf 8389533805) (lf 8389533805)) (lf 3408207))) (node (node (node (lf 1220741) (lf 1335340) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 119858981978166) (lf 1433647) (lf 1433647)) (node (lf 12470512451469814947858) (lf 122610311200848) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16712130775) (lf 8707664936990316838954) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706439) (lf 702640712344371216) (lf 13892706439) (lf 13892706439)) (node (lf 16443154581) (lf 138554572243056) (lf 16443154581) (lf 16443154581)) (node (lf 16644776136) (lf 9002776796880513089548) (lf 16644776136) (lf 16644776136)) (node (lf 16980549869) (lf 972886377069412422) (lf 16980549869) (lf 16980549869))) (node (node (lf 3959660571) (lf 12214255640) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 945837291984273428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 801722104512135188) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 10805813393) (lf 109956800512044) (lf 10805813393) (lf 10805813393)) (node (lf 5973352521) (lf 1062972118746890278) (lf 5973352521) (lf 5973352521)) (node (lf 16175194347) (lf 8707664933691781955620) (lf 16175194347) (lf 16175194347)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (node (lf 16107700398) (lf 1116998268757901376) (lf 16107700398) (lf 16107700398)) (node (lf 5704933397) (lf 118754235899992) (lf 5704933397) (lf 5704933397)) (node (lf 113643749955258445145505848) (lf 8707854088174666743850) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570453523) (lf 9664364560) (lf 5570453523) (lf 5570453523)) (node (lf 135801968320663) (lf 860277698176778252) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 8707754992490189996044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 8117540281008563880010) (lf 2056439) (lf 2056439))) (node (node (lf 85837127537679366701088780) (lf 1135017065582231576) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 891817740586237988) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 909808493958610964) (lf 7986815079) (lf 7986815079)) (lf 3457325)) (node (node (lf 98967120789636) (lf 16107044908) (lf 98967120789636) (lf 98967120789636)) (node (lf 1053962173196812426) (lf 1062972119552196658) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194349) (lf 9002920925262728740900) (lf 16175194349) (lf 16175194349)) (lf 3252619))) (node (node (node (lf 11476770955) (lf 1135012670153392192) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 136352864600136) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804250415315) (lf 6051198665889813790732) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615675) (lf 9003001997752602951730) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980732527781374738436) (lf 95660598984728) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279136281) (lf 122604942393356) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832844956) (lf 8707836057283482812428) (lf 14832844956) (lf 14832844956)) (node (lf 17249050873) (lf 9002984000946279481426) (lf 17249050873) (lf 17249050873))) (node (node (lf 14832345229) (lf 9150368772665060474908) (lf 14832345229) (lf 14832345229)) (node (lf 1630403) (lf 1004423674189283364) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820872) (lf 8707836061681529323540) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3350935)) (node (node (lf 1035927981061849222) (lf 7084369478396991160372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 761869) (lf 1062972119954849848) (lf 761869) (lf 761869)) (node (lf 16846315699) (lf 9003001990056021557284) (lf 16846315699) (lf 16846315699)) (lf 3539325)))) (node (node (node (node (lf 1597579) (lf 1597464) (lf 1597579) (lf 1597579)) (node (lf 837765199679471754) (lf 136351522422836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434513) (lf 111057654505546) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135043461982863588) (lf 91266445082662) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 1135024764781297750) (lf 3154255887) (lf 3154255887)) (node (lf 12148170901) (lf 1135039055815114836) (lf 12148170901) (lf 12148170901)) (node (lf 48933972287513) (lf 747674509326467084) (lf 48933972287513) (lf 48933972287513)) (node (lf 139105067245805) (lf 9002956965054864048184) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429905047) (lf 819754091852234776) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 1004392886789505044) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 6272640663966070390804) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 1237135) (lf 12080021548) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 122606687223846) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091627) (lf 765702101975515172) (lf 139104396091627) (lf 139104396091627)) (lf 3162451))) (node (node (node (lf 11074183301) (lf 13087653934) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 9298276005921082507318) (lf 11745452199) (lf 11745452199)) (node (lf 120410953375891) (lf 134153237332048) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 828755796904312874) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784716) (lf 79170474704912) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 105013293342740) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 8707664920497642422284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 8117540278809540624454) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 900822184887795736) (lf 10537361555) (lf 10537361555)) (node (lf 12550840477) (lf 122605479460884) (lf 12550840477) (lf 12550840477)) (node (lf 860261) (lf 828743700665794580) (lf 860261) (lf 860261)) (lf 3490079)) (node (node (lf 303139) (lf 1080973869248479276) (lf 303139) (lf 303139)) (node (lf 14564270279) (lf 1004411579963850794) (lf 14564270279) (lf 14564270279)) (node (lf 16040943823) (lf 8117396144929766834212) (lf 16040943823) (lf 16040943823)) (lf 3342691))) (node (node (node (lf 109960827551876) (lf 981891933633462330) (lf 109960827551876) (lf 109960827551876)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (node (lf 5973385237) (lf 120953259155548) (lf 5973385237) (lf 5973385237)) (node (lf 141303956283609) (lf 9003074050948594499626) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161191059) (lf 119856431841296) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1004393985764278284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 909804097522712588) (lf 6241869909) (lf 6241869909)) (node (lf 2023647) (lf 1062964968028782672) (lf 2023647) (lf 2023647))) (node (node (lf 10478164982626875768844) (lf 131948912214040) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1581247) (lf 909817291058266148) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 945837291111841812) (lf 16040911047) (lf 16040911047)) (lf 3457327)) (node (node (lf 1026919682161262724) (lf 1135043453861691436) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436432397) (lf 1004411580903374904) (lf 5436432397) (lf 5436432397)) (node (lf 7986913395) (lf 90166933454884) (lf 7986913395) (lf 7986913395)) (lf 3449251))) (node (node (node (lf 11476885643) (lf 963883580894396494) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 963883575726997582) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 8117234002149041668108) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599003) (lf 7969885253729721565240) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840616371656237060) (lf 105557411594264) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639449) (lf 972854491702034444) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 1062926485121990668) (lf 1826911) (lf 1826911)) (node (lf 17249018049) (lf 990910672257384536) (lf 17249018049) (lf 17249018049))) (node (node (lf 778273) (lf 105563585773596) (lf 778273) (lf 778273)) (node (lf 827477) (lf 1062939679261188132) (lf 827477) (lf 827477)) (node (lf 7181262891) (lf 1098959680724336660) (lf 7181262891) (lf 7181262891)) (lf 3473729)) (node (node (lf 7046897703) (lf 9150404814656219037748) (lf 7046897703) (lf 7046897703)) (node (lf 44535523106831) (lf 108858027147334) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727597867093) (lf 6567806593440074252326) (lf 68727597867093) (lf 68727597867093)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p25963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7213ec1cd04f909de0e6827684f7073413d42278396089a1d4c37707510e961bb83a487430ddc1d043a386ee0e8a1eac37907a90f5e1bc83d688930dec22444878a12121a244c5090911136e28384da89af141c26b44d58a0e135226cc50709b13c5e1bc8f169ad30ddc6b44fa38a9e3d627cac37b1f453e060e58f9483bb15440ee4f398a123ce27a4c1cd1e913d1e1b18f469a53099c7c080fc8fbf05d403347298fbe1ca20fac56703e91cee39d818c9a4b3494694845f1c513f7e01883828e9f1f7c3a7476d8eda1e9e3db87a68ed71f7c3b54fdd9e56099a7edc60b1fb30e0c3c687d29c4b034c7d94d239a4638927ebc24100f6088a7eac7230fa53f4e2b286689fa3167c2d085369f9f05340834d6980ae159c1d440b5816a02c40124a2588ba11542338d68926728941828932944b251c1798a24888f0dec2234d2588ba119c6924d2388aa119c6914fcd838e00e47d28fcb8a36076a7e4c14d015206a239bc7850e6d12f609e8679085a12f2249c4a10926258a7e3cd7508ca3bfa7e2c5b90b6e14da3eec7df0fb924c618582f5060e24c240ac30b060e20527e1c04b1f8300dc02e4fbf9afa115c77d4fbd8d9e1b5c35e4fb3806203ec7c6cf8d0705111e2fc8446945b28b47d94e259a52115c7124fbb968e115c629444781d2111a7dcc4ed131521d637c8f4d1f4214da411c875060a208a7dbc3790b2214da7dac03900960172516c30505e628b27d9c93b05da25327d8c0df08913ebe008801900b93eb67d08fa49f5700dc0828fa9802a01727d3c50909613e9602581f69f47141c28484429f4315942b086e884cf07141334f9f86f6037c2234de59bca344c2288d169bcb119422b8de49e9b1be47a64f9d86f6111a499c93305da251a7cdc54f03b53e6601b80629f2f0b7c08d80629f2b16440418224941317142e08536842f070c035821693ff128c538492d8936126453b491f923e24b41f18cfc925b0f8448fcce107ea3372175c2eb123e24b44fb830913fd24b617782f71411247e175892d123e0bc44914f938dae1b3433741df838e077a3c6c7b50f191c8e3da872283af00f40eb41df807a077a7c8c54d0d6e18827c7c6b905f93e363c787258eee1c927c5c54f0bb53e2629285270d193e1e28e851f0d19188e2b386229f0b1b6c36c86d703de0b840cf824a85731bbc1b641dd838e0ae40ee4f838ea21d0a7c0c7610e413dfe7b386f70dd13df61bb850b0a120ea27bdc24b00fa02e41ea4f7980de08523b0c7e70ec13dde2cd859713b5077601f81dc9eeb14dc30885a29ee703a42254f7186ee014405c83a883eb072402b824703e93dbe1fc8ce69edb01e41e94f6b828a05041e94f698a120474012813f03511d663fd87588e5f1fbc3974f678cfa19ec29b409d8b12172204cc099001602727b2c1c903e93d8e03c83d48c4707243114f619ec20f941f18cec9ec33b3c1fc8cd88823142c05c84109ebf01e41eb4f5d87ea0fdc6764f5b99d20fe47744f59807a076a7abc35b03c616cc11e818705853d561b086891e9b16dc3744f4b8a0e0d8434586e89e9317e407482789e870a2c23380d301f93d062ae804507211c1e3838ea29e6f032402e4ea781ba00ec750c171020519c634086e88cdb19c4367866c9d331e443c3470f87b63a3a383c7070e1e39fe66483ef1d1d1c3e005807901923a2404e83e102ee3a82383cf491d4e3d2c7a68dbd0e0e148c29082930512350c731803701ba0092383cf491d4e148428e8f410e861c1c3cf870f006a00dc6648d4307ca0fdc2338e891d423cdc1eb470f9e821d24387878d1e9a36f40198f4b1e923a9c29c85230a42009473f8d4308ce3d0c1c14e7f819e1d24387878d0e861c1c3cf8f491d4e14e406e80df1cc63a642f28455086e0e0c2348e7e9e833d346de8033037e3d2c29c81d51e8238f41148cc91ea300d406480969e9b153c7528f511e9939fe290851b07560ec41d38e7e9ea33d2c064803900b93d2e7a58dbd0a9e3a947a68049008e00245f58bed1ea13d4e06380929ea30324049816d02ca06a27a5c04b1e953d3e291851d04453d262a68f491d493d361fc8cc89e9707f47084f418a46146c0fe8f409e930fb47474f478c86047c16e4f4587723a8a7a1c3b91d1d3d06708823f03e93cfe2fb868b04f53cf622c80d501f93cee2a4829303a93ce6321811f09153cde25c84c11d32178c79ac0d508713cce0988657021b1cac3db87e2820f19fc26b4067821a0034083406580ce00240324f2f86f23cba798c0db02053cbe2c8808307a93cb603b823f0445036e06d80d903513cae3b087e70f9d10462e384109e5301540124f19839a0a9478c4f278a1610423c8c7070f211d463f387509e4b006c08547c186e20c723d1c1c71e491c2e38587a28e131c243e04f258566075a3b1c70b0ec51e4e38487929e47071c15681d69e43071c0eb4f1f81ba042a0edc1c703b51d363f3874c9e3b071c0ef471d81be042a2d6c7cb0e39047608c811d004916a62d6851d0b513c6e08d8117004918a633f814509ad188e02b81f686df1dc43fd87ea86070d5c1b742fd8c52147c31142eb85fa3c6c18182eb12613c6e17e8a2d05d2253217ec2fd05ca0bec49d42498392092410f4f1981ba17bc13c4f17828205141eb4f15858a0c62789c42108322992788c03b02153c3e226845b1ad5) (q (ReplayFast.packedGroup 6 0x1f3c07d860b06124182834c36106c609dc13a851f001a3c72833d05d05162e3a18bcbb906c20d8c1af903120d22e3c1428b9320ce0c5a839c53f175d418e1b1835f062a418a838c5e50c1541be35b834ea0db0d841b180cf01a609d45c75063a0c60d7c5c982ed05e6248a835c36306be0c52834cbb906c60d7c5d79067143e0c5c3268b92a0cf1b541b186e106be0c543345063a0ba2e3c1b1835f20c62d24832c28120c1418e82e8b8f06c60d7c8318bb9050a4182831d05d171e0d8c1af81dd16420a0c830c3151725417e2a88f1ca0bb0d841b1827704ea40c428f85ef001a2c8478e8bb905262d2282dc36306ca416602581f0a00b0d6433b87b88e3f06d438f47bf8f061efa2fbc5f720091a6633b8698a0af34fc74b82931b7541560cb84da9fd33c9c20983cb1fd13ca60d490471e51414e0a7868b09ad02ae05480ab0049414632082e0858718c408a82c29ffb082c7fe504f8a960e0a826cf1b004a09b416e4f77a09a3ddc4eb504d9eee167455b49ff93fe3abc3278f0c93ff192c3288eb2925b126c2508a8e892f24b44b48951092e258a496c92d13fe2a9a825c11f091d412629282249db7247c1f283f91db5411e07380e3035141162cd859713bd238e471841b1515410e377867509ca1dea820c361028606a21ccc0b70b760e6280dc2230b7e406a81fc5c70172104a3bfc16901b51d4e09081a88d83161c111423b841608cc3a987570eb21dfc11d86c1060540f64718425156940ee2f78624a07300d40495033a066052413a50339e9240cc13b50378b1e089281ac6750d31262e278898a9e7f09ec79f85f909ad40ce2fb84d6a063037413a502f823e12323b7c76f0f7d40b61bd837909a940ae0a481a8a0531b3436884d9204f06647934fed826e19dc7f6815a8e6f1cdc34b502583321362811c0db0211408601b8f3b0049407e79d805ca03b1ca43be836ca037164479350198ac60e9a80bc0370211405628e852d0c49404e2a881d89e9f3c840ec800b1e9d0e661cc8412a0230e541e0415781e2055a25fc777097d403e181815b0e6a1e023a5c74b070517ce2f98644827f04fc0a08024a01b0444098500b8bda3e7a804c1a905a2092a3cbc7af0f2d3fde3778ff6a00f18ec3744403878a16d420150058be61ba2801c5b50475400601f8f1c9fff1b741254ffd826e19dc1924ffb8b0e08827fcc6ef0ef70c0c34c87d10ef53fde0da808d0e3d3eb637a8fac8e3704c4394871a8e971d2c3c74ff58cf20f1425f4ff386da3d740984ff18d16136a7f7c03b01291c7e181871f01813eb67d687cd0ba91cee397873a9fdb1a6439bc7370fed32be1178cae996332c41178e529fd704f425f4fe9872e14da7f3c04b1ec93f960bd83249fc7153c0ec47718ace0e9a0c1c7c50eb21dc40c1823a9fc3053c34584d89f9303c40ac4fad835e3e5e37a83029ef716f42ed471f8e3e1e027bcc13702b53dd603c809a8f9b1e0c3e64f5d8e561e020c1c183064908f62da823c9eb71c2c3c54f4d8fa21ef239ec78d0e793d0e03d80831e4d3cee023804903511c36386873c9e5b16ec2094a2d80260172498c5471fb521d60f18d86904716ec2ed4815872a1232401c0391e41200607485f904f51ffe0e488748ffb15347ba47fb86c63e5a3fcc1c91f591fbe1bc8f7a8fdb3d747ad47e98a0e3f2225ec50109791f9e33e8f4c8faf205441147cb926228b215cc35705711ede2bf8f788f6b00bc79d47b180623d0a3c2c1cb1e59098e0e2826284770d7411d421583860852161c35b058507ae0e081ea847b0d7411e423986ba08e20eac1bf03a909a60e2826884cb0714132436d86ae0db21b5c35706d50da61ab8368897f140425f44038a0a100a389c7850e251e0e3c287828edf1e143b7418d8f6e063239ac7b70e691dde3db87b08e3f1edc38f472b8f6e1caa003c777000d1d2e3bb874a8ecf1ddc3b3470d8f6a1c323d2c7b50f4901c63e580708f931f2c3e4475f8f961d7a3abc7cb0ead1f463f787ec8f5f1fbc3d747738fde1dca3aac7ef0ea91ee63fd87b88e231fec38847718ff61dc23b4c7fb0ed11f0e3e187d08f5b1f0c3d647178fae1c5a3cdc7e90f351d063f387408e0b1f9c382479f8fce1e7a365c7ff0d951efe40186ca8f7b1ff436547bb90021b2a3dcc7f90d9514663dd85188e831ee428c473f8f7e146239ec7bd0a31063639f818c8e731cf40c647138e820632388c739031901c63898070800f1c44003470d8e1a001a382c705000d0c8e1ac8322864b0d64192446f8a0611ba239c50308e511c628184709e1f117c7874fd783963f5a7e7c5071f9d041e28381069f4b07247d24fb783963eda7d8c37b1f61075e0e381d69ed70de47b54f6d86f23db27b9c5f91ee53d7e1bc8f5e9e7f073479f4f6386f23d8a314c4f30c513c8e01f8f2284970d9412541d9838e076220ac50b0829087e0e5821e8447072c111422183960882269c50709a50f661bc83d887a70de41e943d186f20f42207c50b081d1036285840c8827142c20942db86c60b6a16fc36305bd0b861b182e088870dec221433786c20cda0fbc1c903ed07ce0e481f283f307240fc422583960892124c07b049109d60e6827484f3073413c444b86f6112a222c37b088907c60e481f0874f0ddc1d3448f8a12123a246c5090919122e284848a85b30d8c16c42dd86c6) (ReplayFast.packedGroup 6 0x1cc2131c36106c60d9451089e5041626920c6c18d0f7507ae2a6862682771e0c3f2407184d21d9c39f40438de60db2003c4b900e22d4c5a7906b15ae04ec1b0835f04fe0aa41558b1b170e034c01885e500861f4c39180fd02a6001c1a840438a8e0d841af860d0d1e0d440bb804316e501b626083d2800f2e1c2f285470062034c13f8ad715860c5c1aa868f0c1a29043e787d30faa2d343b0872304ce09a407e80fb02220c840d580070e221cb40ad804387d62d8a003c1c100da010c003413b82762da40f582a905562c6c2338b868277115c226845516362dbc5c382a920c501c656b807102760d841af8263163611944e4426386c20d7c0b883508277098c5b4838f06961b9c15b813a8dcf0b8c15d803b07ff037c082438f84c62da40f5c36106be07ac5b98177069907ae2328b1b007607aa131c45508a22e1c35c8b7284271474296861e83d705c438e413b9636119c2328b8721062dca038cb4f062e0afc56b80710a1e15142a38b81170e04ec14181eb163504ee1b0835f0d6e0d3c1a882b702a62c6c06980311a5101c65a78317057e2b5c1b1835f00e22c6c0f5813b13f2289c18482b7169e07ac18b82bf00762e1c2f2860b02e21f3c0828761019e099a0f5c36106be09fc832413b862e0afc1b1893480e32d3c18b82bf15ae034c14180c900e23ecc5b1836308462322038c2830062034c18b82bf15ae2b0c092812702462dbc01a813b00be2d8c1df8b57008a01c209dcac3008201345ab8b6300e30c5c2ae81c106aa0eb41c187870f221d343b08705071e07ac131813b07fa0ffc10980710e7112e65848c6d15ae1b9c25c82a1170d12e6584907d18da2e3c56b86e704fe12e48468b1b06c20d8c13e800d019e006c5b484550bc61e94843860a8f4b00c422a87d30e4603f40a9809a897341f45b484550bc609fc2968bb9169a1e945c089ed174218343e7879f087212e47af8b5d0afe29125d0c68f213d291618b81c10e82156c5bc47a58f4a27b684b89ec8f4b1e944f6c29f16351e96296907d16d211542f1827f0f4a1f4c306868f13d91e962f187a493db0d841af869113932e845b946e7a0fa0d841b1836506be09d48188277003614b42f78227169a0d3c5b48b1b08ae1b6c1b086e70daa0d941af834d02ee18a45b986bd16422d7425d8a4513da082c4e447a588ae1e9421c84b907c63d7c5ae4c6d853a41a25c7c547161214fc636853f06c20d8c2f7827705462de2584cb09171d428e006801b012d0256006801b01292ed635d85aa96132ed40648b08a14307ec18b509f8a3e14b42d54bb986c20d945dc509d88aa182a84dc64d0c152ed60fe831695df2b845da8aeea10f191c84350998bda3e7284bc0d301aa2d3c83e8b68a12b14942d54b9b84422e6c10f509382ea0d4218bd05b062d42462a6861f0a5a168a847c51b0a4a169a846c36106c6037413e508b821a04b2844c54d0d6a187a843c36306be1f2c18d8b529c4b119c71250858c9a287a840c009002a0422839c6b70c4d2ee603b8226976b0d841b28baf8b22020c1134ba98a7a0a2c5d447958e161e520c6c505014e06325d4c5e521012e6e292801303f12c862c28f5e862f0c5c5904b93802602525c7c36506be09525c6c04d00c527ae2ac838a862f27ac18b846717712d262608f5e862f0c5c1558b9295bb11d44fbc04d074d27ae83989eb169200bc5c78ba913ee1d243c6838317360ee45d749f793ee27ac5a4802f062e09fc84481d493ef27ac5a4836106be27dc5c6822b04522ed456e90758d762e860bb8350971f27ac5a481bf06ca0d7c83a8bb9171e421c3da4b8fa0ea2ee45c789eb169215245d0802f062e09fc3a487470e461f0c84250898a822eba83ac9eb169200bc18b827f06ca0d7c2a590750e920754843c9f7171a08a412a80c915b941d64f58b49174200bc18b827f0e4603f41fa8bb50d6e41d2842c0fd0c1a1a3c83a508382ee0d841af86b906a1420632584610c152c86590831705522e4e5c989eb169208045d7507f86ca0d7c7cf49f793d62d24520906d13ed41d60a9836106be0d425c7c5e520ea2e3a5d0c0d501a62e845c7907d86c20d8c83cc0e90bf209f283bc5850b4541d61b083630bba178c13e80e9174127ae83a89eaa0cf15440ed4f9f81920952520c36106ca3e7a4f5d07717260c5c1b086d50dc20d941af82b5177241e48338baf0cd2193452089eb04162e3483dc221043e147400581daa0cf2ebc56e831705662c8401482b517720a745c79077172609fc29e846720cd41e618b82b5177241dc5c9836320f241ec5d7864d05da26a283dd07717260d8c1af89b505ea268a83cc317056a41dc36a86e10cd141de1538316a0eb1b9436a836506be095c7d185daa0db0d841b28ffaa0cf1794069906704ce1d943b087230f9e03ec184860aa0cf0bc417780fb1faa182a832c17106991d162f7827683bf153c0ef47178e2e1d12831c36306be418633183189e2305cc788476d8eda0b0a82ec36106be0d3a7cfc077043d27d623a8f9e932f00dc06f8108862f0c5c5c7905d132d27860ea860b0f861d1a18bc31716920d8c1af9065132f0d8c1b2906313c20d844fa83171692265c1058b8d0442087c2c3807713ef2ed41178adc862f404c8348b8f20e6418c1b1835f17720c5c590906d0062119c83389f70bca099c3b287610e46))) (q (q (ReplayFast.packedGroup 6 0xfc7904217879202941ef8b0307f22d0c1e38217169a313a1e3c5090a16156c2ac8bd4842f141c28581bf0a823c5457e83c7042e15e41e843c780d63c5457e802b0a0e142c38a8743078e07f413f8bb7006e3f0c05e809102a63c941e942178ea21d0410b85e70bc60c7c5eb838718e92c961d58b87181a0ecc61e4b0387923c541ef8b251e2a2f145818bc297eb09fc0334bc38a0e0fec27b8bc296073c540ba83fb17852bf6117822917890f7e52083c987922bf458183df17ea0fa46024c09806e3ea40844c0596c230140ba82a900cd3016052820117c12fd63d18afc87bf30941ef8c3c97ab30346b48bb6977305d428389e88f4700fc3d14b0395fa2c0c1e44b7d86e20aa41a94b038a0e2c0a5b9c58704492cfe1d883bb077230045718c30965f0eac2574b0d8ab615645a58d6916b52c0601c825d068a3c8257ec3e5165d2bb6284850b0ab615645918d6916552b9628484ae8a231444326864b17d9144662e865117f1001628b851100092b8e284850b15c92b46284850b174e35a46024a45806e222602580628e0b14242858bbb1ad2303a306c0dd04f50f261f283c88863161c2d243c987ee30721e3c541005607521c3c5ef01ba0a9413d42638a96098a0efca990a1224b2052c1df169e312c28380a515a2114459f8c610d722bf2052c1df014a0e1c018803315da2cfa052c5390a8a152c6358b7d03be02941c4c2af03b102960ef81a30dbe2fd41c48bd505ba0f1c15a80a4878f0a0c5228b3e814b2fd405282f313f10e260ef85ef054641ca1c3c3c70c1a29ac1c1878703be14245a78c4b0a0e142c5498a8f15022224218842f070e0efc60443878a0e142c1c483870e0a1d0403483c90af20f6461043c78c1a0e0c3c381df169e312c28485070a162a4c5478a81111210bc58085250aaa1d041e383d11841183628483ab18da12bc62c41df8a12141c6388ae30a8e2ee46108c6b07c20f946308b0d1a5213dc27a815302e61a3c59f803103be2dcc625837b1ee63e545ea85dd0c192dce2f18b731e79400628e82249efb01347be4d2988ce11546948b3e98db31b41d78c089fab146c84a41df84fe0a4c0ef460d8516141c23384f509ee1a3c0a985470c1a3f543d84f8f8a0e1ad427a4b018a12142c62c826916013c56283850b010616441ec4b5d8bde09ea4f4c6b909f102964f480a516ba312a052cb4d01492d765ae842d12b934a65a68c4a98db142428583ab13c92ee657183e31841029659f8ad112b9028e05180a50e092e86193834e971f14242838b08970f1424283850b07420e8c292801307b12e06193834c96e73f543064b6985561af25aec50712c92d5e477896509d225aa0efc1df16f92c062358c0895df029c8014aed83ba2df2572c3bf13c92b8e283850b1eda290458683f918d52b46233845718e22d3c62549e98a12258a07dcaef01f627a458685090a16077456d81fd15be012c6b480370782018a4f4c0fb15de2c0458689e90a7e1b4c36f8b190cce11743258ae304fe2b945688fda95cb142428385dd0bc62bec06f844a95c7287c5718ae915da2b6c0fe828915be2b94587c3711e2903ee5778b01161a27a429f86d30dbe2b54018845f07061e2c3e180fb1632199c3258ae315d22c3c50f829315da2b6a587cba9052a2b9207dcad5161a2bbc580845f0da61b7c07d866f055600c44f4853f07061e3c3928b570d6e2bb456d81fd15be0dc41a9815301fa0a1c57282c5062903ee56a80fb15c62ba41558a1f1f222bb42f78adb050e2b9207dcad5006227a429f8b0108be0e0c3c787250ca22ba41558b0115aa2d5c07d8f910bde2b941438b0e81f7142407d849b14312bbe5778b0c96af142428380cf01aa034c57d8ae50bf2112a5a6c5090a0e2d325a7c5ed1f292d3606f8444963714247ed8b158c8e12c2587cfe315b52c261bd8f7295df27a429f850715a22b8c5748aed15b607f456f837115de0c5418e82c50c8e198c5728b19051217947ed846308ce2c1c56a8b038d762bf60ba84f895df09fc15482ab052a2b5458c8ae508ce034c2f283831fb61e1c323876106360af41334aed8a9e0a9c0ec4ae384022b6c570c0391f352b5e5768d6915bd2b46019803115b62b54522c54f05664002520c5070a1628862c283d093db141c35d84f493d3142428583ab07622bb44f2c04d07451dee37786750ef51dc602b877093c71bf433746718df219c24e4d0471f39269629682248e431e7c39047a58dfa199c1c8c6dd0bb5001621b80050721129632584a48e9b16145da47498cfe134a3a3c5870b551cfe2c385a68e7308fc360472d8c7e14da38ec58507a91c462c883d68dcf1bf437444b989ea051427e438f828a136a1aac2891a610c8616281f68583190c8254269809a0ea2131c03303a90846152903a841f0d841af907482b70d841af82ab20dd001e003907f15a212e4571815b15c22bbc83683e3161d056e1438317041e08441318ae705562c540fe815a84c70c5c15f826284230c5c1b1836513f2078c4f1420f88ca117c2338b0315fa2c548508ae703d30aac3318f8e83cf06bc807415b81a6152c019831703820d841b285e502b61ed413181e703d2078c4f4820f04221c320adc5e501a61d0c3a487470ec21c8c3c687c304ce09a43d880fb0706183430582bf05820c840d584a309e21bac0ad86570fba) (ReplayFast.packedGroup 6 0x1e7c00287410bc6179c5dd8ad5172114562aa853f0a2a01ac1da850903ba0e0c3c587c30a2e2e8c2358a668a2f142428385168aaf142428380d501a62e8c5848b908aab00c401983c71695146600083828a2f0dec7b98b4f17222ea45dd451580d60e1424883c087bb034c2f28fdd17510f260df87b51f061eda0eec3c9169e077422f8457188e2acc1008be8879307742a081bf01da028c28485070a16119c2328fbb18ce2eec1bd8f73088a3e545ed80cf0036005429385dd0a5a0a1c1ec8c290792099c15e81f687931d8c28c857b13da31d20eec3c903ba119c5c541dd81da142428383dd08ce117c7dd8bbb18ba11147ca800d002a149c28f81dd1e390f76233845f164a31721e4c457169e04962388b6c82472acc5f440fb8a122cba035c0fb180201ac1ee8ad680d703ec0918b9708e22d6c1e486e30da600fc28a806b181a176c11789a1050e0a340928b23161901ae28a812300d6149c28d90728a2b03ec091847116b60aac28a4471856a404a1eec0fb08e10f2607d812300d6149428d85cb0b9e30341c4c6b70b4903ee284850b1ad22e7c1e48b4b007203ec2e78f9b176d03ee28585091ad20f245a58ae315a203ec2bc845f15560eac29f803107061e24384812300d6146c05185770ca20e2458643c98a1614246b48b9f079203241f78ad6879303ec2bc850b0a1235a40518ae315a2117c55583ab0a7e00c41c187890e122e7c091806b0a4e149428d83c91e2a2e641ee8bb70d6e16942e585770c8e194431082ab16190f2637181a704960804586837104a903ee28585091ad22e7c09180ed01f60fb45db42c582e23fba091c06b0a521b4c36f870502460b145718ad10cce192c22e81df83be2582091c5090a0e178c2f281231ee60492162c51716b606fc5cb87050a7a01ac29280a3058a155401f8ad707922ff43a0857f0f0a2efa2aac51716b614545cb804b0e0a145c5ad82c50ec20a4c38981f10a7a01ac29280a3047e2efc0df85070a161d042bf83d117f90b1629e87870f9e0b14017829308ce0e0c2ba860a8a2f01ac28d83218072076a035cf7d172e012c0358125171e0c840918b0d0a2e2d6c1e38039170e1c14148864d0bc614fc01884571fb60eac031451780d60494190851584022c3210ac4590c1501ae7be8b970096068c36f825f00d60b740fb406b9efa2e5c7d28fe7058a01ac5ad82af0e0a0a2c5cb82af0e0a14f401c804b00c60eac10a42af855e404a10acb970bca1c4c3b2878d0062119c1c14061806a0324030406b858a00bc1438541046e2e5c2388ad7047e2efc114806b03aa1d0c3a88761042a145c3894471806a2e5c0258f36858b2e5c01f85790e2a2b5a051c5550ab61564051827f1efa0b1423843219efa155a162c55b0ab2028c13f8555172e0c8457e81d92026147c382829105162c34162812486430a1c14681250a2a2c32162cb97058a09e400a8320824b142428581248ad73c645c84471807e15e454e8ad683bb07dc18784b0814715642ad856b0146119c22b84710e09028e05185590ab60774568856d0e0a198c7d38ad08e270af41628bc901a6099a2b6c56b0062113e2868513089d15ae2ac855b03ba2b44051850d0a260f1c2bc8afd169a2acc01981230e0a1154227c56d0ad63f6a0eec7130ab2156c22787050c96124436f86d30cce07744b047138dbe1244369844f0cce07740ef4557972e1456025832088e32d3c091444f83ba285c15580a283bb15642ad81dd0e0a2d3c226812283bb15642ad844f08c2077409140a38ab6156458680a3078e2cfa0eecb4d0af104965e48d691721028e05185590ab62b4458681270dbe1b4c337865112d1048e284850b174635a460140a396862e3c2ad8559161a143428986d30a121b7c5718c0303ba2bb4018845701461c14334864d096a0eac7ed40a3968615640ee8aed0ab62c345c7855915c6300c22b803101aa2b2424885570a1a144c28a84ff15ca0eac1c18fb30f0e1e3c09281230f3e1c9421c843701fa11c409c87a90e26028c50982a3167d284e2858a12970f154415181d89687156c2ac8ae3172e068c36f82dd0aaa3e920eec55b0ab22c3407681dd167f080457e4b258da6142436f866909612c8e1628b1986e20c52586c5090a162f7c6b48b9496072d345d14ad78a12142c56b4afd8a12142c58640fb878e00fc28380fb15b62c847c78b6107c22dda56ac2a51d4d2ace3318fa69557142428589e48977037475040fb897615e401f80fb04fe2a760b88066897715e401f80a50a0e03ec590820103fa3e3c54e8715169a141c5d18b9517320ac425d8a1a953b2eb438ac0c91f8515e61e3803f014a2b5458f81fd1646144602583df806a3cda1e4c5070a1601e41ec43c787be0f1c1ef8511007a0f22288c511014907760ee80a51e46144659f86d30dbe19a47d386d30dbe19a41ef803d014a1424285851114ee0f047e5826887bf00fc56a8f2315d203ec58980a50da61b7c0ee866907be173c57b43df83ba2c64052864d01f61b8c36985db169a2bec284850715662aac2168a9c87930a9c79043c7807a419a156c0d70bce01c201fc3c9148200fa10bc01b0016041201fc3f9042e02945a18b85007e14f4156403f805a02941e48217168600fc5c242ad83ba31d201fcb4d189e2c940ee8c750bc6115401f827f055a3f6c3268bf6807f)) (q (ReplayFast.packedGroup 6 0x1b9436c86e30dba3f143ff81cb039a371a6e7c2dd05b6046c7b24dc79b8e0b8262cc9d918b2272a156c1c50559371e0cb83369b6b16042d241598392073416d412d82b204b26d6c7af0f7935be2c085a68a2f170c28b4d518dd617fc32a4d2f889a35ba04dc011003e026a694c6e50dc6343606d81049a0b053c1a84c7598ea2704487849f139d31d663a84a3094226da63ac901093a2412638c37b06ee121a636c1cd06f617e429b4839906e20e429b4c6b84de0b72633c28b1b6131864b888f911cf241407a88e698b312844854c4f9aee0fe463e4c4b8cee311e2ff8696987b078c6914bd5891a2f542434c2980f6088a3cbcee307623ada201c13d0f2e100a610c4db032e123a302c605143d30367a69034980b13ac302869c9807047c3f44bfd937a105c4e24bf79d260ec473e435b8cee0d6a5f8d08b0ca92fa619382208177006c00a80ba972b09ac7a34973823e0b824b8cb9512e625c25cac0ef01e226723b7c3110cd11c4e3898b950ede37ea1aac3551bc634441458dae97c30ce413e82ba8edf0a2c1498db48c630cf41a3827a86b70d6c318876f05852f5e3a18dde97ab04642244bc59aa20ec46ba4bc389b2134c0a48f9c8adb3d742b647db8fa21f6a5cac7131a311c5638a8b94977f036c0904bbd883a294a32bc62f05ee195a5ddc6ef172d2ede07281a8976710744e243938aba0e4a5d6c14f028e1122086c131021a195258dc11f05bd2ba600a805e83032ba44ec417d9aea0a1c738415f81ca2c6a0aec327057504ce0ae817b02bd04be099817d025d05660c08158974f0c9c1a84ba38de62e5a5cfc30b12952e6602981f6972f06cc7f94b959b9e34341458dac812701d40494b9190020b825c3c3ed07de325a5bbc2a710051efe33a87be9697053c19b4b4380ae3d9259fc2ab0cc60c72597c08f192d2c9602a847d074d2c6e194827a962b1d446bf4b0d84462c0e005801300c52bf6331855295db012c02482e095d3126c4e9409382ca024a572c32d04492b7e0bb809895af1934783497381e625ca56ac3f9191d2b460708278959300d404b4aab809a0e920dfc0d3037d2a9e009822283bb1bbc0ee4a95969e2722548c58907ad1fe629e909a889f00cc22747efa0b61fe22aac3650fdd124e249855494ff032481c43898a9a0e2208ac53f02290f7614583dc8ce30d843384403814e100a09ec13d1fe928be0578f2c8c53141c3144005800a2eca509c1cd039627e61a789ed86a627a60a183369343071c0e48d9708ce34123fac4c107ad1f06321902e8f6f051426b47b58dba1b642fd8fc4874701541d147a9832e063c0bc47858b120f623b6c55f0749014602881a88ec7108c21088e08ea3118c2338d7a8e870ec41dc8dc68e831d041d883ad1ddd1d0676283b91d750d561aa8287052639ba1aac3551acd1c5638a8289050e355238acd2f052639aa389c7131cf20a4c69b471385120a1c6bf4705862e07f40fd8bf08c4317dc13d457b8a1602bc0d4456d836604b22b5c1c906ee159c7b3455b8a062a9a2abc42d09c635aa2aac969092a2a9a28bc5bf0a6d14562f7861e897f020426483d6897701dc112446f8dee199a21cc507205507762728675206a410c3fa817b097d06fe2f2826682470a4c1458b50822b0ec47ef4029822a00a40358385078215e45228004822b0774014806b07620e141e08a6a81ef17bc310402988e206fc1008123022a01ac1d8853f15b600fc01481dd01aa0e0c3c78725087203dc17f80fc8873141c0a989e915b605545bb41bf956606fc2388b54885f09fc0ec41bf822a2ba401f802900d60ec429f81dd07061e1c3a88005009606fc1fc8bf6876b3f9c2928220837f153435b85ab037e14942c285871eca2f845de823704521eda092c54d0b0e0e22091cb4f0246080409242a385561f0208ac511000b00145d38115078e15e45a58b4d17460a8c1da845517750a8e0028ba7022a15e401f8adf078e2d2c1518b4d17461504035842f1776178c1d88555163510be0028ba7022a0f1c5a583b5956608045ca42a3807609fc1518bbb051212ec5c842a383461b7c5598b9505be0a042b54115800a2e9c03581dd0aae14fc1d883b5177610e42ee82a31f6609fc08a86470c4a15445a5828d15662e5208ac5570a7e077403583b105463ecc21c83b5177604545d18005174e1424283846f152210bc54a446f83461b7c3318b9505be0b9c49a42a3822a2e8c21c85e717220ed45dd81dd000a2e9c0d186df0a2a3e9c3318b9505be08041798b4b054627e221cc3b51776077403583b10aaa14fc1c1878f0e4a1e1c3cf81151746155c283843908de03f40a984e713d22eb2237c1dd00d60ec42aa853f07061e1c3cf8557022a2e8c21c878f0e4a141c28a80f702a6139c23784f9175914561da8bbb000a2e9c7d3866305fe2e52237c1dd00d60ec42aa853f07061e1c3cf8557022a2e8c21c83b51776139c35c8bac876b077403583b10aaa14fc1c1878b0f8604545d18005174e14242f183b50d1e2c5430343b58a0e142c27a8bad07c22e645208f6d176e0fe456f411583ba00145d3806b0346142436f85070a160dec2158f7305c22e7c5a78f95088a2c94296801b05c60f645cc83fd14fe28bc31881150eda11ba002c06b076a028c29f85550a2a00fc1e3857915be2d2c0df8b0308d611341c187870f22) (ReplayFast.packedGroup 6 0xd2c1a38f13019239040964df789263bf2096c6dd20fa13742498c910259081e103874f0ef933862c483d098db37e472d8cfe94bb0fbc1ed8ce08c3b0a6c153906b16d2297430c831309560c3c14a861d04ae390436c80c9015a17142e080590dba03343a985fb07da271c41c461d8536297430c8295061e12ac1898647054e41ac1548b6904fe095c06480ad0d1e0eac30e86d90da21b8c3f78059019a1d4c636461d9de218746b247538dca1b8c8239063098a1d4a636c6d90dba17ec654888d1bed297683986dd049a0a5483a908a825b242c4eb8975136204b44e5492d8636125c3e6cc6d1e711db61fb8ce685370d1c14d470d801e005c031429b8e1a0d2c1a3829a8ea301343b6429b91de1b7414d875120fa0c6c2ca82e30d760a9c14a82a915da1db43e08497125a41d42d786dd1dfa0b8452e9003021e15d45d18fc70f9a257a496c8ef0b5e29d44968a4f20063c262b887cc9d730ebc1dd83b71d711d461a387509dfb376c70e81fd1dc534a6512845f089a35c23a8c29b0dba1adc7cb829b20ea016436e830f1e26095c2e38f4d07810a6e14d90830ea132a669183ef1a2632a2693c0371a51334e210841715111d461a3875104ad31fe0988f5d06d126062af840515551e3602585608ea316042d385390ea20a6c2e285c715560aa41a3834b0d760d0406485950d1e09fc66985c70b8a2aac25b84af1302191c23c87411a4e183c3e9878d18fe0fac6a9c3f707c23362669c5950b02169c29c827f0db21b7484684af0c8e123c0cb84d707a226043a0860f0fa61e344c28cd318ff31fc1f783e51d95334e2738a9298ff31fc67d811519a51d4614d85c50b8e2aac154834706961aec3a84d27815a1b9437180cd208e06a404084cd02a11d462ca89810e82118c23387511aa60ecc6b049818b5e260214dc34705353236689861503fa349a4e4cc8f07b6323230acefd08ae35fa14dc0590dba272430c831b053618542b049c995c2033406280c920ea1aec4e44d1388aa119c68981fd1ad937a66898d279bd23472689c45508ce344a4e4c3ab04fe0aa47298647095627246934df7911628224e4c68f1ade14e428f89c91b5a37dc3c587c30c1e0fdc6544dad9a4637940fe84651629349e3478d271b59394e14a86dd2115349e30e8d271af607f468b4ca9995232640fe8d009bef0e0c1f58031006634426d6cf091bee07f4716461d8a8e00c42338fd90c1d0f2611483c88c2b187430a8dad096132466488e52995f32bc658474b8e960c6a84ac30712d1392e4e38e4a8e971b743a547cd8f9a3e3a14dc29b211504b637a812ca11b0c6c16084b0a1170c6c4b984b0995f366c1168c88976726f45d989d6938f271c1158cae938f323c1168d9e893326dc4828499138d04b6078812c9c83090c12b4cb19b8633341148e40992332c46d1822d1921394e7298cf7045237ba81cc10505751f363e690389f7740d425b4d6b8dba3c4c259492d8b5e35ac53a4493892624b27cbc46f06353a7e7e7871c93931b9437189c88e970a54170426384c6152c019874a9a83352c22a8d409bab0f6c1f68dd48ac315847b2470d8b8e095a0e0c561048e3d92037c46708ae3a7a022c045038201bc386497f863625fa6f4c4571bd1375e36e8f1305762c6c7dd4d0f87b6343c2338dd69ad7293c37a8d6b1f2d421e538849512a1420e30c84b6a0ff171c8394fad90f210844534e6b852a0a9c735855314113c4e18d829512e526065278a7513023c4c7d6507d8c3211ba83ac24720e70d1c12b4ea18926222a72dc2291cb5162e2c58ea0996308ac658492d925a2a627edc1cd1fb541be018846712613f2e2fc8fca9d8b12bc76284f6a0d718742a9497f9f760aea477c8ef12fd2da636c86d116d13e5e7cb85d4a0d33abc1178dc0a0cb0ee45fb475f8eea1d7c57750638dca1b8c825d047088940ae7898a74903b06cc40e4eb791de40ac37983029ad706cc0d788ec977b11546b54a5d977a2972735c6d90dba39aa24eceb712a2257424e8968925b24b44ae5043891a125a81dc4b1184213da11cc20b047140e637a85d2a06b1b4436e90318c3219a27cbc7cd1f2d40be1148deaa05723bc7cb8ab4a01f15bc2e948ef836606bc4774fbb9f7609f2801cab51516107453b4edb87ca3a1a731cd431b7a0a1c731491f923e0fdc76d4ff590020b027e4c4ef1f911cd626f87349fe7106c5444fdd9d26192c74b4ee79d1e3b9c3268ee29fb73eec0124fcb81d211221c9c0450725017e01a805e9d6f3adc25184a114d52e4e0048b9298431b6436e8c209f87254420b89588e2b0ec438a4fbb8dca1b8c0708bb69f1f1bd41b64f83896e1c1a4c5c98b15713dce55a896709362a927a6c55f07510d6e281835a9e7b02bc2074f0780a63c1a0bec17d1bd93cde17587069e4b1f0424b497f929206ac4bf4f2394ba10645294f078dca1b6437186d11e0d3c862c483d49e2b162c1114f1180fe06a2783cfa103f13b1621e848e9d7723bc07a89289d6f2a6424f8a769d4f294c20b8a4e98db047c63682e09d430d041104e7d839607344378b4b10b539c62c582209cdf01240904e6b8c2a17ea6d6c6dd023e36b41608377141207240e682e09b5b17042e286dd06f631b450481c905c11e0613483c081bb037478847358a0a04f433c8dac825b06ac1b6877d0f021ca439a812c8fff)))) (q (q (ReplayFast.packedGroup 6 0x1fd4260801b08912b4e2e585390066319428f8505017a10a43cc879b0f221e244f5838308ba119c0648ad295ff1aec2d44aeb965a2d2459b4ad395f22b4c57589f515fd3b5e2338293000509962f2828904c931ce2338c6e96172c5c02f83ed161531be2808a92961714e4637803318ca2c2a020c5050a060104026838d18152c2e1f58b0a98cb11546324c6f98d2153c5bd4b0b87de0f6c5854c6587063d6c0634b0b8a3a2c2c62f8c1f16923122219cc631622308c5a48c4c818f140428185e30865017e28e851b07560ee41db83ad18ae301c5558b25009a017c56683ef07d60f6c5858c5f183e031c2648f5e80bf017c628c3ef1615031e063857a984f00d47af840700f213247a981a8971308ec0824061809a01825a2c07900492c5e6378ed7168a1404281803107de0fac1f683db162e31946398c270b0a2d2462880d508ae10d4385878b0706152c7d18b8880e701cc03c8f2693d7141428189ea98df0ee46374f098072018a77ec5010a06035421a40df81be009276bc3ef162e00dc1f583db18ca309c0b98f7484cf179c1334ec58b763d0c3604baf9ce22ebc7934cd18c22185c28b49e186c618e4374471183a216646e143a581061c4202bc057074922c631b8668912333441d88cf4874b159c1d2484b8c7e1232421c32f206d18162fb82768c0315244f045f18be2224c4588603109517c62f888910c02210a2f8c5ff0c090dbe2fa85f10dd10c961b7832497db17ac2f486e8847b1a0419b40a7814e08f25f5cbed17d606a275bc6350c6614da757c6fd1fa218cc30886689d5318dc740c395102a067c2094e118b8e38442084e6b9eba3e3a72dc67f0cf61b5c255846f0c2e2f541cd8f669c971bdc35e4b6f872a40fa175c0af019228bc02682eb0b763c9c37c85db0b3e3c5c7cc8ae7836e1aec0bc42eb8b761be42ed8a2f072e0e541cc83770b7602bc793850b0df206dc2cf85a104a60bac24880c91c9614dc7b38b6f0dd20d8c729831b0f962f8c1f78ae69ca718442374c5586c60c6c3e58e5296df3c5c37085f10c7a06a4314812100360f5a175ca2f06ee0e5c2d08e4b1ece167c29b86f90b7606dc0578f271e2e0e541cc850b05d618a41eb800b00363e6c1df8b6f03521ba431e812096df0c5c5b781fd18a90bae5178377072e16847258f670b3e14dc37c85bb0a1617c417586e89c9716ec51780af1e4e167c1ca801d07ae18a429a80211f3908d60e8823485d728bc72583630dc20d7c57083bf06961adc237831905d6394e3828b529c9716ec720c6f90bb5389e2b186e89c2b18a433f900b0d792c5630a84671629384e0e4824a9c233e041254e0f9ffe0b820dac1b506051f6e3ed86949a9b35346b14dd78a3614942d24b918b1a0f4207fc6d90d9a176a07cc11f0f823ce45a18b90805300a4052400381fe000c07c4d4d876235326dfc30505da24da6d6c46704c536461dd8e9297ef2fdc83283ad1d0131ae31e8c6a9637190c58d4b438ace2d0a0e2c3771e5101c60e280709adf0d9480447859a1a1e12096c4c51606032409683471a1a35ae7908ca89a1b171c2dd8256825b343409684c5068e175c83a903515c21b746b587cb1636125c6764d6b95c240d424e86e29a4f1adc15d4d0d898a04b47dd4ced99da08040ff8d8e99db37b40fd8e2696d30c14183896090330c144ae41818302242a3ebcdc31c2a07f475744c5898a04b481a8059068e1b740e08b690f961f5c0ac82db04de0a7483588191f8a095a654c61d1ec12ece7498e0f03fa36ea5b4c4c5019204b452ec95f138f0fb41fc8cc692ff08b471d495f9d2a0fbc66648ef845e366a435ccf307ca3b5a262c5d7025a40d435b84c490331b743e587d702b20b6c1378a088dc736f470881fd1d451316096834706960d042628ae100b6016437286e30dba35bc28f9075018a033412b83c10b8e3d3458d8d0d12fd1d4e6638e3b045236ea262c12d068e41d406680c515c2165435d84c48e97387c0fd8dde8b5f07fc1008d908b17385c0fe8dc4898b0d2c4778341077e12442d786dd0962349c58d82bb1bae1f2c2fc848f021e0a6c6d68a551d6e1df4394813112be3c244b0429b9c263aa40fe8dbe825b1b7414d907d069604b211dc00d002a018a096c23b095e08ec581812d0b763c8438684c5054e2da42dc8aab09ee30841bd843d20d63f1214dc0c9025a16f4262858b054e08ec3c6825305c61b7414d874b1e26043c24b8752847704b411d84c50b7a162c153878d04a60b8c36e80c920fa1d2c789810f09261d4e64889d913622e8c485423b855604b426280cd018a0324153906b16d216f42c582a900b21e3412986d90dba0d2c1a08295103212ac18787530bf608ec2dc85b7125a20e211dc5bd0b760fb4654861d04763c8400e87b4903304b42de878d04a6394a30ec3ed14b913162eb812c847720d443e886b103220ec42e882b0366029c047823a825b41fc096429b868e35aa096c2ab068e095c14d8347025a1d447209075019217142e082a70dba131430e492d938e392c67682291bc118761a3906b20fa24b46488bb30f2e26f2262c12d1606033414d84c50c3a018a262c34106962da437286e30032005c00a8f3b1cd613140a8461d825a12bc14d82a720d617142e0834b16d21b7400780111cd614dc23c8ec4825b1b7430e907d20ea0a6c5b482a705c6) (q (ReplayFast.packedGroup 6 0x3d5a246c5011e4e103c2dd839514e6140443c407d8002140403e870b0b7612342f68aa3072a29cc43cc4211559123636e8c7117aa101424681190a2d1c2e03e850108260e5424fc43314e5123628088a087870de42a683c280fb000427f807d1e4e104c1bc83cb072a0e7421e81a10a6e0df61be887883432fb42f685e90342122a21ec0010a9a0fb4063cc5b089a116c62684c118c501f600080c700fa153408c84c10e3501f600080c70bda1b7463885bf0b8601f429b44338772123208cc0010a9a0fb421440c78dba0464551407d8b7640447d6405f8da21b3c74040418a4e14ac1ce874c8003000402f8b17093e1c2c06385030866010438580010a062cb2020c70b00fa0004020850306f610f438580c70a0610ca21eca8f087a222c3a64b2d95462a3a425c14900491c2e58b805f00021414540849f88ba315a063c505018e127c53240c780fa00040208b1709fe031c1bd870b087a127c43c8a6b0a2e1d34240839d095a14dc1e58f27034a02bc37488d310962c862128a74909713fc3f386fd14f217fc53b474d8a2e103420983cb033e212c29b470b8a06127c53840c78a06031c02f8b170e9a2a3a063c07d00022a8c06386dd02331b6420290550915031e03e8b21033e3c9c1e6811900022a8c1cf837700be2c5c624874d018e1c2c3c58b17093e21e42a38383004e0092590c00115460e741bb807d0082122c36b863b15e23c9c1e58537093e21e2578c199080e136a566c0af0846237a55ec4210bb62ab2551c489090e067c36e8412893f000402f848d876e315a03ec50100fa29cc000805f12ca2a4c24f8c5680fb140454985010a0a2a1c605903f13e200042818aa10f8228dc58b807d155a109446f80af08261b742468f0703c611745d2407d981614142808a870a062a842dd8f2d081a3aa40cf807d07ae2abc40a85850bfe180c5588a1b1f7a0d2c27b4a83881a103c36e8a6f833e123a533c517114e109440348db8cfe136a3f1c8790846201a3ccc40d081e1b6481244d589a6135436c90268d0f053c7f840018002017c34347958a0a1cb61be8a648e5729ac2108a968dcf140c547468787b6307a341c40d1e4e11d41ce8199095a136a32bcc21081912b634186870a6d083e2dd8f268327165c63140018002017c1f58c5e81cf02bc209400180be2c5c073819309820efc1d585050a06301c624854708aa319406380010f2a0e32073c0e70a0a1404281820f095a2a0c537842108462a8c51788da895b039c10784c100be2c5c2818c49180e11541d68a66841f039c1bc85050a06064c263820f150a29c42028657095a108455244ad8a06226402084ff095a3adc373465780be2b32107c52507960e820c9c4a501cf1404107896503261e640cb849100be2c5c0bf81890d861cb423a80e715261124233812b0e561f8c55e84ab155e180c596865714360b8c6358a36957b140402f8abc8327083c1bc8041162e141428084ff031e06440c988a1150e2bc4582841308f6302c1ce8a9308ce115459b816b16412cb6363817f03121b0c7994b2189f23dfc25b4b058dba10142474af1841e14142808a87032211d420985bb155a13dc21281b711bd2af653987f5875a301a3ccc20f0a0a1404543872d08ea1e640d286e508251e6639684790f3213fc0d4807d0fe927d6171879d85ee3d1c51b472d841e017c58b874d18dd083e58b805f09821d343ce804100be1e641bc84ff11160fb41f7820f0e5a31a2107cabd041e2b3a3cec05f0f323d8c628479b801e008408247998b0a0fb402f8c688e9b1154624405f87da017a252c5010a062a82219c395151d0f0e2c2853680bf0fbc1dc805f162e14f40208b11078631940198f5917050f0e1e1842987b6308a1e1c3eb078631346318433098214b47d88c731681017e58b804107de0fac1ed874d00be306c5da84a50a0a1aec56f85a9017a172c21444a58a7a1e643ce879b0f221e7c3d6878913d62bc406384a5070600c44fa4af188ba119c22a89f480bf14f427f83790b0a2c847b185a70b562cb40078027007a00ec63280070e5a2bc45a4805f16e92bc62818b3708ce2a3a3a6caf10e9a2c125fdc5d70dd12cb67ba80791ec60bac04b4add877e2b724fac52d0b0a305c5fd8c1913ea2cb2613c0c90131302e28285010a062a841ca8a868e5b169c2d585bb0df219fc374863b0e592eae01c8b8c96d70a443fc4b5f8a0a140c542855b16b316ec58ec6fd0bb52c2e37e86370ccd144e289857695f3005408244a58a061292575c17516812b660648ade95a7002c02e4ac380f23d4206cc079012d0106585804101b11e3e1f68c6281b3036438dc3ed07d6318a06cc54f07de0fac5ba8b0500bf07f42888baa80830fbc38d8b0b162e017c29185210a3a14e427f878f15a6115463280c7004e00c43d0879313d60fb41ed8ac30a9e2d046058acf184605cc02080d89587148c290851d09fe2b0c58e8b5916be01340b980d980f23d8c01280d9184d2b4e38d878f0a3a2b4c2a78b6b16920f6c5af4ad389ba14741f683db08651e3e56c854f0e4b0fb4588471b96162c5c02f81cf0aa60fbc1ed85390066319428e86bb0b52172c5698af90132054c0b98aeb052600cc282817f0312062c2338383089e1e3c3c487250e121e6c76b82010aee10a405f864b0e352be629c803318ca147c28e8af915e2) (ReplayFast.packedGroup 6 0x6941ca8a7308422ab437e84b70865009e03e8001004e14b438d86a90bb2064a013c07d00021aac36686c502fe1b0c2818027020203f432f84b082032aa454785fd0e020ae452c40fd8a062a945548a8f0bda147c29684b90b46165c06384da804f01f400085ed0a6a14cc36886cd0d9e06941ca8af11e4e0f340d0848b023a000435585350a6614b429384fd004e1bf43fe843314d629d453c8597018d009e0a980270bda17bc2ee850305fa127413f810117a6311459d80d308ae10dc39080fc8343197c0d041a594de104a0d0c395096d01f6000807d06fa0e742f585ed03422a0c1ca8c6f15e23c9c2dd872a834301f42808a93079a00041ce85ed0a6a14cc0d2837d00fa06842dd8b05152e0474212842111ae016c535439f81de285a0d0c5ef09fe2fb40d08363062e2b1451982bf03d22b1a1cec37d00fa0e74204843d111610fc28b8683079614dc31f839f0fe910fe03e800111160e741be854d10462a5c08c84250842235c53580af072a104c02c805b087d10f61be807d08664044535440986f60de41bb8656873b01f463741a580fa1404549837d00fa069426a8799072a11d42198a6a834b0df403e800109fe0e740d2840917da0e7c31f888b09190e761e5837d00021fd41ce86d70db217ac33f843d0a4616ac385443d80020f0c385439d8e3613fc000837d073a1fd403e888b07850e762f684d7032e066c5828bec86fb01f437341938a9a168a086c7dd1aa101f6086864700fa0004280850315420df41ce8193130e102c30f854d0e35102e2f585ed0f6d064e2818aa909fe13bc56581930b762fb421e861e8327140c5548aa52122064a1cec37d021a191c000839d211214b4588439d80fa140c1be8aa90a022a8408686470816208c552839d0231102e000837d021a191c30f84dd09fa1404281807d154200042f685eb071e17a41be8aa9021a191c55e87690b762a941cec5970962031a1bec0010d721adc38d410d80fa140c086896285730e743fb87830605043603e855b0a02140c5508001021a261c15c8a1901e6102c554862920162afc1be440b8d1e140c03e80010ab60ae450c80f3021a261c2808aa108f6189c2f585ed08161edc2dd8db5154a165c575447b8002140c2a68b5f154a11ec5a0900b02ea31342288c6288f7140c2cc89d2881713fc2f585ed17da1edc0ba8abe8573140c08689870bfa1b140bf86c30c320d145548a59073a1fdc3c1830505710e762758696821b140c2fe86c5030a05fc361810d143218641ce410d8a06043452c835f01e2054c2fe86c5030a05fc361827f00ce0df41cec73715510df628188991136140455084ff0cfe33444f086e9146a196c1748b28821b03c40a985031132226c2808aa10d8a13fc0c2817f0d860434554867f19a2186450c806705f62afc594865b0dd104362fe873680fb01f40cf81a5015e0df408680010a0213fc45188a111be2abc31b840b14e6109c55685bb17da1ba42ed854d0b0614dc1ce87d8881718dc2558814821b0df4280810d09422592086c50106fa102c5398395000217f4363850102fe06243618965021a2b3c51b410d8bfa0b047e58f4705c604320a4c5fd078212440a4896488170df4205807c887b15342ed440b8a022b321bec07d034a13fc000837d17da02bc1cf840b081a0de423d8477098a1f8c21e874c898b01f41be839f08f611dc20583c082770db409d8652891b2cb4000447b86fa01f41cf840b0c6e190c36b81a509fe00045f680af03322a8c26b8491211200042fe86c702fe062436185db207a11ec21288cb159e22ca23dca39159e259a214cb2111a5102e36b848115e10e7e05781a5033e13fc374839f06ee0e7420383950fc60464256439f891e132c206437d8dba01f40cf840b091e00042f6837b081202bc2dd811914cd0526185810c80fb12343fa807d06fa12ac0a4840f13ea104a1bec429091a01f426284b682930df4000848d085219fc03e837708ea11ec1cf8807080a0fb426d84d5029a052435a88790049201e33f800109fe3c9c38586e90d6a066c26b44c58fea00041ca840f1e5a104c58b85230a6a229c3128425098a201a58bc001162e2c142f684c1165b0f0c38d4b178cfe00040cb84790d72135a214c48d00fa000421484ab072a103c796841321222c5c1e683790e361304582811d1eee21e258bc5230a6a187a21fc3cd06f20474012843f16092b3e17b810c885312343fa807d000210a41e58acf0cb227d43858b118a9a16aa385c4ff07d62af438549f5879a0f2c1bc80010b763eb43fe83eb07da27d2567c4b700f92af61f68ace93eb318c2608b0510f204724f8c0f106162fc243ccc4d08ae0fbc5a0803b162110a679383ed023216ec6da84288f1f0a847a3473789de1cdc7e4476989fe1c2e37484c70f1d1236246807d092200042fe86c70a0205fc0c486c30ed212ac3858aaf12ca3f2c4fa810c8ed301f4280876908ea1f6453947f58b860e7420947d987721fd23b4c07d0ed212dc00085010cc625944508a730fb2104c1ce83c315791f6653988a106f2101428b82c10c362fdc51b82e914351da603e80010bfa1b1c28084ff0d8617bc2f6848d0e1629cc25b86130cc6286c7a38965146e0ba45638bf317da0ecc2028bdc8e171244255839512ca2abc81f8f2d058227c45568a3705ee19543ec87590ed2))) (q (q (ReplayFast.packedGroup 6 0x51481648a589d6137c45249d58b761032442c37706f60444089885190a20b04442498796ba2004072810682370c4431c836305ba0b6c0d1811b03821ba24b9c4ab161523d64c8830b11e925961f68ad489971ba426586c88d5f1abc35186e892c7186c336494b85be237e2b1864313ed23763528dd691a7158c31b89f69197130c34648a78b761d4244cc54d0ccd21e62c085830dd11f3632187cc909735e468a82891a65205637b866e900f186c2a941a5882206923fec4330c9610f23fbc70b0fcb03a479c47d987c63a1a3cec79d0fb20bbc1748a068fc717b422443cf8dba1b4433740b381660f3a3f0c6110c2e14da3eecded0c9a37c23edcad71e0512f637f84bc8fb324ac172894a8f3b27f449c82fb1455042e0ba810a8f33158c31b83a8886710cc67f843307da33aa3cace0d0c9638123b6c63905c11da631b848a8ec7106c529474d9d260fbc665473799120fbc6dd472b9b82192c6e247258e561c92396c3eb0ed91cae1ed83e519cd1c9676483ef19b50f3e1e78f268e431bf4585882307511c6e2dd8f4c8e2f18dc337420f815e083a001cf8d00051c2e32189728dcf0e5407341a5834a35a22c8c0830b22088a364c36f08911b1e7fa8f468d8b087c0598bae8d57147429686268d2f00a45f646938a12401a341c5f704f9195e04781e68cab09147b24653890a0ea22fec32904f9037e01b80de8b47259c20c89588adf1bbc09c84e903cd156e31e82df05c209bc18e45158eaa1d6a24fc21f0442006c24f44e18a36149c31344d583e607c42928aa6898b087c03d8f10861b0c3458d44bd862218e433744a580de350224fc5250a5a09ec6e7443d887a340c1f68cee891b0bfc1858a1e88f73f2c1604475825e06cc80e42b9857232a2133c0d704cd10fe1f783e51ba110f61f783f91de110ce1f783f91dd910a62c283d688432efc0d4440b87de0f9460844098a62148c2d541d583aa331c1ed8cc483ab0fbc76d413b87da04ea048c3ef07f23782015c02b03aa1c5c04843bd87da3dba1cec307173d0e3e4b6830514c107761e281dc8717166c2ce8a9e86fb41144ee859d15750ae629785210b4509b60e58e12842308bc08041a59e72188a0c4c7c116862c6a0c2c363022e2edc0bfc63905b9052613682d882771fb41f783eb19f904a606d9016820304046bb84571de9040622f8d2e818f30dc1f78b070a0e142c1ed8f6d183901f60098ad2808302940fe8028804f138425e40018292140c2828027150a031c255863700fa260c00085fd0d8a06140bf86c315020104729813a808314140138a810292140c54280c70c6e04041cd807d130601044418881000217f436284ff030a05fc361853712b203c40948abf167a1cdc5468f7f0fce160454485cf168104a64ac8a81130617f403386190e6e2a32063c505004e052403e89830082000406389590a0a2a045458503150a17f4363817f03121b0c078812909420b8c1798b3b146208447a341a1829a212a0c9c0351689052601385050f2a2a0209dca8d0e6e2562080c0270a0a04043ec8a64825303c42508bf082331bfc33740c78a06141454285fd0d8e05fc0c486c3018d0406013850500fa260c2818a85000217f4363817f03121b0c1e080c7892212ac5408a8b13e2256203ec5030a0a009c54281010866299403e839b025101f608c81010a0a009c2808a8700fa13cc54080411106220400084ad0a6e17b41c783ed0b56031a094c505004e040421983c114c90466282802700021404543807d09e601042968627068a294c5468a8109ba17f4362817f03121b0c1f686930fe21ca44ac83050262117c09441018a0a009c540872d092214140138501150e01f42798a8d09ba01042818a85000217f436386c50d8612ac545851512b20fb434987f10fba195417182f71e8e28c203ec001004e14142808a8708160514020888311021c6c03e852501fb1adc2d5407d895a0f0c26c40438f220e2a020c1190002153428e80271ec60fbc392402781fa009c21980010a9a01f4080805f008601041f680c714d5010608c802781fa01f4367810118e2017c02180270da2010409d8fad0a6e0f2c79380af0ec610a209dc07d004e04ec00041018202140c44c889b0086009c03e86d1000204ec55284250842237453880af1fd104ee37e86f90c3d0406281807d0002153402180fd0e361aac5548119151e04ec06340fd800201f432f8043004e1b4436780fd0df2187c2a6811902021c6a09dc59d13a503f6000807d0cbe010c01386d10d9e03f4355861f0232040626084b709620e540d240fd808601f400090290e36153435490768087140407e804302020c1c52d41018a0201f407e8043020229cc323802700021bec3808ab10c3e2ab40d0854d0ade31a2080c5010a062a8417186d10d9e0e540d289651f961e72021c0fd00021b1c280817f03121b0c2818aa1008629cc1ca8148808703f403e85010326010c55886fb0df2296c0808aac8087064c07e813b0fca1e0c280817f0342010c52d41a180fa14043808aad0b3227520c9c0fd02761f843e4807d000217f436486c50a021b0c0c9900f1559064e37c87db156104ee00085fd0d8e1b0c32a83bd0ca5040600085fd0d8e05fc36185cf027503f603e84a50da200042808aaf0cbe3aa424f4027804e140403e86cf0da200042f685031542) (ReplayFast.packedGroup 6 0x4d4553413d827a21ea09ac135014e172c40f81e7110628ac12c4135826a079c40f413586ee0de409a41e784fe026c00f802300220ddc084888d01e6079c55f83fd1a76198c565413d814e109c09e8808857303cc04d801f06f6357c69f86631599079e04d801f06f20dec6ac8d3d08aa198c6ae41b18e2a1c4a053c1e7036222a40538ac710e5029e1bb8faf145e094442b883f03c6029a098c09b09464032053c09b003e128c1bb837b1106029c3ae87290ed60b0c44d8637091e207c08781b30261079e05e8fae836b1bf433341b1803e06c41888873061e0ddc1bd82c1103e06cc04d84a3036a1df4394812f0262044c44280f3108906d604d836883633ebc04d83790192075200cc0190022018a0c6c6b50b55026e04d881e827b0ddc1bc841d026b3cf4441409b9f5e03240f38253013504361fe8dd2821728d400f40c18dee40c204dc30510e5011631c82de804f07fc711401f803e026c02285330a42187c060802706f20dec431868709ea0f6c085409b804e0de41bd809b10c61a1c1a184f6813f0fbc22a8ce28137026c4ea8749021a007c01380230022218c04f813d06860412085c37906f63b4c22a8edc8183030400f837906f63b1c09a845708a23b446ab810b1d9504d61bc837b08aa3b1a086c01f004e137426f84ed008a1d2442f834310590306013837906f62af404d89d5013f228c1e288828137079c0648a36808b027c27581b11065007e00f8893004e21741a188ab008a223c378801f1126009c42e882b06f60de43438887067a21cc04d8834808b20d445580450de6007c449837b06f2009c42e8687110e026c1a1882a813704e42738656808b007c449802710ba0dec1bc8687110e21cc1298805146e0d0c415808b13aa21f41e2841b19b1007e1bc801f00221a3c0868045026a026c439825306b2025c654409b804e217406088ab0dd6026c0868045026a275443e818d100a106c0508ff7106906361ab89d510fa0dec1bc8687110e139433a850104a220ec2da8c0c826b20ac34781b4821b1a3c09a40458a661484347861f06f60de4013885d0d0e221c272882b008a0cfc2f84027804e223204dc59d10690116290852f06f20ae2013c18d0a66148404d861f063e22ac0118019003e14bc294837706f20dec2ff84eb004e09f40868a73044e07e41928044821b299c37584a31896215c3f882f102190c9604d832509f90d66290852f0b55011676e8efb1d8639dc72c8e2d0bce035c1bf83810aba15fc02243258a4214bc1bc81771509009e0c684eb115617fc29985210136187c011801106f6009c19289f1020a3efa192c37706f60b040c688ab0bfe14cc290809b0c3e13f425884a3154205cc54f42b99dba0f8c2d58f0a836b05dc15c417b82f60c92013c37706f60b0444b88ab031a1bac33b85330a42026c30f835906f217fc44d8a671146009c21687771daa3af43dd84011562220c4ea88a8836313744f888a4831b026c45741578a0a063209ac1531505027e27884ed1125026e455809f11b604d43a484dd02ae06c40da837b0c52026c0f3c5210a5e0de439d41b58a661484297852904a621cc37981e7011e20e20d8c09f06f618a44184157813e0dec3148831013e1d2426e88db03320c7c0d88a6513fa055a0d8c1b503620d1c43941b580460dec04f862900220414446874909ba236c0cc831f094614cc290837706f2189454f903b082a055e404808b02ad06c604f874909ba236c09a88090a6614842978529155a20e209ec37906f63b4c22b8d5a818322ac1bb837b0181027e451809f036222ac379888d09be2754441813d0e6a1ecc2da8783107e06d451841b1911a137c5398873107e2754441840314b62b1a060c62d0c5e214204fca8b115216c44418a2b14ca0d6445588a30a0219e4533888d107e2ac440486cb0f7a137c04f84250b5a1f243d785d51fd60fa406081b1103d2a2e54588830b6329942d888a30e6b0d644558a670e6a22322d8c5b111512b3622a8d6695970ddc22a8d54957f0ddc1bc837b1ab2357c1fe8d4e8e7b14fc08a85590e791ee61bc837b0f72401433a8abe94b7275452d4a6786ee0dec316862f14cd225e2818501112d2a0e290852f06f216ac541418d8b6a0632563c25310112b161ab835d14e620fa55fc8a3157b1a1c4314ab18b6216cc4418a2b107d128e558889b0922128c553887a9463094440444a3892228c440f84a311552ac64468495103d2abe6e28e430452333a1b5c6ef06d52ab604481e68fab0674374410b856e042a3b3c2b706a5099e2a385e504ce1d9c3ea909c954718e416d47978f2e0eb41dc8ec08877140c280843a95430de4550486b954621aa553c37707812a8e1f083f719b5042e011801102152a8667c83e51db12a7e1bd8a25152735e422b8ef695170ddc1bc8f3c91b70de41bd88da950f12446944a858b5632a2541c09b195127561bb837913a929ce7d7824d10e529c629985210a5e14a441c4a6f859a07da39dc5a71951055e0d6888310c6207c446850501420d6409b8a6f0e76055a537c37706f604440898a6790ae0b0444d42b986f20ae2532c8ab0de222a2530c3e31d951d261bc837b0e91296e20d8882946f007c0088096946b12ac518c63718e128ae2e3837706f202e420a4a079df2115c6bd49fd86ee0de42dd841493eb3bcc22a8f0093e3)) (q (ReplayFast.packedGroup 6 0x8dc1b8825504ae0c0c161831f0682007c2018139035e167441242c380220bc411b837104ae14d40e6852303922c6418e834d06a618e43ff82e1034619c20abc2ad06e2055c17882371f3d055e178820b046e0ab41b8825504ae0c0c26f8157045608a40d7857f10c20d0400f813882af0ab426f8156835f204440588130682007c0d78825103613a43bd415785e2082c11b837104aa095c18181c70b6221841a0801f0272202c412881b102606bc274856f045a1dea09cc2f1046e0dc412a8257001e005c03183bf145e0c0c171849106ba07340e482c30c8e0c6c09c810f02260b8443f889f10da225431585b50dde1efc1b5413985e20d7429585590c5a21dc437882910ce105437581390356055a161c2e309220ddc2ac84f9058515660d98c7e8a57227c5dd886c86ef0444089889d061e214a156c4df002e071c007805d0192018c34c83bf06ee156417885350042180c10582d90a56007c22582ad10a914ae42682f310210b661788237039a072429581cb15460b646e781970dae0cdc432830b1021180e0e381c903961a322acc3ef19110ab617881cd038e07240e581e31b0e364c6c18d851b123634173820d041614fc2ac82ac89bf0bc429a81cd0042005c0e385230392072c007870b09be2c6435f805d0192018c34c84ab0c4a405c38b81e3101e210442c884f091a180c55747178a4614d431281c70392361c4d0848d102d1afe26f81c9039a1c2c00b800f00ba032434c86bf06ea1c5c38ac2f1038e072442a81e31b0e123439a46bf801e005c0e481c700ba032434c806309be073438582f1046e14d401081cb04ae0c0c34e81030f96342c6de8dab1b0e370433981e31f220f7455744df8392073438582f1046e005c0e3800f0d7e137c02e80c900c61a6439382570d3a1c52393c6bf09be0dd438b86bf09be1c9a39ac2f510411c9e1a283470a6a073401081c70a46003c39a46bf8392073438585350042005c0e38523001e1afc02e80c900c61a642558727068e0d1439ac61f20711c9e17881c703921c563e58d8703c6215235fc1c9039a1c2c178823705560dc412b831b12e61c32346cd8303fe369a339c1c7039632ba26fc1c9039a1c2c178823705560dc412b8b0b06350c0e26f80c9060610240e381c907da0fbc2198475992e07f46534453991a348a1abc0c904a6114c41b800f08ea06dc010835702f20aa4084435789ba100418186fd0d1a0d5c33986d90bb616544388ff911591a361818837002e003c0318475036e0bc401081c9069e0c3c1558973024221540f180c5062e00140d44453860620dc00b800f00c611d429a80210a6207240b0814302ce0514346825314260aac4b9844b08a6222c58a81fd1a45114e229886088eb003c00b8063036e0bc429a81cd0042071c0e482531546032406286990d3a048435f86cb0352059c0a2904102c2112c229847510ea2132229c2f1038e072c105888b1b42341c2298da48d970c5c5bc81ff16a51afe0e381c916aa00140ff80a48d3b18dc25589e288eb11d442d46998392072c34c869b840207ec65282291c111a660e481cb0d2e08a470081fd1c7d1a5e64e81fd19951a3e0cd87d48d0f07340e4876c82371bfc08d4679862e1a5a0b9c14702e5195e15b87de8ca7158c32945fd81ca17f20a4c117029118be3198e52816716fc059462980022cca300c001187117c60008c348bab00045ce45c180022f922d8c00116c915fe0008af48ad3000461d455d8002304a299c001185514be0008c408a5300045ff4521800230ba05ac011046e0bc405a44e799a640aa184c309174513962f68a9489bf0c0c41b81c703960324204892c86070bc418184df041620da26fc34310c10c0e1a482f1046e09541a1834b06920bac42382f110c221c444082f915de1d6c3ac87730ef20c0c1b486bf1fc9128e0578f2688eb07340e482e305da2a8c426442d80022f320bdc6770dde1a640bd8ff8882b19cc33a86771cf9100e28185011129100640e88708607207418143fd99da1b8a1f4c70b09610f160e681c90e160e041878ea0870307340e4870b15463a821bfc1ff040236521bdcd1b050636da189c23d06990bc6178883d04a20c4a178c83d0a620bc400e83d50a460c4c2d38379819232a21bbc377038e07245d981c703921d2a1bbc1c703922ecc0ff82011b150d666d78dbb050634421abc1cd039627a2192c8a1105e138c44542c38f3614d40108f9d105221a4409886d058621ba189c017001e0172178c0b90b8e09b2161c0f10aad007e0a7801e857317041254271836a19b431c831483cf1a7435f869a8307082c2d981830ba505ce1388336826b08fc12b413192561664497412f8cb2197c374410b82e601e47f740a788ca115c74d409b8dba1b44333406f8c6a15a202fca25150e2a4a011c2890c01007e0e681cb0d160cda00cc05f10450046538881f026a029c04d801f10920044189830f10e6215c0d98e6b0261004600f80190216226c281888d014e2ac409a8849158a207c2e5809b09461484297837706f6004430c85a5115e1bb42cc8e9d1d0611b422b87b90e4e04ba008c88d026a212440f80a70136128c011801106f612940378105068a21cc37a8474827b115430a4135903e04f409a827f0046004408482b9111904f625181350a42004413f8a711e3a07446ed4135827a) (ReplayFast.packedGroup 6 0x2cd2014c0a5007e310c559802903fe2f9a01fcfa70c8e010422a85e320de24c41e3803316cd00b601681a308d630b401681a3075e01045a78b4d171e310c5e78b350bca035424d906e805b300401680a500d63df428d8af703fa3d645b3402d814a01ac29f83bb010e00b401f80ed07061e2c3e181ff03fa069c7be851b17ce2d9c0ec82af052e310c5d48bce834f029403581fd16b6029403583bb0a7e00b404380ed070607fc5ef878b0f8600fc24880410da61b7c1578667181e192c5d48a1f052e2f220d1c5090346124a076c0ed089a117c5a787148347142454781a309221b4c36f80ed089a117c5a78b39056219ba0d1c0410a1228620cec0350192025e5168096832b05dc53f41238bba41ba07bc5070a163db2076c45f08ba2d1c2268b4d18a503562a3875e818f179415f81bf1e562daa051c5270c4901060208b770329010613f868d018e1f7c020873501ee048c5c58b1f01da191c052869916ce028c06a845915821c9c1d981150f0e1e2c3c4879f0f861c2479a84370c0e15dc23686ed0cea1a3427f85cd0b9e3032076cfa701d9048e02086d1032a09fc05281fd1646001207bc0ed02462b8c07b412381da2b8c5ad40f780822cac1498c0e81db09fc34680c70fbe15e436980410dbe199c091819504fe03b4587800481db1b4c02086df0cce02940fe8b8b16e2192c020819d0e0a2e2c22c81df16e101060ca827f0d1a031c5a781e90d72068c02081a701da029401480a308562db45b88457006214fc1c187870f121e44384873b16b63df428d852516ce03dc32385770b96173c1c48b8488570abc0ca40ed81da01040ca82af16a1069e0d383bb0149069e020868d018e06540f482af16e1068e34680c7177215e20cec42b169e2d3439a4195885e1b7c36986690cd614240d381a3032a067424984b117d510be33580a5005210bc0fe8b54885f19ac0768bc70bde09fc36f81a30052078416f8279001a417a076c76b01da19ac1458bf9050e2d542a8842e81db1dac076825f04fe068c36f8b770da200a40f082e116311dae2bc868d018e05d45fa466b8cd609fc401466b8cd61a34063876b0d7209fc28384f90af205dc146828315b62d442f781eb07f22e123b5c76b17160a4458f476b851a0a3c5a3466b85c61b7c369876d0cd23e9c17186df0eda1b4c3b5866b0a12124a3b6c68d1772031a3b5cc5d051e2dc23afc28b1c491d2e0938fb285d30ba4514474986920972001c03100051cee2358f408e6b141c28486d116121c1459c47278bc617945b68b8f16a115b62b68a8088e71e9c239471794aa09344f745dd8bba178c2f28f9517a10426005801b02111c5601f8afa8e0b314c1498b6c8da3048c5a38b1f05122c9a091c12317b60a1c5c546cb8d6e16a2346c68d07c21b2a346ca410d191b2e1f58c148d7f17ec01546998a7a15045c5468d8a0e142c7b683f507ee2c4a339c7050d9518ae155878e8c0717645fd456f9a0608a472f456d883e2a5a2afc035203d14de30d8613005514c612987ca8a572d0c3e0451781aa115c21b44e99912333c1448cb889bf0a4c69644ad9b3208b46db4461845a37f220ac20b0ebe3ff2201c9cb121612544e9405180aa0142200c1e502f10f1609f817887032d0c208805686ef1b1c02b8b1a86d31b743688668822703cc17d8495022615b41b4436b8abe389a008c0110fc1037e00880de832700440c9435d802212b20d0c011034104fe008813e86af004472d432580223aba181c0111d6d0b660088fda8587004428b42ad80221ed2055c01101550836008904c8407004450441e5802240820e9c0111fa106be0088fc482af00447bf413980223da208ec0111ecd040e0088f1a805f004408e402580220092015c0110a6d008e114802a804300bc2f28022801f0084007810881a7005c41b4071879e2c7200fcc831b2a08b46c1401785e2055c1058103002e0d04430401782ae01c4114801701a60bc411b837104aa095c1818351003e072419284f919f607f465140d385e208dc1b88f9e80e3005c1b881390206055c20082ab05520b8c178820b041a01c41e2887110aa0da40f1877d0e9e080a038c27f05e207340e381c91bda363c6d88d151be20794069853d0bca01c200bc10305e2055c1058139002e003c02e80c90d3206bc19c8860835f06bc16c887105da21520d7c2f1038e07246de81af1b0d040e00b800f03a6040c02e80c90d31074e178823706e2074c12a410385e2055c105810305b20ab440782ff10810ab617982e71019040e0078017038e017406481390a6236f43398103071219b41c0871482070bc40e381c91b0e078c6de8021001e0c0c08183811a16203c42080ef104d055e00b81c70396003c02e80c902ae074c34c86031b35074e178823706e20b0c12b83570639055e09c82f1039a071c0e481cb02ae360c6d38d991b46180c0f18d9b05520aac68383dd1b51055e09c800f002e017413f80630756032417881cb03a61a6415482ab055a078c0fe81571ca10ab60e681c9039638247028e0d0f2a347c6ff84610bca24c20d7c1e302af0f1442a413989be0bc411b81c703960ab41b8825704aa0c0c1618157019204e41a886f9025a176c35d81af06ba0dac0fe8d9f07de32121b5c1c903960fdc64d435d83960fdc65a41af838e07240e58e551c0e07f46d2413985e2))))) (q (q (q (ReplayFast.packedGroup 6 0x17961168e0316ee07fc71c457d84a2094c51786d50dfa1b3c4398ca90b2221dc4b2847110060c8428d843310fa070e5bb829d056632ac6678cb918f6070c2be85e490fb200c171887b909a1f2a43bc25104a61b3c37e83f310ed21e628d85270c3d21de6548591125a200c1908b77053a146c6e787cb10c121ce43a80cd018a10cc6548877040207f46668873194d21de0e78591045208040fe884f10e6382a43ac22f0456073c06680c51952164465a820103fa213c64d88739fce012c0f882cb0a4a010404083d490e333541168e4490df1644654486d9e260c72434c10306350fa614a83e890cf0c2c1828a5090cb0d4c1a882951075218e58181031039218671d8cc7045a3a5242fc6430961217684a894890b7293c2ac895090b332541168da690af087c364842e90ab33c46f382291c990a5e321811f05be0a5c38548339c7a3a941168cc88b1f163c1b1863d065a20ca429c2cf0081214624b881100ae1c2a2c7c363044210bc2c78830909f32c4427822d11dd213e644822b1955213614e8dce83db07b4012484b8d4a160c2d548458dfa1a942d08665108d1fc631b81208ebf047c0df46af8ebe1abc1478d66858b085c162454b80fe2b922a3c353108a0d420f4c361068207a22a2c5470a9615146fe4685866e1a143f8484988be35f23f2c7e51e8d1c4e1b0806b01b61c4a3c1c783085d02a6360878f20da02a402048478606199a31dc04d0df218ec0354845852a0cda420c3db19b920fe35b854d098a16920fccfd30cd218e40fc483d91a6104a31ec58f0c7920ee3458b4a90731d0c5eb83ad1b9520de01a80930a0d194e329847f07811b2600986c8906b1e3c614863d10670104418c2cf00d518ee1b583a70c76074a31ec32f044108f61b78f9c83d30d4c1a6823d0b3e18f40f4405580aa101c020482f99ea193467c455f8dfe157a416c51b1b9d20ae0db81788d4f1a9c33f8b91123d1ace35386b29053167c37c88278b421a94412c63d00d509ce1a7827313d9208618785370cd1207e02781f6851737146d5828b1a15207616f82e1052a0c7240dc09b079e14dc18a47bd9b861ef46a448178a6e199a409c6f7057d20462488f24901f03ec0fb480d837a0c6c16580408c57188c3158d688bd311942f4480b8bd2119c7df42e9940a0ba44a448098dae22642c187138d0a00aa31fc6930c7e00aa17bc92905ee27ea149c84b0526319c6f843558e260ee41aa480587760ebc6e547ff89261c1a3fbca551292125452c401180220da23f8c68900551fbe1b2836b1ee11f6e4ff87da81d703ac01784928fcf0dbc3f0c1a91f391ace359806a8fbf33243258cca8fab11942338eac8f93118c6a2423d869a0d4c3588699047918f6320863d00551efe0b084208b1b163403547bd850e399a3dcc23705e20c9c10d853705751ed632d866100d51ece6f683b11b911b2600d812081bf037c36447af8cf23e423d3c47f09691e6e23f806a8f2b077c0b481610e751e3e196807f16e51e0e19680408eff1a94358806a8ccb1974332806a890b1b44020405580aa12123bdc5ab0cf600aa3bcc3030cd11dde7978ca88edf1b5c060473d81021c722f2c4670bca1cf2218c54f08611db62b28a6e8ed71b5c36686688ecf07a47a584f48ebf1abc688473b824201020c6c54d03191cd618180ec8e4f3d942b281e91fa91c564f1866d0a9a0c0a382c13f00811ba606580c300811b7e08e86bc8da70d4c5d382ba89a70d7426946d181c20482364d07905751abe14682911bc5136636d84d88d33079413c4021987e2f2c5b18021166110765078a15083a2872341c6830d32335c1148e468d3308ac1178cac87b316341ec44cf899e1a3a149c84b05260a1c73a468d8d1a0a341408d308d1b34fc1438e608d07322c6e6822d1b3919d66d28c93045a37d2338c14b028e0092242c485203119ae04083d6847316cc11c45ff836e06fa01fc4ef007d079e2ff84ef03cd02d605a824a8c4308fc2c8405380a6013c020460783323dac78b85bf0825145e2f185168c0b03340204603866601022fbc419138917ae2a38fde8bd317a422884631ae117a65de8d7c8bbb02e4796457980fe01022afc6390edd142e28589bf0b2e270a29fc2931b59142e2cd859d14f903e62a681eb0d5617a42f584ff0b4902ae31b84ab0cdd0146321811f01f21fdc01280ab02960102002c00500a11426002901e8a0f00142af436b800a0daa200c005080113fe0028602825f001409744cb800a1812262c00510f111b600284ca88d700143644459800a1aba210c005084110de0029022885f0014262442b800a1a0a094c005025106160028184878f001482543b3800a18821b7c00506dd0e260028bec857f00144f041e9800a19c20f2c0050bed071600281c483bf00143bf41bf800a41020d4c005208d069e00281e4834700146b74157800a3cea091c0050fcd03ee0028fa081ef00143f740ed800a055a06dc0051ea903560028f30814b001406d406b800a1ba2020c005035100fe3758c46805b1adc3b340298822406a002c0a500520fbc1ed803f15e600b42888004805b00a41ed83ed007e30940fe8ae1005900fe01483ef07da290407b8b12805b00a41ed83ed0a0e142c5c28a2116c100a601680fb005100b60168c30805300b461880411f4e191c0148c2d169e2d345c78c430246) (q (ReplayFast.packedGroup 6 0x2cc2205c051003a1bf400b909f1faa102433483c3056e102c00344b9803a1bf402885d7057e094458186c1047603140668017213e1654370863711a628bc38e857b0bfa27e42e582a90cba1ed42ad84b91f3a2f0c02f8a6914da29340ee8a628b97014400e86fd1606175c15f88d3145e1c742e586590ab624cc0ea45cb802e014400e86fd04a22c0c360909f0bae0afc06680c504761b8431b857b0bfa27e415d803702c204122bdc1570e75005e028801d0d4a005c1b1863909fd005e02886bb0b4200742cf86b70dfa175c00b8779062a0aa442285238a46001a2bbc3890c3d156e75c87968a470fdc1f78c32803b01442ec8251003a416c7f3851b109603ea21fc48d087e0be4180894c83d33d2c1a84055876e3d1200ec05500b6016406280cd00a2094c0f4836301a6037c10b8523003914c61b184c7106214c2291c0810082047c25885228a630d8c263806b05aa0cdc849863a8a4701440418fd500b203241e083a9079a13d424984758e5a393c8178cf2842f0d8c06f802502061104020401d83d20d8c02a805b00b2031406480cd00a217642eb825304a2007406f83ff0b0e20d40ea80c904a60f7402a805900a207a400e80df0bb20944062805b07fe3fec2eb80cd0e8e15341b18587106a2fa410b8201089f07ec7184217889e0cfc10b82ba889f0a3c21fca1f06160c1c49143dd887e27220f4c05500a2175c129831b0a6207a41ee85850b56113c38e86e7145e0efc3ff444f8192033402a8059015214c4129831b00a207a41ee85850b56153455785390756172c23a83bf0e0e11743a687370c9600cc82787890e1215dc0e8844e88eb0f7406480cd00aa14c4129831b00a203142ec85d7145e0f0451080810a461b2423a452398aa148c263829b07ee152634b8c888a471e6c3f4447598aa0102220c13f028e0d421ffc085027e052c1a840a984a218f405441e98a62094c18d805500b6016406280c9019a01442eb859f0d761a9405481e90dce083c517839707fe0f5c00b81d3004a0684220810687ff1b2404083ff0af507a618d81e887ff2fbc1f58be283d317642eb81e90e3a07520f4c6bb0b42006c00e8475144202047e783ff078a07a41a690791a4d0ffe1ff834b202d11d600e801b010a066c09f814b069a10ac10b8d26815301442ec85d704a23b1483680a90d8201ac32986c880ab0144581870d0192094c2ad8009006e015406f8fd508ea0c7414a870b13ee28bc38e852284cb09941d683b907b63ad2132c5491a9a19ac13287650ec21c8c3e787b120e2023c2ba8cea88eb0144386855b001200dc02a80df1faa0d8c58180c5019203341298b1b13ee28bc38e864108ea13fc425849d096e33b4383447586c60b5423a80408c830144581870d0ab6002401b805501be3f5458d89f7145e1c74064852281bf0d8c2ec85d70b3e209a02ac05104a22c0c360823b019a17642eb82530636037c02a8a2f0e3a0f7202ac0511faa2aac107858507ae16ac28f854d0c7609f42fe836100aa3d2a31dc2bb10760d3a06fc53104a60c6c0288b030e1a03242eb86b70b3e1aec35281d50e3a0f5c51782eb0c76066c1b0810701be0d322adc05116061c3406480cd04a6018c0268049145e1c741ee836310c6156c0ab86410c86074c23a85228dab10fc647466b997608a471a452390a212d4392447586520d440b384b7102221aa1eec0c904a60c6c29881d485b316f43c6429785b200940d482ac83870d8402040eb8daa1b942ed40518192070c07586fd1046176c2dc85b70dfa09445a18253019a01344538f4d00b60efc055897300a2148c3e682ab16310146372853700a2206a075c253052e03ac1c8c2a7063903ae14b80eb038e09440e18b4304a6257c3e582db06ff0a74401429781d6070c129829706360c7415e837f110231b41ee8c91077e12d21bfc253052e0c740e3825103862d0c789429781d609440e18b43110231b41bf884e838f1b3c1c840eb88ea071c0e180cd018a013419080390a36147414b871b0752176c10786d501d60104090c1a10cd503ae0e1804d052e1c6c2ed86cf08ea0c8428d847100722e341df872111020314066825101d62ddc426880281d7065c0e1871b0bb61b540e38253063614c436486d10242108441981c501d50a5e23a83210a36070c026847100722e341df8721100609445a18253052e0c6c29889c68afb14941d4426b86a20d4c135833688eb220444141c38192070c128857d0bb616e436e825308ea11c443982e30cd221f223ac1c304a215f42ed878d110224b463683ef08e917961008c968387070c128857d0bb61e342dc86dd04a621d4238887b0bc9070e0e1857d0bb6220443f888387da24b2440c25110dd21fe238887b96ee0da2430c22b045e32d20e1c25104a615f42ed85b910ea2ddc36e886f10f6200c238886110fe08b40e18cca90ff0fcc655487b90f6200a43ac251145e15f42ed86e510e921de2498c9090eb21d44b2457d819215f21eec2a305520a5443b887f0452340c64083dd197d21fe71b8e5f07ba34aa43bcd1b1bfa0f746db48639112218a438c67106a11fee44487fa8afb09441298a2f0d9e1b5437e857d10e20c8428d887d10e72ddc4af487190e6325c1f78de08afb09441298a2f0daa1bf436788730afa2594190851b1fce1796654859110e2179443e8b771985) (ReplayFast.packedGroup 6 0x74a071c00704a60d2c18e80e30cba001c1a58b1906c6048c06980df0cc60bac07f8e4b02ee13cc1e88ca881c7001c1a580d31632036e31c846f0c5e1a8430b81af102500864d8890b01c6269a003c0211606031406480cd04a60944003835306a20a541b080db0636085c2598643023e1c2c576878316861e343938865145e0f4c27e891e81b7094c003835106c20d4c1558b7d004208ec58180c5019203345bb801704a21bf4187905906b6197406d81450446077443284fd145e2ff43f689cb09fa175c235813c828b1bf4129835106c208ec58180c5019203342bd814f066213ec1f48a2f07a613fc48f4007818a0324066802104a6094410b8007063a0c6c14a8363096a047c385804116863f9c3038fd51951001e06280cd04a606c40ad8217036219743238253167e1244010823b018a03240668b7705c6005c1548295000e077407581970c0e05142478449213e32a2075c0eb0081077632e86fd114e11f42ed86650082131425c85aa8363085c32e86fd04a62cfc248802104762c0c06280c9019a2ddc171801701a609441f48a2f08120d8c187834f028606fc06d81a7021e0b1c11183d5107632a42ca81dd135a06c44cc41dd8ab20772204c0210dfa0fa4517801704a60b8c1288b1902430cfc09043e9809a229c1d38fd50bb5085e01082e304a609441f4831d06360a5410b8017055a125c00b825304a22d0c46f80eb10390fa60108b0306b7032437e835b078d0f3626384f4878f176c4118d6a86b7008400b85d71faa02a458589f7055b156c4de4121932a27142da8120842f14ac38541dd9222240c0ee890883c7005c0c041b59362242c4e9899f1396044e0d981128243276c4d8899513a6269c4d586ef03c60d6a075c10f042d008601080eb1632094c1a780ff06a6050c1b081b704a203240628041058e21bc4fc40eb81a6008415382ab052a0334062805900b603ac09081b4852f0204012412184a60c6c1b180c501920334069825107d23f9c165852500821e0c220812107fe009210bc3cd136106d60108253002e034c15382ab052a0334062805900b603ac18d80c905520eac12883c116861c2c0c0843d077a313c29f8dee81d71bf4187897301d6176c2a98297055a1b243f483c68043094c010834f06a606dc2ec85d701a6094406480c500b2016c18e81bf16320b1c10b858f057e20ec0da83fe879b156448541b58bb2034c7ea8a21101204461df8a2e80430aac15485d90bae016c02c80c5019203345bb825304a2005c2048111077e28bc010831b06c6085c2c783ff0b0a288409088650fd214c44154021852a0aac1548b770c8e12ac0038665036a212a003c00707de172c01041b5861e12447ea8fe705560aa41718665097215ec02081a9021e102c4d189af187a264a088c2511faa3f9c84f8409052a0aac15485d90bae016c02c80c50192033412980170782044418d82170b1e1c2c00d83ff04d20f34225805f1395044620482ab0552016c02c80c5019a0b8c1298017036a25cc18786e10f32083c2c281210af606a402f8403022226ba028c867128e0c1c4aa4017802e2b8402844d98336136230fc197010a040a2fec44700bd15de2d0859f0bb20c0c3bc869f09fd151e2c38b0c8a730d8c08180250082039417045178b0a1c7409084858d92010220bc54d0aed09961e08799098a205a0efc3db19bd05ee31c84c51041005e129801682b70d3c3af8b18827b348c6f281fd162904a652a81119466077c088895c81c704442ac40a98a9a056c07140178192005a016c27913f10076425812e802f03140668051002e00b4094801d20da187a00ec02d00a2175c00e80a90a9a038e42587b48153014400e86fd002e10242eb80cd018a0994016812900b601640548353069e2c641e286390ecd02a6132801d12e6014437e80171faa0334062802d02520b8c02c82511fce0c3c054817b0dae212c33384b909220efc020857b145e043c36480e30e3a102c09e86d514aa348c0fe8d131ddd04f652a8d231a1e07f409e8854881715640ef8d231232078c49b417b84ca0164066802d003a0c3c054829512e6014400b84090bae0314094805b04a2199427f83c10f32083c0bd8081088200920bdc595008215ec2a3833701c620ac02f84dd02f50ade52a81df8ab225720bdca55148e27bc54d820b02f504a6154905d025100b6132805b00b2031406680510bae005c84f8fd50812007437e869d005a077c2a683c31096083c1d483c10ce604ba0efc01d0d3a014400b909f0dfa19a43b586e10c7202a40ef82bb13f1077e2fe8484805b427c7ea8409081615341e182b7005a195c3a383ff20ba05840ef8400881719a437086390f7e0c7e052810484cb03140668051002e3f5400e86fd04a210242ca8b0304761b0420586d70db6212c2c185390a9a19a433382e3092212e4020810f164a28bc38e8517034e0b1c15e8821069e0c7c3458265082e07441ee44179422283450581dd140109960d8874104ca105c49385591405099641c8d4d08ce099228bc041021e1244171823b0c8e2c6413f8295055215ec23c84690c76216c41c87411a9a19ac23390710f9e1f4c3cf87230a2e1ec40478ce48c773f0c2ac8ea689730cc41a881451f0d102e028825116061b0400b84b909fe417420582a90c3f001c1f78bc104522d8a2e5cc3f08ce))) (q (q (ReplayFast.packedGroup 6 0x7a618e82ab03d109ae2148fd508221e020f4c00704aa013402e803508020c6c1df868903d21a2c249835b0b7a034c06f835109fa3f5484f8f710f023e74125841120a60e920f4c689000e09542de804d00ba00d403e831b077e0914406876d047e19cc1358d69092610441ad85d90efe07a4214426b800e06f41ca8f3903c61b3437c826b07a6074a344c00704aa16f4026807d063a1a243458697033e0cfc014c24b1f0200a42be82248d2f0c7418d8295103a0cfc82881c71ee21a4e5b98e0e8d170c6c321886c8d13001c12a85bd009a017401a8fc108020c7413f831b077e0eac122876d059608fc0b386891ad2124c208835b08eb1764236805f0e5a11d41318dea8d130134003805d006a0efc1ca8f390d120d6c3fe88e282cf05bc0b380408d13001c12a85bd080201f42ec871d09fe11ac26181d28ce71db435984fc8b7f103c07385bf097d025e01a80968a7318e429c466f82da059402041a5834a2d0a17bc2f7143d19ae18582f3135109a607082688ccf120c23c83c08817102c2d446579e720efc160465385e628fa2f4c5e91015192e40287b28c83036c7f3463f8d5a03da2d2c9c10ae226fa278cd471b820a1c73244c58a9a131434f85a4899f13c454b406f83de01ba0f1c4cf03c5070e4cc830511f1039607280e1038609da31dc2e712750be617f82f911fd02460488c8e8b1b1bdc33445898b121632309c7e30ed10d8e33086630c720d8c4c087b5071211b479c877113ee0b8428d8b5d0d02189a2ffc78d01cd111626084448bf33e1c015452b8a563b322e1c9e513ee170c25145cb8d4213aa2dbc2bf101d0766317820303b116d636e84a30f31169e24a8a188b2b0bfc4ae458f86c618e426245778b521bdc205866689ef13dc2c8454786c62092298d03f0eed14ae1f28cea8a47327c1f28e1a873b18e4106438f873a0e3a28bc5a3060a3c8a27dcdbf0fed13de81f8f2e89e3259c24a8aa489db35d42338f0489d71b5c366866689a7114477b425384a6289c179895c83b31bdc0ec447d8a3e1692225ceff07623afa220c41f148510f616184128817153435484c50b4d10267c480da880300347d44271825a1dfa00ec6fd06c612f431c82bf061e007413840c78522031a019c033209d0fce2d0859f01a600aa06dc1e101b5027e1ed809e87e313cc70a420d82b20832135cd0504d50fa62088b42878f1c3c74443bd89d626321bcc25113090d6e1de8cf707de3b92198c33107da1f62198ce8d07b63a52176c45b06610ab617682ac8663117442443258d5e415a18bc31712920bfc502431785f20c14494431383a63b2c1f28ce883a70fac0e942ed87d60bb217dc85d060a0c2c52f42ef8bf22eb440042ed9d2a0fd474842e98922410a172c2e905da24a4172893685db0bbc17d89fa85d70f8c74542ad9d560fb4748426981ca0102129c30505da24d2128c4ed09e22a6a10bc72d19e60fbc770420f86de134a0f9c07f044d078e0d4846a83a70fbc420411d8b421be40e9811d0d25077631f806a83b30c0c423869f00d506fe04083d280a7014c7b241b586560a541d941b186a617fc1a7417b86a60d3c4fc82c7037d05360db80c500b2016c382402d8de61bbc4ef401d898a153434f85aa802f0c4c1a94007803a200c064801704a600b40d7800701a609440a686f902f6037c2ed878d0a922ecc1f987d682f706bc82c854917660fcc1f8829b0d761f5a0a6c007003a200c33980c9019a005c129802d035e09441a9834f0286055c52e85d70e4e05162a4812187de2eca016c121000e00740a28673160608ec01680070dfa18e433480d3029a176c4118f2106f1053606f909f098a15347ea802a805b0324066825304a2051433986fd01a60f1c2a38577213e0d4c1a7802d02861a243b5818d0801051637e847103b20da47c54121800e007434e8144803b007400b8253035e048400b8007003a31d425b8e8f00aa26f2090c251000e04840a68ae106420a740e3882c829b016c02c80c5019a048400e800701a605ec1df814c835f06bc4da8305121d06be183830b11fd05361b184b11e8e190c08f82c1041a01040a68fca82f709440c483c103c62d0c1fe415b827e21c2090c121003a094c3e5801709220082090c01d000e094482c801704a61f2c62c870706421b8a07dc0371711007606980070dfa03fc2ed8121003a0d8c7ea817a803b034c00386fd01fe176c09080fb02b606bc4588471003906be00380d30dfa03fc2ed812101f612bc0ad401d8ce600720adc6fd002e034c07f85db0cde1c5431a86370b0a083c13482ac82430c9431a80c081f7005c12980fb022336fc4d840fb800e1bf406980ff01f6176a07fc5b70b7214dc1b440fb802e094c00380fb02221a74069825102420d441b080fe803b186c00e40ff819a0324062805900b6145c0ea40fb8d3a1bf4069866d079e278c30985db0c6a0f0c107878081c707840f980db862e03ea003c0db01c6001c37c80d304a62cfc07f834d16320c7434080df057e1af4411815b0956047c1b084f7029e1ba46548b031e41056e07f8145802e094c0da40ff84a6001c37c80d3025a051407f831a828b0a9c1548007025a1be406985db0d76148c09ec5d70b3e1adc42240db84a6001c37c80d301b60c7418d812d01ff037c2ed40db81a6036c58c812d0df241f431785db0c6a) (ReplayFast.packedGroup 6 0x4f407683510552007403280cd018a032458182e313ca1d440da8843065a1994020810f0906017c4e58a6b056e0edc1dd81e883a704f4076801d00ca001c12b80c90a6206d643284f9027503b6187801d00ca001c12b80c5067e06d43118e1116062aac82480ec836b0074032800704ae032481f853101db019406280c9160603b41ea8ca8827b0c3c00e8065000e095c0628b03012e04b437b83410d4a2dcc07b824a812f00740328083800e16a2037c24b10ca1e12010c52d08f90076010801d054501b66f78d77050e39ca00ec021003a198c1e0402180de008418e806d01061bf4132406d803a0084037807d010601b412a903f0e3901b618e8315012e18e427f85d70dfa100403e80d3027a06d4421834f107613d404f402180de007401081d30636195c136809704aa40fc03e8ca900da04ee09d87ec84db074c18d806f0042190c200807d0106175c27f8255108609b414bc0350a2202d2136c02103a60c6c321808309fe195c03784010bb2175c235846d0986027a135c4251fe5074e010806f12e60972094c76311a1027e0e98d5306250086010801d09620f02010c06f01a6020c37e8021027a0992010c0830dfa0c3c037840100fa0074171825504ca3f5484f903f0b7a1c741e08fa51f3a199424882a9012e01f442183dd004214ac0fe8522804304a469181fd0042027c42a41df956e239420f8a8c81d72aa424a896a81070974037c01d000e0314066805900b601bc0ef80eb063a0c54069808304ae40fc135804105960b1c12582b904da1b64670834f069a13cc725426d907605cc1e886d901cd020e04181350a7105ce19b8173052d03ae0ef805b00b20334062826d063603ac08f865701a601040d4829681d709b40ef806f00b6016406680c50192001c00e82e304ae08dc81f82f109263cbc1358041021e03ac166892c84db077c00e826d09560f02138c637025a1bdc1ab806a84db001c12b903f061e016c02c80cd018a08dc1788f2f04d603b402086c907a909ae0d081be83d3377c675822f1dd9077e064806f1951053e20c8a1481db14947d282b880df01bc00380ed063a0d2c2d440ed80de016402d800704ae08dc178813f019a031406480ed086e053657385a881db0074037800704ae08dc178814d078212ac248810f019a031417182a906960c3c6eb8e6f1f4a06a422982b680df016c06680c5000e007412b806f048603b41e086650d4a0cbc1a840ed8f1e010411b82f1063621a406f821906a101be003825700b6016406680c5078201bc18d831d052a053c11b82f106a2056c19b804101371b64165824a80df001c32e806f04e216a2037c31506a60d343bf86a50382077a014c06f01d900760f480290136198400e826584aa3dec12e41e98052026c1df804d018a033402d826b062a07a408f8f390d0e01040d481a10c2507a6135831500b6031404d8029077e013416781c503d209b43da814d0206172c1658264859f09ac18a802900b60334062809b009a07140f4826d059e092c29c821906990b3e0f4826d0cc2196c1658d69008210440d080810b120f5a135c2ab0135071600382568137007401483bf0f4a097401483bf09d6026c0e2831510260134062805b142609ac0a682cb04ca040a135c3bf005213ac04d81c5062a204c1a941df9b8e0b1c1948040838b0efc014801d0f4a0974014830f0c460efc275809b003a154c3d2804d01920314066805b04ae092c136829503be056c02081c5090600bc31b839b043a1afa0e2c3bf013601342a9824b03be071419f847483bf11bc31786351f6e16d20e2c04d077e016c04d824b04da13ac2a9815b06a2077c0e2821b060617ec01583970eed077e00d857b010232a2054c3ef03bd007601483bf009a007400380a904ad09960038257069e06c410c811f0792092a054c0070b5215dc36e85b50eda18e42c285551f020d0458c401d809a09742eb80290dfa034c09e8255080201f41df909f1faa00740548b191f4a13ac4b982650fde09ac20883cb04963e042a5833f1f3a13f426b4091970e02420f4c5c71e9906f61d28410805306f4014825d00b603140648257063a0c6c1df804d052a07a438583c904960b3c1a084759f0232a2167c25d018a095c18d831d052a1c2c11b82f1019a0b8c0ad8041021e040c1678df6879334347a642cf8496020c24984a3059b3c8c2ac85a283d306f40148257046e0bc412e805b019a0314064831b077e0134165804103420b341ca81e8859b124c1ad41e9837e32a20dec02904ae097406680c5063a0c6c2d4814f825a037e3bf82cf059a01043c7824a8053001c12a85bd03d2013402e803501be176c37c802909fa1fb2014c0df038e0c7414a800704aa16f40f4804d00ba00d403e831b067e06f40a782e1033e00a20a7c2450596053a0dec255023e1c2c122814f82ce1fb206fc00704aa16f403e80d306360efc2ec80df1faa0f240de835108ea09ac7b88f4b029e214a23ac31b000e034c06f83510bb20c7414a82550b7a190c38584ff0e26091425c880c87930c6c00380d301be3f5418e8295054609542de81e9009a017401a8fc1080201f413f83bf07560cfc5b983c90f023dc4208824b09261db4165816708e90f2619f8b73046e0e5408f870b0e3a09140b38d5319d237746b08ecb1c920f2477544299086092a119c08f0465)) (q (ReplayFast.packedGroup 6 0x8bc6dd44d9800e145a0acc15905b617bc01544619086118226ac84f18b1134e63c8c81045631da25cc84f097235241fc8c7a89930fd453044b992e2239a086c10d1b9501fe385811f00fe010223cc4790fc1128e1a48096894317f415d43a79bda173c6f7435986d60e9a040c08106b21a3a204c409057511ee5fb81fb1071007e427848903fe080400f406f80de0eea1fdc47b1e8d0d6626883d686671ac4352877f048e0fea051c51b014501fe03f8333134a04f2196c68d06b10ca634183af19210bbe2d2857505dd06fe26481be83db087c11080130af9051e1a6832d028e052c19481ed1c1d126e36b86cd09891216242829a892b0dc404b448b891637e42a18dfa8917150429e853b1bf9053e0a78a1c8907122c2418ab4891715d42b88a74891331b4244885884671674119448990c231b2243c5f713ad12166f981fb1c55120e2b98a7688fb08ac65b4187830e02fa1b0c3610d31077604d81dc88830dc400e429986de0a6221ec68d1a220a0c6d74227888229220f9c2d1008101ee11381f300f612121f4c8d708362a021eec1ff1bbd0e7637886ed132102a60ea83dd073a0804054439d83aa0f74100852a872f0e5c21e41939726064a187c30f073908762c183e8816302c410e43ff80260ffa23ac45f0e9511be17187da88db15b446b446b894a0e8c0ff8d2288c3074c035445b9e8e12c216ec33705b9115604588be837b06f405c44439f96110c224870b048a06a2226c08d116910ae460842513ad0be617c8a1688533b9c7ee864f0ca23bba213c26904e905060a08084841f149c26c820e881f103c50740b788222d0c05b442382be05e220fc16902c2055a20cc00d15d1078e23c847703c5103e50e8427118d0d861b0827486bb06841ae440d8ac617ca0c9c0d3012a064a0b1c163001102de207840d016e158220bc8b312b2107c4b3426b84d6235420c88e087f70fec035440984d210aa0b5ce9f1441058e0b5816300810fee06d85c887d31a8c2fa88ca83eb188c0fa854687b3010419a813c87a310247b243cb8796118c22d84d2879727d422e844d1df50f264c488b9083e260a072c0e504f10eee81f862301710ed650b85a7125103b60768a1c874b047c32181e305810e8e30a846708aa35b21d0c00d003640040ed435d86ba136a1cdc64f0ca234021b1c07b0af10d6e21188c086af0fbc76f84571ac90bae7af82ea86ab1a8409740ff81a603fc58e43538faa1f246a54337833e187a17bc6d10c050bae17b83f505d50bde75583e11d1903ee07d82f686372da44ae830b14ad0c568438a6a86273b9467383fb1dc10be650f84a112510bbe2b989dc85c3023c04688b6859f41ec19c8f4e80a7036c02942b7a0d2332a02bc057056d0b3604d841685971c0441142c786ea18f4035421d843a092a0f1c1e300810b16335890f05ea23ea15bcb1b07420e8c2b182de8173171c05c425b84b629da155c30b14ed02e605c824a855308fc04b83390769096e185825a854708fc26a429980d60dac322400980122be214ac09704ba02b4125426d993211846d4424982e200ee04d803a81970dd41b9863d173639c4124806b05ae1e0a061c26904f900ee01d82c5020a030c06580a484b70bd449b42579572126c55442558c1e143c304422587d235a210dc24f168507ae3ef8cce83d304d442741d9804207aa0e9c2431e2907162468955060224920e1cf390c46121c24485651731026e1af809a836b1234487830111f105ee37f817a83630bfc17388fa82f71bf412e413d84d209ea080c2f9038503ee24683010c7503b621288c6803b2ddc00e40dfa07e096a00ec01d01370d9404bc1c504a900a631c802880df3e04208401d80de0a8c037801d00ca032404b84b7093a0d6c00e8065063a04b418d800704ae033406280de812f01bc18d801d00ca001c06680c5012e237c09e809b01da047c24580410e06078a076c065000e032424b89f71bae0d6a04dc01d00de12da04bc01d00ca01bc18d80c9096e12743e0855b14d60d6c18e831b00ca001c12b80c504762c0c38680211f3a017c01b8299148a03ec434833f0d2501be00e8065000e095c062823b16061c340378661012e0c5480b809b027a1ed41c480ed0a3614940f7862704961a0411240ed809a0e9c555811f06c6104204dc6630cc2026c32d87c10ab6426453581010a16184430b8029840600a204dc54d0b1e076407c4097855601be00e823b00de0c54032800704ae03140648b030e1a025c04d80ed009a04f4409867b0cfa19fc340844904f608947c2824b0e6a0e9c1658afd0ed103b681f8d6b0d4e204a04dc097003a08ec0379017062a01940038257019a03140648b03013604f407683530362210c08f82c70f5219942e1844500be29ac1aa8a1681db0c5412582cb0361026e29881b1013605ea04bc06f062a18e400e8065000e095c06680c5012e03b43bf813d9a1a1d42076c6f70c7211bc257811f0582010417781e3048e0b82037c30f003a01940038257018a2c0c037812d0dee03b44698623085201aa076c06f003a0194096813d000e095c06280c9160640fc29886f7061e092c025876d01ee1acc33f83d9013d01be09e8295061e0074032800704ae0334062823b16061c34076835103a6234c31181b5082201bc421832d043615ec02085530fea120c35f41b583a6) (ReplayFast.packedGroup 6 0x16c02c824d06be03340628007016202cc21b84e501f201ea059c4bd126d01ee171835f0dfe09fc2ca88030162034c055865901660354293852d0a3e056403d801f036102ce17f827f06be0b8c19e86710d56010408080b30219040617181b10d92088c00f40d584fe0b8c09e8aa30362215c00f40b1815619a421b86330fc2114a03fc2e3007e021437f80ab00b60164126835f019a031403f895d01aa0d1418f80b120ce076c0fc846b0a3e1f82058c0cd01920214126803f00b60b8c37f80ab01aa0ce408080c506be0d1418f807f022e044482c82bd0161045e37f835f06d2157c204411185422a8c42b810d803e242a080c05b018a0334042835f007e03541a2831f068e01fc4ae80d305c61bfc0558059049a001c5708dd700423f9c3f080f90cda258c1e1835d16ae13e414d40f988d6196441f40d5925201fe042803f0dfe0b8c02c80c9049a0d7c062800705e602c440189fb133e157c25e863901660efc41f807e8163021401f86ff019209341af8007068e0ce41a280b10abe18e441f84fd027502c651d89a71472279c0588a22819702441008432816718e424f832f064e046a03fc007003e24b40e08413029d00fe064808506be0334062805b020200fc1a38349100606d407d80d5067a09341af800700fe0c04489892b124216cc3788571041602cc11c875d0eb21d3c3e282050ba608bc65a80cb194902ce17181e103f62c6c6ef8da70b221b140f6810d124d01fe1af800712da247450f88f3128a074409b820b016607840ff8ddf1b4e1644362895b021a01fc0f640b38416074417182390eba1d6c3a787550ee6081411883230b9e097c21e403f8202021401f800712da093448e80c9121e25bc05889450672200c50f81d1067623cc487896f000e25b42cc85a9165d02c637680f8807f04044b586eb06020404042824d000e00fc19c833b036a244c495813111d216cc2b885d30f8e1f440f3895c807f1bac0698101010a09341af82e3019a031402c805b000e04441a280b1058a25d447e88f7121a045c33b85b30ae2009430080b3120e18b480287eb007e2572059c085049a0d7c17180cd03120efc05940b1810a093400380b1123623c4096894281631bac042824d0b3215c4058891511d616cc2e987c70fa2079c4a040b18c02021412680b1123104461808007036a244c49589210ae21804058c5990de216cc33b80b10c92060a080c30b091a02141a38ab9000e0214126810102220d1c09c89d90356166437681531316023c7f6413993ba27cc55d812d9ffa082c3ba87570465044624681110109045e00d8149022e10e410686cf07a104060428101091a0ce41a2897c82230ce45254101810a1234080834512e904062468347049a0d14003898f12ee23d41ce80f9841619dc2cc8183040207fc11885150471030613787e9088502d63f48fca8167300c1fd4085810a0bea058c6770de240143e287eb0ba6193434a408585c603340628059000e034c04d8097010a1bdc01480ab05ca030409686330aea09c414a826905ee09f2042c0d3016603240628007010a02c428d8527072e375c3bb408580b6016406280cd01a6021404b80b3048602d404d82e320ce076c336851f09561f8407c8363053a2a8a07cc2e3004a0c3c052846b04a502c602d8059018a03340698085012e02cc12180b501360b8c0588025061e029413482bb10861ee41a8812f027213ec67640b180b6016406280cd01a6021404b80b3048602d404d82e3016214dc33684ab06c62a8c223829f08a6052a05ac09701a60b9429c80b5069d02ce04280d3012e026c17180c9018a001c14a82b90b8a0da4238853701f2007c0804085812e01640648007026a02140888fcd03ee0eec6eb84d9125902160698007026a025c04d82e3019a031402c805b030a07bc0128085028202cc1b686568167016c0698059019a03141718185004a0d3c29b80b30c720ea4069809b00b6032406283c10cbe16241ff414185c6034c0038135012e02141a7827f00b6016406680c5030a009415e80c90382191c33683bf095640fc041813b09fa04fc0a081a3088a05cc0ba82ba82e7073c00384d91eee099a0a5c95d060a2952042c05b01a6016406680c505c60614012809703de001c09a80c90382052c0d1808502e61a143b5861b062d15d606982e30dee00a42db876f05c90db608f87e90fc5099e7368ef104ce0db21d0c2a116b900a631c858d102a184430b83bf005109c604d80cd018a016402d8007025a1864138829506c6009405282bb06820e821b6cedf15c237621b1c6c906c508562f18214840f06cc37a8573040e0db21e7cf93079e16da2b6c6b5031a427c7ea8581211208662a68219025d1586555855a8253238c18381288433160c3bd40b58036002c10c80b48a13119c2f5403d9cf200f46dc8441040239a20b6c4950575024e31c858c807b2b8473d803d07f2330201ec0c9013200f40498bd902da14222acc0c50c091556380831c8aa72c6c5a186c68a7b0c7429e4547887e150e24e8f828a7b10fc29dc49309621c1a295c423214609ea25dc5250a3a405436f41798976152c0bc448588f20102160c05705810a6e14d85af0909054619c81508a471cac328864f1bf5145e6a18d791aea19b4842450f9e92414c81944f3857e1fc2275c00700c90db6182836c89b7)))) (q (q (q (ReplayFast.packedGroup 6 0x8ce1ee8d8a846308c40fd82011c5d040e08181fb04023292118cdf903fe3652081cc9503fe320a065c0cb14b9026e04d810280b7026c02d42238136107a110c09b0ab1086604d856c841b026c10c420b81360f3a102c09b08c107e604d835883ef026c21341f581360a620f9c09b1051078e04d81e282c7026c0b141f181360e920f7c09b047904f604d813c82cf026c0b341ed8136126a0f3c09b0cdd079604d857683b7026c2c441cb813616da0e4c09b0815047604d811c8387026c3bf41c1813615ea0d5c09b106d06a604d8794834f026c40741a381361ed20cdc09b0dd1001604d80048333026c283418981360daa0c3c09b09fd04be04d812e830b026c2654183813610820bcc09b085d05ce04d83b282db026c1b7415d81360e220adc09b03c9055e04d81568247026c09140a581360292035c09b00d5010604d804082b3091c3c6415181361f9a072c56b01c9053e04d848480a71194029414b851e02120a3c9b71372155c4dd4141806e3c7a09fc3250e8a0cb209cc45d08be021207cc0f91d9e0f847744133a07e025a029c4630109009604d823f0c7a025c1b98375004a014a095c1ad02661cc439987290b5a061c095413785c211544ba41318a461f746de412d81920512092cb430bfd04860258a45002e3f0208bc6fd1ef5044e23382ed08ca3c02088c3c1021f00e40268bab021b005c02e410382ae3c22080c901122e253c4ab88ed082a24fa06ace7101a900a62438007005100960cc802481f30fb4264404f809e1952011c007004503960e481f481b30fe41ab40d586be0b1a060c1990b7d008e011801d0b0e005c1268b0c804716a42c380c1067a008a060c58701aa152c06040d5802e2c0c5b940c181820494336873f0a9e41b400b81cb019a2c0c11d81a702ba151a060c0c101aa090c1b28587002e2c0c066823b16e61a04358854b0efe15640ab84f30f4d030606a824d06ca030409285870862005c00e8b03019a08ec0e5854b034e1b4a06ac587002e2c32061c33d012d03062d480c106863fea060c5a920da030406186a304861164409885e818716a40db858706960d0c5b9810902f103062d480ad20da06dc2c3854b068601045b9836308fe090c3bf40bd802e018a05ac017096d02ce1a281508163001c00b84e6810b35fc0428d1d040211046a540a381920192042c0391f3636041f68d6680ff00d406c407b850200f202dc5ed08f101666b482da807f00fc329896e807f0c2c17a893c805b097404b85bd049500ae04d81a68053230420d89c4804b065c0cd8782802f110400b4023849a088200bc0c9007e005c0118ae10a92008c01f801715c20482011c0c9007e297200bc02901920164066905b039200fc062805b000e008c4018437004a00b400b824d06ea3f9c06d851b0a4e15941cb80a3005618f43f0807b066e0f6416e407b8c7a213c03d84a50972267203dc1c906920cec1e284c707a1005e02d80c5019a416c21b80c900b207040e48007012e04d40f7807b032e0b4416b8017078a1acc1a7853d0d0901ee020813f028d00b6011905b03920334062805900b607c4126802d008204fc338834c805b00fc151802310060324003905b00b207c41dd81f70056213c06680c50a4e00943f080290146093402d8437021e0604016402580b60314066905b004610dc4018029019201640e0803f000e1b9c03d8f4703e20a8c0fb8623049a149c2b280a30056213c03f81a920b60724066805900b6009422486670fd101fe24781c3021e1244016c4a5005901ee82d81c9019a031402c805b04d2009403d81f70a4e039203dc0cd023e02d432b40238052416c0e480cd018a016402d807b012e008c1a0834b063e01fc04280b104d20094059811f0182195a059c1f70a4e030a058c2bb1e8e1a8431f4085853a3d1c7e6407f805200fc06484b1092639fa034c3ef1991008e01480c9007e001c011909114b9008e01f80c9010a008a016c9cf120a0c244d74023819a031482d805b00b200a403d81c902b6010404b82a904fe03240e0803f005a07dc0d18103023e0aec034831f02a602f424984b119923a8c6de8e3d0a82008a016c0cd018a416c02d8059005201ec0e4815b0082043c154803f0192001c6eb884f136231640168b97121501ee82d81c9019a03141268375068e0ce41a290591fce0f4418f851b10f206840ed81f302d900a6064905b039200fc062800700fe00a47f3851b00f500a6064803f005202165708a5c8053031482d80c9039200a401f80070a3601fc03dc39714ba00ae2b285250666375a014c23f019a0324126807f00f6016c02c905b039200fc062800703ee0614014802507fe00ac2d4884f100e267a015c02b0b0a297203fc0590192070482d81c9007e001c293852d0a3e1cd40108a5c80f701fc11f80cd04fe01ec02c81c120b6031402d80b10b6e021437b852704e607da058c00700b6031406680c9007e09fc03d807f047e200c82d86d70d9a1dac35084c5015610dc1a7884f06560cb43de84f113a6242c4e585cf022626ca042c1c90b6e1bdc0ad89f90346039203fc27f012e01ee02c81c120b6078412686ff1fce07e41e786790a360d54313403f80b20b8c042835f049a00fc37f807f04fe01ec0e08fe703f20f3c1aa84e080f70324042807f04fe200c2ca82e705fe0b8c01f86ff0156) (ReplayFast.packedGroup 6 0x11c0248162808b19a43b5863901c5006e1f986bc802b34542338df0801f0a340a5400d819e1a84007800d0d5a0afc00d85ef0c2e073410184bd012d003600780050d721a8435b801b0bde0a840af86ad1e322b443a282791e92143c3b48327001a00540fc9067008a106402f897518c22f140a3405f83363242022c00f0d721a8435b85ef054209e4006874520ce1ab400a801b1e922b443b481f9064e3c640af8f0f0932011418a819b0651011615085ef083209e2007c01b054217bc0078745067a127431283191e6d003e00d85ef0542057c35c86b7008a021c02f82c905aa0b4c04a8551088e041c110800f00da252c0a08497088e1474383809d014625d44db899b01ea051a051cc91064e2e047eb837302790276325889108962f14146815512f208444ba4087808a0a842f780870c4a1adc036801b0542146c2a880a3064e0cf404e825c814717bc20c827a813b16ec24b8561192226f2043c0450d5a17bc15086a1010e030c36e827b002a038401682df06e22072043c2a10bde02b4043853d03760cf409e404580360a8435c85ef0c863ce43e0805f01d2200431884491fc2101418e80568037033c25b85ef01461ab435c80cf018e073400d86a1095e190c02f82030586047c00382a10cc60114160837701b603a404e8448819f005c051409d813a3f82063c617096d028e35b86b900da04ea00dc0cf05421d1419e90610bde09e4006906701461adc19380c7109e1ab435c801b0686143c78c81cd097631841eb8222819f0a843a2833d20c217bc13c800d20ce028c35b8327018e213c00d83430d72143c78c86a1025e31845488222818f0a843a2833d05c9028e2f782a115a2057c35b819b00d902562f782a10c4901b6036833d0d5a0992036c5ef0542003c04a827a805b036c7b2400f8bde0d2c1a1827b002a0f7c1a48343070e17bc1a586b9084606444c3827b0036003c5488f8104ee017c169802c801f0d0c2f7834b04f6428c35c891e800b1adc308861701461864350806d02d2058484086f700be0afc1a18617000a18dc00781830606067c2c9824102f100161a486a100be01b437b863707e218640e382bf000a04241e9400582c205a431b80c7080e00140d440c781ce037a036c19d018e1ae4067831300da186402f81c70692035c00b825c81af103c20e80af1079033e036861900be18dc1da406d833a031c35081a30dee186402f81c706860afc3a28637069201b420184cf05ca033c809832c819f404c15b85cf0f7901b61a187450692404c09f817d00da173c3ce8e62818f1a843088617025e028e2518087846e0bc4101400180021eea02fc6ad0d4201aa029c2ed0226014c6b940358b0a001c01a844100fe017c043866d0782028c1ca8493042d028e2c280070145021e2c28007010e028e03e83d4810f0efc7ea8399010d017e27e805f077e05bc2c284bf1faa055c003807d0e3a021e81f8f650289017e1e68585097e001c03f84410b56153c01a866d078213f40ba816f09ea130402f807d0802061c38e8407072a059c0e0849305aa0b5c14980c705762314046899c80df1dac0e540438bae001c03285a101a616140e183030d4a077425883c1000e1614021807d07ad010e35d86a50b42001c069858503860c0c0ee81f303ea135c3db809902d6414c037840d0312188c35b8495009a27dc0d083bf006e0f2c2498137018d00d62a680fc8067079c1a84001800201341ef818a800314a43008033006a00042998629008617040ff81210ba9010e15889968067021c29080010a0a140c1d7845f029a00cc5bd82af17e6049c2538043036d00ce22f814d075e062c01987870f2208242888bb0810f062c051818b0002021c2f8819301a60862043c01703160f8403f855c806b00d42288457019e021c06b40cf8c52062c000842d0be20a9406e40358a02140c0438efd086a033c314818b006a05c408240878f421e4c0438600831715fc00083f90ad2062c1f2855d0b0a0632129cdb5025e4242021c50d00861eaa06bc5e701ae10ea0a6c3b1029a04520dbc5050a060ebc25387ab0f5a1e443c581b68003094c2bf825f0002064e2b4817707c61574064819284bf00042b483f50be1094e00083f90ad108262828503072506de28c838c800306dc000857f07ca15720dbc0010afe18040db83f70d7617c20dbc5850b56153c2d88201088217020c5c57f07ee17c20a6ce9913d5000606480010b521d2404c4087876227aa000c0011f4616c2000c0070a5e000456f85f108c6235a000c6010002025c1b882010b810006043800103161b0c127871f0a0a294c56184108057005c581823b0192034c0db800705c6082457080a90b0a3c5c015814c8413005c06481b70412043c04d86071951082617180cb8192032a103c2d102cd073e4ae839f130906ce00b8007152e1c5c0d98819039d06ce0d9895c839f257453587171f1e1df43a783670ae6081c10481e1039e007409640c7999231f467a8cf91942031c65e422d89a608b41178d0684870a2c1218085050e00f2121c28909bd088e6a28c7b07ce34f202ec0371f56088c02e423f83f62eca11ec6b7059908e623d8e18828b110411c8ae1033a040c0a283ef03f5040e0818548847311040ce8a5d033a10cc0ff823384660fbc1fc8e208467329c1f68c9e83f708cc0fd82011c3d)) (q (ReplayFast.packedGroup 6 0x3f400140db89d602dc28880bd068a0aa400983c10c560e540618877035d030e034884f030102de02586fd041502a60098b1c813f013c07b4087804a08fa036c00700260992027c19d00660fe4036804f00263a5477680970e02176c0ac808680db1254027c013009e01b4153814c80db004c0278a5d00da07fc05e8232810f07fc710406d802610ca027c24f003a004c02789c71d29013e036824f035e004c127804e80db004c08b405989b63a52027c92d004a007411f4047806e037a021c037008d00ce2208ceb198e080464780bd006500d61d58bab009100ce0ff8c9e803716a4009c4eb02aa00b400d8007002600d4032401388822b84009837300ba02a2009c01b1faa00cc0098441009a001c0b483a916361104336807d0f963d440ea40338bb2175c220804d0036001c2b38fa500ca00d40d280b7044a00cc02c84810fca030a019c21b0ace013c2208fa500360e040d282250cce12045ca81870066087404f40138bb2175c220804d01a6004c0f085671686082c3d7814b082218aa009c441009a2b8400d80d3010e278c38a87990b0a05a40098441068a13f4083829a8037013437c86a503121adc35d801b000e010c2cf85a101a6175c072811d00da0ea40de84a301b5060e3368a9882170fb46ea83eb012237d40858d1a827304e42764015827200520becb43047d026604c81ce82f3125c25a806882eb095c4b540eb81d62a6a0a6c117029905c60128495047d059e380816682db01a477181ff1c3903ce00b80cd013503c60f6854d04a503be1bd8dc2814f0a341408d3880271aac38a81d8801300dc00480de8017004c00580de80f30cc403c8a5c813b09fc0da40999d7603c4079897a812b029c04a402193960084170809d152e0d1c54d85990132041c27e85a919f90276010806712ba261450b80ef06e205c2010c09d117e0d144628a970b2a074419d834906e223640b681d900423f8c2af88cd118a232413b82611b5505b61b88178813b0d1450b89cb03a2165404e817502d905e6580871082eb109454b41718b2a0252029c053036505be49482f313f505b64018dba82d72dbc04b41698822025a0b3c1d30bb505862718a1a81730094648409d86222c62042c085030901261d58065013a0eac22080490192033405c81158136038609d81bf195102e604e844101950276016855a8093039c0ac8bf7009202742388368813b0eac25b855a810b09d405c81f680c709b4117847c804f05840138063002e0eac190880316ee02f40878085068a02641fc8d00810b19b404e8e171d0a1e8c0348085027204543c387911e8211a429d409d83fe38a4328809d024e117c4b0402780c6005c05e83bf04b240fc5bb8b011f5602140708eef004e3a5a031c1610072018c0268803068e1d0428541619e1a05846fe80bd1c662ddc0ff8eb282c33c3422082011d65057e2d4813a82ab00b41e0403d848600f4147816082a30e2c4e6838b0b2e274207ec10508ca033a03dc07b01fa09b414284ac820b19d4082822b045e32ca0a6c5551ef504864ff846f00d102ee3268de28103076c040406d8a6a01b205cc0070175027615982b5010901fe11887d680df078c0a8406d8a3e083a02ec0c90355016e0cf805a805b01fc02e814500fe005c20083bf029a00b40aa8ae1012e17742ec85d7075600740258511013a01bc03680b9002e17741f440b982be02e4094835280db059c18d806d08ce04820b3c0951d2e36ec3a9853e829b01fc00b802d04b902e62ec85d702da11240a681ee80ff13ac016825d0046025c00e8ae100fe08fc05c80b080ff00b400e908f1f4a01fc25b40f789063a4a016c44102aa00b40328007049a03dc2af84b3163604947f380dd1bad03de0168065049a41640a2402d828a00b41ba905901ee3e9412788dc805b0554016855f08b5057e25283a3040237a2016c14502b2012c00b837500ba10041df8ae102aa00b40ad816317c2157c258815906e60dd400b81f102be091412c416386c20b4c0614161850a0a44684405d802e0172090ceef1d2e08046f1406d9a2208046b1405f80da0484100805e82bf093c7ea8fe6807b021401e8283048505560a286b702a9055e0ab8d7b08a235b20abc465140d05560ac80d30a9a3f542d5820d042505362618477030d052e0ae83c2828f0dc4427414186e203f6274807b01fa3262090c44f1bf5035e09080d6811f022c461808f11750486045808f1179044e306852a821b01a422f809482130a441478d1a820f09441de8378820b33f41148e5681fb0a1464340f581ce02c205dc5bd0b7602ea074c24f0676154a071c4b700d1038623683c901e2105a023c04701bf043403140bd80723ed402580bc81bb1bec06e824d0d4a190206ec259048a091c8478fa506921aec0e1837305ae010439e80db8132027a051c69f0145022e045808d12e9035e226897480ab01a402a8d9081273184033809480ff16a431c81c9012501a60348e8f078e0fbc03f8cc880d33a3c0648068819f08b42698d1b045234aa063c0c90331030e035832b02e501ee147807a812b025469f402d8d621a940d3802d05a6091c0e140a38d5201aa04ec02300fa1ce204ac3db07de34f45618c7a810f175c2ec823c80b33d1c1d4856300b1000e093800280db162c758405f83fe365a024c839047e08041d68238808f) (ReplayFast.packedGroup 6 0xb64054809f0e02020a001c4410006309a036c0050cd90116613808b0065001e003834700d9001e248806d0692001c010899f008a029c4bd8089013204ac49440ad984e00ca053c051000a1bdc26e86bd0cfe05844bd4005800a1ae40288c27027501b637b806c8147013c026409f8026176a02dc18f00b5025e13f813e806b089c01a407186ea091c0b14051805a014400d406b83d60e6c4174051812e2b8404f80130882013433680a3006601c4028806b0261028e04f8441002619b4026834915c2023c214813100e201ae0e8834700d5025e6138349012d027e00986ca8137004c078409780260132036c06d009901a61df903e803b377c05d8dba8033007404b8013059616ec5ac83c10006043c00c806900e606bc034801319220094676407380e629fa00cc01316b2025c00c8492803b004c165801c812f004c1658b5902d612c2049c4410692000c7bb4017802e042a010c0170041023e00b808e8123005c06b4087802e05ea042c017026d020e00b812880fb005c0894071802e10aa035c01701d9019e00b835a80cb005c0ef4063802e09aa02ec0170791016600b840080af005c2364055802e428a029c0171601014600b903c809b005c12e4049802e0962022c017118d00d600b88ce805f005c45940118f7a029c077400d802e0192003c03508e2093c01a8371005e1be40098007068e0cf400686a10022046c2a9807d043e12c406181b50c82007a008c013038e0dc41a486f9049e00d4350833d068e00bc0698013024601ac06a85b90022011201cc26d00c615ba01ac347049e00d424a80390962004c0e3858c8073093c24a88030692004c19e802f0df2001c458855301f601f40b38038806b093c01a8013067a00bc37c800706e612541a4880300ca100403e821f009a00f4024404d8026208c0b980850b72056458d8780809319b417c851719223182022c0fb0073213c0494035868e093c2518066805f1be40098f7b0946309a00bc441002d00ae1e6812e8047055c04a82011bc9005e015810f0046005c4698007019600b40f2402b819a032400b802b005e2974219803501360804048403581820382017c02b000e2bfa015c023000e00ac36580c9027500ae064866d005a04ea011c02f002e008c2a183208047005c01a8097018a03240178179005600e401180b10fea343481f804d01be00dc0968097046e032400381351f4a213c321802d0d76028c0294039802e26f40178017096e015201ac017005e05e4015824d068e0cf4401855320b204b2017c02b002e00d4024802f1686093417d403580a20d1c0e2402f802e012408781fb076e0112015c017005602c405780c9001608ec3868035049a049480d8057163600bc01c8059058a1a6c00f83b9076e00b46f640598056002c00b823b0e1a00d402b802f01620934092812c807300ac005801704761c3401a8057005e02c412681251636096c096402f819a02c400b88030072043c04d802f01ea3cf458284cd0165015e01a802b002e05e424b84b500ae0aac4a84057816209340928049021e33b201ac035016a0bec02a4035805602c40418097207e043c00b805101c6032400b800718ea07a4096402b806a00ac00b80070e1a015c02c88df02fa093420885c70e06076c035823f0ace1dc408f8f470442056c19a84d10bf1016681f8125047d015e00b8039021e1fec36e80e6806b00ac00b80cd006a093482c823f021e026c07381970dba0ba425b816c806b025c81f810f0c4608fa015c02b000e005c0648033006a1f2c74982ef004601c41904035849a416400b80c9019a08fc57081148057005c01a8057009229dc2b88e9300a200ac18581c5049a0ce40804045896e0ff2011c03300b2008c3a940358882011400389d7006a0324043892c806b00d4003802d0d9619b2022cae10192011402e8471015a00d405e810f06d214c4125405d808a093400e4045892a025c01a84710dfe01140a2403580ba001c4eb824d092a02dc06782cf000e275c57080c9002e00d4019895314f60c2c04f40cf800e08fc0b880c91fce375c49640b7868e093424a8007100608fc0b880c9024a0374496405d8882005c02e407180e214741c8809f0a9603ca04fc97f1d2901c622080230a9e03243a9405d800e0e3c04f4003816e000c03880cf087e13ac00980cf038e000c05b811100e2001c38081b900fa06d407d820500ba03a443b40cf89d602dc08880710026001c03480cf049e06e419d807d00ba087c0a38c58819f001c05b8069000613ac08880710026316417c80970b7a100460480db1c820bf45d0803c80e3004c03840b78026071c0018803016e033c380824f03720cec2ed805d01aa056400f40db852e213a067c0cf000610fc06d40cf8dfa01b205bc4eb0026013c1df8029059604ca001c0db068a000c0678b1b016e1f2a06dc013000e01e45648a5c819f004c05b84b10926071c0348003068a1f2c19f814905b6033c52a837f053e0e8425040cf816e12c42498069019e0c144b440cf816e12c4249830700d102de00980fe8007000c05e83450a2213ac04b82450552056400983bf009e03fc20982fb109e00a2001c4eb0756001c28880bd068a025c12282a900963f0413f8153002602dc06d85450576033c3e582070005033e05b8511017a0aa400984d500d1000e0d78c91019e))) (q (q (ReplayFast.packedGroup 5 0x6e4018802505fa008417e84e102ee0594007801b100217b402d814f02fe008c232881f00660a0469b81fd1a4100ce232809b00223464019802d15ba1d0c05840338132173c04b402380460a0c1468db2804734d41408d16803705dc011400b83ae05dc1a4800f0062009401e88010bd200cc00d80a9001500ce0bb8031004a003c0eb803d02ca0d240dc8055003601f479f852d05d500c654e834500750096012814300ea29fa012cc270372031a00ec049005e1094022890b00260074376859b005e02341a2800f046a1d5c3f98c0512b900761a4896a802b0d1c0074007800e01b2007c013002a005c00782e302de18e408c4017805a003200ac00f091a24a2007c441004d0026004800c8003009c004802d00a2003c00a801d0002002c0188024800300b400e83c1070a003c00480510262009c1d580170066005424580011bfa00c62e780ae800300c41c187890e121e2c3d687c3042a182c05985df0bc20e9c2e785cd0ba211d40938b7f0002034423984a880670fb46fc401d801e00240288de1003a2592012cd19052237ea007c027001200b402883ab0066048400780430c9e194409c82630456017c0128e5c80870804007813904c608ac67680251ca100ce013802d0066080409c4033805a060a013c05100f20ab40ca8a5c803f007c179804c801311c40198b77005a0144009802700a6309c0358085001204343268138806700cc0168b7700a602f4004810d027207fc6924033805a2ddc0c1402d805a018c0348018805b1104051802d033a016409d803300860d2435c83471006015c0484059833a027c1df819d008600b401984fd03720d14029806106ea006402c802d047e01c41228159065a01bc06c899c80c301844968ac315b203e2030c4f7195201dc7a8401d9bbe00741d580610e85007605a8441003902d61248d111bc614243c587c308ce01446f0805704aa1a4456c8ddc81670a443fc864d0a25015e2208324806b00d402b408381d6166404140b194f21664058405d8b3602ba01ac05d09de0192001c003006902c60018a748043000c01040af80062a5a054c00302a1029e001837c813f000c0af40278006009a04cc00313ad022e001838a80cb000c03240638006018a02ec00300b9015e00180568107000c267406780063dca029c00300a5013e0018a88809b000c4b640498006259a014c0031271007e0018a3c8033000c024401380060132005c00f021237f2001c00b0006004c30e804e8017007c00c800b009e019c4de401f801600a4027400b8016007c04183d50a3a0c82041c0190019007e00680191e5e11040068019009e000c009884f003e) (ReplayFast.packedGroup 4 0x460338b1b0021000e009803f000605d2003c013000e1bfc0558082801f005c009890b004e0bcc18589a7097a2762001c30d001d000600d801301120064000801d00050006000801900ca02240d68153003e166437680351fd9007e0008019011206b40a9804f014202fc38c872f006a3de200cc013001202240028153003e006200ec0250012001400e401f8b8e01cc00ec3710205006e044815301590006009801b001a02240a9837100020d1c0078009006200dc78f8140803711c422080050112040c0a98c268023007c18582f50051002e004807e800b01442888ca9002e001400c8245048e004c01080510c4211c41ba815d00962b0c05c801b09121944100800b0066023c35c8c9719263ee402e400b80260dc41b9833b068a011c007813d01260042002c013010e00141b8804b041500160118013010e00840028019048a091c02886210cb200ac04083730082016c005801b020a041c1a2800f05fe0072005c663000a014402a8c27006200941d08345001e002c00880950115008e238802180122b0c0098621004201441ba83730072006c244864d05c600641238245014a008c1a283470066157c7e98fa48067014404780a70bc9008e00d82e3001e058c03d40218c42014400d82e30002003200dc1470025002e00581d70692)) (q (ReplayFast.packedGroup 2 0x14001802705ce0bfc005896f069223ca005c013000a003401684bd00da24f2002c0050006012417f8026800b001c2cc8051000a002a004c301004d001e009800706e2000c04e8026800f004c1b88003002e12f40d88026800711040078013001a00b40138009000a01441fe807f000e00442cc80150005) (ReplayFast.packedGroup 0 0x1104013800100060bfc01740018006002400980070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25963 : (runProg 6 (evenMask 217) (s25963,get4 s25963 0) p25963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h38 h48 h68 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s25963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z985 20),Z5532,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1989,(R Z6576 u104 104),Z1989,Z1989⟩,⟨Z2978,Z7295,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4634 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1290,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1290,Z1290⟩,⟨Z2229,Z6899,Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R Z7657 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z502,(R (R Z4942 u76 76) u86 86),Z502,Z502⟩,⟨(R u20 Z1409 20),Z6084,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7035 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3299 127),Z7845,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5153 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 (R u34 Z1730 34) 38),Z6226,(R u38 (R u34 Z1730 34) 38),(R u38 (R u34 Z1730 34) 38)⟩,⟨(R u113 Z2727 113),Z7172,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4114 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1071 u86 86),(R Z5591 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z2042 38),(R Z6620 u116 116),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z3013,(R Z7381 u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4694 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1321 94),(R (R Z5853 u48 48) u112 112),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2258,Z6927,Z2258,Z2258⟩,⟨(R u94 Z3210 94),Z7678,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4967 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1464,Z6106,Z1464,Z1464⟩,⟨(R u113 Z2528 113),Z7055,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3412⟩,⟨⟨(R u79 Z752 79),(R Z5337 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1812,Z6270,Z1812,Z1812⟩,⟨Z2790,Z7196,Z2790,Z2790⟩,Z3699⟩⟩,⟨⟨⟨Z88,Z4370,Z88,Z88⟩,⟨(R u88 Z1158 88),Z5661,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2128,(R Z6651 u104 104),Z2128,Z2128⟩,⟨(R u127 Z3062 127),Z7432,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4795 u48 48) u86 86) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1356,Z5886,Z1356,Z1356⟩,⟨Z2326,Z6970,Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R Z7788 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4995 u76 76) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1533 94),Z6163,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2545 49),Z7112,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5380 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z6322 u104 104),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z2847 127),(R Z7235 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3794⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),(R (R Z4498 u48 48) u112 112),(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨Z1236,Z5750,Z1236,Z1236⟩,⟨Z2152,(R Z6692 u116 116),Z2152,Z2152⟩,⟨Z3110,(R Z7571 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4898 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z6042,Z1393,Z1393⟩,⟨Z2354,Z7014,Z2354,Z2354⟩,⟨(R u127 Z3259 127),(R Z7823 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z5040 u76 76) u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6204,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R Z7154 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3553⟩,⟨⟨Z917,Z5418,Z917,Z917⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6464,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u49 Z2917 49),(R Z7276 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4036 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u24 24),Z5540,(R (R u20 (R Z996 u4 4) 20) u24 24),(R (R u20 (R Z996 u4 4) 20) u24 24)⟩,⟨Z2019,(R Z6592 u116 116),Z2019,Z2019⟩,⟨Z2988,(R Z7304 u116 116),Z2988,Z2988⟩⟩,⟨⟨Z261,(R (R (R Z4657 u48 48) u106 106) u112 112),Z261,Z261⟩,⟨Z1297,(R (R Z5832 u48 48) u112 112),Z1297,Z1297⟩,⟨Z2237,Z6905,Z2237,Z2237⟩,⟨(R u127 Z3165 127),Z7662,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4947 u76 76) u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1413,(R Z6090 u116 116),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7040,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R Z7850 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5187 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1783,Z6231,Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z7179,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4146,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5604 u48 48) u112 112),Z1082,Z1082⟩,⟨(R Z2055 u48 48),Z6628,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z3017 u106 106),Z7391,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4712 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1326 94),(R (R Z5859 u48 48) u112 112),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2266,Z6931,Z2266,Z2266⟩,⟨Z3214,(R Z7682 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R Z586 u4 4),(R (R (R Z4975 u48 48) u76 76) u112 112),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u94 Z1479 94),Z6123,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2532 113),Z7067,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3434⟩,⟨⟨(R u79 Z757 79),(R Z5350 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,Z6278,Z1817,Z1817⟩,⟨(R (R Z2803 u86 86) u102 102),Z7201,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3724⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4408 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1167,(R (R Z5702 u48 48) u112 112),Z1167,Z1167⟩,⟨(R Z2134 u106 106),(R Z6663 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3080,(R Z7470 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4831 u106 106),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1371,Z5918,Z1371,Z1371⟩,⟨Z2330,Z6977,Z2330,Z2330⟩,⟨(R u63 Z3244 63),(R Z7798 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1542 94),Z6170,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2550 49),Z7116,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5398 u86 86) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z6416,Z1886,Z1886⟩,⟨Z2855,Z7260,Z2855,Z2855⟩,Z3829⟩⟩,⟨⟨⟨Z194,(R Z4526 u106 106),Z194,Z194⟩,⟨Z1260,(R Z5769 u106 106),Z1260,Z1260⟩,⟨Z2189,(R Z6703 u116 116),Z2189,Z2189⟩,⟨(R Z3119 u116 116),Z7577,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4907 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1397,Z6056,Z1397,Z1397⟩,⟨Z2358,(R Z7018 u104 104),Z2358,Z2358⟩,⟨(R u127 Z3263 127),(R Z7828 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z709 94),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6210,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2645 u116 116),Z7158,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3572⟩,⟨⟨(R u20 Z926 20),(R Z5447 u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u38 Z1934 38),Z6472,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2940 113),Z7282,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4074 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z5550,Z1032,Z1032⟩,⟨(R Z2027 u104 104),(R Z6602 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2992,Z7338,Z2992,Z2992⟩⟩,⟨⟨Z268,(R Z4668 u106 106),Z268,Z268⟩,⟨Z1304,(R Z5841 u106 106),Z1304,Z1304⟩,⟨Z2242,Z6912,Z2242,Z2242⟩,⟨Z3194,(R Z7669 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4951 u76 76) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,Z6095,Z1427,Z1427⟩,⟨(R u49 Z2514 49),(R Z7046 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3327⟩,⟨⟨(R u79 Z744 79),Z5192,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u33 33),Z6244,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2745 113),Z7184,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z4176 u48 48) u112 112),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5628 u48 48) u112 112),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2096,(R Z6636 u104 104),Z2096,Z2096⟩,⟨(R u63 Z3037 63),(R Z7396 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4732,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1330,(R (R Z5865 u48 48) u112 112),Z1330,Z1330⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6941,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u94 Z3218 94),(R Z7686 u116 116),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4980 u76 76),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u94 Z1483 94),(R Z6142 u104 104),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2536 113),(R Z7100 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3454⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u34 Z1821 34),(R Z6283 u116 116),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u63 Z2814 63),Z7222,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4444 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1218 88),Z5715,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u34 Z2141 34),Z6671,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3091,(R Z7480 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4855 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,Z6030,Z1381,Z1381⟩,⟨Z2341,Z7004,Z2341,Z2341⟩,⟨(R u127 Z3250 127),(R Z7802 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,(R (R (R Z5017 u48 48) u76 76) u112 112),Z669,Z669⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6184,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2576 113),Z7140,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3517⟩,⟨⟨(R u20 Z875 20),(R (R Z5402 u86 86) u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1918 u102 102),Z6428,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2876,(R Z7265 u104 104),Z2876,Z2876⟩,Z3847⟩⟩,⟨⟨⟨Z218,(R (R Z4538 u48 48) u112 112),Z218,Z218⟩,⟨Z1273,(R (R Z5775 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2214,(R Z6708 u116 116),Z2214,Z2214⟩,⟨(R Z3123 u116 116),(R Z7624 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z472,(R Z4918 u76 76),Z472,Z472⟩,⟨Z1401,Z6071,Z1401,Z1401⟩,⟨(R u38 Z2368 38),(R Z7024 u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3269 63),(R Z7832 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z714 94),(R Z5074 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6216,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u20 Z2665 20),Z7162,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3589⟩,⟨⟨(R Z964 u84 84),(R (R Z5499 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1939 38),(R Z6482 u116 116),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2952 113),Z7286,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4096 u76 76) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1063,(R (R Z5573 u48 48) u112 112),Z1063,Z1063⟩,⟨(R u38 Z2033 38),Z6611,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3004,(R Z7367 u116 116),Z3004,Z3004⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4678 u48 48) u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1317,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1317,Z1317⟩,⟨Z2251,Z6916,Z2251,Z2251⟩,⟨(R Z3201 u30 30),Z7673,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1443 u76 76),Z6100,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z7050 u116 116),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3393⟩,⟨⟨(R u79 Z748 79),(R Z5329 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1798,Z6264,Z1798,Z1798⟩,⟨Z2768,Z7189,Z2768,Z2768⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1151 u24 24),(R (R Z5647 u48 48) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2108 u33 33),(R (R Z6643 u104 104) u116 116),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z3051 127),Z7425,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4764 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1334,(R (R Z5871 u48 48) u112 112),Z1334,Z1334⟩,⟨Z2295,Z6959,Z2295,Z2295⟩,⟨(R u94 Z3222 94),(R (R Z7779 u104 104) u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4988 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1527 94),Z6148,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2541,Z7105,Z2541,Z2541⟩,Z3460⟩,⟨⟨(R u79 Z787 79),(R Z5376 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u34 Z1830 34),Z6290,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u127 Z2837 127),Z7226,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4462,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5739 u48 48) u112 112),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2146,(R Z6680 u116 116),Z2146,Z2146⟩,⟨Z3100,Z7485,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z434 65),(R Z4888 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z6035,Z1388,Z1388⟩,⟨Z2345,(R Z7009 u104 104),Z2345,Z2345⟩,⟨(R u127 Z3254 127),Z7811,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5032 u48 48) u76 76) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6199,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z7146,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3536⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R (R (R Z5413 u48 48) u86 86) u112 112),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1923,Z6446,Z1923,Z1923⟩,⟨(R u88 Z2900 88),(R Z7272 u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4574 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1285,(R (R Z5785 u48 48) u112 112),Z1285,Z1285⟩,⟨Z2219,Z6886,Z2219,Z2219⟩,⟨(R u63 Z3140 63),(R Z7631 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z482,(R (R Z4938 u76 76) u86 86),Z482,Z482⟩,⟨(R u20 Z1405 20),Z6079,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2397 u106 106) u112 112),Z7030,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7837 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z719,(R Z5108 u106 106),Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6222 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z7166,Z2700,Z2700⟩,Z3614⟩,⟨⟨Z969,(R Z5514 u106 106),Z969,Z969⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6492,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u113 Z2958 113),(R Z7290 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u20 (R Z991 u4 4) 20) u24 24),Z5534,(R (R u20 (R Z991 u4 4) 20) u24 24),(R (R u20 (R Z991 u4 4) 20) u24 24)⟩,⟨Z2001,Z6580,Z2001,Z2001⟩,⟨Z2981,Z7298,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4636 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1291,Z5823,Z1291,Z1291⟩,⟨Z2230,Z6901,Z2230,Z2230⟩,⟨(R u127 Z3162 127),Z7658,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4944 u76 76) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1410,Z6086,Z1410,Z1410⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7036,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3316 u112 112),(R Z7846 u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5168 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6227,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2731 113),Z7173,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4116 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),(R (R Z5594 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z2043 38),Z6623,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z3014 u106 106),(R Z7382 u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4696 u48 48) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1323,Z5854,Z1323,Z1323⟩,⟨Z2262,Z6928,Z2262,Z2262⟩,⟨Z3211,(R Z7679 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z568,(R Z4968 u76 76),Z568,Z568⟩,⟨(R Z1468 u30 30),Z6108,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2529 113),Z7062,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3418⟩,⟨⟨(R u79 Z753 79),(R Z5341 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1813,Z6272,Z1813,Z1813⟩,⟨(R Z2800 u102 102),Z7197,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4396 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1159 88),(R (R Z5683 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),(R Z6652 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),Z7433,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4797 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1366,Z5887,Z1366,Z1366⟩,⟨Z2327,Z6973,Z2327,Z2327⟩,⟨(R u63 Z3235 63),Z7793,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4999 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1536 94),Z6164,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2546 49),Z7113,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5381 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z6336,Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z7236,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),(R (R Z4500 u48 48) u112 112),(R (R (R u68 Z191 68) u76 76) u84 84),(R (R (R u68 Z191 68) u76 76) u84 84)⟩,⟨Z1256,(R Z5761 u106 106),Z1256,Z1256⟩,⟨(R u34 Z2153 34),Z6695,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3113,Z7573,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4899 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z6050,Z1394,Z1394⟩,⟨Z2355,Z7015,Z2355,Z2355⟩,⟨(R u127 Z3260 127),(R (R Z7824 u104 104) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z704,(R (R (R Z5043 u48 48) u76 76) u112 112),Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6206 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z7155 u104 104) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3559⟩,⟨⟨(R u20 Z922 20),(R Z5424 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z6466 u104 104),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u49 Z2920 49),(R Z7277 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4050 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z5543,Z1025,Z1025⟩,⟨Z2022,Z6595,Z2022,Z2022⟩,⟨Z2989,Z7305,Z2989,Z2989⟩⟩,⟨⟨(R u38 Z262 38),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1298,(R (R Z5833 u48 48) u112 112),Z1298,Z1298⟩,⟨Z2238,Z6908,Z2238,Z2238⟩,⟨(R u127 Z3166 127),Z7663,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u20 Z1414 20),(R Z6091 u116 116),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7041,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,Z7851,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5188 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1786 u33 33),Z6232,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2739 113),(R Z7181 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4164 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1083,Z5605,Z1083,Z1083⟩,⟨Z2083,(R Z6631 u104 104),Z2083,Z2083⟩,⟨Z3018,(R Z7392 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4716 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1327 94),Z5860,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2276,Z6934,Z2276,Z2276⟩,⟨Z3215,Z7683,Z3215,Z3215⟩⟩,⟨⟨(R Z587 u4 4),(R Z4976 u76 76),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u94 Z1480 94),Z6136,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2533 113),Z7080,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3437⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1818,Z6279,Z1818,Z1818⟩,⟨(R (R Z2804 u86 86) u102 102),Z7215,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4420,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1181,(R (R Z5703 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2135,(R Z6664 u116 116),Z2135,Z2135⟩,⟨Z3085,(R Z7472 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4834 u48 48) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1375,Z5939,Z1375,Z1375⟩,⟨Z2338,(R Z6979 u116 116),Z2338,Z2338⟩,⟨(R u63 Z3247 63),(R Z7799 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5009 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1545 94),Z6172,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z7117,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z6422 u104 104),Z1911,Z1911⟩,⟨Z2859,(R Z7262 u116 116),Z2859,Z2859⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4528 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1262,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1262,Z1262⟩,⟨Z2191,(R Z6704 u116 116),Z2191,Z2191⟩,⟨Z3120,Z7604,Z3120,Z3120⟩⟩,⟨⟨Z455,(R Z4909 u76 76),Z455,Z455⟩,⟨Z1398,Z6067,Z1398,Z1398⟩,⟨(R u38 Z2365 38),(R (R Z7019 u104 104) u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3265 63),(R Z7829 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,(R (R (R Z5053 u48 48) u76 76) u112 112),Z710,Z710⟩,⟨(R (R Z1628 u24 24) u30 30),Z6211,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u20 Z2656 20),Z7159,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3575⟩,⟨⟨Z943,Z5462,Z943,Z943⟩,⟨(R u38 (R u34 Z1935 34) 38),Z6474,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u113 Z2943 113),Z7283,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4078 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1037,(R Z5559 u106 106),Z1037,Z1037⟩,⟨(R Z2028 u104 104),(R Z6603 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2995,Z7339,Z2995,Z2995⟩⟩,⟨⟨(R Z294 u86 86),(R Z4672 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1308,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1308,Z1308⟩,⟨Z2245,Z6913,Z2245,Z2245⟩,⟨Z3198,(R (R Z7670 u104 104) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),(R Z4952 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1433,Z6096,Z1433,Z1433⟩,⟨(R u49 Z2515 49),Z7047,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3366⟩,⟨⟨(R u79 Z745 79),(R Z5316 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1791 u33 33),Z6246,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2750,(R Z7185 u116 116),Z2750,Z2750⟩,Z3644⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4188,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z5634 u48 48) u106 106) u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2104 u33 33),(R Z6638 u104 104),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u127 Z3045 127),Z7397,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1331 94),Z5866,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6942,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u94 Z3219 94),Z7687,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z591 u4 4),(R Z4981 u76 76),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1490,(R Z6143 u104 104),Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z7102,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3455⟩,⟨⟨(R u15 Z764 15),(R Z5370 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1824,(R Z6284 u116 116),Z1824,Z1824⟩,⟨(R u63 Z2815 63),Z7223,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4446,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1228 88),(R (R Z5728 u48 48) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2143,Z6672,Z2143,Z2143⟩,⟨Z3093,Z7481,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4864 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,Z6031,Z1382,Z1382⟩,⟨Z2342,Z7005,Z2342,Z2342⟩,⟨(R u127 Z3251 127),Z7804,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,(R Z5018 u76 76),Z671,Z671⟩,⟨(R u94 (R Z1552 u86 86) 94),Z6186,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R (R Z2593 u98 98) u116 116),Z7141,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3527⟩,⟨⟨(R u20 Z876 20),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R Z1919 u102 102),Z6431,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2881 u24 24),(R Z7269 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4540 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,(R (R Z5779 u48 48) u112 112),Z1274,Z1274⟩,⟨Z2215,Z6711,Z2215,Z2215⟩,⟨Z3124,Z7625,Z3124,Z3124⟩⟩,⟨⟨Z475,(R Z4919 u76 76),Z475,Z475⟩,⟨(R u20 Z1402 20),Z6072,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2384,Z7027,Z2384,Z2384⟩,⟨(R u63 Z3271 63),Z7833,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z715,(R (R Z5081 u86 86) u106 106),Z715,Z715⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6218,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u20 Z2666 20),Z7163,(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3591⟩,⟨⟨(R Z965 u84 84),Z5506,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1940 38),(R Z6483 u116 116),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2953 113),(R Z7287 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4102 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,(R (R Z5577 u48 48) u112 112),Z1064,Z1064⟩,⟨(R u38 Z2034 38),Z6615,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3006,(R Z7370 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4680 u48 48) u112 112),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1318,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1318,Z1318⟩,⟨Z2252,Z6917,Z2252,Z2252⟩,⟨(R Z3202 u30 30),Z7674,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4963 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6102,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2525 113),Z7051,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3394⟩,⟨⟨(R u79 Z749 79),(R Z5330 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1799,(R Z6266 u104 104),Z1799,Z1799⟩,⟨(R u38 Z2769 38),Z7190,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4344 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1153 u24 24),(R (R Z5649 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2109 u33 33),(R Z6647 u104 104),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3056 127),(R Z7427 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z349,Z4766,Z349,Z349⟩,⟨Z1338,Z5872,Z1338,Z1338⟩,⟨Z2300,(R Z6964 u104 104),Z2300,Z2300⟩,⟨(R u94 Z3223 94),(R Z7781 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4989 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 Z1529 94),Z6151,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2542 49),Z7109,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3462⟩,⟨⟨(R u79 Z792 79),(R Z5377 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u34 Z1832 34),Z6292,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u127 Z2840 127),(R Z7231 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4470,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5743 u48 48) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u34 Z2147 34),Z6683,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨Z3101,(R Z7486 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z437 65),Z4889,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,Z6036,Z1389,Z1389⟩,⟨Z2347,Z7011,Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z7813,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z5034 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6200,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z7148,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3538⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5414 u48 48) u86 86) u112 112),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u38 (R u34 Z1925 34) 38),Z6448,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7273 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4576 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,Z5786,Z1286,Z1286⟩,⟨Z2223,Z6889,Z2223,Z2223⟩,⟨(R u127 Z3151 127),Z7632,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z483,(R (R Z4939 u76 76) u86 86),Z483,Z483⟩,⟨Z1406,Z6080,Z1406,Z1406⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7031 u116 116),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3294 127),Z7839,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5111 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6223 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R Z7167 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3615⟩,⟨⟨(R u20 Z972 20),(R (R Z5517 u48 48) u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u38 Z1944 38),Z6571,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2961,(R Z7291 u116 116),Z2961,Z2961⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4024 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u20 (R Z993 u4 4) 20) u24 24),(R (R Z5538 u48 48) u112 112),(R (R u20 (R Z993 u4 4) 20) u24 24),(R (R u20 (R Z993 u4 4) 20) u24 24)⟩,⟨Z2015,Z6584,Z2015,Z2015⟩,⟨Z2984,Z7302,Z2984,Z2984⟩⟩,⟨⟨Z244,(R Z4652 u106 106),Z244,Z244⟩,⟨Z1292,(R (R Z5824 u48 48) u112 112),Z1292,Z1292⟩,⟨Z2235,Z6902,Z2235,Z2235⟩,⟨(R u127 Z3163 127),Z7659,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4945 u76 76) u86 86) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1411 20),Z6087,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7037,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z7847 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,Z6228,Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z7175,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4118 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),Z5598,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z2046 38),Z6624,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z3015 u106 106),Z7387,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4708,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1324,(R (R Z5857 u48 48) u112 112),Z1324,Z1324⟩,⟨(R Z2263 u48 48),(R Z6929 u116 116),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u94 Z3212 94),Z7680,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z577,(R Z4969 u76 76),Z577,Z577⟩,⟨(R Z1471 u30 30),Z6112,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2530 113),Z7063,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3420⟩,⟨⟨(R u79 Z754 79),(R (R Z5345 u86 86) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1814,Z6275,Z1814,Z1814⟩,⟨(R Z2801 u86 86),Z7198,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4400,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1161 88),(R Z5688 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),Z6655,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,(R Z7458 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4819 u106 106),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1369,Z5903,Z1369,Z1369⟩,⟨Z2328,Z6974,Z2328,Z2328⟩,⟨(R u63 Z3239 63),(R Z7795 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5000 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1538 94),Z6167,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z7114,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1873 38),Z6344,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2850 127),Z7237,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3826⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u84 84),Z4506,(R (R (R u68 Z192 68) u76 76) u84 84),(R (R (R u68 Z192 68) u76 76) u84 84)⟩,⟨Z1257,(R (R Z5764 u48 48) u112 112),Z1257,Z1257⟩,⟨(R u34 Z2154 34),Z6699,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3116,(R Z7575 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4900 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,Z6052,Z1395,Z1395⟩,⟨(R u38 Z2356 38),(R Z7016 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3261 127),(R Z7825 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z705 94),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6207 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R Z7156 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3560⟩,⟨⟨(R u20 Z924 20),(R Z5436 u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z6467 u104 104),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u49 Z2921 49),Z7279,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4066 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,Z5546,Z1027,Z1027⟩,⟨(R Z2024 u104 104),Z6596,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2990,Z7306,Z2990,Z2990⟩⟩,⟨⟨(R u38 Z263 38),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1302,(R (R Z5834 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2240,Z6909,Z2240,Z2240⟩,⟨Z3175,Z7665,Z3175,Z3175⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4949 u76 76) u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1421,(R Z6092 u116 116),Z1421,Z1421⟩,⟨(R u49 Z2509 49),Z7044,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,(R Z7852 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5189 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1787 u33 33),Z6234,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2743 113),Z7182,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4172,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1086,Z5606,Z1086,Z1086⟩,⟨Z2084,(R Z6632 u104 104),Z2084,Z2084⟩,⟨(R u63 Z3024 63),Z7394,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4718 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1328,(R (R Z5863 u48 48) u112 112),Z1328,Z1328⟩,⟨(R (R Z2289 u106 106) u112 112),Z6937,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u94 Z3216 94),Z7684,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z588,(R Z4977 u76 76),Z588,Z588⟩,⟨(R u94 Z1481 94),Z6139,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2534 113),Z7095,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3451⟩,⟨⟨(R u15 Z760 15),(R Z5363 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u34 Z1819 34),Z6280,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7218,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4422,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 Z1216 88),(R Z5710 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u34 Z2138 34),Z6667,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3086,(R Z7476 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4842 u106 106),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1376,(R Z5943 u116 116),Z1376,Z1376⟩,⟨Z2339,Z6980,Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R (R Z7800 u104 104) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5010 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z6174,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2572 113),(R Z7138 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5400 u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R Z6423 u104 104),Z1912,Z1912⟩,⟨Z2865,Z7263,Z2865,Z2865⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4530,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1264,(R Z5773 u106 106),Z1264,Z1264⟩,⟨Z2203,(R Z6706 u116 116),Z2203,Z2203⟩,⟨(R Z3121 u116 116),(R Z7616 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z459,(R Z4911 u76 76),Z459,Z459⟩,⟨(R u20 Z1399 20),Z6068,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u38 Z2366 38),(R Z7020 u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3266 63),(R (R Z7830 u104 104) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z711 94),(R Z5054 u76 76),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1629 u30 30),Z6212,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u20 Z2657 20),(R Z7160 u116 116),(R u20 Z2657 20),(R u20 Z2657 20)⟩,Z3578⟩,⟨⟨Z960,(R Z5489 u106 106),Z960,Z960⟩,⟨(R u38 (R u34 Z1936 34) 38),Z6476,(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u113 Z2946 113),(R Z7284 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,(R (R Z5562 u48 48) u112 112),Z1046,Z1046⟩,⟨Z2029,(R Z6604 u104 104),Z2029,Z2029⟩,⟨Z2998,Z7341,Z2998,Z2998⟩⟩,⟨⟨(R Z295 u102 102),Z4674,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u94 Z1315 94),(R Z5845 u106 106),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2246,(R Z6914 u116 116),Z2246,Z2246⟩,⟨(R Z3199 u30 30),(R Z7671 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4954 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6098,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2517 49),Z7048,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3372⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1796,Z6248,Z1796,Z1796⟩,⟨Z2753,Z7186,Z2753,Z2753⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4288 u86 86) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5639 u48 48) u112 112),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2105 u33 33),(R Z6639 u104 104),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z3049 127),(R Z7416 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4754,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1332 94),(R (R Z5869 u48 48) u112 112),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6943 u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3220,(R Z7773 u116 116),Z3220,Z3220⟩⟩,⟨⟨Z618,(R (R Z4984 u76 76) u106 106),Z618,Z618⟩,⟨Z1492,(R Z6144 u104 104),Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z7103,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3456⟩,⟨⟨(R u15 Z766 15),(R Z5371 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1826,Z6286,Z1826,Z1826⟩,⟨(R u63 Z2826 63),(R Z7224 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4454 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u34 Z2144 34),(R Z6678 u116 116),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3094,(R Z7483 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4879 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1383,Z6032,Z1383,Z1383⟩,⟨Z2343,(R Z7006 u116 116),Z2343,Z2343⟩,⟨(R u127 Z3252 127),Z7807,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,(R Z5019 u76 76),Z689,Z689⟩,⟨Z1553,Z6188,Z1553,Z1553⟩,⟨Z2594,Z7144,Z2594,Z2594⟩,Z3528⟩,⟨⟨Z889,(R (R (R Z5408 u48 48) u86 86) u112 112),Z889,Z889⟩,⟨(R Z1920 u102 102),(R Z6440 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2883 u24 24),Z7270,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4548,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1282,(R (R Z5783 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2217,Z6712,Z2217,Z2217⟩,⟨(R u63 Z3127 63),Z7626,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z478,(R Z4920 u76 76),Z478,Z478⟩,⟨(R u20 Z1403 20),(R Z6075 u104 104),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z7028 u116 116),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3273 63),Z7835,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z716 94),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6219,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u20 Z2667 20),(R Z7164 u116 116),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3594⟩,⟨⟨(R Z966 u84 84),Z5509,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z6484 u116 116),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u113 Z2955 113),Z7288,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1065,(R (R Z5581 u48 48) u112 112),Z1065,Z1065⟩,⟨Z2036,Z6616,Z2036,Z2036⟩,⟨Z3009,(R Z7378 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4686,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u94 Z1319 94),(R Z5850 u106 106),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2256,Z6920,Z2256,Z2256⟩,⟨(R Z3203 u30 30),Z7676,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4964 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6103,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2526 113),Z7052,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3395⟩,⟨⟨(R u79 Z750 79),(R (R Z5333 u86 86) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R Z6267 u104 104),Z1808,Z1808⟩,⟨(R u38 Z2773 38),Z7193,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4354 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1154 u24 24),Z5650,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2121,(R Z6648 u104 104),Z2121,Z2121⟩,⟨(R u127 Z3057 127),Z7429,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,(R Z4785 u86 86),Z353,Z353⟩,⟨Z1341,Z5879,Z1341,Z1341⟩,⟨Z2318,Z6966,Z2318,Z2318⟩,⟨Z3224,Z7786,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),(R Z4990 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1530 94),(R Z6159 u116 116),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2543 49),Z7110,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3464⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5378 u48 48) u86 86) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1835,Z6304,Z1835,Z1835⟩,⟨(R u127 Z2841 127),Z7233,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3773⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u76 76) u84 84),(R Z4488 u106 106),(R (R (R u68 Z188 68) u76 76) u84 84),(R (R (R u68 Z188 68) u76 76) u84 84)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5747 u48 48) u112 112),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u34 Z2150 34),Z6688,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3107,(R Z7487 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4890 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z6038,Z1390,Z1390⟩,⟨Z2348,Z7012,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z7814,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z696 u30 30),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6202,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z7151,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3539⟩,⟨⟨(R Z914 u84 84),(R Z5415 u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u38 Z1927 38),Z6459,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2912,(R Z7274 u104 104),Z2912,Z2912⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4624 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,Z5787,Z1287,Z1287⟩,⟨Z2224,Z6896,Z2224,Z2224⟩,⟨(R u127 Z3152 127),(R Z7653 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z484,(R (R Z4940 u76 76) u86 86),Z484,Z484⟩,⟨Z1407,Z6082,Z1407,Z1407⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z7032,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3295 127),(R Z7841 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z727 15),Z5136,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z6224 u116 116),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u49 Z2707 49),Z7169,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3616⟩,⟨⟨(R u20 Z974 20),Z5518,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1978,Z6572,Z1978,Z1978⟩,⟨Z2965,Z7292,Z2965,Z2965⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z4034 u48 48) u112 112),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),Z5539,(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨Z2016,(R Z6591 u116 116),Z2016,Z2016⟩,⟨Z2986,Z7303,Z2986,Z2986⟩⟩,⟨⟨Z247,(R Z4656 u106 106),Z247,Z247⟩,⟨Z1296,(R (R Z5828 u48 48) u112 112),Z1296,Z1296⟩,⟨Z2236,Z6904,Z2236,Z2236⟩,⟨(R u127 Z3164 127),(R Z7660 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4946 u76 76) u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1412 20),Z6088,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7038,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,Z7848,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5179 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1782,Z6230,Z1782,Z1782⟩,⟨(R u113 Z2733 113),Z7176,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3632⟩⟩,⟨⟨⟨Z35,Z4138,Z35,Z35⟩,⟨Z1075,(R Z5601 u106 106),Z1075,Z1075⟩,⟨Z2049,Z6627,Z2049,Z2049⟩,⟨(R Z3016 u106 106),(R Z7389 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4710 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1325 94),(R (R Z5858 u48 48) u112 112),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2264 u48 48),Z6930,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u94 Z3213 94),Z7681,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z581,(R Z4971 u76 76),Z581,Z581⟩,⟨(R u94 Z1478 94),Z6120,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2531 113),Z7064,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3432⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1815,Z6276,Z1815,Z1815⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7199 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4406 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u88 Z1162 88),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),Z6656,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,Z7459,Z3071,Z3071⟩⟩,⟨⟨(R u68 Z390 68),(R (R Z4822 u48 48) u112 112),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1370,Z5907,Z1370,Z1370⟩,⟨Z2329,(R Z6975 u104 104),Z2329,Z2329⟩,⟨(R u63 Z3242 63),(R Z7797 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5002 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1539 94),Z6168,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z7115 u116 116),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5397 u86 86) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1885,Z6404,Z1885,Z1885⟩,⟨(R u127 Z2852 127),(R Z7258 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3827⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z4522,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1259,(R Z5768 u106 106),Z1259,Z1259⟩,⟨(R u34 Z2156 34),Z6700,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3118 u116 116),Z7576,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4905 u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1396 20),Z6054,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u38 Z2357 38),(R Z7017 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3262 127),(R Z7826 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u94 Z707 94),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1606,(R Z6208 u104 104),Z1606,Z1606⟩,⟨(R u113 Z2636 113),(R Z7157 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3561⟩,⟨⟨(R u20 Z925 20),(R (R Z5439 u48 48) u112 112),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R u38 Z1933 38),(R Z6468 u104 104),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2932 49),(R Z7280 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4070 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,(R (R Z5547 u48 48) u112 112),Z1031,Z1031⟩,⟨(R Z2025 u104 104),Z6600,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2991,(R Z7336 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u38 Z267 38),(R Z4664 u106 106),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1303,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1303,Z1303⟩,⟨Z2241,(R Z6910 u104 104),Z2241,Z2241⟩,⟨Z3177,(R Z7668 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z512,(R (R Z4950 u76 76) u86 86),Z512,Z512⟩,⟨Z1424,Z6094,Z1424,Z1424⟩,⟨(R u49 Z2511 49),Z7045,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3326⟩,⟨⟨(R u79 Z743 79),Z5190,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u33 33),Z6242,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2744 113),Z7183,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4174 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R Z5625 u106 106),Z1095,Z1095⟩,⟨Z2095,(R Z6635 u104 104),Z2095,Z2095⟩,⟨(R u63 Z3025 63),(R Z7395 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4720 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1329,(R (R Z5864 u48 48) u112 112),Z1329,Z1329⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6939 u104 104),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3217,(R Z7685 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R Z589 u4 4),(R Z4978 u76 76),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u94 Z1482 94),Z6140,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2535 113),Z7098,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3452⟩,⟨⟨(R u15 Z761 15),(R (R Z5366 u86 86) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u34 Z1820 34),(R Z6282 u116 116),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2806,(R Z7220 u104 104),Z2806,Z2806⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4442 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1217 88),(R (R Z5713 u48 48) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2139,Z6668,Z2139,Z2139⟩,⟨Z3087,Z7479,Z3087,Z3087⟩⟩,⟨⟨Z406,(R (R Z4845 u48 48) u112 112),Z406,Z406⟩,⟨Z1377,Z5947,Z1377,Z1377⟩,⟨Z2340,Z6981,Z2340,Z2340⟩,⟨(R u127 Z3249 127),(R Z7801 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5013 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z6182,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2574 113),Z7139,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3510⟩,⟨⟨Z864,(R (R Z5401 u86 86) u106 106),Z864,Z864⟩,⟨Z1913,(R Z6424 u104 104),Z1913,Z1913⟩,⟨Z2871,Z7264,Z2871,Z2871⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4534,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1265,Z5774,Z1265,Z1265⟩,⟨Z2212,(R Z6707 u116 116),Z2212,Z2212⟩,⟨(R Z3122 u116 116),(R Z7617 u104 104),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z471,(R (R (R Z4917 u48 48) u76 76) u112 112),Z471,Z471⟩,⟨Z1400,Z6070,Z1400,Z1400⟩,⟨Z2367,(R Z7021 u104 104),Z2367,Z2367⟩,⟨(R u63 Z3268 63),(R (R Z7831 u104 104) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z713 94),(R Z5056 u76 76),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6214,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2664,Z7161,Z2664,Z2664⟩,Z3579⟩,⟨⟨Z961,(R (R (R Z5490 u48 48) u106 106) u112 112),Z961,Z961⟩,⟨(R u38 (R u34 Z1937 34) 38),Z6478,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u113 Z2947 113),Z7285,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4094 u76 76) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1048,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1048,Z1048⟩,⟨(R u38 Z2031 38),Z6607,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3002,Z7342,Z3002,Z3002⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4676,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1316,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1316,Z1316⟩,⟨Z2250,Z6915,Z2250,Z2250⟩,⟨(R Z3200 u30 30),(R Z7672 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4956 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1442 u84 84),Z6099,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2518 49),Z7049,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3375⟩,⟨⟨(R u79 Z747 79),(R Z5327 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1797,Z6260,Z1797,Z1797⟩,⟨(R u38 Z2767 38),Z7187,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R (R Z5643 u48 48) u112 112),Z1129,Z1129⟩,⟨(R Z2107 u33 33),(R Z6640 u104 104),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z3050 127),Z7421,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4761 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1333 94),(R (R Z5870 u48 48) u112 112),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6945,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u94 Z3221 94),(R Z7777 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,Z6147,Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R Z7104 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3458⟩,⟨⟨(R u79 Z786 79),(R (R Z5375 u86 86) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u34 Z1829 34),Z6288,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u127 Z2834 127),Z7225,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4456 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5736 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u34 Z2145 34),(R Z6679 u116 116),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3096,Z7484,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1387,Z6034,Z1387,Z1387⟩,⟨Z2344,Z7007,Z2344,Z2344⟩,⟨(R u127 Z3253 127),Z7808,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z693,(R Z5020 u76 76),Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6198,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2596 49),(R Z7145 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3531⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R (R Z5412 u48 48) u86 86) u112 112),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1922 u102 102),Z6444,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2889 88),Z7271,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4550,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1283,(R (R Z5784 u48 48) u112 112),Z1283,Z1283⟩,⟨Z2218,Z6884,Z2218,Z2218⟩,⟨(R u63 Z3128 63),Z7629,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z481,(R (R Z4937 u76 76) u86 86),Z481,Z481⟩,⟨Z1404,(R Z6076 u104 104),Z1404,Z1404⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z7029,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3291 127),Z7836,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z717 94),Z5100,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6220,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2668,Z7165,Z2668,Z2668⟩,Z3613⟩,⟨⟨(R Z967 u84 84),Z5510,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6488,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u113 Z2956 113),Z7289,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4108 u48 48) u76 76) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R (R Z5582 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2040,(R Z6619 u116 116),Z2040,Z2040⟩,⟨(R Z3012 u106 106),(R (R Z7380 u104 104) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4690,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1320 94),(R Z5851 u106 106),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2257,(R Z6925 u104 104),Z2257,Z2257⟩,⟨Z3208,Z7677,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z557 79),(R Z4966 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z6104,Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z7053,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5336 u48 48) u86 86) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,(R Z6268 u104 104),Z1809,Z1809⟩,⟨Z2781,(R Z7195 u104 104),Z2781,Z2781⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4356 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1156 88),Z5652,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2122,(R Z6650 u104 104),Z2122,Z2122⟩,⟨(R u127 Z3061 127),(R Z7431 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R (R Z4792 u86 86) u106 106),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1343,Z5883,Z1343,Z1343⟩,⟨Z2319,Z6969,Z2319,Z2319⟩,⟨(R u63 Z3232 63),Z7787,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4992 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1532 94),(R Z6160 u116 116),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z7111 u104 104),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5379 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u68 Z1853 68),Z6316,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u127 Z2846 127),Z7234,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3774⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z4496,(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨Z1235,(R (R Z5748 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u34 Z2151 34),(R Z6691 u116 116),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z3109,Z7488,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4894 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,Z6040,Z1392,Z1392⟩,⟨(R u38 Z2353 38),(R Z7013 u116 116),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3258 127),(R Z7821 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z5039 u76 76) u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6203,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R Z7152 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3540⟩,⟨⟨(R Z915 u86 86),(R Z5417 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u38 Z1928 38),Z6460,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2914 49),(R (R Z7275 u104 104) u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4626,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1288,(R Z5817 u106 106),Z1288,Z1288⟩,⟨Z2225,Z6897,Z2225,Z2225⟩,⟨(R u127 Z3153 127),Z7655,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z485,(R (R Z4941 u76 76) u86 86),Z485,Z485⟩,⟨(R u20 Z1408 20),Z6083,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2401,(R Z7034 u116 116),Z2401,Z2401⟩,⟨(R u127 Z3297 127),(R Z7843 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5144 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 (R u34 Z1729 34) 38),Z6225,(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨(R u49 Z2719 49),(R Z7171 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3617⟩,⟨⟨(R u20 Z979 20),Z5519,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1984,(R Z6575 u104 104),Z1984,Z1984⟩,⟨Z2977,Z7294,Z2977,Z2977⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25963 ok25963)
