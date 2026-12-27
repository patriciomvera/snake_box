import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s41662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 114362765885488) (lf 57349)) (node (lf 1237135) (lf 113262784528460) (lf 1237135) (lf 1237135)) (node (lf 6241755211) (lf 122608163454984) (lf 6241755211) (lf 6241755211)) (node (lf 13429734148749317144652) (lf 115454224302088) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476787339) (lf 3547567) (lf 990906279848017980) (lf 11476787339)) (node (lf 102816082649227) (lf 105563317338136) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852433491) (lf 860285396368900132) (lf 7852433491) (lf 7852433491)) (node (lf 16443662515) (lf 846753699786588172) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 3309941) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675118133396) (lf 113261375242286) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1810525) (lf 108864469516344) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259417144) (lf 114359141859348) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959644171) (lf 927848736091652124) (lf 3959644171) (lf 3959644171)) (node (lf 16980091037) (lf 7084387489496965791790) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 738667307118723080) (lf 7315693605) (lf 7315693605)) (node (lf 1007727) (lf 8117459195324550135844) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335435) (lf 3309861) (lf 1099008059235991600) (lf 1335435)) (node (lf 532513) (lf 1135024766928781398) (lf 532513) (lf 532513)) (node (lf 1504262753983447054) (lf 134153237331976) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7449960495) (lf 1098987168514752520) (lf 7449960495) (lf 7449960495))) (node (node (lf 702640716170477700) (lf 3490127) (lf 1098992671576195142) (lf 702640716170477700)) (node (lf 91277957943850287122169894) (lf 8043645190834743672856) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443416725) (lf 1099000915631702052) (lf 16443416725) (lf 16443416725)) (node (lf 13724936103172250681428) (lf 8117459182130410602508) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10537312403) (lf 3359103) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161190) (lf 138550679928886) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725718491165) (lf 945860937725395004) (lf 68725718491165) (lf 68725718491165)) (node (lf 114248065300118170422165562) (lf 9002902902068126203924) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 33537051025429) (lf 12886237248) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788228421268019740704) (lf 9150539923744552026166) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6912794663) (lf 81367618715656) (lf 6912794663) (lf 6912794663)) (node (lf 1958079) (lf 114360349753382) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074183301) (lf 3522863) (lf 1098981670956531768) (lf 11074183301)) (node (lf 1351717) (lf 9664299024) (lf 1351717) (lf 1351717)) (node (lf 131955422773392) (lf 1062954524816015372) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129856913457) (lf 1098999263142838280) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745222795) (lf 3318163) (lf 8560235117180634153034) (lf 11745222795)) (node (lf 1369129474381430800) (lf 9298275989428408090648) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9076798001593970114710) (lf 990896932791222314) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461525) (lf 8707854071681992327180) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3691192343) (lf 878297594512916496) (lf 3691192343) (lf 3691192343)) (node (lf 94902964506261946789871642) (lf 136352327729216) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 193522637176864) (lf 1004423676470984774) (lf 193522637176864) (lf 193522637176864)) (node (lf 68727329366077) (lf 8707908119275567382548) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521223348365) (lf 16644333688) (lf 88521223348365) (lf 88521223348365)) (node (lf 5302181895) (lf 981901273039798348) (lf 5302181895) (lf 5302181895)) (node (lf 8121098345) (lf 1062939679260966920) (lf 8121098345) (lf 8121098345)) (node (lf 17249018097) (lf 8560181056392919564330) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13745036271621) (lf 3506487) (lf 134154378182712) (lf 13745036271621)) (node (lf 15503646887) (lf 9298023783451228373008) (lf 15503646887) (lf 15503646887)) (node (lf 133605361361107) (lf 860290892853379092) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731837160) (lf 7305658327697637818380) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 87970662170764) (lf 3260777) (lf 8707854110164899299410) (lf 87970662170764)) (node (lf 133603213598867) (lf 9297978754052024352796) (lf 133603213598867) (lf 133603213598867)) (node (lf 12765696388745191374874) (lf 122609640030256) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16712130791) (lf 765693304271880212) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759301653) (lf 878307490654584856) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150619963546) (lf 131955623329876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 120960239263836) (lf 1990887) (lf 1990887)) (node (lf 141304224653533) (lf 7305712384087305895972) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270359) (lf 878307492667850806) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 105012755791880) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 103358119936008) (lf 16846266603) (lf 16846266603)) (node (lf 3244301) (lf 111055640920112) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 115462680231984) (lf 155655)) (node (lf 1826959) (lf 136352529055820) (lf 1826959) (lf 1826959)) (node (lf 51132458688525) (lf 111063492804616) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104396091627) (lf 134148203675656) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 3293509) (lf 8117513251714218213436) (lf 13624500363)) (node (lf 1053944579064422562) (lf 117657945423896) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6241820693) (lf 1004411579561197604) (lf 6241820693) (lf 6241820693)) (node (lf 16846315699) (lf 990868890009927692) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 65424767508531) (lf 131953073193006) (lf 65424767508531) (lf 65424767508531)) (node (lf 6241869853) (lf 13960208440) (lf 6241869853) (lf 6241869853)) (node (lf 16712130793) (lf 7305757411287486660628) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537361555) (lf 1080971123422527516) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 9150449847353957941294) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 76969572139016) (lf 15906709733) (lf 15906709733)) (node (lf 2105591) (lf 7748542328248197529636) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3227943) (lf 8560199075189475590194) (lf 872488965)) (node (lf 10805780625) (lf 1135039060579942512) (lf 10805780625) (lf 10805780625)) (node (lf 131405666967751) (lf 860277698176778252) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194343) (lf 1044946171204288520) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771370446980) (lf 3277139) (lf 8560280150977884684358) (lf 85771370446980)) (node (lf 96218744414351) (lf 963853888912982040) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426781003847) (lf 105014500982822) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028083) (lf 7748542315054057996300) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537345173) (lf 3473791) (lf 10537345173) (lf 10537345173)) (node (lf 66524816023607) (lf 116560715481146) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053717661) (lf 1044957721713770556) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980598971) (lf 8707773011286746021908) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569869) (lf 13825761358) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 954868679756578880) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257863) (lf 990873288056143880) (lf 15638257863) (lf 15638257863)) (node (lf 8658067569) (lf 990906278371622950) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617319431) (lf 3260721) (lf 990900775847247928) (lf 2617319431)) (node (lf 1315106069256880132) (lf 119856431841296) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1728595) (lf 1004392886789505044) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 666609714423037964) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892968591) (lf 3473761) (lf 8707854105766852788298) (lf 13892968591)) (node (lf 1466419) (lf 105563585773596) (lf 1466419) (lf 1466419)) (node (lf 16711852185) (lf 1098983323848310826) (lf 16711852185) (lf 16711852185)) (node (lf 9298276040563618513108) (lf 738671705970737172) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838921751) (lf 963877532305375248) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124557991190806554) (lf 14362001484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876645) (lf 1062958376529264710) (lf 876645) (lf 876645)) (node (lf 114852675792889672658288700) (lf 7453250307880231714852) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719763613) (lf 16913031292) (lf 121508719763613) (lf 121508719763613)) (node (lf 127008023109831) (lf 981902372551442508) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016103) (lf 891803990382395400) (lf 16712016103) (lf 16712016103)) (node (lf 3162371) (lf 8117477213021594533930) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9739988966106397196292) (lf 3277113) (lf 1062970465587003448) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 9298113855443775946768) (lf 15637733541) (lf 15637733541)) (node (lf 120410953375891) (lf 1004413777510744084) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011597586640) (lf 76969572433932) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 114359947894924) (lf 3309933) (lf 9003074072938827055186) (lf 114359947894924)) (node (lf 16443220147) (lf 954848888547278876) (lf 16443220147) (lf 16443220147)) (node (lf 121510733439131) (lf 127558314950704) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577880247) (lf 9002776801278559600660) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330320810210796666888) (lf 981891931351760920) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723839311931) (lf 136353804124246) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 1044957723190165586) (lf 1925315) (lf 1925315)) (node (lf 139104664527037) (lf 114360215601188) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 188431) (lf 963877534855512118) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 105014366601224) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 115454224236552) (lf 16040943787) (lf 16040943787)) (node (lf 3375377) (lf 127550328602672) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 134154378182704) (lf 1138821)) (node (lf 2214830097) (lf 981897981551394894) (lf 2214830097) (lf 2214830097)) (node (lf 7315496973) (lf 115461539381256) (lf 7315496973) (lf 7315496973)) (node (lf 131957302051044) (lf 945859281344233480) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 15944059559941) (lf 3457353) (lf 7748542346939895201862) (lf 15944059559941)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 945860936114782244) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867123) (lf 7453331359479384997900) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855654) (lf 105565330604086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820749) (lf 127556167467064) (lf 6241820749) (lf 6241820749)) (node (lf 17249018089) (lf 8117414150532183326740) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550627475) (lf 11678277678) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 9150539919346505515054) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 114358604627976) (lf 15906676901) (lf 15906676901)) (node (lf 2056439) (lf 9002920925262728740900) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 8707809056576439468082) (lf 1409392645)) (node (lf 303139) (lf 6420151563962208682000) (lf 303139) (lf 303139)) (node (lf 8781650092566125297862) (lf 860290892316508172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943791) (lf 127557308317704) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3359063) (lf 9003056051943247773766) (lf 3154255887)) (node (lf 1071961176664260774) (lf 7896134288639582126104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1540295949585891350) (lf 1098983323579875366) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16980549875) (lf 9002920912068589207564) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295441557) (lf 1597475) (lf 14295441557) (lf 14295441557)) (node (lf 1405189058262908952) (lf 136351925076026) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 138553297944732) (lf 1099000917242314812) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846250171) (lf 1062963871201722388) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663780156267462668) (lf 14228676692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 9150512907644345892928) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 765702099425329160) (lf 16577781959) (lf 16577781959)) (node (lf 1056889) (lf 990885382684278826) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4765048839) (lf 3195187) (lf 114362765885496) (lf 4765048839)) (node (lf 1368103) (lf 7822203192758487072784) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 1004396185324437524) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132188991536) (lf 936830095748923404) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 26939175837705) (lf 3162467) (lf 9003074068540780544074) (lf 26939175837705)) (node (lf 12550856883) (lf 117658213859356) (lf 12550856883) (lf 12550856883)) (node (lf 136353804877976) (lf 105015977410608) (lf 136353804877976) (lf 136353804877976)) (node (lf 8121147479) (lf 7453223277486374420500) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429659287) (lf 1135014318145765392) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393259) (lf 16912449612) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 1004418179181199434) (lf 942187) (lf 942187)) (node (lf 139105067245789) (lf 846766893926055972) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730829) (lf 107214061273134) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035941177349128326) (lf 1135039055815114828) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712081641) (lf 801734195516096520) (lf 16712081641) (lf 16712081641)) (node (lf 3260675) (lf 990906278640058410) (lf 3260675) (lf 3260675)))) (node (node (node (lf 5033271307) (lf 3277117) (lf 936857586761252924) (lf 5033271307)) (node (lf 15570616484) (lf 85772107743256) (lf 15570616484) (lf 15570616484)) (node (lf 8043744303020015894674) (lf 1004423673115541524) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 114358604922892) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 3441009) (lf 5570207763) (lf 5570207763)) (node (lf 12684927125) (lf 8043708243428550230044) (lf 12684927125) (lf 12684927125)) (node (lf 120410684874907) (lf 105015306289202) (lf 120410684874907) (lf 120410684874907)) (node (lf 9150697582724241866934) (lf 945837291111579668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893333) (lf 10469269532) (lf 10268893333) (lf 10268893333)) (node (lf 1423205656265465884) (lf 138553095848026) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 8929278100447367282850) (lf 1062972122370768988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345131196) (lf 7453331372673524531236) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319063) (lf 1135014320695902262) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 105014769303560) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 134148203610120) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522833) (lf 114361826246704) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1062970465587003440) (lf 1138823)) (node (lf 4362346521) (lf 1080980471888609364) (lf 4362346521) (lf 4362346521)) (node (lf 43435743043599) (lf 127556167467016) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 909835981346619400) (lf 1957999) (lf 1957999))) (node (node (lf 9887797112474035109892) (lf 3359055) (lf 9002920943954426413126) (lf 9887797112474035109892)) (node (lf 26941189316623) (lf 8855220865286147522584) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330785941) (lf 1044957720103157796) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528306045013) (lf 8707709956493916209164) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182981046451145187332) (lf 3391869) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 100617327796375) (lf 117659958689846) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 134153237332024) (lf 6241755165) (lf 6241755165)) (node (lf 8389615723) (lf 936857584076898324) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698373275) (lf 13087719478) (lf 14698373275) (lf 14698373275)) (node (lf 35737953509409) (lf 9297996782744185028662) (lf 35737953509409) (lf 35737953509409)) (node (lf 7047274567) (lf 1062926485121237000) (lf 7047274567) (lf 7047274567)) (node (lf 2023663) (lf 9002956954059747770404) (lf 2023663) (lf 2023663)))) (node (node (node (lf 172037) (lf 3309867) (lf 114361826246712) (lf 172037)) (node (lf 1351843) (lf 95667175669776) (lf 1351843) (lf 1351843)) (node (lf 8781650092016033906830) (lf 945860934504169484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 1062964968028782600) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 3539287) (lf 1044949476316086346) (lf 9731956875)) (node (lf 35737416622097) (lf 9298113859841822457880) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430134423) (lf 860290894329774122) (lf 14430134423) (lf 14430134423)) (node (lf 16980582645) (lf 1062963870664851468) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822122132367603810436) (lf 878287698908119056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33539064487963) (lf 116561118134336) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827031) (lf 114362498408518) (lf 1827031) (lf 1827031)) (node (lf 68727732084797) (lf 8707809040083765051412) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121506572230805) (lf 16107044899) (lf 121506572230805) (lf 121506572230805)) (node (lf 1459221260487196676) (lf 9150666030031676768320) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1908841) (lf 909817289648668680) (lf 1908841) (lf 1908841)) (node (lf 1056833) (lf 1062942977796014122) (lf 1056833) (lf 1056833)))) (node (node (node (lf 13355901063) (lf 3326259) (lf 115462680231992) (lf 13355901063)) (node (lf 12282355879) (lf 7896026197850478526480) (lf 12282355879) (lf 12282355879)) (node (lf 12470512453668838203410) (lf 1004400583371014164) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 141303419347177) (lf 7305649320498383061004) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10035244966473436872712) (lf 3309923) (lf 1062970472298020956) (lf 10035244966473436872712)) (node (lf 16308986035) (lf 138548935098396) (lf 16308986035) (lf 16308986035)) (node (lf 51133398278219) (lf 122609103093808) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986798679) (lf 9002749779680795328532) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429642887) (lf 13087473688) (lf 14429642887) (lf 14429642887)) (node (lf 138001260044443) (lf 136353267253326) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 1044957722653294666) (lf 1990885) (lf 1990885)) (node (lf 139105067049149) (lf 945846087204601892) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414157133615939724) (lf 1080971124630487086) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581641) (lf 9298140914424935563348) (lf 581641) (lf 581641)) (node (lf 7315742763) (lf 1044928579017981960) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 114361155076144) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597722763) (lf 3440961) (lf 936859785784541244) (lf 9597722763)) (node (lf 32438747488267) (lf 9297861658262689251352) (lf 32438747488267) (lf 32438747488267)) (node (lf 1744981) (lf 1099000914557960212) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 7305712370893166362636) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 3539313) (lf 12013707411) (lf 12013707411)) (node (lf 103366039732372) (lf 100067235512366) (lf 103366039732372) (lf 103366039732372)) (node (lf 8191345281055680184474) (lf 1044940128856637490) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077753) (lf 8117369114535909539860) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 878301993364799516) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 7084369475098456277038) (lf 139100906021021) (lf 139100906021021)) (node (lf 860261) (lf 1099005867393450088) (lf 860261) (lf 860261)) (node (lf 9445872510601273245884) (lf 9002857874867945439268) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1269911) (lf 1116999922454822970) (lf 1269911) (lf 1269911)) (node (lf 981897982089117834) (lf 122607492284424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930661) (lf 103358120001544) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277077) (lf 1098981670956531760) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 990902974870536240) (lf 90117)) (node (lf 1564823) (lf 116553870311459) (lf 1564823) (lf 1564823)) (node (lf 7315497035) (lf 108864469516296) (lf 7315497035) (lf 7315497035)) (node (lf 13429788193594314408012) (lf 120952453529608) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624270987) (lf 3178821) (lf 1044949475376562236) (lf 13624270987)) (node (lf 129205167055019) (lf 10201169944) (lf 129205167055019) (lf 129205167055019)) (node (lf 5704933397) (lf 105014366765092) (lf 5704933397) (lf 5704933397)) (node (lf 16577880275) (lf 891789696731381772) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 3342709) (lf 14161240211) (lf 14161240211)) (node (lf 134153036398740) (lf 116559910174766) (lf 134153036398740) (lf 134153036398740)) (node (lf 6241869909) (lf 122608834625592) (lf 6241869909) (lf 6241869909)) (node (lf 13872528070710125199416) (lf 990873288056438804) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107127819) (lf 963877533110681628) (lf 6107127819) (lf 6107127819)) (node (lf 1135012671898730652) (lf 9297996778346138517550) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 958565) (lf 747674506507681800) (lf 958565) (lf 958565)) (node (lf 974959) (lf 8707755005684329529380) (lf 974959) (lf 974959)))) (node (node (node (lf 1597579) (lf 3326245) (lf 891810587452309554) (lf 1597579)) (node (lf 10805813401) (lf 1117012567442522202) (lf 10805813401) (lf 10805813401)) (node (lf 114912858300615) (lf 134155384815624) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449927727) (lf 114362765885448) (lf 7449927727) (lf 7449927727))) (node (node (lf 702640716170477700) (lf 3539279) (lf 8117513257211776352326) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 8855301930079440338968) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206549) (lf 860280998456541222) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724918087124272316500) (lf 8560181039900245147660) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220161174) (lf 105565599039546) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103053766869) (lf 990896933999181884) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599027) (lf 936859783100186644) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537050976269) (lf 13087801408) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115624304800) (lf 9150566947541339553850) (lf 106115624304800) (lf 106115624304800)) (node (lf 108203214782563847118569510) (lf 846758097832804360) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 9445859000902036996286) (lf 1062940778772693030) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 90169886736517) (lf 3178801) (lf 909835981346619448) (lf 90169886736517)) (node (lf 160531180961796) (lf 113259361976336) (lf 160531180961796) (lf 160531180961796)) (node (lf 131955422773392) (lf 1062972117002059788) (lf 131955422773392) (lf 131955422773392)) (node (lf 70926084186217) (lf 1062977062656868360) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706443) (lf 3375457) (lf 8707809069770579001418) (lf 13892706443)) (node (lf 1369155863667154990) (lf 95667980976156) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16711868629) (lf 1044940128319766570) (lf 16711868629) (lf 16711868629)) (node (lf 16980549861) (lf 9003001976861882023948) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838675991) (lf 878301992559493136) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665770) (lf 138551351017536) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193522637176864) (lf 1044943978019749958) (lf 193522637176864) (lf 193522637176864)) (node (lf 68727329235005) (lf 9003056024455457079316) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506840682645) (lf 16644595832) (lf 121506840682645) (lf 121506840682645)) (node (lf 6912925767) (lf 1080980466318344268) (lf 6912925767) (lf 6912925767)) (node (lf 13282196226605860044900) (lf 1098968476816801800) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249018049) (lf 8707755008982864412714) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1140924421) (lf 3522871) (lf 990907372917112888) (lf 1140924421)) (node (lf 15503515783) (lf 981863889644388368) (lf 15503515783) (lf 15503515783)) (node (lf 120410819158163) (lf 1004406080929234964) (lf 120410819158163) (lf 120410819158163)) (node (lf 1085498367919587536) (lf 936839991353720844) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 936836693155233932) (lf 3178861) (lf 9003002015344788996178) (lf 936836693155233932)) (node (lf 8929061901273685835922) (lf 9297996768450533867548) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765696388745191309338) (lf 120959097602096) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16712130775) (lf 6936741465019331723284) (lf 16712130775) (lf 16712130775))) (node (node (lf 31337759301641) (lf 89620398833688) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227823600260169882) (lf 136353669906516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 127557308317759) (lf 1892547) (lf 1892547)) (node (lf 141304224653501) (lf 846766893926121508) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270351) (lf 107214598144054) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 122604941836296) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 108856349163528) (lf 15906726091) (lf 15906726091)) (node (lf 3260685) (lf 13959102512) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 120960238452784) (lf 155659)) (node (lf 8191210140627507527822) (lf 138546787221539) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710733) (lf 122609103093768) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091621) (lf 891816085010481160) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 8707854098070271393852) (lf 7453250302387237781643)) (node (lf 1053937981793255562) (lf 119856968712216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672045589) (lf 909832139095752740) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 1044912086343680012) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944596496403) (lf 3449251) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 136351119769646) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605909) (lf 115461539381304) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956283625) (lf 7453331363877431509012) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361547) (lf 1116999920441557020) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 9298023799943902789678) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 846753699786227720) (lf 16443580645) (lf 16443580645)) (node (lf 2105583) (lf 8117477209723059650596) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 8707773027779420438578) (lf 1409359877)) (node (lf 12953329817) (lf 1135043458626453624) (lf 12953329817) (lf 12953329817)) (node (lf 114912858267791) (lf 860278797688422412) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 1062960569982205960) (lf 16175194319) (lf 16175194319))) (node (node (lf 85771571798148) (lf 3293523) (lf 8707854103567829532742) (lf 85771571798148)) (node (lf 131403384971431) (lf 981868287690899480) (lf 131403384971431) (lf 131403384971431)) (node (lf 47834326425623) (lf 860290894061338662) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641320661) (lf 8117477196528920117260) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108525703317) (lf 3506559) (lf 117108525703317) (lf 117108525703317)) (node (lf 66524279136281) (lf 117660227125306) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553297944788) (lf 1062954528037240892) (lf 138553297944788) (lf 138553297944788)) (node (lf 16846315739) (lf 9002920916466635718676) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 13826023502) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 140750441922720) (lf 963875879145537600) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638257831) (lf 1044916484389896200) (lf 15638257831) (lf 15638257831)) (node (lf 1056893) (lf 93462246850602) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4764803079) (lf 3309873) (lf 1044943972181000248) (lf 4764803079)) (node (lf 1315106069256880132) (lf 131951059927056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033618231379) (lf 860278798225293332) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577312605488510992432) (lf 6936642381429482881036) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842263877932630150) (lf 3490145) (lf 9003002010946742485066) (lf 7600842263877932630150)) (node (lf 63225878470707) (lf 10469605404) (lf 63225878470707) (lf 63225878470707)) (node (lf 16644751572) (lf 105015306240048) (lf 16644751572) (lf 16644751572)) (node (lf 2023543) (lf 738671706507608084) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 981891930814890000) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648939) (lf 14630469708) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 1098987173548294214) (lf 942181) (lf 942181)) (node (lf 114852675792889672121417788) (lf 936842191987621924) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386137229) (lf 878301994572759086) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393151111) (lf 1080983764853276748) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803301) (lf 1044926379994693640) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195139) (lf 8560199070791429079082) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1138699) (lf 3359035) (lf 1098999263142838328) (lf 1138699)) (node (lf 1360036) (lf 9298140877041540218896) (lf 1360036) (lf 1360036)) (node (lf 133605092909203) (lf 122609506353172) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 846753699786522636) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 3342701) (lf 8707908158857985982556) (lf 1204243)) (node (lf 12013838485) (lf 981870486714155036) (lf 12013838485) (lf 12013838485)) (node (lf 138003542139083) (lf 129755190755376) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781975) (lf 81367618945044) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345598996) (lf 1080971123154092056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860061) (lf 138552827412566) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925283) (lf 1098993770618060882) (lf 1925283) (lf 1925283)) (node (lf 139104664395965) (lf 1044925280483213348) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 516119) (lf 981891933365026870) (lf 516119) (lf 516119)) (node (lf 12175328519692063703115) (lf 122606552645640) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16846250187) (lf 120952453464072) (lf 16846250187) (lf 16846250187)) (node (lf 3440913) (lf 129749620293680) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 990907372917112880) (lf 1204357)) (node (lf 4362346525) (lf 1080977173353726030) (lf 4362346525) (lf 4362346525)) (node (lf 59929625468941) (lf 122609640030216) (lf 59929625468941) (lf 59929625468941)) (node (lf 138554573168874) (lf 990895278289027080) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 42333143965709) (lf 3162443) (lf 8117477228414757322822) (lf 42333143965709)) (node (lf 26941189349415) (lf 6715398552731947221016) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416787) (lf 990896932388569124) (lf 16443416787) (lf 16443416787)) (node (lf 68727329415253) (lf 936852085981806604) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182981046451145187346) (lf 3219847) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 93696104730989123407855638) (lf 12214435894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 127558314950712) (lf 8389369941) (lf 8389369941)) (node (lf 1153058410315284712) (lf 8560136008302017871892) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111123) (lf 13087653934) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 9150666020136072118318) (lf 1564847) (lf 1564847)) (node (lf 16443547813) (lf 945832893064773640) (lf 16443547813) (lf 16443547813)) (node (lf 2056431) (lf 990906278237405220) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 8707854092572713254962) (lf 2483134469)) (node (lf 319523) (lf 7084234350616960499728) (lf 319523) (lf 319523)) (node (lf 8191291231262545068174) (lf 891817738975625228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 129756331606024) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 3408215) (lf 9003074066341757288518) (lf 5301739535)) (node (lf 1071961176664260750) (lf 9298086838244058185752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1540295949585793046) (lf 105014769352746) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16443662549) (lf 945870280353005580) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537312389) (lf 107214597963811) (lf 10537312389) (lf 10537312389)) (node (lf 1405189058732695576) (lf 138550948364346) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1135028616763703452) (lf 909835981346619455) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846119099) (lf 1098992668220751892) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 14362632278) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 696397) (lf 8855392024062220468288) (lf 696397) (lf 696397)) (node (lf 16577781927) (lf 90163174998024) (lf 16577781927) (lf 16577781927)) (node (lf 8658034753) (lf 7453286339975785627690) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208351879) (lf 3227955) (lf 990902974870536248) (lf 11208351879)) (node (lf 56628540203047) (lf 9150368766067990708240) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470512453668972429395) (lf 105013292957716) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 132507192107241) (lf 8707529812508821061644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035172900632860393480) (lf 3195235) (lf 990907380701823058) (lf 10035172900632860393480)) (node (lf 12282388627) (lf 119857237147676) (lf 12282388627) (lf 12282388627)) (node (lf 16644751512) (lf 122608163455024) (lf 16644751512) (lf 16644751512)) (node (lf 8121147447) (lf 936838892378947604) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 878287699444989976) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 116562057658446) (lf 102816351084699) (lf 102816351084699)) (node (lf 13060808272824844976162) (lf 1004423676739420234) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 139105067245757) (lf 891802890870849572) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6936696433977169445004) (lf 927848737299611694) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575395639430) (lf 1135043453861691468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465828) (lf 891806189405683720) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3285391) (lf 1044949474168602666) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2885804043) (lf 3350935) (lf 7748524327043827548220) (lf 2885804043)) (node (lf 1900710) (lf 7084252369413516525592) (lf 1900710) (lf 1900710)) (node (lf 8929188018558074372242) (lf 1044957719029415956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896979) (lf 990868890009862156) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570453523) (lf 3457393) (lf 5570453523) (lf 5570453523)) (node (lf 16443220133) (lf 8043735265026314502172) (lf 16443220133) (lf 16443220133)) (node (lf 138003407855771) (lf 860290894866645042) (lf 138003407855771) (lf 138003407855771)) (node (lf 2039929) (lf 990873288056373268) (lf 2039929) (lf 2039929))) (node (node (lf 10805780629) (lf 10940022812) (lf 10805780629) (lf 10805780629)) (node (lf 12953559227) (lf 136355548954736) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 1099000919389798492) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345000124) (lf 936852087592419364) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319055) (lf 927848738104918074) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 12818186248) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 97860293378056) (lf 1941613) (lf 1941613)) (node (lf 3178773) (lf 990895278289027120) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1098999263142838320) (lf 1204359)) (node (lf 270361) (lf 981902379597906006) (lf 270361) (lf 270361)) (node (lf 1504262753983479878) (lf 127558314950664) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 7584211047) (lf 114362497417224) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797112474236461060) (lf 3408207) (lf 990906280519106630) (lf 9887797112474236461060)) (node (lf 61026184060967) (lf 8043600154838469885976) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704470319253) (lf 1062954526426628132) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329300565) (lf 9002857861673805905932) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 86321931657363) (lf 3416479) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418983) (lf 119858981978166) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 134155384815672) (lf 8389369885) (lf 8389369885)) (node (lf 8389615707) (lf 7748524305053594992660) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 12483584058) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 70922862534705) (lf 7822284278442500816950) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047274535) (lf 1098955282677071880) (lf 7047274535) (lf 7047274535)) (node (lf 2023647) (lf 8707854084876131860516) (lf 2023647) (lf 2023647)))) (node (node (node (lf 303109) (lf 3326251) (lf 945859281344233528) (lf 303109)) (node (lf 1368227) (lf 100065222246416) (lf 1368227) (lf 1368227)) (node (lf 132505178595473) (lf 990896930777956364) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 1098993765584617480) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 3359067) (lf 1062963874825601098) (lf 9731956871)) (node (lf 62126769446959) (lf 8043744270026546003992) (lf 62126769446959) (lf 62126769446959)) (node (lf 16577650887) (lf 909832139498405930) (lf 16577650887) (lf 16577650887)) (node (lf 136905641205973) (lf 1098992667683880972) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237015) (lf 9663963152) (lf 1237015) (lf 1237015)) (node (lf 67624059232307) (lf 117660629778496) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827023) (lf 945864786217418822) (lf 1827023) (lf 1827023)) (node (lf 68727732019261) (lf 9002956945263654748180) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 103914386186381) (lf 16107462768) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 9298239982621621616704) (lf 1630279) (lf 1630279)) (node (lf 7584161895) (lf 114360215437320) (lf 7584161895) (lf 7584161895)) (node (lf 17249050873) (lf 7453331375972059414570) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 120960238452792) (lf 13356032135)) (node (lf 11745419399) (lf 9297996761853464100880) (lf 11745419399) (lf 11745419399)) (node (lf 120410953392339) (lf 105013293023252) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507057856721) (lf 7453223273088327909388) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035244966473436856328) (lf 3342691) (lf 1098999269317050460) (lf 10035244966473436856328)) (node (lf 102816619585683) (lf 7084333436405832597532) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033349713947) (lf 13960208432) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986798647) (lf 747678905762365460) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429905047) (lf 878297595049787416) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 138552290541646) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 1062972121162809418) (lf 1876163) (lf 1876163)) (node (lf 141304224719085) (lf 990882084149395492) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414155484147122316) (lf 1116999921649516590) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047012361) (lf 9298239996915272777818) (lf 7047012361) (lf 7047012361)) (node (lf 8255266859) (lf 1062942977795899400) (lf 8255266859) (lf 8255266859)) (node (lf 3211529) (lf 990889780730806320) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10403029131) (lf 3473729) (lf 8117477222917199183932) (lf 10403029131)) (node (lf 10994736881380318601250) (lf 95667712540696) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241820755) (lf 860280998322323492) (lf 6241820755) (lf 6241820755)) (node (lf 16577896691) (lf 936846588423585804) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 3178869) (lf 14161191059) (lf 14161191059)) (node (lf 134153036513444) (lf 102266258800686) (lf 134153036513444) (lf 134153036513444)) (node (lf 9224371956933029675162) (lf 1044957721042681906) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259515496) (lf 846758097833099284) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107144219) (lf 878304192388087836) (lf 6107144219) (lf 6107144219)) (node (lf 12953559197) (lf 819750794793762862) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 1099008064269221996) (lf 7047258149) (lf 7047258149)) (node (lf 1056887) (lf 7453376408669798318116) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 1135014320964337722) (lf 1269903) (lf 1269903)) (node (lf 1053955576127045770) (lf 12818251784) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930637) (lf 108856349229064) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293461) (lf 114362497417264) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 1044946171204288560) (lf 155653)) (node (lf 1826967) (lf 119859854393420) (lf 1826967) (lf 1826967)) (node (lf 5167996941) (lf 122608834625544) (lf 5167996941) (lf 5167996941)) (node (lf 13429788191944845590604) (lf 127550328602632) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476885643) (lf 3227973) (lf 1062963873886076988) (lf 11476885643)) (node (lf 129205167022219) (lf 113259898847256) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327135158293) (lf 860290893927120932) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 909804095509299212) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 3252619) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 117659421818926) (lf 1499191) (lf 1499191)) (node (lf 6241869901) (lf 111063492804664) (lf 6241869901) (lf 6241869901)) (node (lf 136905775554793) (lf 1044916484390191124) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107389979) (lf 981870486713819164) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 7822284274044454305838) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 76969035268104) (lf 7852564517) (lf 7852564517)) (node (lf 14093889000144529899582) (lf 9002902910864219226148) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 1597587) (lf 3162407) (lf 7748524321546269409330) (lf 1597587)) (node (lf 10805813393) (lf 1135026965952036954) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967755) (lf 860268902083624972) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449731119) (lf 945866977925742600) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174300680324) (lf 3162451) (lf 8707809067571555745862) (lf 79174300680324)) (node (lf 91277957943850287122137102) (lf 9298023787849274884120) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653364884) (lf 105014500917286) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936101522781798484) (lf 9002902897670079692812) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295408787) (lf 3408255) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220062870) (lf 12482871354) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510733455517) (lf 1004423675799896124) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599019) (lf 8117477200926966628372) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237020685) (lf 622627) (lf 51129237020685) (lf 51129237020685)) (node (lf 140750441922748) (lf 9298140900131284402234) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040927463) (lf 909808493555515400) (lf 16040927463) (lf 16040927463)) (node (lf 2105473) (lf 936859784308146214) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3211569) (lf 114362497417272) (lf 1105927)) (node (lf 160535408844834) (lf 116557896908816) (lf 160535408844834) (lf 160535408844834)) (node (lf 131955422773392) (lf 1098983321835044876) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129722695729) (lf 1099005860212703240) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222791) (lf 3408225) (lf 9002956974950468698186) (lf 11745222791)) (node (lf 1369155862660497424) (lf 100066027552796) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14430150809) (lf 1044957720505810986) (lf 14430150809) (lf 14430150809)) (node (lf 16980549845) (lf 8707908114877520871436) (lf 16980549845) (lf 16980549845))) (node (node (lf 3691175955) (lf 878307490117713936) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 13825065036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 23623368736) (lf 1044957722384859206) (lf 23623368736) (lf 23623368736)) (node (lf 68726792364093) (lf 9003074038853966594068) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638221) (lf 16912449571) (lf 103914654638221) (lf 103914654638221)) (node (lf 5839052807) (lf 1117009263874179148) (lf 5839052807) (lf 5839052807)) (node (lf 136905372803303) (lf 765703198936973320) (lf 136905372803303) (lf 136905372803303)) (node (lf 17248952513) (lf 936859784576581674) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1677795333) (lf 3178809) (lf 1098993765584617528) (lf 1677795333)) (node (lf 100617059360903) (lf 1134986279256686608) (lf 100617059360903) (lf 100617059360903)) (node (lf 133604958691475) (lf 891817739512496148) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837136) (lf 7453250294686092181516) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114358941237388) (lf 3244397) (lf 8707908153360427843666) (lf 114358941237388)) (node (lf 12685041829) (lf 864776895462899740) (lf 12685041829) (lf 12685041829)) (node (lf 121510733439179) (lf 122610311200816) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130743) (lf 7453250299084138692628) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 107212584878104) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548349) (lf 138552693194836) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 129756331606079) (lf 1892515) (lf 1892515)) (node (lf 141304224522429) (lf 891802890870915108) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 221207) (lf 927848737836482614) (lf 221207) (lf 221207)) (node (lf 43435877294091) (lf 105013292728328) (lf 43435877294091) (lf 43435877294091)) (node (lf 15906726059) (lf 111055640854536) (lf 15906726059) (lf 15906726059)) (node (lf 3293453) (lf 115454224302128) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 9518673074317735018500) (lf 3490077) (lf 127557308317744) (lf 9518673074317735018500)) (node (lf 1318945) (lf 138551552344140) (lf 1318945) (lf 1318945)) (node (lf 7315628109) (lf 13960208392) (lf 7315628109) (lf 7315628109)) (node (lf 1135039063399416036) (lf 909830483788398600) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155085) (lf 3375433) (lf 8707908141265799938108) (lf 1155085)) (node (lf 1053944578863022218) (lf 131951596797976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7852433429) (lf 1004413778584485924) (lf 7852433429) (lf 7852433429)) (node (lf 9224480056519836713138) (lf 1062926485121597452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496389) (lf 3506553) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424633258007) (lf 138550143057966) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398294557) (lf 120959097602104) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018101) (lf 936852086518677524) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 954858784151928878) (lf 1581247) (lf 1581247)) (node (lf 15638241445) (lf 891789696731021320) (lf 15638241445) (lf 15638241445)) (node (lf 2105567) (lf 8560199067492894195748) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 990906279176929330) (lf 2483101701)) (node (lf 12953329809) (lf 5756068777307456864272) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717255) (lf 105012756086796) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 1098989367538040840) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 3342675) (lf 9003002008747719229510) (lf 1171471)) (node (lf 131403384971407) (lf 1134990677303197720) (lf 131403384971407) (lf 131403384971407)) (node (lf 1540295949585891398) (lf 1004413778718703654) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16712114419) (lf 8560199054298754662412) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876933) (lf 3539327) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023577) (lf 119859250413626) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510666338460) (lf 1062972120223285308) (lf 121510666338460) (lf 121510666338460)) (node (lf 16846315707) (lf 990906277163663380) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 14227767331) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 981890277923455040) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1062930883167813640) (lf 16040911047) (lf 16040911047)) (node (lf 8658067521) (lf 909820588183650346) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617368583) (lf 3326257) (lf 1062958370958917688) (lf 2617368583)) (node (lf 1351813) (lf 136349106503696) (lf 1351813) (lf 1351813)) (node (lf 47834460741651) (lf 1004393986301149204) (lf 47834460741651) (lf 47834460741651)) (node (lf 13577380161132323242032) (lf 7305577262904345001996) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1187857) (lf 3514795) (lf 8707908148962381332554) (lf 1187857)) (node (lf 11289920813158002606098) (lf 113260167282716) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14363033752) (lf 12818251824) (lf 14363033752) (lf 14363033752)) (node (lf 8121147507) (lf 6936714443421567451156) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893319) (lf 1080971122617221136) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648923) (lf 16107044940) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 1099000917913403462) (lf 876647) (lf 876647)) (node (lf 114852675792886373586534460) (lf 801730896981262372) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572181645) (lf 878304193596047406) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575865442498) (lf 1117012562409111628) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175145189) (lf 1062940778772611080) (lf 16175145189) (lf 16175145189)) (node (lf 3219847) (lf 8707773023381373927466) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1812045835) (lf 3506491) (lf 1062977062656868408) (lf 1812045835)) (node (lf 15570616484) (lf 9150666003643397701648) (lf 15570616484) (lf 15570616484)) (node (lf 133605361344659) (lf 1004418175557320724) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255348851) (lf 891789696731316236) (lf 8255348851) (lf 8255348851))) (node (node (lf 1812111379) (lf 3285391) (lf 9003074078436385194076) (lf 1812111379)) (node (lf 16443138213) (lf 1116978477548535836) (lf 16443138213) (lf 16443138213)) (node (lf 121510733373595) (lf 134153237332016) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781943) (lf 846758097833033748) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598984) (lf 1116999920173121560) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311901) (lf 131956025983066) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 1044957723861254236) (lf 1990851) (lf 1990851)) (node (lf 139104127525053) (lf 1098968476816965668) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10551816850932691550222) (lf 1080971125167358006) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12175328513094859710474) (lf 105014500835336) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16846250155) (lf 127550328537096) (lf 16846250155) (lf 16846250155)) (node (lf 3457297) (lf 134148203675696) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1098993765584617520) (lf 1335429)) (node (lf 270365) (lf 1117005970372755534) (lf 270365) (lf 270365)) (node (lf 1695823) (lf 120959097602056) (lf 1695823) (lf 1695823)) (node (lf 138554371817700) (lf 1044938474622779400) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 42333143932933) (lf 3244363) (lf 8560199086184591867974) (lf 42333143932933)) (node (lf 26941189349391) (lf 7084333434206809341976) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295916693) (lf 1004423674189283364) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867109) (lf 8117414146134136815628) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981044251920580612) (lf 3342715) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 113261912113206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820701) (lf 129755190755384) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 8707709960891962720276) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 12214255651) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 9298239972726016966702) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 990868890009567240) (lf 1892455) (lf 1892455)) (node (lf 2056415) (lf 1062963872275464228) (lf 2056415) (lf 2056415)))) (node (node (node (lf 106501) (lf 3244331) (lf 891816085010481208) (lf 106501)) (node (lf 352291) (lf 8855121781696298680336) (lf 352291) (lf 352291)) (node (lf 8781650092566125297806) (lf 114362028228620) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 134154378182664) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239499) (lf 3424599) (lf 945870284513755210) (lf 3154239499)) (node (lf 1071961176664227982) (lf 8043735262827291246616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134471) (lf 860285396771553322) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028069) (lf 990906276626792460) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295474325) (lf 136352529055779) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 12885524544) (lf 1531963) (lf 1531963)) (node (lf 138553297895580) (lf 909835989198389318) (lf 138553297895580) (lf 138553297895580)) (node (lf 2072701) (lf 8117513229723985657876) (lf 2072701) (lf 2072701))) (node (node (lf 86322065875085) (lf 14362894422) (lf 86322065875085) (lf 86322065875085)) (node (lf 827469) (lf 9150539929242110165056) (lf 827469) (lf 827469)) (node (lf 15503777959) (lf 90163711868936) (lf 15503777959) (lf 15503777959)) (node (lf 1056881) (lf 909820588183715882) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 1044946171204288568) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 9297942718657935556624) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12470404365078758055954) (lf 122605479002132) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 132507192107217) (lf 9002677717688710758412) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035244958226898321416) (lf 3228003) (lf 1062964974739882066) (lf 10035244958226898321416)) (node (lf 16308953267) (lf 131951865233436) (lf 16308953267) (lf 16308953267)) (node (lf 16644735128) (lf 108864469516336) (lf 16644735128) (lf 16644735128)) (node (lf 7986896983) (lf 7748371182666264117268) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429642899) (lf 10200834072) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 117661569302606) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 1044946171204288575) (lf 1892581) (lf 1892581)) (node (lf 139105067180253) (lf 909817289648767012) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117288054694580748428) (lf 963877534318641198) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 7896161339924160348238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 909820588183601160) (lf 1925227) (lf 1925227)) (node (lf 3293443) (lf 1062963872678117418) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2885902347) (lf 3375425) (lf 8560181066288524214332) (lf 2885902347)) (node (lf 1900708) (lf 702645109854011416) (lf 1900708) (lf 1900708)) (node (lf 8929206032956583854226) (lf 1062972117538930708) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332435) (lf 1044912086343614476) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 16443220117) (lf 9298113862040845713436) (lf 16443220117) (lf 16443220117)) (node (lf 138003407790235) (lf 1004413779524010034) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528440393785) (lf 1062930883168043028) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 87971199107220) (lf 13087506460) (lf 87971199107220) (lf 87971199107220)) (node (lf 12685107357) (lf 138554572243056) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 1062977068226936936) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513899808129212) (lf 8117414159328276348964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1564833) (lf 963877535123947578) (lf 1564833) (lf 1564833)) (node (lf 129206509461643) (lf 14965669896) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930667) (lf 945853783786012680) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195157) (lf 1044938474622779440) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1062977062656868400) (lf 1597575)) (node (lf 4362346513) (lf 1080981571400237142) (lf 4362346513) (lf 4362346513)) (node (lf 1504245711217672206) (lf 129755190755336) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 7584211023) (lf 990900775847247880) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720907) (lf 3440975) (lf 1044949476047650886) (lf 86321394720907)) (node (lf 61026049777679) (lf 9297978751853001097240) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443482325) (lf 1062972118612672548) (lf 16443482325) (lf 16443482325)) (node (lf 112434676557187077582389332) (lf 936857583540027404) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10268876947) (lf 3506557) (lf 10268876947) (lf 10268876947)) (node (lf 135801968320663) (lf 131953610063926) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995575837) (lf 891817742196850748) (lf 51132995575837) (lf 51132995575837)) (node (lf 8389615675) (lf 8117459186528457113620) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 13087752250) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 9298023804341949300790) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449927751) (lf 738671705165299720) (lf 7449927751) (lf 7449927751)) (node (lf 2023615) (lf 9003074047650059616292) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 990895278289027128) (lf 10000375941)) (node (lf 1400995) (lf 102264245534736) (lf 1400995) (lf 1400995)) (node (lf 16107839694) (lf 1044940126306500620) (lf 16107839694) (lf 16107839694)) (node (lf 62129856946281) (lf 1044956066809085960) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 3391835) (lf 1098992671844630602) (lf 11745239183)) (node (lf 62125695688721) (lf 9150566928849641881624) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430036119) (lf 114362028474410) (lf 14430036119) (lf 14430036119)) (node (lf 16712114405) (lf 8117513225325939146764) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910035) (lf 10939924496) (lf 1677910035) (lf 1677910035)) (node (lf 33539064422427) (lf 119859653066816) (lf 33539064422427) (lf 33539064422427)) (node (lf 23623368796) (lf 1004418178912763974) (lf 23623368796) (lf 23623368796)) (node (lf 68727731888189) (lf 8707854076080038838292) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 121506572230797) (lf 16107724912) (lf 121506572230797) (lf 121506572230797)) (node (lf 5839118407) (lf 954876376337989708) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642341) (lf 945846087204503560) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249050865) (lf 7453376411968333201450) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 891803995751956615) (lf 3424567) (lf 127557308317752) (lf 891803995751956615)) (node (lf 15503581351) (lf 7822284257551779889168) (lf 15503581351) (lf 15503581351)) (node (lf 133605092925651) (lf 122605479067668) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303419347153) (lf 936838891842076684) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697059469) (lf 3424615) (lf 1062977069367787624) (lf 114908697059469)) (node (lf 133603213631667) (lf 9297942725255005323292) (lf 133603213631667) (lf 133603213631667)) (node (lf 12765696388745191374922) (lf 14966980656) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 7986667575) (lf 6936723450620822208532) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 878301993096364056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 117661971955796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 1099000918181838922) (lf 1876131) (lf 1876131)) (node (lf 141304224719069) (lf 1062939679261065252) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615890572) (lf 1135014320159031342) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 860169) (lf 9298276025712291807322) (lf 860169) (lf 860169)) (node (lf 7181262891) (lf 97859890708488) (lf 7181262891) (lf 7181262891)) (node (lf 3293449) (lf 103358120001584) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11476770955) (lf 3506497) (lf 8560199080687033729084) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 100065759117336) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672045651) (lf 105014366699556) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 7748434228663000907788) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 3228021) (lf 12013723795) (lf 12013723795)) (node (lf 134153036513428) (lf 105564793733166) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029609626) (lf 1099000916571226162) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259515448) (lf 891794094777892884) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3959644179) (lf 89620667269148) (lf 3959644179) (lf 3959644179)) (node (lf 16980123837) (lf 8855256906177794457646) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 1099008066416705644) (lf 7852630117) (lf 7852630117)) (node (lf 1056879) (lf 936857585150640164) (lf 1056879) (lf 1056879))) (node (node (lf 1564827) (lf 1080971125838446656) (lf 1564827) (lf 1564827)) (node (lf 1053962173196812426) (lf 14965735432) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110016824881924623630630988) (lf 111055640920072) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3326229) (lf 1044943972181000240) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3244315) (lf 1062960569982206000) (lf 90119)) (node (lf 1564815) (lf 131954482479180) (lf 1564815) (lf 1564815)) (node (lf 59929625469003) (lf 111055640977416) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314358860) (lf 129749620293640) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624369291) (lf 3260741) (lf 1098992670905106492) (lf 13624369291)) (node (lf 837765199679471754) (lf 116558433779736) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7852499029) (lf 891817740586237988) (lf 7852499029) (lf 7852499029)) (node (lf 16846315731) (lf 114358604988428) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 119858445107246) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 122609103093816) (lf 8389369947) (lf 8389369947)) (node (lf 16712130805) (lf 1062930883168108564) (lf 16712130805) (lf 16712130805))) (node (node (lf 85232590957988797898440714) (lf 981891931620196380) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516155) (lf 8855301942174068244526) (lf 516155) (lf 516155)) (node (lf 827429) (lf 801717702841434120) (lf 827429) (lf 827429)) (node (lf 2105595) (lf 936859784173928484) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 8707755013380910923826) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 1117024662070427760) (lf 12953329821) (lf 12953329821)) (node (lf 114912858300559) (lf 1004384090159480844) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194347) (lf 990902974870536200) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771571798154) (lf 3227987) (lf 9002956972751445442630) (lf 85771571798154)) (node (lf 91277957943849737030778894) (lf 954846689524023320) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 860285396503117862) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250566740) (lf 936859782563315724) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 86321931657349) (lf 3441023) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558553) (lf 113262180548666) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766813) (lf 1044940129527726140) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 8560199058696801173524) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569877) (lf 1597516) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231151776) (lf 9298239979323086733370) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 114359141564424) (lf 16577798375) (lf 16577798375)) (node (lf 8658067577) (lf 8560199068592405823526) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 945864778902454328) (lf 1006706695)) (node (lf 1315106069256880132) (lf 117657408552976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16107839632) (lf 860277698713649172) (lf 16107839632) (lf 16107839632)) (node (lf 70926084186161) (lf 1099008059235991560) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13892706439) (lf 3440993) (lf 8560280153176907939914) (lf 13892706439)) (node (lf 1369155863667154960) (lf 102265050841116) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 16711868569) (lf 1062954526829281322) (lf 16711868569) (lf 16711868569)) (node (lf 16443547861) (lf 9003074034455920082956) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838659603) (lf 927848735286345744) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 14227767372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 1062958370958917695) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 765702099828031524) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682637) (lf 16912769148) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834057990151) (lf 1135023662652096588) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145191) (lf 91262686642184) (lf 16175145191) (lf 16175145191)) (node (lf 1157563659344281792) (lf 7748542331546732412970) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1677860873) (lf 3211577) (lf 1044956066809086008) (lf 1677860873)) (node (lf 8486322024707295297670) (lf 8855391997673941401616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 1004411578487455764) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731804368) (lf 936842190377009164) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114359947894926) (lf 3260781) (lf 9003056058540317540434) (lf 114359947894926)) (node (lf 12685041813) (lf 9298023790048298139676) (lf 12685041813) (lf 12685041813)) (node (lf 138003542139091) (lf 127556167467056) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880279) (lf 8117333085738890510356) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 927848735823216664) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 131955757547606) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 1004423677276291154) (lf 1990891) (lf 1990891)) (node (lf 139104664527069) (lf 909817289648832548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221199) (lf 954870335600754742) (lf 221199) (lf 221199)) (node (lf 58829979623499) (lf 122605478772744) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943819) (lf 13959036936) (lf 16040943819) (lf 16040943819)) (node (lf 3326221) (lf 120952453529648) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 129756331606064) (lf 1106053)) (node (lf 2214830105) (lf 963883583041880142) (lf 2214830105) (lf 2214830105)) (node (lf 6241755149) (lf 14966980616) (lf 6241755149) (lf 6241755149)) (node (lf 1135039063399416036) (lf 114361826246664) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 15944059559947) (lf 3424585) (lf 936859786455629894) (lf 15944059559947)) (node (lf 8633913991695749628042) (lf 136349643374616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262509879316) (lf 114362028425252) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 7305757406889440149516) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 3539321) (lf 46731190542357) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 102266795671606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 122610311200824) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114409) (lf 7748479269057321205780) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698127515) (lf 11677319203) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 8855392014166615818286) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 909804095508938760) (lf 16443613413) (lf 16443613413)) (node (lf 2105535) (lf 8707773020082839044132) (lf 2105535) (lf 2105535)))) (node (node (node (lf 73733) (lf 3326247) (lf 1062963873214988338) (lf 73733)) (node (lf 864779649611399312) (lf 83572547584016) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 113813078204559) (lf 105012756152332) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 120960238452744) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973575) (lf 3424597) (lf 8707908146763358076998) (lf 1140973575)) (node (lf 855780147877691534) (lf 7822347312344609701912) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1540278906820018198) (lf 1004423674323501094) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 139104664576213) (lf 8707773006888699510796) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108257235077) (lf 107212852977692) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405158271937331224) (lf 131953878499386) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1135028616763703452) (lf 1098983325056270396) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846250203) (lf 1044949472692207636) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 14228414548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 1135012667535753280) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1098959680723648520) (lf 16040911015) (lf 16040911015)) (node (lf 8658034801) (lf 114360618188842) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617434119) (lf 3162419) (lf 1098987168514752568) (lf 2617434119)) (node (lf 1876133) (lf 138548129792016) (lf 1876133) (lf 1876133)) (node (lf 63228026216531) (lf 860280997248581652) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323209264) (lf 7453151215494289850380) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 26939175854093) (lf 3539297) (lf 9003056054142271029322) (lf 26939175854093)) (node (lf 11289920815357025861650) (lf 116558702215196) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136353804877976) (lf 14965735472) (lf 136353804877976) (lf 136353804877976)) (node (lf 8121147495) (lf 7305649324896429572116) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282175639) (lf 1116999919636250640) (lf 12282175639) (lf 12282175639)) (node (lf 103916399583387) (lf 16643981388) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 122609506795594) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 90163711967268) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719730837) (lf 878307492130979886) (lf 121508719730837) (lf 121508719730837)) (node (lf 963883583311200390) (lf 1135026961187029068) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712016101) (lf 93461709930504) (lf 16712016101) (lf 16712016101)) (node (lf 3227907) (lf 9002920928561263624234) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2885787659) (lf 3522875) (lf 7453376421863937851452) (lf 2885787659)) (node (lf 15570616484) (lf 9298239956233342550032) (lf 15570616484) (lf 15570616484)) (node (lf 8929206034056162730178) (lf 990873288056496148) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 909804095509233676) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 3375473) (lf 9003074085033454960744) (lf 3422724115)) (node (lf 16443138197) (lf 1134992876326453276) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855819) (lf 134155384815664) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577650871) (lf 114359141793812) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345582600) (lf 1135014318682636312) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1423205656265465914) (lf 136354072559706) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990819) (lf 1062970465587003455) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345131228) (lf 7305757420083579682852) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319067) (lf 1116999922186387510) (lf 1319067) (lf 1319067)) (node (lf 12175328519691929477130) (lf 122606686879752) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 15772246187) (lf 129749620228104) (lf 15772246187) (lf 15772246187)) (node (lf 3490065) (lf 891816085010481200) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1044956066809086000) (lf 1597573)) (node (lf 2214797329) (lf 1135020368882270286) (lf 2214797329) (lf 2214797329)) (node (lf 61028197556295) (lf 122610311200776) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554573168868) (lf 1062952873400696840) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9887797105876965343236) (lf 3342667) (lf 8707773038774536716358) (lf 9887797105876965343236)) (node (lf 61026184060971) (lf 783709903146827800) (lf 61026184060971) (lf 61026184060971)) (node (lf 134705007206611) (lf 1044940127917113380) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 8560136003903971360780) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046450943836164) (lf 3375485) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730988573316399126) (lf 116560447045686) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369933) (lf 129757338239032) (lf 8389369933) (lf 8389369933)) (node (lf 8389615731) (lf 7453376399873705295892) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111115) (lf 12215148598) (lf 14698111115) (lf 14698111115)) (node (lf 35738222010417) (lf 7822257256844736544822) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449944167) (lf 1044912086343319560) (lf 7449944167) (lf 7449944167)) (node (lf 2056383) (lf 1098992669294493732) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 909830483788398648) (lf 2483200005)) (node (lf 417827) (lf 85771570872336) (lf 417827) (lf 417827)) (node (lf 8781650092566125265038) (lf 122609506287628) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 990907372917112840) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 3473751) (lf 990906280787542090) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 9150539907251877609496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650899) (lf 105014769418282) (lf 16577650899) (lf 16577650899)) (node (lf 139104933028053) (lf 1044949472155336716) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408773) (lf 878285499884830736) (lf 14295408773) (lf 14295408773)) (node (lf 33539064487979) (lf 113262583201856) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 1004413780866187334) (lf 1827035) (lf 1827035)) (node (lf 68727732084845) (lf 8560235087493820203028) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386186389) (lf 14631329882) (lf 103914386186389) (lf 103914386186389)) (node (lf 630789) (lf 9150548936441364922432) (lf 630789) (lf 630789)) (node (lf 9076870068535266164902) (lf 846766893925957640) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8657969217) (lf 114360618254378) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208417415) (lf 3309875) (lf 1062960569982206008) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 7822239221555506102288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512451469814947858) (lf 860285395295158292) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 132507192074449) (lf 738667308461096972) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035244966473436872716) (lf 3260771) (lf 1044956073788506204) (lf 10035244966473436872716)) (node (lf 12550824083) (lf 136349911810076) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 111063492804656) (lf 1794139) (lf 1794139)) (node (lf 7986896951) (lf 8117306064141126238228) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 10939990040) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 131955220676686) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 1044946177043005514) (lf 1925349) (lf 1925349)) (node (lf 139105067180221) (lf 114360215535652) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8117414157133615939732) (lf 981891932828155950) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 860231) (lf 8043744303011894837332) (lf 860231) (lf 860231)) (node (lf 7315742795) (lf 114360618139656) (lf 7315742795) (lf 7315742795)) (node (lf 3326211) (lf 97860293378096) (lf 3326211) (lf 3326211)))) (node (node (node (lf 5033517067) (lf 3408193) (lf 8707755018878469062716) (lf 5033517067)) (node (lf 1400875) (lf 8043483061248158040088) (lf 1400875) (lf 1400875)) (node (lf 8929206034056095482002) (lf 1098983322371915796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332403) (lf 1062926485121531916) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 3506545) (lf 10403094675) (lf 10403094675)) (node (lf 16443023509) (lf 9298140883638609985564) (lf 16443023509) (lf 16443023509)) (node (lf 9224371956933029675210) (lf 1004423675128807474) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440295481) (lf 1098959680723877908) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269787) (lf 878297595318222876) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 138555109113976) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 1062977070374420584) (lf 7852597349) (lf 7852597349)) (node (lf 9335178535360133824700) (lf 8560136017098110894116) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1826977) (lf 981891933633462330) (lf 1826977) (lf 1826977)) (node (lf 1053962173398212802) (lf 105015306240008) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722712141) (lf 1062947375842476040) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227925) (lf 1062952873400696880) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 1099005860212703280) (lf 1204363)) (node (lf 270353) (lf 1117010368419266646) (lf 270353) (lf 270353)) (node (lf 1504262753983479822) (lf 129757338238984) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7584210991) (lf 1062958370958917640) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720901) (lf 3457359) (lf 1062963874557165638) (lf 86321394720901)) (node (lf 91276186993368266130636814) (lf 8043618169236979400728) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14832803989) (lf 1098983323445657636) (lf 14832803989) (lf 14832803989)) (node (lf 13724936103172250681444) (lf 7748524300655548481548) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 117108257235091) (lf 3539325) (lf 117108257235091) (lf 117108257235091)) (node (lf 855784546461073558) (lf 136351656640566) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718556701) (lf 1004413780195098684) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255135803) (lf 8707754996888236507156) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944730714125) (lf 12885426211) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288176160) (lf 954863182198439990) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7986798663) (lf 81367081844744) (lf 7986798663) (lf 7986798663)) (node (lf 1958111) (lf 7453250308979743342630) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074117765) (lf 3506479) (lf 1062952873400696888) (lf 11074117765)) (node (lf 1466531) (lf 105562780467216) (lf 1466531) (lf 1466531)) (node (lf 14027440272) (lf 1044957718492545036) (lf 14027440272) (lf 14027440272)) (node (lf 62129856946225) (lf 1062970465587003400) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13892722831) (lf 3539291) (lf 8117513259410799607882) (lf 13892722831)) (node (lf 62126769446929) (lf 9298140881439586730008) (lf 62126769446929) (lf 62126769446929)) (node (lf 16577650839) (lf 945860936517435434) (lf 16577650839) (lf 16577650839)) (node (lf 16712114389) (lf 8707809035685718540300) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910023) (lf 13087408144) (lf 1677910023) (lf 1677910023)) (node (lf 67624059232299) (lf 131954281152576) (lf 67624059232299) (lf 67624059232299)) (node (lf 23623073824) (lf 990900782491205702) (lf 23623073824) (lf 23623073824)) (node (lf 68727329366109) (lf 9003001981259928535060) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730843) (lf 16643981347) (lf 121508719730843) (lf 121508719730843)) (node (lf 6912860231) (lf 963886874261880908) (lf 6912860231) (lf 6912860231)) (node (lf 7584161893) (lf 990882084149297160) (lf 7584161893) (lf 7584161893)) (node (lf 17249050817) (lf 936857585553293354) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1677795335) (lf 3473719) (lf 129756331606072) (lf 1677795335)) (node (lf 12282290311) (lf 9150449830861283524624) (lf 12282290311) (lf 12282290311)) (node (lf 118211795902611) (lf 846758098034458644) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419314385) (lf 8707601870102859120652) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114909770817677) (lf 3211625) (lf 1099008065410072684) (lf 114909770817677)) (node (lf 133602945163411) (lf 819740899189112860) (lf 133602945163411) (lf 133602945163411)) (node (lf 12765561280206010400794) (lf 115461539381296) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16712130803) (lf 9002758786880050085908) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253401) (lf 878304192119652376) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 119860995244116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 122609641062482) (lf 1925351) (lf 1925351)) (node (lf 141304224719037) (lf 1098968476816900132) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270363) (lf 878304194132918326) (lf 270363) (lf 270363)) (node (lf 180326886850568) (lf 9298276037806919712880) (lf 180326886850568) (lf 180326886850568)) (node (lf 16040960235) (lf 3758489608) (lf 16040960235) (lf 16040960235)) (node (lf 3178765) (lf 108856349229104) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624254603) (lf 3522881) (lf 8707773033276978577468) (lf 13624254603)) (node (lf 10994736881380117200906) (lf 102264782405656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132995624981) (lf 122606552743972) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 8117369110137863028748) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 3277173) (lf 14161207443) (lf 14161207443)) (node (lf 134152365310100) (lf 11677564974) (lf 134152365310100) (lf 134152365310100)) (node (lf 9224371956382669815962) (lf 105015977410616) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543863466164280) (lf 909808493555810324) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107127827) (lf 107212853313564) (lf 6107127827) (lf 6107127827)) (node (lf 139101174472861) (lf 9297978763947629002798) (lf 139101174472861) (lf 139101174472861)) (node (lf 893029) (lf 666609712007053320) (lf 893029) (lf 893029)) (node (lf 1007735) (lf 7748524313849688014884) (lf 1007735) (lf 1007735))) (node (node (lf 1826971) (lf 1116999922857476160) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 105015977410568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 13959102472) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375385) (lf 1062958370958917680) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p41662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49164448900a487089c1d4524184560ea291fc7fb120148f62d985ab0e2548ee304860b0ae148e60cb912aa46f016c2da83d4a46b08fc394872305c548ce06280c1004d48c61c886e5029e0c8a917c7b90a8148b63dc8515021e48248d19224a4530d9c914522b8e4e149c3b94473876211ca914c5152405489e1c980bd226148961098367244705e40d652218f621454904921f842a233c0d6880f9102203a901c221240548760c2871f2437112c2705219845205d290bc72906b9485629c84caa42718a43138570a4230e440a7831ea41f085428a87b10a82483637d920b918e24264858908a413085428a85409b5738546cb81a31b553ac620184111d61438e79f848321c511ce3458472a3ff47fc56b52079dee120c80a4473820a11ca902c5150a222bb2901c7b90a8245fc1cf44df82f6112c26f5201875e17bc2b851ff96820d9c598435f871e0d7a8fec1ef03f205d28fdc5d900de154c13e88db107721cc41d51f983ee08140ba51f7a3d2088c0fc81d6a3eb03ec23a51f38a72133a8f8c2e3004e0a040ca8360a3df1e2c2ef8774a3db14dc29c846ea3d716cc2d787a2859b08dc16651e9844605d25c4c2bd1711479e1d880fb08e54796394835ea2eb1ef48ba51e3876211ca3eec8c10fb947862b885df0ee1477e1d685a907a10e9e1c6822b06fa0e9a8eec0b105491f662a982570fb2236a1b0c38f06c1476e1c7872906c147662f7808905190ad61c982b4a3af0e3411383a2a3ab0ac48e9c6350c6215c2757c23500de09fa5e8cbd11d5e100c7604eaf88022f46757840d1d552f2e5e5850717a147463d48748a39f00d48e551cd846a01dc13f51cb8afe0ee2418c4110afe176411a806f006a09fc41883b89113230444451c981e200dc2429149115344fc08a47fb91821fea124c231115223b440f8248a38f103c0d2914f22e2471644587fd90e61ff241ece370902390241ac40d081e3662414c5890b56467a3f6c899113e248c47a87e9116e035c0f084b2828b087c3da861f071602c419a88c31192248c47a8811107a24843f688f323860a9406b80d90c9a193c13b859b009201bc01485d90aea09fc41c8835118224143ea88d5105200342a98257028a1b5c0f6878502ee1c541b051c38c3e0e2c15e80b105450dfe1bf91c18f7e0ea28dfc7ad073946f63da8542a37700b412351b98afa1d0430251b78bb208d4037915f04fa446c40c51b581d21fca8d9d19f0f761e8a8d8c3ad0a7614e41ea484f80ee09f2074c911109d039607481f301c946be082847686270e24189517d870a45f28d6c07f07f146ae0c7818b07f146a629c8155004e062410551a7924620f28d2c5430356468e46291a1923620228cfc7250e4615c28cecacb015714245a540a7814e0044055519b80fe0fea8ccd00f080640021d5c38d0f860eaa8cbd197080a100c75c5197a176104475351958bd60fec1fb80210e5615c28c9ce330806388a8c8c38d0755463e0f380d6a31b05ec27144358a76032421a518b80fe0ff28c4c72b08c213ea8c3ce33082236428c2c40d081e3ae28c1ceb5082243628c0c5890bc618428bfc87d11972334465517d84420e828bdc03d2246009a8bcc71f030a0d128bbc38f0e6245d631387a2a2e714dc1c787330f45077605e822d01c1076e0ed81ef03b9458e2a991630c0945c624680ef022d45be40d87db92261f6a8b6c62d0cc945ae0ce8532a2d31ca43d151678f7a1dba8b2c8e51039104e39f84130c09458e471891111a1458639f848b0d49457e1188033049545760e78532a2b7175c30051598bb218028abc605110b2214472c90511c9454e3a086a49063454c41847d38fa623fc35251558dde056c19148939126454e4888882a2a3224c4888818a29f160c01c848d0771453632c86530f45452e24280f1022d45262c2824aa28f08548a2c1ed0a82204449188c2a28719bc8a0c0f108b144fe40f87f991da1fe2382c7050e161e8a89ec1430da244ee0b691398e0244de40188cd121944d63158664a26707cc0f882b50f320c92898c62d056944be1c481410da60c54380912d90b6248c483512b8e4e13ea894c07d0141449e2e986698e121c443d14607875e449a301c6070a92180a331c6630f1619a2893c5ef01120fea892c73106b9448e07b80f504154486427891111f510d631b843485670e4c15947798a7618dc21c47778eee1e1c3bc511f829e05d2417c53b08691f663ec882ea23b2444449511b922220c246fc151041521563e988a88f9b1f3446f48518fa62152413c8271226214288cc8931222238a88bc913104d0abe1c982ae9067209c4898832904b2444412485390a644564828834a227232430bc8f50fd905560aa8159004d184e30b85570c2544460ab8153004d443e0a6814b004d0ea61c683a8a21b02c415c80d8a21719942c48666a21321ac4918916873f0e141cf51079c661034717510583e207e40ec5103881e101482951018f1a1e2c1d683af087143fe202841120ad43f61d78405082241fa87dc5770df21a7287cc23b003a158c13350f783e607ec0ec5065890e11ec83249fd93fa3a64207908a93fb10442068e94848f08c412349cf8f1e1e1c0c6835e928b43dc4fe8945057a273a87bd0f713b20ae44a650f785760afc4a050f58f1e1e34879c05300ae082a529c2bb057e294a878c2210739) (q (ReplayFast.packedGroup 6 0x1e2c15a52f7806a026297ac73106c1471e058861f238d4bce1b687ad073d4bc61b58622a5df185c464853ea5db02c415c80d6a5d71eac2a14145857a0512974c79306c14b9e38e8346a5cb179414452e384421ee42a248df8a72237a96fc7ad25bd4b863e28666a5bf0e7c96ec74b11fe21da448c89111914b6e093811b004d4b6612c8325040244c296bc52509954b5643988d8a5a722d425952d180ce0362967c21f00ce4b362a2924d02d94b2e3c3878b09fa13ec8ec846324660aca964c2af056a18c414652c782f206bc962d1a1118a14fa961c06701b64b068898544a57f08a495792bd840205d295dc71f07c6138a95cc0b708414ade39984fea56b13fc27e845b0a694ace1de92b18dba238e0a484b28c471c740bc83870a361eac10a88c3118a21ac8d088ff068e0d140d681af0e961d24897806f0bb219c407780930c02238c88d80e9102e09f416686db0c462352957c22901c14ab60a78322a55700f405142e18e5a06441708362923f066427e480f8e96203c48f52a9830a1c7c1a352a7829e0c92952c28b06c54a8e92e8542a543050c0b6529f831e13f294ec5b507a54a6e0fd80e2a53305ec28792978e36138a94ac58124a645943025293844604ac0ea5271a4e21932948d1a705454a3e0cc873309f9194608781ac8c9719443be864aa51b084c943528ba5064a2643e88cb0a894a1e3db839ea50b02f415952838f720e7a940c0bd24d549fe479864ea4fb01fc054527b835e49e68d18542a4ef187493ac3bd084123e643f88f8a4e707a40b45271a4da1512937c3bd07bd486e0bd871b243549b646588f6a37f46fc06c526b8c5a0aca934c63705650a9631282a4a4cf1854330526581b246fc327526390aa221a930c71b09c1497e46388b5096149763a5925b91fe231292cc87d119648ba92bc83b102947ee05880d8a3e31f5c46151dd844e46428eac7d51025473e1159190a39307b446c51c781ae19348dfc7f111f146963158436a32b23b42a951858e3646328c1c0b301b145d62c18f5ea2e31eac8b0c51b0a814526479864ca26718b4158486f90de233a897c7490afa1d2a404c215101105161c78144a21b08fc8f850f1846a47ea496c39323a924ae10a91a492531ec42a049278afa4582492c58522a5104e2be841292470cac8974921a30a460a48dc411239d24663929174922b0e2c8ee4829847620a2489c385237d244611891c8921700e48e3484f8bba213a482c1f5226523d601b9148919b0ebc8ca48c1807245c2121c23104850e861c283a085470e2c151427b846a09ea13fc23504fd09f611a827c91430874886431587120c5212bc23304ad09561198254854b0e2c152429f87160a7a18bc389062d0c461c48310861f0e241874343870e0d0a153c38b054d0a861c582a0848b08c412242cf846e0b3a440c38521e10e761c2839c900f2204403487f910221fa437c88110dd218e4408862908322044204805910220123f8c8810fe107b646681ec901b23344064873919a22823f7c8cd0fdd200e4668802801b21cc006484d90e62132411c87310451f9e43987e690b321cc42c47d591821f523f2c8c10fc922ae46088aa91e723d4479489f91ea227a448c8f51121168e48585a2915f242c45748b5921622d2447c90b111d23fe48d8918917b246c45e48d5924623523ebc9230fad22ee49188ba9163248c458489992462262435c92310d5216e491885a91db23b447f487191da21c2434c8ed10d1061e4828186912b241444a4847920a211a3f0c9050fc1219e4898866908b244c42248179222205a3e4c9110f91229648888a48f0b24a43c248dd925a1e1246dc9250f092366495878491af249c3c248d592421e12390c9150e41168e46e85a28aa7235c2a948d391aa154a468c8d30aa5205e4688552902b236c2a9481391b2154a0f6c81503d9204640981ec900f205c0f647d7902207b20c3c807030d00363eb800c8fab1f5400647d18fa200323e7c7cf00191f2e3e5800c8f931f24006424b846215f41254349870e0d221a0c38706810d161c38344868f0e1c1a352398a6e48e2917c221245d485e1c79216a25714dc89551ef8f2647ba900c23d240147961c791e4a3eb0ec48fa5255843e46f28bec7b922f947362ee91cca3570ebc8d551ad875e46b28d7c68b235d462e1d7918aa4a716048af5179870e45e28cdc3af2335462629b9188a2630e4c8985125871e4492158c39305610ade1c982b6887314ec21c4287847a0a1a145c23d05150a2611e828889ef14dc27b43ff875e0ffa1fcc3af07f10fde1d783f6886714ec21944318a7610c221bc53b086d0c861c88320864b0e44192446f876211ba1b1c38f06c50d761c7835c86b70e3c1ad42678476099a146c23d051911de1d8847688e30ec423843d3875a0f4a260c53909810c7e1c8831e86470e4419142e3847e0b8a147c23d051d0f561d683d487a30eb41e843cd875a0f321e7c3ad079d0fee1d783fa87fb0ebc1fe4475876211d21d2c38d07490e8e1c683a289ff14dc27f44fb8a6e13ea27cc53709f113f629b84fca46f0eb491b51ed876247b28ecc23d23b10dfe113837ea2ab0e448aa52518c5a199a404c541118a246c404838702f2451c0d780ad011a0382927c16b249b231c400c90b10012176485885ca497014c10552498c5a1982923c22901cd) (ReplayFast.packedGroup 6 0xe3c1c88393051250c414354518abe183245bc89f116d300e6018beca89f1554a26c55f0c21512e1c78391289303e41715137a26e05aaa23c2bf057a2e12a22c5e32335510e2c787670d91350e47686a29833157c30a4c039806350c60c544180fa0a3a6a1d43507b2350aa1fc00f014950f6037809698070f74a1a83d7180550ee2f78089051d50e62ee83eca86f02dc0f6543587220e4ca19c5b500b6099aa18c55f0032099aa17c5e3231550b600c80a2a85700ec2c394298772509e44594259046091aa11c1cd0151508603888210fca0262a0fc12909a950762118606a83701dc2ee83eea833127429a541783a20e0aa0ac821048d504e3b48382994b0674652541186d62c8a34fc81f11da1a7aa07c39107260e345bc832b1529502e0b3940ca8130e0456454078e1e32c633f86c899570e3c1c88ca9820a1a2c1714ca78bc61832652c73507052fb65f6826a994723942ff4c4b91de193a615c43b01cd2fb61c7838d185650146518bed2816312c17582f1194e32ac19b8b2297db2fb46528ca9072e32ac17282f105e6501c6538c4b196200aca0493fca81b0e34540540b821232a410181f5071a2fb40ba8167150150161c7839327e530aea02940b281a30ac1788c4b00620bcc65882e5194e32a4a04848d27f950361788ca9040607d41c8838d16822c4419581751501502e615940505e2312c01882e5194e03bc1798cb10ce232a4379940728121a8c48087fb022a059c5f6540985e6160c658540785e632c4178848d189550166558c2b1952081c0fa838d194a2fb4070839701a228faa01cb41064e2c7aa00c38f07264b929ffc74116e94ff633880ef27f60b3442b80e90ff623ec08a832d0d454fee194832727f3045491f86a2a7ef191430053f580de0262757c5d91d5d4fce03e8286a7e300dc08a913fa27e091a9f7c4b523cd4fb625a93eb8b520f4a9f4c67901e6115a9f3c24727cb1a8c476881ea7c719c435153e18cfe47d292fc4890906497c91748618c3e21828d2c43b23494f7e1c3871d11a94f7642d8874a7b708f411d82b0a7b31f148e753d78f82174433046858d121a123a5c71d0e95090e01b8242a7ab1b4437d53d38c3e0af432753d18f921fcc08a52ff816e4bfa9e7c8550aa54f363c487990cc14f2e368814309654d7610f80b326ba15123bec0b3116e22c444f88c308421df49dc53c984560e8a9e3c1990e6613ea9aac7ab26a905be10d806702dd4f1605c80bb004d4f0e0bc93c18e3a0d129dfc7ab0a0e150a9dec7b927714eee10888c311921f5c30b819f01a54ee610f8544a76f1b740a48314a76b08b41d553a186d62cba9c0c22d017a4e849c053b38a3606ba9d8c143275f1b442584ffd87b23ff29d6c2c90d1e0c02407c36b101d2f362838bcca757231c464890911e61c043c18648a75315149cd886390c6233a9d3d111004e0b4c19153a586e64b22405c8f3101545ee03e823d22f54e8e03e80a8a74308b48c883a3071a07743e2837b017a1e2c15a825d06e61e343c3807d051a155c054803f224e09d29cfc03f04e94e7610a817b0a1249ea9c1c32b27054e6e19581410da60c529ccc5070a362b4a9cbc15b09814e562838a78a7271c6c9515391843605b29c7c6d10df94e360a0814316314e0e0a09382a1932f442028411219103fe08180ff04154e2e2fd8b76a713116c269519da33a145c28c850515ed4e1e54885fb15194e1621c843ca7071ec4966c21b25994e06159878b23214dfe1be930ea6fb003c00c80a8a6f706341ba81d2a6f30e3c0c6820aa6ef06341b0510b8f0e1cb4398910b0ae14c46033931095832b042838abca6eb096415b532b851618bc99553738c6e032421b534b82924d2a9b8c07d26df1794145530b86f24c2a941c22125054db638f818510d60d1a8a4c5210bf61ea410a917122924a8a9b5c093042245c488980d6823f047c0978026a583087c96080d8a6d3050c8f88544a6cf012412b536588824d3e31b934ea6c7019c0b653618bda0a32430c2bd0c99200e4018860a6834d040d6535f8a36145c576535d883e4d6e44f88c8a6b3144c10d9354a6af21ac8bc53558a82496c3a448dd90c62372986c89911624c3421052a38f564a8a9a9d23305694d461d883af09f14d3e06482b4a69b06340eb534b8dba0c4a9a4c43523b249a2969d2d311394d1e40388a297471c7438d8ba2a68b46449a1c7890f164cfa9a0c80d10d9203e0bc871d101e06ba8a4c8c90f024522468c38710d61f5c1a2813b05920c8a3e6c7cd11a14cf612c82b1055e1e6499e533f84b20ad499ec201064949a60649268a677025c99cc7e711154cde3ea8838a66b0944999c5b904e54bf61c792fca663496c2a0532f83f6039a996c80110f20e82995c5ef105d4ca602c84bd0b620f4a993c19906bd247e14582870bde247a992c8b5118d4c8e45e88c4a643203443e531fa5664c7645882db91861512132c26505b6009a98dc09f23511f4609f813d059a21443e85319821205aa989c17926254c5e0c4818b004d4c561288272a6270dac9735311828205b2987c22d23814c363c184b29023185c408489b917a226a985c18d23b54c260c4812303ad05be2a2924d02dd4c1e04c8605260b1f9c47553038dce1e8a980c3e325ff189420f52fd8e5a0d7c342c6850f454bee11387c507510a8e31282a2a5f3))) (q (ReplayFast.packedGroup 6 0x32ac64884810cde0dc42ec869d0016302462382e7190a1d0435288fb22363096612827c8d3b159c6a58c7b0bb215642b08cab192212043378c39188e0b9c64287410d4a1a7447e88ab11ca116461791b89873159c6558c91090219bc61c89010d4a1cd461d4c398cde30e261dc38f071a1d0439f8813990a505c649469d86e208cc4748901102617fc34e859b0c761bcc2e98c969873120c455888908b2453c617c4d70806462c6454c25852631f2549ca9305d63054655837104660b946208c2518b6342c6178cff091a19bc078940522a632dc47d89010bb2229440b888908ae16542d0914f094e340420183cd1a12108c6824c2598820b9454982ed05d630546558c39184a3184a028c4f1af6314a61cc78f0be61e5c3b88c39188a03c4337848d007207d40fe8c3103a6454c47d8901114a1fec22c914b09ae069c2988c3a988b0e34a028c45197232cc65fc741190f0e5c5a14c4581e219bc246803906e20e4c1c68c4519a20a4c64393fb15f9321e1c8839315f13116078848d0072454c6bd89010ff604540b38bf2987330e4690940519be35ec65f4c4185ca0bb46228d2f1a3250146208cc895270bb46a48a93190d31066bd8cec95272a4c6208d1505ca34aca028cc71af633aa549cc1515255036412825497e31c4c37c91fe9527500465582eb05ca2a4c6278cbf196e00e424680f1281a04540b38bf0a81b19bc24687fb12021a8c35286f90e6a330c309865b19792a4e3478371071e0e4c1c68a9318b633fc2468ccd05262c0c57e8afb094a0da41b38b0d0a522b0a549d42518c2348401c848d0cde03c46688c6106e2080c0fa839107260a4c0ba8bff02ce50349fd8a92a84b35ec6298cdf0072123433780f118a6080c0fa839102ea2fcc0b3940d27f629f26bdc37107260e34a124c158b063524655838f072215fc643868105c60bb417780eb192230546234c8786e20e4c1c68c9f1af60b94a008d2f1a3233b4a128cc8982b120c01c85790afe15cc2a5837104660e3c1c8868105c6006c17482ed190a325c6148c9b182a31eca2d87f3114a115c22c84a709ae50bc64580770f9201449f58c86a8b7045c0d3945b192551be00f8013014951b600c80a4a8d7004c00f80a2a8d30ee44428600a8cf00ec12388210ff6045c0ce80a6a8cb007c05454638ace15643b68614a8bb1bcc269545b8ece1c3c24e86c8a8af1624a2b54598092059c0345153890a19bc8a9544185260e5c160542585260e5c57e540fa84a240a6b5c37107260e341cb8293281e04c45c24d4b871e0e4ca204cd599aa0dc26a4c3711a7f094468ec24104d53356128826a990312043514c658df21a8a60ac38f07261794a2044138bb2104a606c4d907dd300e601881897f72fec4744c03a23a0fb25fdc7e528792a5615e82bf15292fb6078811497d30c9c51d4a57864e2be21b8cbed180609a45fd8a5717ca0dc401d802f17d10dc6134943528ba50d41b88cd507b22fca1b8c58706e2091a5f0c1cb01510dc640e8847103e21c441087dd07220e4c2d58267003201140079435182a2f84a2c945b039a06740e583d91a7e34746a58d39072e0dc4387858b0e8a174c32d8d4897c320744238391072616ac1338019001e0e34610858b05ea2ffc63283970e1e04a42e98c0d0c76196c1638c1d019a028c5f08411166930560af8c1518423196250870f09a93056a1a8c1507b2352a60ac5ab286a162c1ec80670e1e174c17a863b1a3a0e5c1634be594ae2f945fd4c118e1e174a5f2c391072616ac133801b003201140078269286a32046088c6517c9304601d8587040607d40ba824710421fec3ee888918220ee460a8115023203bc078819d1ad6516c5fb4c1582ce30842c5870f181a174c32d8c1d081a305469ac49d09a9304623c8489090635ac69a8167182230526b5c38f072232ac17186811ad534d601d8587048e20843ee84891a6a120c23c8c1128b2516c0e882f89823304417c82ff280f162c3b59406a8b7516403480cd01453206134943528b9302607780f1190232ac6484a5797f60e441c985ab04ce0064022800f04d250d452b945d0b0600ec123881f11da3024a2d816718cb0f64632545b8b06080c0fa81750f3a2f94246945b09823044269866f28c31bcc351545b8d1e32ac17f4c098b0600ec12388210fba1fec60480cd00d22f94246811501de03c45fb8cab182130262c1803b048e208444487dd0ff630245f2848d0232516c0ce80a2981351641ec80a318ca0674246811894af2fec134943514ae30242438d35982a0f6469f4c09981200bc2c183d9190e34fc69c8247104222241dc8401081a34d4a118d489813160c5f48c150076091c4108889077210042068c0d18123074a11c5e31a77162432d861094af0e441c985ab04ce006c00c8045001e09a4a1a8d3b2846295aa2fc15f00d1295ea2e820703ea03842c18391071a00ec12388210fba2224a2d945900ce127c52b832714b9516e5f0891b181a307432d84469a771a3c23c84812846516c0e78d3b28be304269dc2fb19560f6469d545f99560beaa2dc13902be516ca2ecc8707b22fa2a2dc5830076091c41087dd040e07d407087a128b23044606843f0a5a139421c545980d20f6466a80d118652feea1a8bfb07b23402a2bc65b0ba5495e2ee925723995156195832d1621514e2ea8610a863) (q (ReplayFast.packedGroup 6 0x52346bb8537095611e423d84811ada35e43b5852e895700cc2c09427123512a6254948d1aed12a6254803101e2120ca50891a895314dc0ce81a5034635b469484a91af21dac29844a9834a35b40ce848517aa14dc20cc7350a61105e25584a90832105c8e44aaf88f2127c248849d18e635a46bc8039229e03c4a504a758a6e29d455787350a62067429584790a72127c248849d18e635a46bc80390b0603c433781110ff62404a3084d2955f2abc6bb8abf17ae2abc53a87950f1a2ab455e849d0ee12af653a8bd7155a1dac24f8abd18e52f5e5578a7515521e543c685370a5a14ac5608aab154e112c6b491ed0cfe2eae1c08770958335dc55fd49f0806356255ac9090e012ace352924507712abe5598a750a6e2abc55f87671af2127ca4a8ab5090235a2557d48d1ab22acc53a849f155214eca4a8aaf089635a2559c5370a7652346ac8ac1157e2acc1f18aac958331cca468d5914ea14dc29d87671af22b042468ab5155f2a9c1f18aae958335e453a8a9b88f212446b480390b0603c43378a9a957b11e46bc85390a6e00e42c1914f1116221c3fe88ed022a1a9407580f10cd611dc6b44abb8a72517255cc5390a6e14ec1e683cf0abe00641ff4aa5807650a254ec40f07712a6e08a8a77a47e1a9253acd6d0f1a2a6c54e87950ee60e0429b8a7514ee14645554a758a12141453a4aa186460c9416a8a9f84c215c254ecd6d153a141c2828aac953b35b429b8abf0a2e2aaa54dcd6d0a6e2a6c54e93950a12146c55f4a9d8a721b1454f4a9b9a2635b43ca82050f1a14e40fb81ff0f362a6c69483a903ae04d4177832306be2a7454fc6b9099d2a7629b8a9d15422a7c1b48abe953708143cd853707020ba41bd8323153a2a6c5508abf0652144c55e86bf15692a7629b85070a062a9454e8ab906521afc5604ab187021dca554c53b0a722eac558853715762aa41f1949f1ab12f5629b853b235a0fdca468c3f0baa35dc2bf949f22ae246a151c0b705452eae5d58bc9826247e25d5cbd5175635b429c85370a22140c5e44bab97aa528c29b852d0a56344c3c6853903ee0734a4a81cf187e35a469483a9090235e43b38d7708222eac1cb8ce897ab2f546ac8539293e2efa5eac5370a722f5c29d8bd507c62efaa51d49d18e552868e28110a93f14dc29d91ad291a30fc2088d76a93b12342418d79292635a243dc87b0741526e3da9255293349b4327527f83c2151243dd27f10f5238647688e0a92f1d9c29554958a7214dca485487a90e30faa49c67f23d9524607d8470a91f0ec48d7548d8a6e14eca45c5e307ed522629b876d0a55521e1ee8be2a90b2d442838b4a8e9b1eac3a654838da2050c3d9832d074221e440088b5121205b425983db0e015206399819906c151fe2eb94698afe51a233bc6770e3a0b3aa3cc51728f151f611d823904d94a7602d929ca8f7144c34b94799252482c37e547786ee47929cad39514ed45a63de9168a36b03bc3388115236a0b3a94dc1ef253551d60288254981b01c42048c0ca8e7154422c54718cea19e41a2545b988a515e4558856a88311242809440a8971c9c27b544189ee13642048bc0a86f179430a54258bca1842a0bc5e307f54fee2f783fca2d701c42058096a27f13546a487c10f45445e295818f0a6935ae29585351a97063c27f4d4989aa1b8c2664d2f8f761352690c59b009209521f6c0710bae0fb2685c73522d534060af84d48fb317643ec47cba22e1f2a663c4a7193f057c26643ed88160fb264dc8ad192f1ff408a4c938f221e24361c6c30ee1324637793969917155c2aa842307a2321600c83fa99070b3c460836b0d4931ee483870098c303a440c4c4fa27e045a622c0f31889311e2c38244988b19e422c4c41a86e236261dc4030bae181261cc00b059d30a62f18614974b208444483b895c72e942848ae2984b0b3c42c8814982b1ecc1d04c0986da2cca026c23300e601340064b858aae159c3644b818ed60be256dc4d908b12a4e0778039022a46d41664927893e14ca409c54f05991a766558d49152630a4648869d193e0bbc1748c4719063214241940518f6204c63e8371071e0e4c1c68293072e2e045c28adb06d61b145c54813990a501463d81f503fa075c641837107260e3463e8293072e12745c2469d9a922a4c614869d280a31ea34ecd4919562a4c648866f182a30a4240869d2896311c1c7839105c6004c075801f0072009411f8c391026326ca1784d708b222b43fe8c08902735246558a93192219bc60a8c2909021a74a258c47071e0e44171801301d6007c61286a50e6a0e348a98927102530e664884810cde309435186f30d4a09dc1b882330f2e1e840fe8c8b09fe177461d8553187216542cd85f1192e515c6474c3b8e6a00e43fc8855022e11640ce850f0a62324a61cc3710466221c2a9914f0b2a166c2018571192e162464d4c258072120448087fb1813045c0ce80a88d3b32ac64884810cde159c6a58c7b0d3a326c6048c390d4a23ec452845909ae462c64580770bba309261cc5670ab21cd430a4c2f8f921fca604c69d193632ac0058c09188e0b9c6418c850ace352c63d8c91090219bc61786a31ad631f2617c903109a23ec01e8d4b18f60dc43cb81fd184a1774645807f285e13ec0e680a3019a510463e4c25a236352c63d8c2506e11a762b38d4b18f6) (ReplayFast.packedGroup 6 0x1e7c3c685f30cc2002c1e38893177e31544758d5119b219142408b6091d7002c2ba85370bae102c63987e711d618148dc93f70e6a45746694c73881601c429b8099033a14b262ac3c7093e224a626c82111123262624c537104220743f288e50132342c3024af595ea002a04dc5370a7614b4221819d019a026a61fc6d311a930662f2828c98170f746074bbf893252525dec5dd102d2e963c6879b0e26326423c9214957f08843dc92590741204640880d8930b0f5c00545fd8bfa191462a48939126002a1e3c00b078e224e1ee8be68aa314e429d859b0b32313491b8c66878f26141e3800b157e15e401a840f0aa2224c6a88d5d08f619bc1dc8883174a205c1188237191a0bac67a4ba58a7214ec2cd8599195a48dc69b4893801615e444983dd1749224e207803508f6303444983b8974b2afc609455180162afc624800b0aa22bd61ee8c0a95374d1c20f4551930a0f1c2078035001615e423d83b91106229457a855119fa0bac650888b10462fb22a8c551130a11ec2078035001615e41dc888711da1a8c37c83dd17f9280e05992c0930b002c1ee8c1688a31e343cd8984889f08c411b8c9505d633da1f4c5390a76166c2cc8caf246e35021e3c00b174a306461f8405006a002c2bc94931ace01c429c85370a7631cc5df8bc1177a280c1dc844f08a20fa444187c9102e01141e38a9a98e71014a498d670a7214dc5a5844b169130fe60c8795187e524c624c3dd182530fe23d9440983749b43264c19a92635446a9847b081e2d1a5d2c00b094231c4634840908f23064624857b00662e945f64c199832229423c82ed18b22bd42498c6c983301c420487df10322fb462482f318c606a497b4bed8af6457a57ac4d918892a6e2ca91b11a81229e9fa93392395002e4538a9b001614e40af86bf09a52bc63378a7722952b06070843e9537002c0af85390999229e005815f0f1a14e43cd871309a5225690587008833067420c47e38ce21a92254c14304361eac9278540801712a46ac87e30bae100c54d8d6d15e235a426c847b000622546bc866f08b2002c00283ef1126472a44acaf11ad22a6c6b684a91ab2136423d87e30006311467d8ac105de31ca001c4030bae229c42a8895110e0fbc00191ca95832a6c6b68af11ad211ec2548d590fc6100c01c80f115812bc654d8d6d0fc612a46ac84030a7214dc1d891af19f62afc6398039091203bc560c4ab23952afe24a949495372afc44587fd158231cc01c8a9b08f22fb2560c49f15352afe54d84790fc612a46ac8403239600e424f8c72955301243e44a9b8fc612a46ac84030be62aa43ca878d0a6e14ac296819d153630fc0e681d118e61dc401c949d2926472c5e08d69111611443fe8110953714dc296852b0fc615fc2548d590bae17cc03880351581261638992148fc726143f184790952356424984a1093a35a46398d6d01e200e420084d915360ee42a58c9b08b12a6e3f18985092635a42508c73007203c423c84aa930b1f8c4c28d6d093e2a6a3e9c7d3110d2a6e6bb8d7918e626146b687e30a7214ec60d8a9b07b21cd46a283cd14eb155460c49858a021f8c2548d5914ea10040988d7908f214e429b8c73094a00e48a783b1235e222c67d87fd01de04523f1c5390a6e1f8c6b483b1235e525423891ed292633ec639801b0ac219ac6bc91b11a8a26146b6848b09523564554853b08020ef45de49858a6e1234295852d0e6a06742c186a5247e23023f1c7e3187e14dc55f8d790cde26146b6852b0a5a1cd40ce81cd0b061204639803914ee04624c2cabf1af212a46ac84d908fa261255fcd7715e22afc6b64af18a6e525a55fc4a91ab2136423d89858952356429b840117811f8e6bb84a91ab214dc3f18abf1ada10244c294931ad2136423d8bc0930b26142498d68930b2afc2508d6d0952356426c8a75011a07fc9498479006a01c455485390a6e14ec63981a501e2261457881110fe60ef43e48d45008a0f3a55fc767093a344a557c7670a6e128c29547e39aee35e43f18d6d155e2afc57a4c99880a0ee257ad4951ad219bc2548d5914ea14dc20280350b0612041dc888711da1a9439a81290a5d2afe24f8aaf993231cc57a8abf155d326604681f703fe14dc296948903a52fb62488bed1ad12bd625484051ab12afe29b819d034614c43b68d288fc735e42548d5900e2102401a8af518e6069404c87e30ff22afa57ac035095235642048d7900e2160c2438a9d11161f9c4118099035234a4178824719312afe01881a509160462254c4a91ad214e429b853b07f20fdc00f856708ed12ae64b888a895314dc29d84a9235a30fa254ca75095231cc0948a75095231cca468d7709562afc6b68cc502622aa429b8af505e234a257ac74503522bd42258af6998b12a4639948d157e12ac3ca878d17ab0bc43ba4abf895231cca4684ab0a6e2afc0e78cc50a5a1cd423c8bd4998b14dc2984abf9aee2afc66285d91a5233a468984790822128c6bc891b110a46e2674c7950f1a0bdc3b844ab957e33140378a75095231cca468d770bb214dc64c8581006612ac0988ce922ae14b4560c7351aee06745609306a2af33a40988d138a6e14aa674cd291aee02343ca878d03ee07fc6b6877503b21d140d48ad8895729d42548c73025212aa5ebc7e528292afe29b853b157b02242f783fe8957)))) (q (q (ReplayFast.packedGroup 6 0x38463480bd0c714bce9798a409f0b0f647c253118da61c027c5c403081a3e2a983c2bb15fe4c0631b843ca5e70afc59a52eda4161512961c18d06bd4afe5a192bb8bf62cd2949c49f167149661278dc107b23e547c184290879490e112923f887a039a91bc0bd055d486e52783691479481646488f30c9147b615c8b08a3930f7470351c78b7246e61278274a363100c74851af817a469611280e69cb710442018e5a9d33101474c517180fa02928b7cb51164a0da459a516995860aec5644c2f985e045a8aec1ef03f60382763d0d1080a3b1a8abc36126ee0654054510b844a074a87dc4252335237638e88dca13b19c407782ce9c3720946904e05817a35f611280e09af303bc5e54d7791aa241c37e4d6d96ea2cbc6b6836924862cfa6b9c2ab051135c651b8a3d06d6293a6b6cad527422dd2613c02d184d2bc62428af09ad31e4c8854d6784364da2132c23f04c9357e15e91c69abb085c9614c658aee31925efc50317bd35663d3947a9aa7100ca3f4d458a0e4e4a698c215276534b63d593589a53085c9884c7f8b4a31fa62ac21518a92fb62848bec993300d464c4adb88fe2b6a692c38f22d12a7601a8a9c987715fc61d4d1f86fa502268dc22b02e9345e05b93009a27061495d4d0f843a4bb2685c50d2435137e28684de9a0f1f148c84c7382ae31ca62cc6ef18b133f61b593c299f712549f74cf784264bca67ac21522e1213e11a884e91eb08c447a48818f7222021f4c10907d1126e24d93e099df02fc8d243a78f7e0e9a552c58709122a92674c3d71c09339603785d904f9338627283fc99b34b241434cd38b4a169c3d14cad8a4a32b2189c6d30625333e135858d04e5331603e8079056532be2a1935b084132b622d8ca1831e13ea64ec7990f261a349094c958ac6156c2e94c8d80b20f3a63fc5df0b1215c263cc5ad07a131d602a820a98e7097c1924c6d844a02ec1054c6b98da31aa638c59b04a931b61ee83d9213931ae71883d71c3531a629d80bf0415318e10c816a98bb08ec1d685b5233d3166249939698ab14242a04c518bde022429383fc989f18bc2b84c4d816618742104c49810e13b41fe4c27848e45bc0344c0d80fa0a32605c78b0f261dba5f8c7c3239d2fbe11192bf013e0274887817497db05ec5ed4bdfa43a4c8c29f4bdd842a06b25edc215035d2f563d8938e979719c41664bbf8f62086c98e93b0955b141c5564adb81e22b6a5dec037189d2e964588906965b1ec49ce44d989b251cc6064aaf8702029a505c2b304cd23ae29c84d311c31afc26645998b3616643e6c3dd0f991f9e29c853b07991f3629c853b180a48dc5f745fd8ace156430a45c380fa0a2a2a8c6a311c2170a227c1cd0a6e101e24f852c87d30fa420381cd0a6e14b424f83e8880f026ca4343e98f2a1e341f4840717aa101c1f4844f05ee15446be8d730e8a1f9a2a8c5510e7e1d0c1788d2c8aa335c43a082f11a49113e20383e90f3e1e34330800b0f3614dc17b87130aa2113c6778ccf0df22f742828bd2889f113c3228d7d1a2e1be45bb444f8aa214dc2278bda8aa335c46728d731a1e191437c8bde889f14145e5440787d2026c00587950f1a14e429b853b184e154463a8c710aea113c63c876f0e7e46b463485d7080e282c5068bcf09b231b48d78c590ce2234c47285fc889f0fa404d8c2718e231d429d8537235a31a420387950f1a0bcc3ba948487d3026c3ca81f703fe14dc1f48c2718e200fca178c69089e0bb41798c5906be075c63180a911d201f46368c5109b20cdc596444f81360fa429b8c27285e31a401f8c71001615442c8878d0f3631e42bb844f05ca316462e8713046e19c437c88eb0702184c3e6861491d71be42bb8551015248149af807d21f631445de88fa889f026c1f48c79184e00fc638879503ee07fc0eb8c63015201f46288361155e23ac62c43e985ee1e3417887950ee6113c1f48ab98a6e5212227c3e900161e343cd82f71ae61c4c68786f9169d0fa6178859100161e543c68ab907d2113c17b82eb0ee635cc67b8d0f0c2618542bb86710df21f3631d85d50f9a170a55cc40115712b8e09a80a695735234178800b0f2a1e343cd85371aa6347c17b87731aba1c4c68387430df214145ee4aaf98f2002c3ca878d03ee07fc3cd82e503ae318c1b08c5d07522fc2475c7950f1a07dc0ff853706ca1d0c19b81d70ee62b8a474c4932925224e07986791849125e24b94928137026c00583d707ba2ae46024413890e104c442891a8af719bc35143c7887a31aa04dc00b0a6e0f1c449809b006623a45f688210fca127c2bd8d5b0a5a01c40ce8405013115ee005857b00662fb457a840b0bae01c46248479189923a624f8aaf08a1026e01a83c71126026c347849f08a1128e21e8d4e8137224c1e3879f0f1a07dc04d8661155e35746508cef11d60bc420283a9166a0e5c68d409b878e224c25188e901362abc6ae48eb99421f9e1788d30813710140058aaf1816002c2bc80710a76026c2218479019a4cec1dc409b801615e45d2888b0fce026a474cc9d05ee35f2251c893078e002c3cf878d0be6198447588e908f2128c6ae8cef08161914a3f48e9977e31544748c730c8a33bc17b8c7e91d3102c2eb85750a7633849fb88e90fca45ac06684451abd31ce29c853716c22d9c2258b6c98ab323417b8d5c91d7) (q (ReplayFast.packedGroup 6 0x2d4153547f857a51fc8c38afea81b18dc6c8947f07b2503474e54d1a2360e542ab85550c720a4416094d119ca03446eb82ab199d53466c8826b04b60f6463c8e9ca13f111c2b9803b048e2074423826f072a155c2aa8e331ef20b041ec8291213e18e4a06c42d232e2902979c24104e946de3d789228bef503440c426f9ee618dc14885570ae600ec1238819223609bc22092f30bee465c30383fb00d6030413e94cb055d3f4e15f8a4088371a5c381427ba236213c13e827b00e60e1c38e841f113e1e1436686cf102d09be13785cf25761ebc2dc8f730c6e533430c864911ee21cc2208eb91c663de4520840507b2106a137cf730c6e0a44120857304de0aaca68864508823adc8db8fd2a9a318dc120826f04b631e42208e3321ba0f6c84f54cd966e0afc52154c9857e2cdca668b3a90bf532442f51138f62444aa67cb15163253361de8c4c9e971cdc7a554cb8c6e0aac12d8c791f7d53263c594c3a3ba029a857c3d9215d328e651881ca8eb0f6484f5113843e151488980d2a5571684a3a485f8826090442f8b3f14960ae410e8b0904ea09ac2dc85cf04b22dcc58e87b30da60ca49a3485f9ee618dc2208f730c6e0a4420982410c3209d413585b90b16173c12882ab04b2096c95d94c9298231e43d786d312463efc9e182410ab215cc12288192236530c955817505fe04ec0a582c9062e0b8c42f833511e609ec2ec8648a55704a495554c99ee6090413a826b0b72173c12c92bb0f5e530449193c30446029aa63cdff298b0f6482254c3909e01ac03f827d0bb242ea7dfcfbf07b2375aa60cb11057e28eaa5fc78b26b152f686684051d8952ee422881b048d52e610994b786da244aa1ec43d01c92f5e0198bd7287945468a883ee836306c40ef81b2a96b1c6c46b46c38f261e2c361522182f24882a59c48d285552c61e880c5055d52be25384d2a95b13542698491098152ae1a582fea953123418386711525527e82f864520b947268e4906ca7ef01eca4f4f8f80fe029272fce5f080a3e3a9eec6d3284d3e6e0cc83629f173e2c7c784011f3544e636991391a513cbe06093f69c8b1ecc10c93dc9c431b4c6ac47cf9c420f5c7224187830e1f3a72bc059097a0f4a6dacf310c8a3cba209ce57049e104c6da54a786e60df4597941516e936d64dc83650aaa1e2c3cc827504d6173c5b98db5294a2cfc9ac837306fa0dec5258b2f16ea2b543d88623277152961968329151a2c74956814f04b20b9c5848175057208a45254db59b6a51ec7b454a38f62528610d8544a85b003ca164f658a021dba6dacf651b69527e0dd80a0a93b05049665493959617ec56c547f857a019c53d483390660952a3dc42900b60f427c2c07b037602a2209c24f1cae0d942ab878b1f0a0dcc1be837b23224d6410681ef045650a413a858b08253e5e51782bd14f535ce57c82bd1475104e30c826b1ae6524c323947b082629fc5488a71151e0e1c38e8cf50a364d544618f4b8dea2352209c6470f26111c6dd8f4b1f2e059c76984d5093e12547c984fb0e7e104c5b8939d15b151ee6da8f6928fe111295fc4c5167149be54082bb14f53e1672b824f285209d4937947b0b16155c2aa87992926191c7c286391ee6525405f949f15024abc95f8ac9291214642fd949ca93f0aec1948a7b15f208a40a792ad05ce05d2a4ec36515022d0c957853d06ee347c04688c5164646840bc8bda9ef7100c7bd4f8584d618dc12d91df2939370e7c28dc2a93b10f47becdbb07b23df2a4bc229247d49be13a947b292e524a446c3bd24de12cc458888ca92f50a42ab855504d65184196832b1622096431c815f292e10a421284d309aa2cd464884911f15525e0af8dbb02ce134c76982e722a95256a208b40a92709ac6e083d91f063e54214805b23bd522659a948785762bfa9eed39b27ba0e72a3dcdb504d63da42ab855528f618e4a3fc4291ec951ee31b825b23be3d961ec8f64a8e72d8c1968b38a8c32d0415d83271616096458f545d865229f2a20c2bb161550a63c587990d7a173c3894891912215120f0c907121e216c43f831503c20e72a13c7b1268d50563119160956b0e7455a8878a6d308649b4540984424d1a9ffc215268d4fde03e82aea7df493c2a252bf83a2302c95f53e1877a12ca9e1ca81057e28ba9d9c22126d14e8652282bf16714e5e29480a6a63b4c749cac20101c14e4e917917f11014da63dc928911014d661169190a5772d04949c2bf1499496652691c7857a2c2a7bcceb901a238ca7bbcb0d057a293a7b9cf73057a0aec51f4f7395fa0afc51c4f6d83a2029a7b5c2bf149d3d8e07f84769caf1e2c8e39259074a1e4c1278e57167e3d8c1cb8f6b0b161dc49ff8f6c9ec71e2c1d28b3f0f263ddc7b1858b0ee23de45ba85cf16e60cb434b8a8d16c23d9e09883029caf1e2c1d285570f263dcc949858b0ee24aec5a182bb072e2c3431b8b510822100c72b919b1ecd4d1e44a8544a60f096419252bb8b1617ec3a093471ed94a4e7b9878b074a1e4c7b5839725261b0c5a152939ed60e5c3c583a525753dce3c583a50f261e647bb8f630b161dc47b98b430b9e0aec5bb8b0d06520cb45908a911eeb09649534f738b163de43c583a50e7e3dd42e78f7325260c0a7b9c5fb260e3dca949cb410d2e4a4a9a3c39716694ce63f2916aa63b155c2aa87a122ba) (ReplayFast.packedGroup 6 0x2c2aa93c7ab2a4d54c61de84c7167554be28b8b34aa5b0da438e952b8d2e1d22a79d4f30cc5032e065820aaa531e2c8e755278a2e14f2a92c5110a2a2b2aa91c6d327ff1ec49ff55218a22144c5a8551f82f24b1610a8515258954761bc8770aa3702041455519966e2cd459e821b29de545e9ad8d16aa2b545426a489b9a26226c68b55158f2618643cc8b5116ee2d6c3d8821b0a8a231c46188b51132518468b92b925fe2dac5b883bb07c2116c27f81f90981544e10d814129d954468d08bdcaa1f02dc969c14925a54cc6998874aaa1b0cb49b452d3877a1b74969550b892213faa84c4d32a07540c26a55078b860a2c04080e0aa0b1eac96654858e6a145ca42550388b63242a80c21b1ab21a5c3bf8d2ca9ff2bf4196936906ca0da41b68afb158606341af82c905a24e2457c54fd8a4e4a7aa7dcb3505722bfaa7ccb3705722c02a7bca7b05722a02a7ad1370df953ce315843e800f001c2e691b8a9e353bc5bb8cf515ad53be3d88544a5df4bbc06954eda49e14faa75c2d122a953a627f84910a694b169628bdca9cf0dec97d474d841e1e9c28d93310e9953960a484b09e5f3cbc96454e3963a4e0c5b9521fa43e150a003c00729c316442c48274a9bf0dcc17182fea9bb3adc37c8ebaa9b70dcc59754d99b220f7475b54d78f161e6438954d58f56144c2a052d3a5a61082a69c22518d153465ba8ad52997146c1b69392a94b14a43b9547f843615caa3ac329262151860a19194a81b0b44a3b538982820c4a980c2c9062547b62e082210ae546de3d89106a32b0ef436884b2a27721d4440510784364ea287fc7b50a8942be0a0816aa12f46543524fc39502086c7e14fd583d210827e1ca8116222d043da93a89e9717048db4dfd887a31aa6ebcf73149635b68f68b3e9acb2a0453d82bb1519351e0ac82669a6717042b9485f80760ee2423d4751c652116891815c8b471b4c19587008ae71ed49028544885b2d9428b8b46884b1ee496644138da6050489d426fa1fe3a342018e8480d31dc46b64007800e09bc06684130ae601a414882c5108a206c1224069800e1e2c1379359167e104c12082750b9e2dcc3d9838504d6162c2dc85570ae6155430c8639017e08845a6842d0a8a230c01d8247103e23b4423842500d2381c3cc8397294a385a034c40300d237f47a58e2c885b15cc0168247103e23b440c824104ea173c5b985570aaa18e43c59359167e088405f87b3070a09ac128858b0b7218643cc8545118e230c423947b084a10b42e1931d255e07c442f442d805a08c41ec83b30b4610b46a990431e964262603c73711a9211e11087b3248e2a34196905f20c24d1c9b483b30d9a2492336d38909a9001e003826f0cda301c69984130ae6090413a826f0b9e162c3c593590aae155430c8639292a1094a4487af108e38ac2028d98980f19b41378c071a6718dca1e4c078826090413a866d04de4c7411481f10aaa001c135947b0b9e1e2c9ac85570f3218e4212885f2911300e168832290bf0f6442f94ad17a1217e2088405212d19b600393010aae001c87d855508260904135947b04ea173c2c585b90f1609bc9ac85730c32170ca4a87af291219b442f86491c5623dc20088cb0a79217e3d788478bf601a601d83b3080610341238c071bfa38b440f86f511da01a2336d4950f5e094411885730c3200b412388190cda192447888ef0b470f646a38fc3209a42cc84b86f50bba168c60188d48cdb15cc0168247103e23b4a4494950f5e18642fd842d87b20ecc201840d208634cc84c86f500d31a9433688d5118614f2003c26f019a104c12085570ae615543c5879901ca4d6413a85cf108e18e42e18415017e039c923820d03e208940038e331bae01a42ec842d10be388a003c24104ea173ca4a87af04d609442c585b9046215cc30c802d048e20640038d6520be437c7ea864907b21bd447888ef0b4623542ed8c038cda205a003c573048209d42e7841504d615543cc800700b64a742168267180645527bcc71f11a9300e0168247103a2394a4a8c031ef23ede57e832d14f53de63d782bb15922a042a28f791185300e8288c031f6d3de643582bb07160b240b182d1164605e467e87d718760a547e24007848209ac7df85d9000e0aec54083d9208a059c26984d51e3212542604847848209ac3c59359019a1e641488637017a096ca6580e7248e31e40f88069000e1764a3a40698076091441084d5295a222423c91070771001e01682471032208440e911b0fba211c13e82c1000e01a4a62832d28c1387e20191ca9807176442fc0770076100c6018246888311041ee90ae8883387c1eb8e4284f70f6484a426f8826217c13d826f149618dc58482b9167e09042b9844104ea173c01d824710422224223878b239e2a3403384d508f2461c8e544418f1618dc58482b9167e473c54680671b323de42128e2b080a2d3213dc44104f5427e0ad832484f7104c42f826f213e173c5b98b570aae155431c841310be09bc5258291046215cc30c8f790076091c40c881d108e239416187b304f6532c667427b8bb209ec2ff509fa5e6104a137c4470ae64bcc01d8247103a211c40c909f0c8e173c3c5826f239e0e5412086190f32534431b940d04d64644128820d03e251fc16085451186469ca699197124210b4a5654d3848e20843f28bd7012e))) (q (ReplayFast.packedGroup 6 0x21347e1822121fe231c42e88b52a7602f431886350f26490c2b98bdb0d5a47b495986dd02922a1425892af0892557c34651eda92e2a225edc9a90ae24acc4da4573844243fc46291a11186226430c8799098e551c2618a8514e22a1c28a86ad299e16e42b985f323da4b145ed808d28794b163c9861903ce05dc0bd841f15160f8423384fea3db1e4c3c5836506da1dc45484fc38c6a18dc3cc86312a7647b405e862d22c64e82426c0bd166e2a047ba84c71622490c59d8ac92566085445888c321fd212e34c80992a7602f45aa862d0c6218d431b8007043643fc4638801116a3f0c0a0953110960c9c9d98c6306ca18dc31680bd0212533c35682fd06060b641349237259201f4a1e484b800e18dc31a86310c5a2d541488099017a54ec34c821b21fe231c40088b51f8654c40668b370582212c42687e5258a490c56452c5843643fc46388b525662cec4cf866b02820e2440088cb0f6a1e4c3c586190d5a533c2dc84c30ae62ce42f9810f02d2019496283650ee22d0c39d85f90bea236436d8814a58b145446291a11186226496281b103ce45ac20f5531828226a42b892b3134626d419384c318c626c408794c1a48625d27e1c21b21fe230c44c886b118e22d4a9d80bd0c5a18dc3cc8fc323a65304a8f8b152a624e3458c83bd24ee4f8425781e70efe112492187930f322b14356868d05920b645878367068954c6a9d91d30c6e086ca8f80bd0c5a1e4c3c586190f32490c56286ad299e16e42618573162e17cc916810f161e0b643468467163605ec962836506da5562a8fc79922c55306461889910d6231c45a8b37162209646b19237064a0c8459d827702760b2416e927727c22c8c0f3877f06913f0e011899904b24b2416883208d33026405e87b50c5a18d431b80070d32088487f88c712123f0ca6094c9292e2a3aa60c5d3017a558c9d0d49714f947b6aa885711eea26627e1cb550d32088487f88c71212217445a80992a7602f43da862d0c6218d431b8007274253049d291ed27660504a648b591f86490c9598ad716d2493c5b194cd8f261e6422e86b30d193f0e05e82c905b20c3c7e1955ca9931704a3a54c1800e18d431685d32ac5524e3b88b6aa3db088487f88c712121e4c3c58619274a2c7c9d985c123da0d9437f85f30d1e1d04aac53a19352553c2b894610b8251d495dc3b1075a26d470dcc9113311a6604c80bd16aa18b431b8699292e2a0234cc00701322d545a0862d0c6a174c0668291043653bc46389092ac64e9470d4099800e18d43188b55292618dc3cc8099057e088487f88c7116a1a648b1951f2576131c9e152bb8c6e026415f8b55044243fc46388b50f3218d43168445000e18c4a49869922c6547ca6087b5064e05049b493ef06ca042435682fd20c24b4c2619059090a4e828b1c2592aad1a665aa8099044243fc46389090f6a1e6495d85c128ea53047ba8259213e134a04cc0070c6a18c45aa94930c6e53343da86190f32267c51f821f01664ee49ae88c71186232440088990c2e532462683c10d3254c49e1806701a601c46b194c1071205043eb816901da4eec01894cf0f9216e43ef947f082202626b1c259213d1a665aa8637299a28fc3da93b91186226462683bf0776532446389090c324d7410f899f000e18d431894930cd618b422287990ba64aec2e08d331ac6175cab593c31eea054426294c109824e84369846711aa1bec59e87370d320f8c8b1556b96aa4aec00386350c62524c2b7815f00ce13549c1953f298155a623084f6aacf00f409c55658d1e1a32413c827059d558e12c8272aac353f45b7555f85920b6418b8c0d2abb094491b555b8f261e2c9d986fd06ca1a3c39c95598ee22c82aabc2d50641555627f8b3caa8f55442b8815107620eb426054cf8f161e64aa35493aa720afca01c9a1134615c29d2d45528053f0e8ff8c0d1af9386e0af87b505822c447e188432706386c98852d3847e0ec4345857096ab4d143c591cf0c6218d431b80070c32555c9da83ab03e207cc1d293a516aa2a1453e9551145e02cca4992d31511524e3da86190f3213042338a8b26ba0f8c5414b558f160e941d58227041a4ed43da86190a8a231c4618801116a2264a49938d2a3e019ca67816906fa0dccaac8b5516b6555459355598712231c45a92b301664eec568551f948628ec9598a46a9270eac106878b074a0d9411381f1276a18643cc84c10762130c1be83732ab20e240a0955b0b72524c51b8a452a3e28f2a49d47f0f6a1514463880100ce05a4a498acd021e2d4aa49c7b50a8a02cc9dd9492aab7535ca3e86ad0ae155665628b17161e547e087951eaaaf1e2c8e784d30c5a18d400385d30f1618c431b8799239e0e948c8947d03e207cc9d284c10762135422e8570aaab1b749ef5345a68a241612c8904a74b0f4400c825b2749441e88393352621554e1be83a4aaa3255c4ac8570aa9f27044e18570935326a44d58570aa9b26bc4d88570aa9706f4054554985aa0c8aaa3c6ad0e251c0e36e81490f261e6445a885d0e05551616a92aca49f086c087924f2411550e2888b4caa83050c5df938f090a4fba63dc6d1116231eaa9fcc91076211748e9553d88ba1352a9dc23d047648da381c4b126961124164868c8dff1c0c3bd86feaa7324fc49e8570aa6f1b44380553586e60e92a99ca4d0572) (q (ReplayFast.packedGroup 6 0x94c0038c250ef6522430c8d011ef254049d4c5fb1a653de63c9878b0a521abc3b7425381324784a4a8c250f261e64129945505aa4554a8f8f790d661a34962c449177d3de604c91e104a65254a2a8c2505aa4554a984253813247848b494950f5e30943cc82532ad60b5496283231eee04ec9274d7384363562612c0991ef24784a4a93a504a655aa38ccb0705762cf2129c6d30f5e026431d80070f261e2c10d82532a021c648b494ef118e24241c086fd0d1e35ca38cc09904a654040a087af0c76001c9278f770d8a551c1b28377271e05e4a44821b02820e243d78519275254348a3829915f9094e10d86d302820e243d780990f261864a7793ef2752231c461823310ba24249ef88d5062653fc37e87170e3203bc1298695184955be2e0870090af1f7442b556b95f20aec58855578bbe183a7cbc71d1a592c0615d8b009ef33de404c91e1292a3e5c31d80072aae540436283812a8d555e04c87932aba4e3c10d87af0a8a231c42e88c30c3253fc9ef95570da2547aaaec18d06ea0b441af55578576268c3cc956d000e1e843c9879f0f1632b484f91eb2aba15c2a9fc77b0edd3de604c91e122d2083ca4a87af0c763e5c00387930f161864962832d15fa268c1c5953f2a021b14aa38377271e55aca8f86d12aae1dbc28085231ef21502ab5c9a301322bf43cc956d000e1e843c9879f0f16427caab91eb0ede15c4291955d8c5e5462a9fc799013255b43d780070f421e4c3cf878b0c32146c2a088c310d655748aa83210646547c8f581f90da215c49ef85e906c64e3a962c20f013255aca8086c5013218ec3d780070c32551c1b28377271e0e1c962951f0da254fc28085230a824e4c7bcc8c31ef22cf2a9fc63b000e54faab6c23b047e0c82962c0070c76551c1b287af0f261e2c8aa82c92aae1dbc28085230a824e4c96288c2aaaf1864aab556b8132083c3d781b30f2618643cc851b0a82230c435955d22aa0c8ca8f81f903e2080436893df271e03841b1955f8bd2170aaaec2c905a233f49c75559a4161bfaaabc5f31a65551e3c9878b1ae554fe3bd8c0a97571e4c3c58baa922f4f7c38e836b122e1d2246dc8bd11b5547e58282bb16753e5e7cb9530aa032d0c15d8b0ca71f2c8c15d8afaa58b21ac8bc8b3ca3df16942e951e1a97e06ca7cbc1b30132001c3d087930f3e1e2c30c87990f6a086c9ac94951eee3e5c8b485451186231444c88ff213e455411d91eb05a20b4c8f0832d15fa268c59185710c5e179c59b92b90776324423a94fd29122d0ca9085fb0d2e1c743a351e1813245a4164878b0f421e7c3c991eb0476086c3da8545118a23fc461886b118e242400391ef06ca4b148f0868f268f170437f52c58f6a1a5c289938f0dfe1dfc3228746a3c31e2c3d0879f0f2647ac11d8099000e4b1415d89a323c22d0a962c78b0f421e7c3c991eb0476264c8f08b0ca3df4ecca8089a316462d0c2b891791a3e47bc2938b3ca4b30aec5614f9781321e2c0d993591eee086c3da80070f421e4c3cf86190f3214540879209118e230c46288af10d622648d0909f22aa08ec8f582c905a23e5c15d89a3164615c467e862f0bbe2d0c59b8179257206b41dd836519221dc4224868f091d3e5e57d922d15f93dde58182bb167135ce3b8877b8bbe18420d9c0990366547c6b941b381321e2c7b991cf1f2e54fc962814324b20eac10681b30f6a151446488f3118621ac46388b5044e4d1c1d2861907121b7446a84b1096619d435f837d0ef603cc1e194d71eee08dc2dc871d0e3219242fc8c24aa3f02643c58f7324b20eac10687b50a8a230c4358227268e0e940f887992a3e0c8aa9fd259098606ca962cb05057a291a92cc09924b21ebc3c58f73239e3e5c3cc821b0a8a230c43592c51ae646441d281f1044e0c8c9a3951f85921dee7b9837d06e63ddc67e877aa58b086c3d78545118e242419586d3275209449998700989f18cc62742c5857a2bea0d9c0990f163dcc8e78f97058a4b141d5820d044e0e941b287b5268e14540879209118e231440091a117ba06cc0bc81e502d203441b98a3ca68f2b0c15e8a36a58b02643c58f73239e13523bdcafb057a28f2162cb03057a291204cc007052218b404c89bb137a474c3bd80cd058a210c41292c5268e130c2648b67151a18b49da8b3f043218dc5ab87b90a8a231c45a951f25662c729a3c62d16e626ec4de91d30f161e649a38a8d239e3dd42628b3f163a538c5b35347843618b45b987b10c6a0a449a354e38442538aa98c15f09a14d1e2e99563163a4ea49c1832b0da634849a3477b8c5a026400389bb137a474c3c58799258a1dec54691cf1eea2cfc58e84c516ce13245b98a4b043a538e3dc83290a8a212c463477b8c5a292c10b863716ae1864a7184c316ce050c16dc0b3077a1df421084b311321dec16d54e38c5a292c10b89bb137a474c3cc8b730f6253bc46394e316ce458c58e832b1095538e31b862d16ae292c0598619042e2dcca7788c3113210841dd89bb2a7e019ca71543d85b20d7a9d0cad506da2dd29c7c7a70d2e1bf2962c0990c5a2d841d98b4ca3db1454087853f20ff49340b44e999d3241fa7e1c327164131ee2308ca097b705249f04b55831a51da426cc7b28c1212e48487030d1e4e3a34cc637292d15ce08482fc813302645aa80070d32212c3cc86370c5a) (ReplayFast.packedGroup 6 0x522246ec4d529e20b740d9809924de23741128135290a55fc31592c50132089409a9485000e06cc88387b10c32534463d899922762672a68c7b1132e266c89dc6d306d244ea63dc1b30132089409a94852afe001c883921318f60da458781410436538ca778b2b26034c044635485831a557a883c7b104362cfc5a191f12a5e441a63dc79324264e4ca42850118f5237693784d529e206cc04c800729a218ac46e8b2116862b645868b5b07120504a5ac0b727a923763d886192b020e14a658ac512ea25cc0a086d3242652d416482d90626237456354b592e625d490986b30c32533464e8ad108c21c0ca5a8ad2ab031ec410d8ac923e2146c883526f89aa53c40d980070f2649bc09a955d2afe189c31495831686136ca8682d50d665602ac1c7992ada1e4caae87b10436001c30c94892b060ec41d6899d19220da44da88810da24f7c43a55838f2604d4003879924260b54359868d08c25214ac0c36505f95216a429392a9131ec430c89a1134654bc59192130a820b5446194cd291155fe59f8b75165e0da49c995158a2e2d32962d515161949be26a94f103660264003879929a2189c3158629258a2d0c56c8b0d16b6136c1c280b724dd4b1600387930f3255f4a65897512e6484c16a86b3299a1a349628ad0aafb1ec410d87930f3226844d18ac92426146c16a86b30a82533434688c71676112445a93b0a9a3534459f513ba7be44eaab5c18d06ea45a2ab4d5551ab21b4c5889565a9962b12a44d4891675555659c94cb159d54ce313879305a254c68b4835d2a3f06541455501950614642a188c31132345c97f8a8b07c253fe2919568a9f3080407354f1a97e0b72a53c999132e484a883c8c70a81188e28c8b4c89b7271c4e4857085bb06cc04c80070c465054a4a84db149628fc19682dd147624f610d94ef2416441a16eca390c56290c05b832d127a24fc909838b0f261e2c3cc93b306ca529c51b82dd2436552416a86b10ee648ac0ad8153193a14a423854a7865a49be9ea813b2a91136e04c8623282a525410d94ef118e242426d93a524de441c15c8b1089b70264a4a821b036635b431594f929de230c3d8861926ba0f8405980070f261e64ab694a7065a2bf44d1838b2426552409d81f902b61f5c59d8bbf0892136caaa54a78f3255b404c9495043606cc6b694ef118e21743d880070f26529c15c93b3132653fc58683652426552416a86b102760bf408493eea94f1e64ab6821b29de231c48487931346484caa482d502b62cec5df8bd508925592a4ad4f7145d5056a998b40a603217498094cca7ab1ec410d94ef27664fbc46181a10fad49be10d94ef118e20046948af8a3e321744d089a31622484c0a0884b06262cec16494cc9ecb2ce41298b1085bb189c3c9818d26ee0d7c11e828b05ba3d924aacac912630ae4561462383660264003878b12622dcc4df8a4d043e46441d2822706ca2b5c937837d16622ddc31194f0926306cc04c80070f161ec48c883a5041a089c1b28931151a28bc4aa8a7124de0df453f9415152124c63c583a506ca4644113820d0f6206cc04c80070f3224c45258a39146e18ac1c5926f06fa290c51e8a4f016e05e438e851b0a82451c461814111a228ea498c78b074a0d948c8822703e208343d881b30132001c9c791f1065624c4562899524de0df458793d5164124c63d8938f06ca1e64ab68323292a0dcc16a9213126225d44ce93d58c4653ba8f8c1b30f621e2c1d29191041a089c9c781f1000e1e648f8897512e6484ca7788c71212441caa48ac4a3e306cc3d8878b074a46441068227271e07c404c800727aa52541b9837d16662c34590838702f202c40a091f129dd52563cc956d06460df416a89c924254f560d987b10f160e948c8820d044e4e3c1b281f10132001c28d8541118e230c484886b27aa49bca4a91078f62441aa4acb0f132a188a9eac7992ada0c8c1648cfd06e6267416a9212a71f0d944dc94a715a949be3c5837322d247860f783a8a2d3189c3c9835f06c208fc16c828b1ecb008c909473796c22c74129c141249d06ce04c825323c249bca9884c92a62026412991e124de18ec0d980070e6e04ac8f48201029a053c92186330ba6202613382728e6f478404c94952a621ed40d9825324de08a431d80070f261e2c30c9169042a1cdc09886c502ea551c09d836506ee4e3c69988090be63d9239bc09923c20854a9887b50366094c93782290c32540428d813102ea13140a785412a3e55ac46388c30b8234cc36883891212235439b93d4aaf747a4abcc151099555de8f78272aaeb08a43d087930f3e1e2c8f5826700a60534957820b02ea02340bb953f821206aaa44c6d127bd3de62e9827496032c0459b42538c76522412980070f261e2ca988f790a521adca9f4f7981324784a80953104a61e2c30c87990d7e3de2ab8c79918e6490c10080b92ae21e843c9879f0f161e64ab68325274e47acab9c5690c7155c612681332ae1557e3c9837526ee557c0e95571813e010aa44d531013247848b4821b0f6a18ec12980070f1618643cc86bf0e2616e42a2947f118a17cc8d095712a02551c605836506ee14049c7948902f210440d755718132478430c82530f321e2c7bcc7130b723de4a3f5531813247847bb83b329113de62fd9488984b0f6495c425381324784a4a821b0c76))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec11c826a9097529c3d88c7b2426231c87c890919390ce6314862709b62b6428a939306ca0d9c19c8b3285bb001c3cc814f2ada55141918c7b24260b44467897505ba21fc1b3888086171ec4314862b0c4e1e4c30c879915fa26844d18b37071615c4aa28b110da6212c1858ac92ad604a45f78b23147e4d749dc83e1118623549ef871f168653f459e430b8f3226843148627134615c4aa28b110da62bf43158b37016e0e2c3d88619042a145490488c311aa0c2c5a18b5f164605e438f9147167a04ec0a4913b16750c2e36987b10c322bf41c59209118623548d388c7116a14543c98697122e1c6c5918b3d05b206641b182770516022415384ff0616112423384b11675212e3cc89a10c52189c4d185712a8a2c443698afd071618ac59b87b10f261e2c30c884b2ad62c8c6018b4307021ac49158773167a140446d8b3498071a5c601484b8f3226843148627134615c4aa28b110da62bf43158b37016e0e2c3d886191592085428a92092ad2231c4618b43109623545af8b3b1646054438f8b3d2277119c26083bb195d448657c82b9147526be04c800709322ce431486272a9a26c44d787992a8a2c5c1948f65167218a4313954d159e55545b28b5f16520d9c9d95107aa5206c261fc1b1036602643c589bb137a2dcc5b091cf1ada292c61f8ad51ecb04a45f74c3f84521e2c8e78b3f04421ec43cc92090a2a231c4628909234230fc58e9575193b4ccca3a4c3f829e4ab40ba82d1021248945974c038f4e2bf45918b1107161c743698d7696bf0ddc19c48db9a261c7c46d4b2b8c52189c04c80072a722cac15c899092ab255451b4b2b8c52189c04c80072a72484c558c2b91325266e59b8b3507c62cf246ecb53168e0f8c5af449996722c0c15c8a448673189c3c982d92a610b764cd899d2425094e0a086d329e906c60d98099000e1e4c3c5861929e206c45468a7b12ae25645478a810c56484c1108a8504a60b7453888dd0f620e2c54885451186226495c83bb077a2a2422e8cad19222a2c53e871b187d0b763158a85150208843d8895712b2484c3c982dd2a022a4216eca8104421ec44ab895924261e6428d94cb0a820ca446386b314fa22d416a9549299a0ce2129c62b150a2a041108a8f14f61e4c543825305ba2a4454185111252230c44c92ff1a2e0f84a7e8a8a85bb2a0411087b10a2624a446288ff2a5a55ac53f4253950e18ac54280b70f62255c4ac921315021e6453892090a2a231c45a825315221ac416e9393065229f416a954922aa0ce664e813b151211249d742dd8d6229c43c9878b06ca0d9c3b98a7f1c8a14b2129c7b12412231447f88c3234e145454087930c321e64a65952d065229fc16c8a7d06420c8c12881f9054e09dc1b141b1a9e20b740d98099000e1e4c3c5825316e627044e1921303622b5c19c849911bb14a43578ab0893308944e089c324262d043cc8b772ad604d43598b3106d24da49d28c732a920b5410082ff049a4e9c04e80e0867306c456b862b16b22d043dc821b16161e4c5b183390a8a2d3c461889925fe345c1f09560867318ac5ac8b410f72086c4e089c324261e645bb85130a82231c45a956b16621c741b48d2d27261a3c9d2954905aa04ec0ad8c9d16d211241de84ae83632c2c3158b59016e2d043dc821b1382270c909838b0f2606c45bb8339169e14642a088c311324bfc68b83e129fe2dba19cc9c11386484c31387930f162d8c9168b310d620ddc16c877122d2485c32a85c3253506c65a087b9043627044e192130f32146c0d885412996233c9d2954905aa1acc09d8c9d100e11840bd8b6e8363146c5a0836d0f72086c5b185412996043c46293a5234206c4aa4808d062707c49ca425391ba1e4c3c582530702135414cc6c52949094e10d88dd29e206cc04c800709324e94595829904a60ce41898ac50282538ca77930115a10c4e33586c508f218ac3d8821b0e6a02643c9878b2a1a0d941b387730a02148c2a088c71186200442e89091132300c0a086d3262205ac18986fd0aee03bc16791210d49300e57c8b151626345c58d43398c5218ac31383851352529c0a0833924262644a5a897286730e144c994b512e9094e31583850f62086c3c9878b18061ac4a8683650ee614042a0852d118e233c42e8e4504a62b1c5628ac3159a050418980b70672201a129c367161e094c5944e4585b24c9a601c6290c4e5534a538141249e25d44b9921285330e143d8821b036602640038b0915aa2c7439b81410d8a551c1b28377110239145978875053205e43eb4b2b8f62086c59f8ac91eca47c44638b350a32150224cc1b30132001c3c9878b0f3255b48838c0316561b1489d82d50d1a54341b2877309320bf289dc6290c56189c19683851352484c1d883ad132625d464880b7136a050c9ea4b2b8f62086c3c9878b0f3254341b2953322761ac416a87730d1a140422485410a5a231c23388b527622d74595922d15a144ee31486272a9a484c4ba922d133931ee31486272a9a484c904897498070cb43cc87b10366001c56a8c0316c21b14aa3836518f5300e916924f165e04ec60151078f621e4c3cc8afd167e268c56492130d620b543468449220e2ce490488c722aa22d49d88b3aa20f18ac230951898f7188c9c948dda9e206cc00387930436135446e832d28aa2cfc5a1957d2aba) (q (ReplayFast.packedGroup 6 0x47ba9b4c5ad07994c9e2aa9326a6bb016c63c47378e6e134a999c1f129f11cde3cc84c10e6e0ec4909532f8b1247ba993c5570c7120260a68808a603158cab9522b8f421e4c3cf878b24554b362f383faa1530f64854527f817e10f2404d1ed1011108636883bd0842227444c88b5118649fc9f052c58f421e7c961c07b00f2082a94dc05507a13f5636883bd1faa12ca93cc07b2a9549d62f4828aa4df0214105522ba3d6099a425d10f1096009a910c0bd292d1a6605e8698a3e30b941b151ed8b4a16bc1395169825a04a4054513b825247da89bc1491375441e31386290c561e641149107255a26bc639814f25a6477c0ba84c1224304c42655107845218a4316862b0f32441c32b827504e609341338019029a05d489080bb255d44863d0879f01ba082c884c1b50151441e1149247040202ec0ba8267025a04c408e827304d6477c11c84cb09820ec49e24f6583de4cba6b6c2d128ee32760fc832298f7179c8cd4c3f807a02a4612c01f0271300e3d385170a812cae196851927252786884874a937714240bd914693670ec49e38a249353146493d4991a7be230a4b0c51b24f234c249ec0b9015124ae00c80c52591235e316877a91031b440a191370e01094e34b8252868308540bc90ff10de0d0239bd53d0981136e01f912885bf146449541b386ea06ca16ec2e504e906ce16c92c2825f0cac49e409992c20cac4f04069a9de1b4444a4007825e01a42e894cf09b604bc03485d10f32131c5f886290c56189c04c80070c3226a40d982df05ba543c11489af294d136e003812f00d21cdc2e886290c56189c04c878b0c321e6438984c30d561adc16e9551135206cc26d821b0f560cea39ec21700ce2d7a39bc007013204bc03486270c5618a42e884cd0e6e51f4a67857121f209ca39bc79918e645540ad8c790e074b4c26042df80d218a431380071656500a16ec9b51366484a0d9c9931322484a034c12f036602640038b0900d22fc46b68a4b098e2d9c5f88b3f137a26ec3c9861904421ee419d8b570c6618bc05f8571255e491c26490fb16c2151446388b505ba2c740a486dd096211242258b6d09fe47f403d818f007a02a216ec7992a8901a604c81b3161204bc0038a8d00d20b7c16e89bd137618cc31785710d564ed459f8b09071618643dc8737163a0c9c2618b670dba1c0c46b8879118e220491783650e7a551c5ba4737937a26ec319862f0ae21aac3c587990e261e4c3cc82d506421a34134849505fd0b769da8b3f16ae086430c87b906760b7216fc1b3151a0264097878b1496085c6b683ab044e0e949c787ab06fa2dd216ec4c316cd01a60d98a8d01322c2409780070c320b74a5f8b3f05be300c4de89bb0c6618bc2b88b1d064e05045b082190f261e2c3dc873715aa08945a6877b0a224e4c9f7836502121ab4a42806898072d5c58e8327028208643dc92cd0a8a230c44c8c2485bf06cc16e94bf167e026400382de96bf0ef40a192b9113a200445a8169090612ba2b7c5ad28f50b7e54682df09990cee1de8c030a890b7e4de89bb0f421e4c3cf878b0f32056c84f91eb05be18bcaa4857085bf45545b0957105a22b549168b2e85bb06cc5b08a8d025e02643c58a4b1ada0eac11383a515aa0d940d8c515021e085c033853f23da23140f29510825f06cc04c80070c3206c416e833b16162dcc4e089c30c562d642628b69220e5054097950f163d04be11492130f32053c4d792ad02ea195c16f812f278a491a19dc1b105ba2d7c2629107013215bc19d8657248e08041148b05826205d219dc2290f3226bc314862b079a18643d88b050676088463586550a8a230c44c8c3f06522c5457c80b724e930fe36887b10c320e141108545118623544638909116a1e4c3c593b30dfa556c1b2868f0e724acc3b88b5a960b1ec4314862b079a1e4c3c5861916762c641c2822118d61b4c19485450caa4ecc46388c306ca242446a86fd0d1e1ce4a49456f96be06c416e84c5220e15bc5824c03a6b64ae2582c099160a18ac30c833b1656538c8904b059676291c15c8b0496bf441c16e81b103660264003879916122cfc6b68a4b045247bc4d78b1d16be13145b34b5f937a26ec30c950f16ae18cc31794e30ae126be0a792ad02ea0bac13a499782ea047409693c492ab04b40544917a9f629022b7c0070f3255b4aa28b2b1346484a19dcafd166e2ceca878b1086171d9c30a42dd987e441c16e8b630132505400386270c52553c4e189c103620c2c7b28ad686172d043dc82210452270c4e087990a2a482446291a12a8a245a16ec1b1187e441c4d78099000e0c2c16e8329072e0cec09483391332265c5f79120867708843d880990f320cec2b6856f2a8a2b148908515241208a446291a1122f55d4139826b0cae09349238201278a212e08e81748677001c3cc8b2b294e08a40a7956d255a05d490982d1021225d4910899c85bb06c461f9107135e0b740d881292af50ce60948223223d0b760038099061608841c287b10f421e4c3cf878b0c321e6416e95690672212c3588b5f122e25545628ac70da654949179393118e230c1b2885d11aa1dc419d914d262a0c424aac2210f421e4c3cf878b0f3214549049393118a0d948d087712aea4534139491798060ae44aa89171479300e5618afb122f14541b3939290970264003884b11b7) (ReplayFast.packedGroup 6 0x3bcaa28c55528a156ae1e98055105d56a61ee8deaab4f404c2418ef2ab4b178430755a38f261e1c33055a18f261e1cacc8660aaeb1ebcaba559f8f664a261109288ab3b1e4c3c38664ab37172c2e2919eab33171c2e6919eab2f174408cc7c10ccd044e2c3848301e24fc2002c119000a044aacacd0703e644c2aa9c5a518212eee3da87ab177551660159458a2a715f48a94b2d8e522cb2997c653265d55163df9552a2c71ba48b14d638dca358a9c4c32b271139163998e44a573189495c54fd8dd255120d9c72d036551e639394fca13f1bbc84f50fb8bce43ea965d35125953fa63d394788fa305043e84fdf9fd20f5c7ef46398c7243fa63cc42918f1564e7f584111cd1564682f84111d0d41fe10d907ea8cb179c1fb53af966a55f45654353810a0d4c080819aa40f100475344f1810e13c40cd50e7a1ce120c7a14ed59daa519476c4ed58902123476a4ef1a75e3bc4903558f8912121c77b558d817a038260dc7b51835562e0bc80b7228d23e647c9568ab130b4490b52058f6a48142a155078452038405e9506a9db086ca76528791f24a1aac3c3dd1b11377e7f483dd1bbd4c9e993877a9b2f121c1dc4d8d9b1a0f5c6cb50b187ba0f6485854838432520a47cc8f92aa950e603b9438ab0b54c459f5583967255fe5678367165148e691c9416aa97121ca1551d580a24752aa4d10f243154b6181954b05f554a67ca84031f0d544624a9488a2eb161c8ba546589063e629d7c48d240d4d760099464a63b19bc352464d8c9a379a93ac6c51ff947b60a79218a20f3244269505d9bce0f748064ffd8d7213527fdd3331eca039c634929a9bdb3fec6f683d71bc53fee1ee8ffc9f731354265815109811b0e3c9878b0ee21b0c3589212975737fc1ee905c92ab0aac93a48098452517239bc3d91cb11a663458fb88533160412340e381c61a6431682991012173488346998ba2552214cc0e30c561cdc3c9878b09aa1b1414c876f12aa4d7463c937d0d3203924aac4d50922134c3168799295a324499993af0d33195c139464d87b23fea071c64d0e6e1e4c3c589550d722eac3b8876f06ca0ddc28086990f164d648f692af017e038a8f6c08d000e480cabf8ac89fff3f7c1ec8dde935f3ffc1ec8dee92ab193434c864d045220248f79511263a333c1c09528901347b4114879904e620244d78b8b12aa4574850464d8f164d6439b87930c9a1ae4aa48bab0ee21dbc2dc8365000e140430c92032a5956069be915ca6034e94540464d800e1e2c9ac87370f26186426a86c50ee21dbc1b285010a46480c32646398f6a5262071d3010c7210f4071557f96464b1e10a92c6aa5b14045398b3f0f6a52642a049978a122f02071c22901c654b44cb4a6f842629baabcc239049a009aa2ed57902e9347e9d2945d151d2cb61bb83608c9b0d941bb838114e62d0459f87af0a82230c46488bb11e6347c59a8b23167a1c7c596864d08164632abec367164955ee3d0879f01fe11c2a98d53115a9008600a8021015155d687f85c1293127fe2e0864e813302644ff557389023cd2ab8c17b0a122f72ab5c24f0c2155a63db83a0a99f13042694099a99e0cb404c43118da60c42032c06502d955563db864c8e6f5554329860b2a92441c39b82992aaa194caa484d485330e043c9878b05313bc62408ef08e6f555432995490c16195431582752666039411c824d0152006463c8736aac31624308555fa3721842aadd26d0c954a26944917caaab177caa6d4e10c21552e07c8138aa931e2c3cc95329d470f64751553d8f6a49c260dcc1b0a7d54e6110928b8f724a2aa99c6b90e2554c61b38b2e954355b45504a9faada056c84f9549153d547e90b951f23c954b60f8820101c554a65c9895582ea4b144aa552586ce29faa8cc6d10959117e26a845f09a554463c9878b265e4e3c3b8550199ea21bc98949ff93fe25b2a7fc40520a153ee347920e95471ec49768bd494cf299c15f8aa2a9f3148c3b749a9843e26a2864c6970a264d525e8cbd1081e43224d4c093135153be74380d11bfd095e0288256a88f127c26a5161826a076a328c51f0ca140fe3d39160911b019c2e086d1028622325d9c5fb0e9527864f09312972b40fc2019036971f3f441498fa89013053c4044a5da88e29745d94a6795460ae45ca4a5d85722e3a528ca5d14ce0aec5285409843e53ba530c2210a89294e5298a60a49723fc3a350a18f421e7c9d7924b04cd01a63d880689f73041423a4e0987b2382244ac7b10da222549dc44218f62108271ad0a107b238d264ec6d314bd2ee694d84c09727053c9d74b8b825247a25c4c2d1193a0d7a551cbbb057a2e2a54acfb508063ee2537c6d306522ad2536c21f284d297e3d9940894ab0f2c02e4a5394aa0aec5374a35946a294c5dc82b91725294e5298b88946b297c5364a31946a2a5451982bb146129663688a58946b2a8c51a82b91531297e5298a5ea9e30db459554e385aa1a32a68c0b7054d533e04c832912b927fe4ff832713dd52d625284d4a663146c99854a78d620b5417d54a58f6e0e72a4bcd350ee9224644883de8c7315942b58638a9271ecc1ce548981f604e2a42c6c50ee50c3e0a0830ea8f717ec6a254038bf64a8a718ce310c8a38ca55ac7b315694f5605d805ca75f015c9154a738442085410d8a72a72b31cc9d3538f8b16))) (q (ReplayFast.packedGroup 6 0x5b4e3c984389a8b08841b48d448ef303243bc56d1844604a40eb56cf85a259225f0c58317c15b36372832303e20eaab65c5550ac217149e84189831204840eb56c98bf6306a431c21b207e218c9c454aba9560c0ab63cb7729962b5a72fc22326f1396e72d8e5e89df1e8c27796c2ad8b1d843aa87a293c30dac4f056c38d0611d2b60c75714e95afe3da85c111215af628a927a9aeb0854284921e987b35d42088c3cad770da43a54af38a0a14642888af290df21bc67e56b98a36085495156b78f761c4c35b84ccad6b17b41a8828ead6713bc25256b18bbe17843d1539182820cac9c84caf816e189465740cba586032ab57d1d30ae2179415956ad8f0e1a32b55c5df0bca4a12b54c1f30f160acab53c40320a15a36061968cad4b1aa435a8570a5272d049498b72ad474d3c30356a18f0e0d8299dc91b006a4ceab1cc7c12c715a3e2f2968ead3f0dec8eb569d817e02e41fd569b8ce20b3ab4cc663000e18543de8666ad2f331405456958f121e643334c39866e30e413f569385265a4619b8afaad1f3064144808105695a361fa882ead1702f415a535b817e18ac21d882ea4ef02cc93b935b2b9d5a262f28c0cad0f1ef49245685800e1982b41c4e50d315a06115911eacff0bb48aa567d893a1c1c265567b8bd613ac1fe5679884657cab3bd3fb24d20fe2b3ac5610ab2174ab39c4ed037214b2b38c42307a159be12c82b4acdb1b94953566b8a2a2afa946c367251923e619382bb11f159a60bc836b035d0f2e31583cb086d2a762438a9ca60714e498156678d0a0b8a878c5590c191b6e15f92868daf21ac28d871d02f24c4c1b593df0e9644bc69886d70db643c2b32c59104e94fe633780f127f1078e7d58fd7066e3f7206dc22503ad035606a81e301b5598e1c48141100d59860fc835eacbf14141f184e38a864c8c27151378f6244dab2ec7c5074950f6396943c97671ea45d9565b8f8a4d62b2cc7572b41595e1b983a2aab7556c92a529183c64a44477526f850e020493754998f6a5264ae75653aca63aea4b2c6991921258e4b28963004d0b3607982cc98c303cc63082ccacab10147c356538822437a86ec41121b959462f183fca76308649d8564f8b92173c2b84845908a082aa7fc79109814c06a7f8e8689371a6424d82fa9a3f347c980564d88223e52b25c56b0aba183215bc23d056d59263728322ac8f0b4c18f56458f260d7ab21d31703a54f4690986608f971f2c12a4233846601240b393d0a6734ce44105641864e2a32b1fcb13166a0ca45a7550f87262bfa68fc3951a3d503e312950e8c0b17643025245846a01bc3e451d58cb6184a6a0c23323a9326629c853b2c69305e60b85390a760f741ec800b2c6a35025f0c4811932491498e48338b0a503c98e45f7807a2f822a6c0f1090a152633784588a8f01bc13ec54d0a92151c419827c8a9b091c2fb88190a9a446c13e45f78bee091ab1ec7c50cc158ee28d821526a922f6ae7917f2ba122ce0f891908d7722f445946ab8d761aac2b85639a426199a93dc21524f558de1749154ac6b16a41e64193832e064ab19c2ed06bd58c63e087bd0d9158be11683a2ac5b10c4b11882eac43588421b48a98e5615c41f884fc8487090c01b80ef115158ae29a93c6ac530664399835eac4f162c3645625837204e2b0ac3af0b1e58520c9c193004d588e0fd842f09fd44e61959138a5bb4b741ce5321a6420e72b10c2010981587e0fd84feac3b2e2c29a52b783324ada896c5a3225a4e22395c72b0e5e15c223ec58508fa1d0c98e561b817e10dab0cc08707f930960088c2499c3169c373857088df12d424884e519c2159c23756178bc2178c27b56158bc615c2455c8ab1201584e00d8138ac2310bc94d5609807a5822b07c48d0009583603c807f105d582e09a80a8ac13072c93e42cd8cf20b32b03c7bf0749581623d942aac071d042be85feac031aa435a8c4eabff0e4437287a2abfb1b2c3cc831504a20ad2afdc62d2b2d4fee04493faabe7016caf955f987021ddaafbc5cb0b8a15c2afac6e30e2543ce8798266abe716d41e854bb8c5a44c4a5d82b0abe316149f3534182f24d0498946879e7a100479446838d0e1a0c3d155ef8dce1e8c34384c0abdb0304af5c35126c157a606082b2a977030414642c3a9760b0aa61c7c52985579e33e867b0f4557968c587310bde0d82af1c71b0a161d1aaf0c121026648ca152c0b70549577e1b69570aadf1b44ab755dd8b12174aaedc7b72511576637086df0ae14cb610e8327265a34a2aebc7c323b957563e0923b0dbe1aa43895265843a02cc3db861d24c9574e3728f74aba30afcab453b182861b443d983a110f2200445a890918c64ec424286fca6c7085c9b155cf8f6a4ee2ae6c06d030d572e1f98438ab931eec3b755c78f5e4ee446388c9121223cc37d87830c9d45f6196917cab8b02fc8d255c38b0623043388a7694bb0dd49bb48a78822229a528ca5d14a157061e693692b7f16c43d155bd99a6174a704ce09209d56ee94e82b50c6e4da2adcc12702360e4c919820b03164b6a15bc23b056d4b5610e839e93ff18941de871d25aa4ae2478c7af13fd21ce30e87af0b82193c47888f7116a21cc7ea55b784d616ac2e955b58ac2174aad9c64d0b52174aad8c61f11a956be5228b39057e2d82ad6c5612535563eac7901b091a) (q (ReplayFast.packedGroup 6 0x3bc0238255022e1fec416473b93d616761ee85a2882f00ac2bb8af080071a3c001896f1456086c3d88417093a5b54512859d0a821414506459d918e24242ce832d2d3e268a20bc003145625bc347898d093a1ec410d83ad0762105cb7e89a313ba0e2c39d890d0b3a0cac4f88c911442050c42988c3121e26ec05680b1016e254450b910126b1243e1c58a252e124d449ac817712a202c43eb48538f62086c2a0851914191cee46594a28b3b1ec41d683b10b39105e3d8821b075a0ec419684170b3b1bf45ea86d32e05105e486890f119621fc62a839d13660d9c4fd40038d1e167424e80032dfa088420b873b12a61d341968fe912fd1cee1d783b106da532c28d859f065a1c5438d84f712d1105e1d783b113160db428d859f0e2a1c6c27b8a228007105c2ce849d0f561a3c1d783b10e7613dcb788003134629cc91788c7118a233c48488ff10fe214c4c58a2306da5c6a429c85312a61d3419686fc90a70db4a5b971b065a25a2001c3b1075e13dc23c87ab0d1e000c1b288530f121f144c3896d12d2254c4ad896b0e3631541b5838b0c3e230c46a86d10da6270c4ae49878f8a0d941d883af09ee1eac10d85411186231447f898706d606844c48a23144e1c6c3a385fb1411262610d8541118e24243e2878913122f5437f86fd0da6270c2e089ec93870eb41d88c91171227d24c4c789065605844c489cd1712272a4c4c7890716451c05680b7220227cc5c489e4930f262c4bb898713121d341c5871b2b61214e4ba868f00060d94011856906d60ea4145899d03de0d8239dc73b26a25bc44ac868f0e2a167c1b287870f56086c2a088c71186231448488ff0e8e17cc429836d13070e944d148938da21b4c95d48538f261c544c5897707161d3437e88d50df60cb430f85b9134658f44c4474d875a0ec436886d32de51cee3c987150f221eac1d683af076205dc0fc81fb098210e439d851b12a6262c4bb89831302086c1c581430da2116239dc3ad0f220ec40fc84c103de1e1c38a868f0b3e1cec4d1922f06da231c4a9898b130624241968bd48e770d941d444598c4a3102001c3af0762167c38a871d0e361c5c27b89f71446261c4b483730e9a042c83d9089000611622cec4170d1e1274b6a86772daa04243d5856d0ab6008c2b48563002e0eb4aa889b704361c6c2a09355118a0d9447f81db0e8e5bdc05289a7137a33bc11289ab03ae0f8c0bb84e2882f1a3c23c849d082e5b5409a873b10a63c44179859c90a75b5433b4831a496231239dc73b2daa15b42ad80230ad2158c1d783b12aa2270c4db85071e6a3c9477c8f030cf2214c1968ee72dfa0a2a39dd6d50d1e0bb42ce46778a0e145c502459d8f5615b42ad85690ac60ebcaa889b704361c6c28385411e4a3b5c462942b11fe100c3a344178d1e11e41d884a1082e0d94174859d2de23cd477c80f30b3e1c6ca2d86768b3f58ec9aa821b12a516763d583ad075e0ec49a884f703f21e4438a84c1064658ec4c1897912a6262c0a186d10656086ca7a44178f560eb41d783b10b3a3c2c7848c5f1e1e3c4428d96ed12a64d4427b821b02ee07e40fd87910e2a1e4c26084391306105c4c0459d8f561a3c1d683af07625ca4b788f351e4a3c7441883350b3e254c4c3821b0e36150446188c511fe16743a3459f875a3c741d78f2507623cd43d5868f042a150446188c511fe16743a3871b136d1676637873b0bae15fc201942b1dae0bb477c8237112616742cf88d490635bc43d5868f004615a4b95895f12f627dc10d817b06da3154b7e88c5051e468447f8ee7035620c4b91572b875e5bc479287ab0d1e008c2b4836b06d2254c4c596fd043624a414788c51dce23fc19b97231df2100c176942b1dad5ca61d783b1256e4d4427b81ef0f0e5cac1b49728ae5725ec1b697298752268a36dc61d0db55c9e21e84472e4b02fc21c57238e8e1c7438d89f6ae430ef495c571f8f6e0aec327571d857e0af4b7e89a312b62fc44ed52058c3a48124eac2bf057a5bf44ea518587c6461250dc9f5256e286ab8dc71b0f5a1d22b8cc1ff0f4532062c18671059a21644818c80ae2f091424093e4a39b1b94190485381e60cdc167885323995c561d48098a5df087c9775713927e26f415f82bd2dfa264a2a3c0330a8d5c463d58960ae1f038c942570d86ca0e5c4d1970b8f860e92300c5d708061802b30c2d106420c7c3c89660ae130ebc1d887870f7e13dc51242578b42095ab83c7910ee15c161ec8e9cae0727c46488a209273140428d850712715c06282889aa6471b143bb4d0b8a3608543d58d0b26461502b78d6ed2de22632b7fc4cd1a921302b7ed6fd2702268ab7ec9a32dfa5a7c4ba56fd93465be449f82112dba0eb41d889ab139202cc9a28999071233d446188cf2df6598c3eb8959027605248e789b50f121302b7dc3af076205ec0bc89b7256e2672b7cd5451345252e4a18c91129114f63d8853c927324e4b6a894aadef17ec4d356f5880642dab79c9791922260ab78c5091449512e1d783b128955bbe30e953caddb146c2838986add7024cb3456e984ee5402b73c13509495b9616882faadc70dac3a556e18c2e2324ae756dd8c6e5b72b6fc3bd0efa4acab6ec3ad075e032421c56db83f207c40eb5067a0ce0f7470156d9875a0ebc3158438adaf18ac21856d5831e4d42558cab1127d) (ReplayFast.packedGroup 6 0xec41d792b70cee275c283922f118622ec94b89d10a0e48bc46488f3000651ec1f185fb2e1a274caaa86190ce519de05b82bb0c3e000c37283b1075e4adc33b96c9240628041b286730f262e224b4c3af139602c405b894313ca4d6c33989ed0c32038c4f187b9057649c42fd89f092cf1b941924963a76a000a4b0c9a306e65c2c001c003134d257e1d783b11435243e369890e80070ecc001495d8da60ca437e495ba2063a224a9d0190806400a4a7c3ad076227d464889de92971e443b9493581c61992001c003136124ceb5d925b245d24be7588ec6921f0cac6b9490d84421ec4196954080931ebc0244893865a0864ae8459d8b3a3aca429c44b29c91f2e07186728e9b3af42408ec28b3b120475d45979c3a0f5c71e418381c65a2a001c0030305107607186608007000c20e84c5136910761d683b109a632444ac841d1332528c46389090f6216722a0c067128510761d683b109a632444ac938313310efe84783d91c4505fe1be877281af086c9f74003883a24fc3d8841d000652bc2cb821f2772232430b85410a521f2c3de874d136e269c4ba817f012626acb6e96d9132602b468780d713460efcb42474d8f7a1db43a647cb875a32542238c6a8e9b26dc4d3897502fe024c4d596dd1326343c92089a28a83000ca5783b10d8a04c4252441da95e000c3d885970a820e9c07189a30442298446388c3116a226433987cb10a61d344c083e3232a0ef40f4841c90a719cc3d886d1142207ac5ed89d7030227aa3e5c6730f621b4450081eb17b627440c089e28e9b05ec3d88a611186226446388b504421d34b2f87811fa91d3607189ab0ce70eb41d797248c431ec462a459fa49a24a22cdc387071627322cbc5232895150629483b10d8a5b9a20fc14318c50f9e10d8c02877f156c2b193d90ba5060605e966e8007000c4e48181077e5b741f3856d0ab6008c2b485632a9e4ecc194899904b24844168828d26790f9e11087ab098a04c41b2836d06d225d44da89ab133a088c04a8545093a231c17e88b505a24acc4cc43bf82620efc110856d0ab615a42b1954f137a264c15d833a877f08843d584c5075e26d44c981eb13564d6c55887ab0ada156c2b485632a9e24fc9dc959f119e0ca443f899919ee053c8f489748303272400189a304560e8c1df89a327b25bf41b989bd0f5615b42ad85690ac643fc465954f133a1c740c043bf934608549e4837b12e90cee30f957483d7189419d41838ada156c2b485632a9d05fe1d683af082a0f8c1de843f211d02561ba934c8093170489c4003875e0ec400189c9009206740bf89a7012a4adc29884a50212060c51194f12dfa0efc4d14095934e05fc4e480490a361eac10a8541118a23fc8d088c310d6067423c81eb13460db4a658b2b13f21c74b348cfd244a167c897809527f907ae1ca96fd0a361eac10a8541118a23fc4618899075e0f9c1b296fb133a264c0f589612dc62ecc49f840b137a4d6c97f89aa87cf146c3d582150a82231447f91a1133a0dacb3496e30be643f21e0c2d105f90efe28d87ab042a150446291a1053a27dc1b980230ad20e8c1d2828b03de5a8214ec36b244509561d683b11295060e3d5851b02f608542a088c52342577cb7e957113460d940c181eb842a15044678993071602c48a3966302864aea0c1d62f127d06064c9838b0c3e224c46c417f939201240018025003a008c00b896d12c6146c3d582150a8223148d0819d075e0ec40bf89372dd6024c4af92b712d214c40bd953f094905fe10a83ad02fe259cb6e8cef12b625ac30f93a882ff146c3d582150a82231447f91a1118622ec44c886b075e0ec48c28969256e257c1b5966926265b8c5d98277081625ac97f928112b501262b6855b0ad2158caa889c90f56000c1d683af0762086c024898b026a129428085250a82282451188c711861c6c400885d113252bc50f8c9113de05fc50a81812db210e45138619000e5b220c0c3ad076232444f78141071202b40f98201017e1f5c260894f030a1e2469489f906ea5c520bfc141126a086cb2f8d1707c6079c0bf818313b6107420f96fd077e0f043c18327062a01943e540498092200404cc8c7294501264e48003075a0ec4883804906560264b4f89788093086c3d58479075a0ec40c084a50a02150446388c31212012445d939102da25e4499813b03ca07ac0a1813d0a4a27a44f189eb09821c6c94b92610d9623541f386730dfa1c042cb84570d2a4f3a0c0c109026a05ac0a089788093086c3d583b110ba0604339825502821b4c9c485a3273605ac37e823701de15dc2cd8049021200ac8a584a50fe6140441280e9102e1504638829d118618849ef42558f56060433988b508f20ec44bc8135094a140429289e313d60954078802b022e1fcc45284570e774f2c1ed95368ce719cc34886fc84ab086c3d58541118622ec1d683af076205ac254813b03ca27a494b84c107c61e644f28067087202fc4a1418190ba086c1d683b1030205ac0a08979026a0f6478d418184361eac23c83b1021200ac25285010a82230c467825501da045c3f980e903021cec0c28183053a24cc02f87c8853b1b4c9c4969b0df906061d783b1256e14944bd892f12f20604554939a84ab22ec280802b08f20ebc1d892610e764adc292897b0e9a25e49ef87012712598c9cd829d0b2e)))) (q (q (ReplayFast.packedGroup 6 0x5c9da89a2802f005c4c980230576177200bc54100461ed431d8017000615b42ad85690ac65b74b7e80bd135617745308007118e5a2c45a825913324acc4da84c3098e26c4aa88141249e53022a0c54100450ec633793e504890ebe10f8d5e875b1ed406b428f8ba209b2011c9bd00060a3c1d680230e6a166c3cc80030f82156c2b49266875b000c35f83ad14320ecc50343ad80061c340118735051e005c2ad8569075a1854b428fde80470ec4147800300460ebc4de8999132627243e086b92bea26d4a0789ab26b65b640f98d0713462ac42ee43b1851e000cb6e89bd135627243e086b92bea26d41de828f002e0eb482583dd1bf50a3e001870f0762005c1d68e0909020a3a1d8c0030ba2008c4f6870f002e1bcc1d683af0762286426184c9143a25ac36e814904361f2c821904f208e238c3378583117222c43518805118623ec0b5853f114a2b6a3e5c023000617444f684c3143a0524264896b002e0f64a8284252df228a22eec0170b431ee494443e38f7207aa011c02313790e6e6748dfa83c70f641ee904a8047000c37292d90b3617443e080170ab6008c2b4828b04ea0bb417986b9064607e41ad899d03c61854b42439985da09d2147c017075a0ec482383d91c01007636e8852802f005c1478399003a15b42ad85690ac60ebc1d89551127226c44e4851324060d941b4836d133a25d495b818d0a565b4200bc01707c60a3c00e80030b4225ac4a684c7073608843dc8a1d13b207ac3e58a128b430e6400183ad0b41005e1f1839900060eb400b85a1140d005e066839900060eb400b85a18ba237b200bc017004602942ad8569075e1844223919687c70f8c06685418c76156c0118569002e0ebc22380a50c22465c4d343e38c760a3c1cc801d0ada156c2b48563075a24fcaa8839b044215042dc8dec87375b74910428f8006268c5f8828e87330074001856d0ab615a42b1839913462fc4aa8439990ce5b741f1839b0732007400186f312821684b8e896b1426131cae985dc8b435b7400e8003126e251c4a684c72ba643fc4a485a11285250643396dd07c625040014939800613244ac486787c62ac2339c00725090f8e147800304520e641f1867304e609d487c923105d6447a339c0030b7217442a043e3adba26ac14780bd255e023400196dd09920e6cb8683e3248626c44ba96fb2d7917764f6931f1439168699292b287c70a3c05e92af0006574c1cd83990ab6008c2b480170f8217449139281249209441468615015201dc5c58b5502760b241f188c70a890f8e36588b510ba0c5c339428f92b2007600e8003051e4ed449c89a2851f0a3c00e89631346086400183ad0dca0f8c43380772ac617742d0970d1bd9219e00e828f07c6258c4d182190b72177631d80230ad20a3499e8540851f0a3c001815f075a0ec464884cd0dca1afc4de859b8f821744389428f87c6057c001855b0ad217744d1832713da166c2e887c10e261e646a493d7051e18522eec9630039168694582bb139a277438e87b725160aec32292a31a8a4cc428089d72daa25da2cdc15f00060eb41d8868f24ea1afc26684a71922253c4f889e706d23e5a2a0c9bd13261ee430f854524da5c7a147c00309865adc372899884ab57d426640778f7654ca00ec3e30006008c00e96fd064e095403b854084ab0eb41d8828f04aa386cb7e96dd000627a450786e525b228744ea92650b72558a147d6fd04325b741d683af051e27944a180b3077a254470c80d3080a278a147c003004601de12c896704024b2200ec59b003a219c01183e30ad20a3c001870f0ba201dcb8980030de60ec46f48df11b6645d4337971680ef000c38785d1075a0ebc1d8826912ce47340f882eb075625146e78de31bd237946f88dc71b3e19bc2c1803900ee17742d080f11a81219e001801d0dca0eb46f6827510ce2ac438987c31345219e001870d05e62ac44c1481b90ce206a408c7930ee5166e033893e804b0f747e0401d927e264c10b83e312c2268c4cc8141003a158c13380250ada0b8c03380030f86008c2b4828f0b3625a48ee899d0162000c1d6897502f220446e487d707ae1fa46e580d90ba20af44de481181620a4c40849699ba20c1c6e24961864e15044a189cb12bf22844a8c61711924ef24a0c62d087e565a1f1c961064e0f8c4cc4677aa2e15121f1c00307c625841c283b1075e4adc1d696cf05a204ec0fc8201239a09644a887b90cee10e44a0895e8cef000cb6781f905a2008c2b4867692bf28444dd898092a325841f1800305a2473412c83ad0762324410c83af256e0cd43dc895113ae07ac4af4941804615a44a0495180061ee4b67813b070a26ec00182d1239a0964b6781f9004615a4145835b06ea25d24a0c37505160d6a1f1c3e312c224e619389988ce7000c36586e327c227a21f1c15f12c20c9c10c83e300060b4412c91cc87c7000c4b486e50ce635b41f14673815a000c0118569075a0ebc05880b313a65b3c168893887c7000c4b486e5075a0ec4648867307c61f042e888e191c21c4a49cc1f9087219de3c992a48ce7000c01189dd12a202dcb6782d1142e07e433991cc87c725a400180230cee0f8c4ec96cf05a202dc0fc91cd142619ce339879312aa0d8a33bc0030dca02b41ca83ad075e25144a08939240602dc1b289472da62e221f1c96903ce) (q (ReplayFast.packedGroup 6 0x140c5b841d785764a1a095c7e702560f1c251878d0f3614dc0eb81ff186e2aac8ee88e9065a24e435f859a83ff04ac28081f703fe26120ebc12b0a0207dc0ff879503ae2616577898483af128c28081f703fe14dc61b8939026a575c0eb88e914c70d949d9497d94ca141c5314795957604ae095879492732f345e948e9975a141c5d7412b894614040ff8537025624e4575412b840a07dc09581748f2b2ae41e384a30a021e54102878d0f362ba4474897d09922bb464a8b4b15ca0ca456f86c529fa0c943b782611399325655c84a30a022ba44748795192a05fc5724c9591d22ba428087950f1a4ecc1b29484969723a464a8ae8878f0f1c55cc4a30a6e02aa1e3c3c715722d2c09a8c37894614dc5754b4b95720f1c09483c715722bbe28087950f1a0e0409a87730d7247ca575caeb0a26140c5e74aeb978e141c5e04aad8286035a555caad15552ae62518aca88ff1e340fb9190878f128c28081f703fe11fc0ea8acb08fe0f1c29d81a5087a30da474c4a30a6e33a4577850715d511fe23f83c78a760f1a23fc501169611fc4748ab899d3142428d8bce91d31e543c688e90edd11fe5a5847f0a021e543c68ab90d8a1dba64ac7950a0205fa55cc4a3157111fe23f84890a6e14ec46e447f8a6e14ec8d684a31aa211fc5a34b4b8a021e543c6861316961dcc1c08ae9169614049ae85370a72310c23b84a495d3128c29b899795d214544cb4ae995d6140c5744c438ace15643084b4b8c2614040fb81ff0ed2075c3f3c7e70946142456547e7894614dc5a544a38fce10042514af58a7610f23f3d48d1885128e3f3853b09451f9e200853b0a6e1f9c1fb8af5080214ec29b87e707ee10346ad865b1a9d26161c081d68fcf100464a85e31a9e32542f1855f08021f9c4c28d3699c3003ca364985992a196c4c24c95988610342008d5a988714dc29d91ad081a103c62148278dba4d2c63884b30cf2209c9554c7f8a2e2afa275c4eb2d6531d63d592ce98e31b74a724c6f9a2622ec461952698bf0da49c94947926e2e241918787128d313e17996329883145c9c946ad8d7a1ab42b8441384321ecc2094c2b871a1f143414c038ce215f43a085d90d4a23ec88d80e91871047e06180c7023d2fbe0b393f888af03c4241845697b7160c243840d0e7e1f4c8e54bd58a2e480a5ddc7a90bf621825d2c447086d2d7e302911928352cae46595ce851f08e411d828e80b3016463a4adb83321ccc9e3847306bd05fe3df86c502fd2ac650081d4955302242f7828a81b706341bc80da9543088c8fe81d2953f031c0134a9d844607e40e98a61813a027c4da494d8a4a063c4a643c186ea0f02515c0d1005a4ce492940018002002408a4a23807a288a514c7270ee1289e31294d083c31ecc4a883290da60782512c78d0f1609441b8820b21ea053c4da8cc504cd288e03d9108944315c448c85d2943f145cb644a1d842e019c8df88f08e1716ac11d858b0e161c14af385ed0ae116b62d695be8ad715ac00e4003800658e250dc0032d5d286600196a4942f000cb654a1580064d4a509c0032cb12846001964e8d57000c35548a9800622a2395c0030e55283e0018ce0941b000c9e841938006064a504c0032c85281e00195a0940b000c98d4a0180064c5a4fdc0032b3127e6001959a93ef000caea49f5800657624f9c0032bc127c600195b893df000cb0049ed800657da361c0030d8527ae0018aa093d3000c54f49e7800655e24f2c0032729212e001884a93c7000c62749df80062fba4eec00318fd276e00193c493b3000c9d349d780064b6a08fc003023d2756001917a93a7000c8e949d1800635a2132c00304c92736001923a9397000c90949c980064432496c003125920a600188289387000c8d949bd800646a24ddc003233d26de0019110936b000c887415580060552013c003004d15c600185709367181cb3b94652bd110960a1842493631cfc30149ab8ce257c24d3c23f047648424d1c7930ccd07f60fe971892671eb4499496b842a25aa4cec2152e210e8610e83a08d771eb435d49998f5a5aea4c9c61f2e3d26363d7956e93171c9ca7c48bd844222f24c4c58b2aa50f2e06383ca930f18b4b3749838b062a724c0c1532c8d25fe3dc8bba92f70ddcac4497980fa57aa4bbc62f2d1925d600188db246525be3128b5e85b7087c16d496d842a487a4b5c7ab26611f4611b87d08ca3083c32849698f66532220dc7a70835258e11a925692c3083c81f45af8b5e42824acc32b1a5125463d9947487430ae41d043af8f6a0eba43dd4a3065621ec463494f847e08ec8e6494d844604ac0eb4949806a4fd24a3c1f1075125163d58544928708ac8e049419fb20cdc7d7493f847608f4899493987025b4236dc21d0db51aee1b492d4856f032431b82b68ad71aec90e455d8aba15ac308427d80a209f2459c321063e1e2445949378f221e241b991e106bd238e1de930c91731ec498848b18006552243dc6d30282200442e890902d64e2437e81092759219e25a929c90a70d7c1ad85ed0b85201605f8c2a8e1b54dc5d293ca8e0f1c1c38687a28f97195432e95e68c1b40248088eef12223d5a2eed0010802402a2b6ce9321020694786456989fe13e439385348ac7056c37794ac8ab739bc20890068a831edc43d40238b12183200bc3d907ae3852001c0030a82) (ReplayFast.packedGroup 6 0x378e0b881730415005e00b8de2a00753747434e8bab0e3a2a7f4c3a3074a07cc97c4fdf8242276a7eacadf146218527e0d15d221526760bc899c9f5f0d843988aba9ec7181c8cb4ec79d8e3a4a79dce1d0f2201da78dc07d10a60a1a77cc087282d3b9e90b912518093b5ea6b93d69d8f03447074ec391b607ec0f989f303a53a5e3de96849ae735cc74b4eb19b92183a6f2c65d04a20dc446d82670abe29d429b8de5246a0bf274dc25106e21a1418d8adf0ae10fee03f83fb0152157c8d58e229cdf14c429a872b2a152eb65d6908c93b31bbc0ad88eb13b1397e2b4852c9c7b093c4f285710f221e642f84e2384a20dc410589b70f99387635c87bb0ee137162c88dc49c370a0c55dc8db049e2aea70cc4c3253938563c887870e25382e0e381bd0415327e3c691730a55099605e8393013e06345aa859904ca2edc0aa89b5193d38062f687069bf71f9c34283009bd303c4a33430b8b1e0c2a6f2c58f0f9618526f1d07507ba382a6a1c22311bd1f2e30587bd0f961d3c6a14dcb87260aac2d58dca9ba341c41ec8e0e9b97174c6e4c9f50945371e3ad87e69b8b5aac3084d5f91b6357a6cfc4bd079d35d6b2e83a50f86174a6b9c6f91d3535a62d585892be64a7425d935b08fe1caca174d5f93a20d826adc5e1089d35462c4944d0ba5353e35694d69a9b14dc1334d4591d602926a1c5370ae13506500820a9a7b03e401344af8e7e1d147fc44ad918e230c45a88bb095a12bc3bf81e509c134de4dd876e9a5329f453d8a85281e2a22692ca3f14760ca45264d1382aa1302681c0e309453376045802699a71cac27b4ca78f121e643324c9f81fa057264cc967064a169c2e94c958e8a1d0c86f4c89898613043c487910f321e7433289c298db16042c28f4484fb0a4c13e4c678bae4542632c369158d312e27981fc986f0d641464c2b82620bf2611cb6b16b62c34a078b20973b0e5c5ce47f38e5613f226cc0f1034a00c426c87f3022d307e0ca8c178322009a609c589194d303e3cf937c980b093c30a4c01887644d25fec61f057a23c25fcc1f325792fd63e085d124912fb6a51917f22f92fae9c883db0b452f9e112859897c716a472b491982a2088c48c817497bb04740968974979b238c625494787e21cbcb0f8438915b0b441b9894690b313142b143478e3e085449488c3117646340bd84e1118a468443588c710ba0e1c3d88bed17ba0d1c1a2947100e2043408587d127d2451c456804d10b24e6c1664bc98502065497482b2976f015c029820a976319bc22b4bad9c2e0f6c83b4b4b836a082a57acaf508f6121c79d4af5aae63cfa577c085041520a638e836b2c7519f62c488292b4919ee3648aed0cf619f432b865f07612bb6ada86c895d31604122400b801630aa02cc00b00b11c2e005870a8b5b002c2d64a21801628823e5c00b0f951c1e00587068197002c0654adf80165ac2277c00b09dd2b0600596c294cb002c72f4a3180165b12422c00b108919a600586689417002c93749f18016599a4eac00b2bdd270e00595bc9233002c4f848eb80164b0a341c00b0d051f9e00595e68fc7002cae047cd801643ca3d1c00b2bfd1e7e0058c6c8f37002c669478d80163492382c00b227d1a1600586848b33002c9bc45518016275207fc00b01fd14ee00592fc8a73002c48c4537801647aa251c00b1385125e005870488ff002c8a64451801645da227c00b224d0f1e00591228763002c3d1420b8016082a11bc7a72a550826109836726424892102c00b0d063d8a0fbc00b00b20f42095c34b05a2282a04dcaa9251d002e11b812b182e14e4005849d11d6132c8fc870f0212026c2278be2801708dc0958c17041207dc29d800b093e114464c8c050fc6113c560400b846e002c61185850256305c102853903ee05d45f384cd09a6125c24886f30762304a11bc00b0256305c102878d0a7207dc3cd802d046e2b7c23c849f092205d426986f30e263264532858527ce19bc1ec8d3c846f0f1c251400b846e2fac1ee800b193211fa227c12b182e113c5f38497046e2fac29b852d033a15444108c468aa314e43fd8c9f0009125e0958c17091a120c61184971825113e095844f182d11fe1ec8c8887d305ec6ba423787d208dc5768bfd0f1a14e43cd84d30e2632641ec8d02846f08dc23f83e915da14e43cd8c99180a1f8c269859b15e911fe11b8adf0256305c23f849f19320f64633447f82ce08dc13482090f3e0ad423f8aed0a72134c57683e90f36166c5748a310fcd08de1f4800b046e1be457742378946002c2cc83e9049e2b7c23c8c230aee2fd43e68bf9046e19c4632855111f618ec322881728a6307a3e6cb4b17ea002c3e683e90f361e34389847f0a7214ec1728c01072e2ec41de8bb696970fa43cd878d0e2611fc576820504a20c9468f4aef87ba308a576cbc915bd2ba610481f70a7648fa56fc12b182e14e429b8ae915be1332574c2050a7207dc0ba84cc95bf04a429643e987d20f1c00543e98b720fa40fb820502ea23aa55dd43d0ae12ae600f828c955707442984a6598460f646a643c78256305c24e83c689b3447445284d8930b00b44194939a29e220c07480ef0ce235e42c1914f0956221c1958d4291d30c1c16647e78a76111466e47e387b2303a3cac5850fc512ae8a780390955128e1ee800a878f1c3c90a41ff8a26))) (q (ReplayFast.packedGroup 6 0x7fc5b2442daa4210b27efc1331fbd533e0fc808b136d21165008844a9930b4442954c18b1e1b221abc35702020b8aa5bc73328d952be3728adf1d45523610d87ab03d5000e3e096950006163c3895485878e04e2a3ac38315e70b44956499795e6265a9d8c32d276151c63f386c88dd7103c6b045b78dd616daa36c4fd09fe12448f15467acaa3972a32c08b140206541c1490b9ce240447778fd91216402aa2dc8db14321dc2a29c3b30009513601f9156a3e712248f94af78a062bdaa25c56309a550c62aa85610d912fbe0158bee9f4b100c7d2542fae0a3642a0dc5ed05114fd62f683b0a7df0c4c9e251b1882246c29f3c7c1142e4f3433087130c4e1ab26cfc0591b3e082a3f1ce152bea1f8a279c39129fa04c426586ef213e0ec4af981f9098a13042798474a7cb0f746f753d197164a929e2c2e506454a2e2d386f0a4cb08a48bd921884cb5a242f2937100fa1854b4b8265244d49861308c58a47f1ef43b849df8252277a8f0d5f30c9941667b2825106e208948d791e09f0b36cc1ec8f529e3b3fbc1ec8de098b3182430589bb24450b7611c87c10ba209cc128837118b2164432a8e0507621e8c4fa96ab05b938163ab85e10c290b762e8827304a20dc43e093c5001e006402b826326de27dc16e8f8522b9316611c87c10ba24f5c50b8ed70b264a2a600ce05247d276601f8f850472198c6ec95a3249605344da809d083a416249acc590ac6302a381c5c70b9a1bbc8aa8703126a0b449304935844a027c4ec407bacb601ea381c7bd0a72300478e87028f3f1ef449a42dd94ea4a04139826705ba1e7c932510b84761d5c29b910aa79f1ef40718666a78b09441b882672d8235329d6c229255e02ec05c8e6d847209344254d859cda0f646c2510ba21627329d4c0391d914e9e55f8ba8a72b12ec2185379a2ee4ab28f8d1f107054db69a684ca80170e3400587e709494d7617396cca6ab0324add844726e54d4e1c982b5056257b43345351a3fa447c8f044ab891a12aa906c7b1241a4ee2095c2ff02560e0a9a6c4c50de246fe3f391bea67317c42b8533183ea080c0ba5325a3c209aa97cc58925f1409e3d787009f3b37dc1ec9026840b08142524ea58b06161c2bf8f9c8ea7162c3a989c28e5b0d8c3968ea4a64310f498fc07f08714c6e0b892a4a3c316ac3e6517b825a212a89fcadf0c2130fe0b381128397072c61f4f1f85a20e0a155c2ab04d536b678f83d91b5925e63968731142111461c783b108a2478203dc26b04a20dc49be935d004217342e385d109aa25e40f781f91eca01ec402865f2be627542b8913f250a099c3778c91189611440cd513f83f207bc8bd834f24ae49d44c5497984a20dc49be8979250a099c0ad924b0cca1ef4a75926092f31354128837126fa00844bc807d015200f489f87bd0cca0ec4884924aa27f49841a594eb05fe099c359913ea62f0494013530da1123d949998c0f007e3fec11291df2c1a02a2964c7912591413670383d920994bf63ce838f0406130424a8ca909260bfa880d101141549c63de927107614166955926089b33c0482c8e8720a2136482d52639e024164830914f24c62ec297ccadf0c1d4ba691e87130dca099a96dc09d14090d462f68350a59317c48bb52c3995212927cdc7331f354af68e083b0a5771ef433052ab85ca0d8c0ca819113cd4a9647580a8a517189c821528980fa0dd4143415d80320572938c5ad07a61b9c4e6526fa2aa4a721a8c351051149b634191e29ba7374c635441d8f7a1072933c1f5040e0382932d26114ea47ac1b15261acb60e0a4d1c7871345496e02c83d2a4af492c475819aa49b08940ea519f8a6e1f323acc759233d48eea1881f32475492e06f80dd041549067378bd0a47f50c48ae8d7d044a48eea8d855f0f992f760f98bdd223d48ce30487bd0c161d5c911d17707613a8e35687129b1b36341ee8ea2a4430e0c90fc5350a62124495b52178dca01da90ac7bb0f45484e37784d28953146c25451f9894a117c01351f3891a43b257ac48915e9438e57a848d21c547ae2f091e18e5a15c28e9d3030dd615c25d1cba32545472e12a84d4a383352425284b709a544a6b448375225128ce10d8a3298df145c63751bf8d061292752c7310ae1366e75283d91b3546ce7a083dd1b5946ae01f9170a35303fc8f1519f8eca0ec28c2cd4907613ca62028f289c9f394c2018e4ea2ff07241174abda6e62af28bdc34f03760e0a78ec5ad07a136a678e83d91b5145de37686e90ae145d6395819309f945462f583b0a29b4db4461507fa0fe528289fc2830ae144ce46d834b05061ab417f512788be041a891c5670de1444635685e10e0d443eb4782b0a21b17942b8510ba606134a0aec01f02b9442625f84d2a2030d3c10550fd86ee47623b1c7570ec60ec287cc5912d561852741ce832bb943d68aa84d2a1e727ec3ba503583e608045ee81749d63236c4dd8e1c9bf337e41ec90349d07356c7584d899b120f6474150a18abe1784847c6692bb942260fa820701cd41ee93a84d508be0494252507781ce081c7fd5075a13e134a838c0770c25413e11181d29bb31e3c3d0866094ef29dc08b4dd3849e50cc94e95f300b6455437789e90c5e583416989e6804b37640128dd29bb30f5c1ec8dd8a09718543918570a08f117ca6750438f821ab481fc9f50e25) (q (ReplayFast.packedGroup 6 0x379409a95048633182c3de89cd13764c0a076c02100f71744a3e89f728fa1ef46ec93cd142e3b5c29c8a1880430084913965b01da01ec12c8d1e80f700849138259004201ec2dc80ed244e18b4940965b04d2096c269831910f501ee010922704b203b4010928100f610ec30384d3244e096c31692812cb609d418c90f9049a5a5c1379578863302f4a9d8393044a30046628a0480f7008403d866281db174401087c10c5a198403dd6ab2cca1852012d5f30b52427c1e64021acb6009403d802101da0c6410d83e716822d0c57e8b35166e1ec4a518517118632bc44c83bb25fe54244cd43e78436542c19692e316162ddc5a78b590e72230c28b909f29d62264af9958b25fe54242018ba286332a0453d952b150a53d4a8582212b710086b2d802500f603b41c8867726b633bc21d8aa90b523fec99980e51eca0834112808d181e00841e991550592173461487a50f0e19643818d5f133a1514461886b06322d0c5648cfd16450c661968b772a822b5c9af92c7166101ee07686770b720094b2d807b0876196ca57885f2be60c645a08b4315fa2cd459b821b07ce01a428b88c3167622642b192ff080641a218cd65b01da01ec21d94af04320094a85867710be09a42e6825f0b5608ec32f8657072216e49d9854506ca231c4848beb284e1bfc365868f08a256d417d82251fbe0c64ab94bebaa161ce4a75958a90bf03b4012907480f703b41c880250cee3f8c26a84d3000e11e484f823b0b5603946ff82691ed2161c623882107b22224822885f2be63fec6b4960d044a01ec82f80a9081a00f482d8d35060503b601286770b72596c68f8be7193a10ec32b865f0b8e173446d950301da04bc52f8b2116261b2c28b845117d5327633b8dd30b5632726e9c0252cb6347c33b8fe30b8e001c0728dff04d64c34a624c9da0b2554c1334be79a3e327233bc0252cb609cc6e9843b2be62f9c9e6867729ea09d46fc90f515fa2cd459b84d32a1253aca9250f5aa16086419687391bda056c1cb93c5002d37e66e9965b004a10ec5f3867704e657cca7a8df916862cd428b944b20cd37e6ad18275279a08ec9d98365049a2e244f295b5017234a604e8d7c8cef2f9cad180251ba609cc21d95f32cb6347c33b950327660d9422080ed025e2c846fc87451a6a419a076cb0b16ee532c07646779a3e55246948677195a13525f3c0251ba609cc11d865d0caa29d45f382750b223a6c87a4be7acb600941398dd3087629d41288d1f04ce09d400780190176015c602936f0bc22f9ca7c9503962204bc5a054f9aa160dc49d995bf06ca2974ae08fae97cf55245f395b0a9eb2a0433b950329e952be54095b129d653d26e9c27304ea374c072499d950253e44ce548d865a1ce65858b5903d62da21a3c509068d00962e895d504764f9caea95d9087657cc11d8a750f82195412883712cb652bc133801926de09d416e8c050bc22b7c36586e3184634a40128b3715fa523459d4025a71a0dc43d68ded004a005c38383971c121ce41c292e3118e230c42e88d5062a0a5c57c55d9abaa08ec33185fd000557562e88272aba309441b8823b04ce1f344dd800f22ba49e43b952618f7a09441b8823b24c1474e8e983b0aa4b549459155bfa5c656fc9d9958b06d246dc59055bdad0a37b2a9fc25106e23d945db5497ad8e2d0262fc8db0b72196c4fd953f0dfd316658f8b0b16b2503c5b443e5a92e48fa0c3c3910f7a316433240eda5c6230c44c88c71002542c1c2821b137e2c7c5ac8b4f16ee0504a4e80b725fe345c28b8c5f01ae1f5c032805f07ca03b40c34c9d94fa2a0464e8a8e90f729ccaa4887b16224f745a0487baa164ecc97196c706ca233c43d887f158a52e4590489b91362c8aac5cb7706d22cc2a90d52115015416a8295bd16222bf459a8b4115922cdc5918389028214643d8958aab7b1ee497193b3118e230cadf91ff1002242444c8367158a2b34ade8ac2aa0b2a04a8293b2ab8307bc0fc92a522b92fae10d853f118e230c4008909113257045868b2116862ddc5ad92b92a162faaae0c21b0a7e230c44c88c7121220043d595bf18be2c4457e8b412b7a2cdaadfc8c31132231c484880116622c3c57d8b272b7b2fac95c55b9877632ba4b5c36b12d556d6b6395b515b22ccc1b3950cab6b532c56383692a19552654094f92a9156c654095212a915596ab28b208cef19dc54055a58a3214fa3bac7bd0ee9568611c822923fa05d46cf8a61088247c46fc559b813a027c01355999eae1774a15558989a6135424a8c90aa5f54bc5a15587a9f22a02abccb3516a2532c5654df99bf21d04704557381c2082c04f8a00aae33f542fe928a933b2a4453f899d14e1139e273852aaadf056496d5553a6fa0392aa7d4cb16a130a69ad8c2922693f7e46d8fdf06055526a959392aa832b5c1b68b7698130d9c6044a9d82522a745c5553f8d1e48faa9bc9f90e1e48fa33bca7b15062a1454587b9044219daa99d09f167554ae548851715055496b808b3caa432a441b48a7eaa2f04840998026aa171ecc3d68b76aa0b549453854f995220db453847ff82861ffaa7ac2210f722a2453d81eb15091ffe0b688e30ffd2fee5fd9158a9e304b408e8026a9cb54e459a54dd8e9e1852651cca3048d27de4fb86e100ed353e31386291a9d14de1b88536a9af16b492d54d1a732) (ReplayFast.packedGroup 6 0x128a6afc3910dca2b7a5f7cbef155135363c092de99df1eec81f4ce98f761dca66ec391244532be5008cdc993b420475a81a31e593116b1493fa9853100c2028e76919b23341d8493998a6332c2468938984713a423a4c01a4d247643bc4befa6e6181a5e1c3031e3e0bfa3a2cb510e8a2afa5c6cb4f15062fb459a48fd88c2334a3f0d3e3012e1f8447e4aa79fda123477548f9971a2f0c5d48b9f11f22a9a5f5c9d305692f9e2c7875b227d2f2629b8570975f159c8784ba3804237125b4c48517dd104e19684128e7b189439e42538f4e094a50dc8db143523e610c88f89413236c5044ae7855248ea50ac51919d125763d9895c940f4f6c50a493f927e281a572c48d2b85229e01a88a693d31bbc4f4492d91b624b24a3c62f128d2a760608bc88d131ec490443578d120d5a531c60b0c12298646d85708a6f094429b4233805608ca22cc38b08b1094e195825294bf1ebc9d54a25890a4fe247cc61f11f1285e0109242940b0e2489b49df807e582a4ecc36b26811b0e46d86c2939b124c65849c181de3d324d0d001080a39c244acb4f148222545a4499dad4e417a1fdc8db07f5266e780848d20c1255e206900a859b3114a2b82cc926b2ebc28d8ae490f70c8cab689b690bf42dc2028eb4906339c4208900e900b41241ec8e028f3f42b41ec8e408e73100c82941018202082a381d16b260a456a33bcceb082230b22d9c8db13b514f63e0871289e71044703435b85ae0d6a21dd4cd139510863d692dc883b33546fd441b8ace17b494583b087f7272c99c42638a2e098a1f2c3e51b1e100c6cc43e58822101471542dda9d214c2147c5170a322b9a131c7ab24ba549a076c7ab1062150a010c0ed083a0082076c02104522014b2d83e704c603b459a8b11166e2b2428c853d118e22d49598b3b098a0ecc59c40ed84c6008407683e7045220149718329118e231458a8b13158a22d48d0851907ca486420d8109071e48945874263acb6098c03d82dc84c7008411488052cb60a3c2dc82630f620fec5a18b3516222cdca9386d3118e22d448492b30df62cec34b92be87f7098c076802107ce08a4402822125c60ca446388c516422c545898ac5116a468428b83e52432106c084838f053a2c3a1f2c13b02a2465458c4263acb6098c16ec021045220145a08b4f163e2d6497188c7116a1082147c02101da596c1f38229100a236c139827504a257cc12683712b82106c0a889b5062601f49408c230f9a29d4ad189d9289a37b400b8441072e1d0456488291645098e147802111b61f042e8827304ea0b741f293d71dae49245c982f7243103b601080ed04c6236c14786570cb6197c1fd89fb09e610ea20dd21911b608a420d44f384520e4488f83b10dde132c24f84a10edd10ee131802101da236c2dc965b08762d0458886d327fe277c564443b81da098c147802104520fec40292e32766231c1b288b51212317c5a78b59163e10869598b69098a0ecc5b1441d8452447c0a7839111b6106e1f3812d023a4a944ed92ae87f7098c010822901da20142dc965b07f616cc20e8b4116862cd459b8afd2a4e02dc31288c70842242459d841b257d1076010822907f6447c2d9814f0722098c076828f0cbe195c40288db0b9a171c2dc822127662fac52f86cb08a24ab463983b114160b4c8bd88cd025a276c27988eb01150fee13180ed0b72596c20e949707f62c44a918ac887f74b8c90583fa883b0f9c01043fba92e22e4ab243e791b6277a147c02111b608a4132d247017202ec8bd8bf884c70084114947d04e609d440295f307f63ffc0038e9724c2182c30482632502541c01f826484c71ef401083e70eae008413a824d28fa09cc147860904a20dc43e5860b0f7a08a4ae88263275a39b49e8801f02e237921fdc021045209cca3e827504a20dc49d6803f07f6053c88f825f11d6275c95243fb804209d40768229100a51f4139828f2be63ffc20e93ad007e037432e8787000e09441b8965b27a207e40a88a61144a132c2b09697007e08a4128837127a226d403e817114c2052c0a881f907f6308cad0946d093a4e64833441d800e0084a3e827304ea09441b882292d0a164487c861514ea2b7c2f083e7223e3a6c37782f709960bc461543e784e609441b882291a9a467c00c91fd22d24572147c0210452491c999953f01724992076c5d10f820084114827304ea03b4ae9825f223e0bdc97440ed804209d4139807b051e1f0411480ed05ba4f9c1f2c27304a20dc413a822914ea43e413387cd153a5602076d2510cce54fc9154021acb600843de80ed07ce0f9468f83910b66171c071841d13f6061c1d8843b0dde0094a7a821b0cee2d0457e8b3b166e1ec40f5467784361ee4a46441d92ae270419689a087cb0f9c07680210f7a0f941c8841d0cae484cab689fb076116ce12c922687cb03b41f385b90042596c20e865b17ce236ca8189fb14c61ef41f2441d80421e7c01083e70ca603b42e388db1a1216ca1f3c0ed0042596c1f38d1f279e1c0c20e43e781da00843de83e70cee1c0c9e6866118e631e4269893509a91c0e32a86ffa4c209ca33bd3cf00410f9e07680210f7a51f41f383930c5a489c924825d0b670c6426943e780421ef413994332b7a00849e7865504e609441b8947d01da134c18c85b314621e3413184d508761ef4b2d910b20f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a841c083651fc628e451f8a4d147628f4527838b0f661b4c4a881e10e3a241c14d88d48d83419c1a891fd27b20084360836505ca484451f8a4d146e29bc51d46c1a0ce00847f18007147e28dc81c836d06ce293c51e87bd1f5e2aec2f2866489b71ef4879420584d600fc2e3858d06a24f6401088db09b6194c32c8f8f0d820bc417982e527ee44a47b68aaf17f24cc410246c184d6008426d858d06a2225436044db84d600fc26d85c706a24f6401088db194e4a9c65082f127ee2fe4998913120b22e2c9448d43136a395c03f84330c9a58fc62c88471f7e3e9414992bd95fa491e1948af899430d44650812920b132861a88ca7254e09ac01f84db0b8e4f6401088db17f244c482c8b8b136a395c8d5807f0c9a58fc6e888471f7e0e5c7d2829315f9136e135803f0b8e16341a893d90042236c26d86530cb23e3c65091fd17f24cc436082f305ca44a47b68aaf040b1cb43f983830446350c102945c994300841a888958252029a360c6590ca6171c01088db23fa2fe499892070ae2029c56f83391a864a2a26dc26b007e0d449ec85b90042328417893f717f24cc426d8d430d82225226dd59d0042136c3de9246994309ac2e3835120724164ace803f27b2008446d8b8b136a1b048d5807f22ae32848b752afa2ee4a9a940cb1716c60ca459c5165a662481c8564aef81022bba822c7e7295514ee29d90448c07180c8b28ae8a203546c88046798cf235fa92ecf9b15524ada928c4bb1fbd321622084111b190e6e1e683cf0abe32120f1c1e307354546b1a83d30032031cb28882ea1e7236c8794ba197420c9c5da4b9b86560cb45cd513793f6459a277c4b709dd449e1c1916f1ba1442e24e910aa0f31f0401094f30cc1408e211843e86a30d441394ff787921332742c82f1d0a031c1e94fc395223f0c5a14e0994e20c9c5624be997d228ba6f9cb35064e2c4a6c3c5a11685360eb14852a97d32fa451f46799b0e360c6c98679060e120c54943518ba20d426edcff91fee1cfc7f948058bce462a0acc1591009362625a9368984341e42019084983b2ffc6108741183913ce06883d91d410d4613984f306a244dc2694cd980f24c7a459d09f004a0f4c2158423003231cc66c92c886a30d4432d8d0703de09ac667965d29ce0084aa282e51166530c9139250887737341498dda86a3134c26a8a551a0e07cc0f881ef04d6333cb2e82f129ce56543e2838d0b8e008446d954505ca0bcc893843b0cca10fc40289e706a2022c21183f513aa15c21a8c38d15520d448ad92bc8877236c21d4a55a9ce4162279c27309e6196c52a90670b720084269909f149a28bc51d821b27b9295627986530cb6008413585c7007e029400c960d07a2531a279c4f304e5239e6c48411209920160638a5489e7239c4028021087e134c84f8d0524a209bcac984231b1203442794d05945e29340978a3a91cf201401090672b222902402c02111b618ec1358ccf0b8e341417882f305ca135426984791eda129425a845d0ae2175482688051c121cfc2be85ff11ce23b4352867120460f646f94d0584d600fc66785c70042497432f865709aa134c84f80a728de46ac0529251026a454403f8d0513e21ce469a82fca4cb50149fa8c0ca4bb09ac01084d3213e1b04928cb4f150649360978b12a48f19940038fe2a487145c076523b8b4228fa915c5d928d1489e30a85e10bc60b7442f52258402533a911ca3f149a0cb4517520b8106082a903c6850fce0bf28bdd53922d53a36746840f082241a2746ce8d081a3a2268bcb3715fa345c59e516b9592024c51f5169893e14d28add15b0a62487c0cb8286a2b7487ca0d82dca0af0bf407e89e689b700fc9fb84db23e13456a398a868e73415c20687389a0b34542018d04a0af41a420090569943236c12789bb07f61ac491f446388c632828a8c8db08a21e449bb4a2d843e0854516513f893e12741815137a13e347a360d591133a00fc7c746af8d5e1b042b840a391d6028a885c7e72c4d440e17d9449060543e63168a068e4356acb1a400d801a1c8287ac40b20a1206e900853b23b10cce199881b048d401e2009006a1e3073405345b1abe616c2871c3290b4142de010843ea15b15c494585e6a0f716a492d441b88360a2283ad2f119e91b7e36f9200a0cf53bc7f150618f3615c2646d177064916c684f83cd191a16c4192505387a6006482950598042029a829c021287e0f4a824c981004d411697a85709ff70dccb2e4fdf876216b437846a7a2ee0c822bcc5790afe41b2350c0fd05c5152e353854b0d413eae10c95689ed304dc98b4f4d93760ec2794c61f2a793c7e30f947e875308b43e183a89daf127cb124e8593c610c260bc35d06be0a0460b4c23841603fc6114af78a2a144c57b4e738f56280a42fce7310bd39de5b28b3906da2b3a739c40f240d07260e481bf041507160c984fe83771cac27d4101838a06ec10540fd81fa0402727c0210c252f9e5f3861295eb2bd48714e418f3a1e3c3894e07831e381a4add10312b610047424e078a4a4932701ce4f08223ca21fbc5e707ed37fe2f383fc985330a4206840f1ced30a680c84111ce5229e4538faa8ab730a42ad4df9ac9a39726f2c7bb0e2537662d5968a8bcf179c8a848cda59a23326e9c4e508e1371685e84051d7536660038a309b1f236c2514d698d6a) (q (ReplayFast.packedGroup 6 0x4e123adc74f0eb6270a78ec78118353b1e4ba82ae9cfb09448db4e799ca21014791484582662112730d00b1d6a034471746fd8f621bf2726d26927f61de241ec02f007236723a6c83d01a21d3257bc0c704cd24d60e18af6851f0a3c49a4e4b9e260f746d14df7a3ce52442b087f29b9b12d42394d89a4d257cc49695ad055d3616805840f1ce132860fd81f303a5321e4ba82b28107020ca0b4c598c3e236254fc0c3153d30de029843690231e2c4084c3381fa27c24a5c7891295307691c948a8b6f0f242db41c3838606e41054bff8b4e28c234fc5850d3e091a593c9bb0ee513c63c484f089f3063c27c4af7801e584a278c7910f32474a081c10309e12ae604980d494df392c2028f0a86df0cd41b7494da90214ca498c0351cb9247e3c887990f3a474a485c5e32c31239e202841121990d761688af30f220d72459cb5b166e0da459345eb8bd6466a3e7c1c7037a032a396d0e7091a120479b46fb804a09ca33ccd4f023113ce85887ce89d7021461b443f8bda0d5455c89f0804b1744012443b8e5613fa20dc5a116690fd69bb916e876f0664b1482d7296d00960128272876b100c756435186da480a142c7b125da1ec437d423382a2275202ecca90e661a62012c05d06a200949ec865b0cae197c0108b8b067204a41008203029605340a89131050a0dd420d89f1076e17342e3826b13ce01ac692963f02a2080c11181f920f608040af88db28ba10fc23c8439076a42b4341872d046619e4208843b1bee37341838af8846703441ec8e611c9a39e40778232876f171c012865706a201745c581510672080c10091310cbe008432d8129050a088c0fc907b27b2517421f84391ffe0ed44738916876b236c7b6807f269a46fc6ff83b1215a162c275428597160544101822303f241ec094820106722a84903843f2516517421c894d1009017602e828505e209aa142c5c700ba009432d865f050a236c2e6826b05ee2742142c0250cb601741a8813107ea416408e828527b2195c32f802111b605c4265909f1a4a4a042e6826b05ee0ed445989d522d215c41db84f307e210fa279caf709e6247a459c8b317fe307464348b381a20f6461943b580ba00941a893d9050a04c432d84cb213e41641da43f580ba0d44142802527b209ac17592110042236c32f865b0b9a16a417b89d120b245a481183b797a258fa1dad169185258fa02ec3510042009432f865b27b20a145fc913120b209ac02e82e524220bcc2c6933123fa195c46d8d250b8e22cc21f963f07ea1cd44dd83b122ce0edc48583b302be4a042628491251619ac1da490ba2d6024c49843b59b3619e41da889587b239321dbc15f08462254701892f0cd61a0c1d983b5876e0ed435289010ff6514c08a809301de03c473e48b380420d9432d843f29ca156c211872d935e10446c243f591b60e0c228872d155210e48ad84bb26d901760108351004a197c32d93d9050a2fe4898905904d616349988657240e236c2e38571049a22cc21f891700ba26ec87989d1112a1b1421c83f10a59017699892070ae22fe48fe924108460fd41f889b50a62242c02e904892174cc490385710bce459426284b70cf62bd494048b380420d44012865b27b20a145fc913120b2197c135858d2662195c90388db0b8e15c48fe843f116610e478e8aa907e23ebc9d78c290a5a14c424e89d09167108c44a855b0f224a9cb1f4895876212ec7ef921105a222ca142c26b0b1a0d44012828502620bdc020811d05e2171c87c90590042236c32f865b13a24f6432b84cb121645a444a49d193761dc248fc4750a5e07fc41e490b9fd633347f68fdd1ffe1d0425d8f4d1b0d22567468916850b09ac012835127b22fe432d8285004244c482c843f122e09bc21188e6853712ec21c428586a24f640af8eeb20b2564c14282f305ca3fb47eb80ef09550a167348fdd03461684564420580b2082c0408026804b0814135835127b20934012813102520bac08e82f1242243e41429281076658fa142c02120ce40e451f8a3706da0d9c5278a3d112a1824a8f4025840a171c135858d06a24f642dc802123fa2fe4998829b004a088c19c81d515420e046a1907b0c9a001c692963f285e03448c386592ae100962dc826b0b8e081414d835117f244c499891fd0b1a4f6446d802505ca48444858007050a19644e888db070650dc3964285ab3a19943de828523e1242e1a8826b004a0b9490885c7040a2fe4898933123fa16349ec88db0c9a242c3298659123e0e0c4e8c7630eda0c649b6491f91b61cb42288aa909761c82485c2e505e6163446d8ca72b3a242c3de8a21226a19946c4868c9217567417282f3070647c4554921f121500962dc826b0b8e081414d835117f244c499891fd0b1a4f6401088db123e009400389d12422427c95382d1194e45dc91385e30e42449a4e8cd251d8e0e5c5648b4306d62c8c7d78abb0bca3ebc142caa9232e58fa012c5c706a24cc448f826b040a2fe489891fd0b1a4f6446d864d1cae05d41068ff1050a427c95380250f32329c8bb915107e220ba48fc7bd112a194c9038a62912b1ef43618664850b16e414291ff0f6215147388eef118e068c4848ac90d83254456242858b8e236c7d789d115762aa431382850e42487c48f84c5132e402a14dc35117f244c49ec802120ce1b04111833926f6) (ReplayFast.packedGroup 6 0x1ed45b952c58f06509a75fcebf080a430a92cc07d265548668e984d29833007c16b8c18a3df54e4564409b81363e6a8d4c5a11681455e5868b4305762dd28a1d3a1167d42ce92c8ac882b308a4010815908790f9e01083e6a04312e48d444af8e8612bc810501ba0321d0480d5089a8222d0a723c021000e5a2c6c14d65845200846b24d83966a521c5a64c8185762b0c1b38afa972708a426a43e7800e2ce45b0968b05762c0a114c3e70451270e5aa8d828b6716cc0e149658f161e4c3b845ad8b5a0f4a49ccccd127233b2458c307190113d604384f503f9202672383d9216509964b29154845308a49a0826501ce422499988088e5f4c9413a4265a682037413284c7045200848a1803f17261c242e485cf04d259b4397817126fa10f405493eb00fe4b1421c472f807e236c06e8bf10e5e08a4998921923fa22c4681814d00fa01fc29a89c322ea1e4c00393512af6265c8ab936ca28709945c985c90e221c249a084c7045209ac128837126ee4a74114802126de10f431b91ed22e630025c9c8db26820994263822904ea09cc01f825106e2450c88f8b92a28700fc98d4b9384a20dc41148021243247f4458807d00fe10f44e19269172520265fc803d2549099611488db04ca450c01093790b1a174c2d4934101ba09a48f7880902e204749ea932113cd4de6135825106e24d04114880926ef00f498d5259a4b22b52404c72f10114db6ad3936ca28708a49a08275007e09cc12883710e5e132c0a892a4997f078c00b8ded09e632fc2204f778a2a144c56c4bc59eee2d825d4c75d0ea207f25cfcb9f178a0ca45d45041a9be0c0a64dcc9b228540ee81d848120814dd611d805b004d4dbe1288371223e47f43e644f589ea0ff29b6d58326bd4da646d89bb19d14d7ea9c8b38a6b728c429a5289923e13028f6c0c51c991cbe1f3813123da1cba6e7cdcf1bdd3c661ec8f188e5f04c490c9333268204c49be84c9098a008421e91fd26624864114872f049e39b403e807f24d2270c5c995768e5f47f499882290e5e4a2263ccc791bd94d36206942a938700849a689c2a6a31e4c07191f0a69b41ec5338272a5130084114843d04ea09ac2d592890ba649a4600858b295546c696182fc9d3346c474c43b5a97a239c1da534184523f6e0108fdb01c94ce6a078b3a8e5f41ec94e827089ef4f1c8ec828d0e5e13da93fc613289e2c9a7edd27f01c1301e5a48b4f169a21cc5a2463d8c7a301a519c221146529663698a589f633fcc80d90191fb6300c7d84ddd967a2d0c94c8ac8940b281451b49a596a22b2c52089a520ea2c9244dc89b122d31be9d9952e91372c1c44d8b0d18de2bea44dc2b911352c1e59e82b9160d373e6e78de11be2300c6ee531f881a100c7924d45814e071c6a25317800e59bc6eb530d84b24d3a61acc351499471e0038dd707260ec261ad1c716e51bae3758c348ad72cec5888b3d0ad62c8a519c21f1465292651e8a3914862924b808a40a02b28ec52691b7145d36665278a3f126628f2523cef11b322bd223dc48708f64052502ca3b1492291c5028a4ca5fb2c34561896b15f52bde9d98b3894a3163ca384a3595ee10e2496ca51125a1a5c51a52eda5da4aba96ec53704cd459e3729166a59709441b8865d0caa4b744f84a6b82f20d224bec97d0a2e14145354e13a596384a976ce9b26f14b761308e9aa59b404c240901aa597034474a52c997b22baa8ddc9f50a7944ae612948922565942657c1db21ee04846574bd98a0a145c5ec4ea3929e3a8a3e5c6090f95303e6078ce09daf03dc76b4d3d804218425f5c8db17d52b9e2c291ba8b6f18cc2db44638a4a118a2f4c1fb15cd0ab62f482ac847f08fc69e510d847a443295fc7892699209e0a488268daf1eac36b52578032519271ec2391c792f3630e8bcc9c83236c9654dcb81be495a3f1c23b1b951d7e72087e28007000c33147538ebe1d4a944d33126a1002e3e2800a9d471b947514faf87224bf23e5c23b0f95388e11d8e229c37386c7d74e9b847e3a6a33dc58b0cf5305e3dd945a955f008455742d985b2305a6fbcdf70ab2479a7b5cb431ed62dd28f5d1eb26ed49461d296a9074528b65168928a48325ac5985239961a293c15e8b749b9b12546e65227a2ee459a0d4c1a50352069c724521f856a443c0fd91e4a417168457e519b9ae63a028b5d30704024dd264ecac3057a2b522b6c56d1939069677d903d034a3a028b3d22506453f4e59a8fd3169922f65648ad5117a28da8b2c5a115011b6e36d8a44a2b751bc053930b05c52d4e21f83b08db72d4c59c8b612b061b6a8a8c0070562375a894c7610eaa49445184a2d843628b2893d6a315510ab6156951a9217242c9059650a20f096484f50f992ea274c15950f389024c724a0c9411fe1247e3c4891e85bf024c16f50e7829e27ae8bb89eaa1631ebc324418ba86609c2045c18b011542b641784330c660f4a824ca9f13c620ba79bd0110e86402a2b6cf370ad92f3e2868bce9bef52440c78df6a04712548835017953e10da7efd42b1eb53e96a158f569b13064c21d4205810a08125f0ce71201240045f0901082b305642694a67879e50ca529d42b1d9124b65338a52879f49a46c440c5ab76031406483ce85c324b41708ec69e9b56a480b4d899b1257cc2aa94b094bf170452f4f37834e06a472849c381ba))) (q (ReplayFast.packedGroup 6 0x8451b88f1030e2b5c2e884a70f82057c20b86cb11c1105e0a1806915b21eac10d8545118e22d425983bb082e2b2c28b90b7004228dc03388c90c2e231447f818715ae1f040348ad90f56057c2a093d70be6109456188a115925974a9a83650e962b1a212d30d18023824a9a8ac8882f061c56b85412b2d061e0108a3700d22b640c38ad1082e0cb450e8ac8882f1eac10d8545118e20044784187830e1bbc562832b004228dc0348b7b15b1061e3798021146e057c50e8ac900ce4d044af815b260e2b0a034c0692a8a2b22034c54112e60e5444988b715ae01a42dc92e30b424ecc46386c106ca24242e38c5f1172061c5624069916e2b5c44987b90c3211e439a92e30b42231c42e890900d22b4420b8ac5028225449c1895d2712035c01585770ce203bc53b4417872a1504ab1909f2166498474b40698f72086c5df8aa300d2109420b8aac916f224c30c87bb0d6e22dc2618ad113de2b14372871293df4b8c463885d262a4eda45bc7bb11261ee41ca854112e6173c2e485d113762b5445e94a12bb61e8c46390b3158a21741c980bd028257f4251489382be15044b9832d13dd18660af854112e622dc51b954515924b8c467887f0c322b5445e889313df382456b890d93de485230cc61900f62b5a30cc8b7159e551456492e3119e21fc46389090f7228dc2a08973065a45f4a86890d07420d945688ac30726287c304860b063213c412e8618943f1ef4b428c5f22d928765dd8aca94332b0c64e91fa8fd7057c56b93410fd64d1456148b7a6fe008456a87b52942233c43f88c710ba057c2a089731592256456b87bb116e576c70487a313df1c8c3928a11242d22de010854112e642cc1c980bd2d16096412e8ac5116e0504afe84a30b9e01da4accac915aa1704360917c91e3050c9b148b782be38249da8ac88fd702c430f82bd14391ebe45b97208d832b543d78541159242cc15f8a372d16094412c8923158918663c694ba8a83186400389ef15ae150456a80210c5618b451b8acd15861b045388067042e460c3f587e9100222d48d3895928c224545628ad104a2427a360c54115aa18b4561862b159a008451b89ef15ae001c30c87990f624ee450188c7118624248d38899122a4ae49ec825107b62b2495386c08a8327bc56b80070c3223c447b88cb0a82573c51b454193de2b5c2e080070c3208a453894bf15920864196854093df25cc6268a711ce614044f78ad514323ddc2648ace943318a431387930f162864ae4860b0ca640fa4f7cc4d14e208a451b821f000e1e2c30c879912e6287c31c85b90e26131c4f78ad124ee2b3250fcc4d14e218641148a37043e001c50f4e73989a29c41148a37000e1e2c30c879912e639cc56a949b0b721c4c2638ad124ee2b34319862f0d5939ce6268a711ce61ee45f88ac89ce731345388229146e18ac566862d1586087c0f58c65898e2b42626c00718ca28dc626806715aa18ac9ff8acd1ce62b62632c02118ca2b5250fcad9143e2b2a632c21b02be1ed400387930c321e6487f953d119217cc479864f0b72503c56b93b5159247bc2d083651c123cec5c48c6515b1503e003878b17da4d645644c4d8f6a001c30c95cf1186232444c861711e6193ca078ac30c6e2b3450183db1899503e10d940ea7ff001c4b9862b0c4e18a456693ff15ae28643cc859aa7ff008451b87b100ce280a5ddd54515b22eec56a802127fe59725ddd54515b2145ca5188c511fe1ec45d985fb177658baa08c4c5159d4ffe3d88517146e087c2a188c511fe2eec9ff85f30f62087c2a188c712121f149ec8a7128222b0c92485b90b464d145625411843e150c4648617281f02c496853ff8be61ec451b821f0a86231c48487c52d0a4f642dc8a710b462b148c881f3130e2b0c05880670822444a5ddc3650e964fda5d9c5170f5628dc10f8543118a23fc5d98a370a2e1eac10f8543119223cc5dd8ac327f34d149e48ac514e20e943e1812f15ad2ece1b28bb327ef0dcc56353f58c3e2b0a5bdc14118e9167e3d887ab16ed05ae10d859f02d509fe2ec827e952f2dec1938a9694af4f7415d8a569ab7555c6ad8022a7cf008459f93dd84520084b208b1c9a271b8c68953db978a359408790b2a7ab50ac7a753d1865a2d0a9e7c6c513153fb67a78fe72a963fb299ccb3715fa4ce458853ad881a5bd2576c58b15d94e8601094f2a73316a4b38490b886210dc100890aa3d71a5caac94d497cb194c32c86c90fce00961b8825100491b262e885c70cb2196c01088db0b1e15c453186c92c2a0e945f280a727321b2c56f8393274232be48b8cda97cb4eac2e38a630ba2163c36488db0cb25854329802104d604d417c910d11b647ac5f28e9b13e2004c00d946f227e32ba9ccc5d10b724e629d5c2690df54e6601080a70d1e4e649d0c49d10bd4e66520920d169d4e160628778887b42dc21e53798e1e19ea61bd433186e099a9b6d69920b94d465a182bf16e9476e003905c94934ebc668480392b2200c9c4489b94922c1c48b88b30a0a226a2dbc779087207ec0f9820129fe467a29dc5b706310c061808dfb05c614ec8ed8a74a68329c45628ad700ce4e0a995d61723394c960248b20840b4dd425e82048357084404981aaa03f37c41ee901ea6431e24b56531b8f624c6a2d9cb610b822d8a0ecc22503b2048409985b2a637) (q (ReplayFast.packedGroup 6 0x164417085e5140e064460c94771809060e2c888db007e0d7418896890bca01f4394837705b2060c05242d984b6097416c857086bb00fc2c8835d198a184c01080a486bb18b4aab4311807e1644b87946f11ae321a184c6130ca619642c48fd480cb29d4506404b80ca29c41148a37043e25c40be8ad506122b643d58945118e230c46488cf116a185c43f835d158a0c4456180b127b22b2415c88a10742343c35d832915ae13245678c6500520e240a48c71256200743eb844d00965732188c17d15aa0194538831127b22b22188c35d00ca29c41148a37043e0c2456c8945119e21fc46288ff118e242442e88b502fa2b541c98ac515b201945388229146e087c2a0841715ae0ca4369895d1ab2524c3478acf06ca0da46158f67158e0b2416b824d06220944503441780ca29c45628ad90f5615049eb85f3082e1b8c5688acb0a2e24cc56384c90849105e0328a710f822b642a083b10b361c5434784c9082e1d1a1aec577159201945388229146e087c1848ad9128a233c43f88c3234e05f456a8619030e2b0c15c80b10d762b1c1ae966104ee094414f461980ca29c4564814f045228dc1b2838323de0b4415c8619063d15de0328a7102fa4f6456a43df8c12182c4f5430980ca29c40be8ad527b22b2418485a123de0d943de8229146e087c2a0897300f62b5c1948ac5072253f41ef86ff0cc10f7e3de85b90b8e17345108a6313a21b2c347828486130194538817d15aa4f6456492e3119e21fc463890910ba1ef41148a37043e15044b982b9158601ec56b83090b721984304860b07be524c1b28553123e45dc5688ac526964edc1648251243d154e1c987bd07621e344dd825d29750f7e194956315890c260328a7127b22b244a88ac5030f2f744c3417d80ca29c41148a37030e05f415f83a7159105f60c3830915ae01945388229146e087c87f88c911e6230c31d897302fa2b2445e857706520d945628641029e0f7c4c995c70c962b0c34785f3260e324c3c486ed13a10f7e5638ac906522b141c291a70f6a01945388229146e16e437b95631586187c8e1833f11a9061e1ef8ac515b201945388229146e087c87f88cf10fe230c8d387b50c761a5456886ef213e061c12885531eea1e0c5618c9d12291a561ef8ac506122b5c0328a71045228dc10f90ff119223cc5fe927715864c34566464180ca29c41148a3712e20514b30861984b22b0a2a9c8ad268a186456343df86122b5c0328a71045228dc10f90ff119223cc4638909116a0f7c56892b1077626341948553159118669fa93de8aa701945388229146e2ff493b8ac3159a4f241b98c0087bf01945388ad906122b5c1148a37043e43fc463890907be154ca08457780ca29c41148a3715920afc8f7455386ca01945388229146e087c34b90c912ba1c749fb8ac887bf01945388ad9118e2424a08806514e21a5c4ae93c915910c260328a71045228dc10f90ff119e21fc46188bb118e22d41848ac502fa2b2415f84c907be2b6435d8ac718ca10965678c71003a1124b158ad287bf01945388229146e087c87f88cf10fe1ed40be8ac9057e4b541b288c3117623241848ac50c76132456788f3118e22d42a087bb0d72131c56892b1003a0eec5698a290be62184b778ac3159a03245d2417d80ca29c41d3806514e208a40be8ad88613019453886e506122fc40c3c06514e208a451b8ac9057e061a184c06514e2150490a84c90e521c9c5678ac715a6140c90e8c64830f2b240328a71045228dc56c86bb15e62b1a0becbb315950196184806915b21eac0c38ad52942232447988c511fe230c10d897100ca05f49da9359270258bc56b878915860d941b985c1025e187c5638649158a4f7c38e85f50bf21b4436786cd0dea432456888150aa64744567815b2c6e208c42a919d0a0e4f14574845308b63e620bec06507be01a456c87ab030e5284467887f02be150456489592166382456b80d78dca4cfa032c3df061201a456c87ab030e2b54a5088cf10fe231c42e821b0a8225cc0328ac912b242cca528ad72d164a141b2836904a2097412c8ac7158a0a0c0a0830f0d5a035c164857280cb0c240348ad90f56061c56a94a1119223cc461886b118e2424400821b12e24ed49ac938115ae58bc3c48ac30b8204bc4c6934706ca0dcc30f91eb0e0219245628ad10d221a54563877f0d9e17d40ad9155102a4f1416482e70ffa208c1a28ae903ca05f47658065022d0f7e0348ad90f56061c56a94a1119e21fc2128ac907be3eaa212c309030e2b5410d93b527022b5c19d8ac287bf01a456c87ab030e5284467887f02be25cc56491ef12b238241b2836915ae1b94563966117121cc41308787068725e47514309843628dc0c38ad500d22b643d594a11192185c0338a19118621ac463888f02be15042bb82bf15921fac9a293f90f860eac562836503e60e24a4e82b304ee0dcc563871d06860c2446a861d0c822b341ef83bb084915de10d8a37030e01a456c87ab2942232430b80671432230c435815f0966280c06c8acd03ce4c3493493411c1209dc56487c32a6a0e94563836525cd12ce3d58c7503d24b0220bcf77159d061e0c38ad7082e2b4437187c100d22b643d5821b0a82528446288ff0b361a3c2618acf1eee4f5c2f980ed2bc61c745699173158d105e0348ad90f56086c2a288c71002) (ReplayFast.packedGroup 6 0x296c53b8a9704d240d47308a1b24d623848224a9785c209aa53bd00b1a4a35842c488a705722c445388fa9060e0a4c8168fd10d0a443252dc0212016194cacb8659239e34942e38a5b25ca229c7e882931f5229c6133942d1cc1296e81a8e612d1249aa512cd61144a296c82d8d610ca61c242d3969f1a3e088c09492bf28b9296e52d87090dde0ce42694a5b9ac228962c488db08fe171c4b848fd8ac2462477c88fc944719fc8104951a4d62544133468da9d64a7419044f99c7e0f6485544d18ba21c442e48b2706c512e60538135025206d40e682eb05e20bdc46d83af0972163413493ab09f213441b184d50b924da2268d5f909a113e609081c1036a0ebc01e89f3144a154476344d1a756475c78d88531bae134427c84af9bb612bc80d44f989f23fe47f9848716c913e6a908067149d13466f58dcf090e37c225cc03d097202920abc157063d12e609a81290972575c26a44b984e612e41d782f705e20bac0e681b5038204a409a868d1bae23ac03f80791e3613442b0944f204257e427c8a2289a312e400c824f05ee0bc417581cd036a04a409a868d1bae01fc78d88db007a45d413391551bee13449b48613144528de20690068d1b006437d84d50f824ba227ec4fd20ca41aa27ed0650902418a25cc8db03820ebc0da89f30416048409a81cd05d60bc417b803d144a15440138c8700fe1e643c986350c6213f434684b929211a36346824f0ae128965db892b2c8a281a511c47b25923ec250fd29d1bd91d6e24f8c248dff10e421e46e18452029a36fcced0902337a1d7c3af039a00f405480a7003e08a4238c49f02710ebe66a808d0d3a18cc2388393071a501417886df1bae1e3c3cb8773071e0e4c6768ccb19c632cc66884870e860cdc6018a5b174e0ebc5c146df8dbe5014046869d08e20dc43cb838f0f1e0e4c17887730dc2333468c8cff196e33c43a18293066e2e0a370d40506e20e3c1c886e119da332c6598cd1060e0cdc3a18b988dc350141b88391071a1bfc18386e10526332465c874317391bfe6798d7b19691b86114839107260e345bf8b790a2e2a5a36fd4051982338c1788d0d1af6348a319c0250b334c541b8447185ee335221ac261255d069e0d38489086700e408b91c50771105e2c784170eb50d8e2c494511ab507669c7858b0cfe272a0e9cfc122ba0c4c0ec40958252074c11484470df6074c21e8229088e18ac11184c709920ab45fc843911b602549b78bf524d60d8c2e8966486c71f0436f8450812b1f043708c9f01290ab694e86fa83a713242198223143e10d40e9852b0e6608a42638363256e2fbc52e41d3831a0de4293930b03a65794156443588661324263818d071e088c21a852b0f761ca4a6b4435943e131c0c68223071e496c319822909920d8c46d8733256e588c38383f30b3226d41ba937b007e0c0a219c22301290d8e0c6838f08e62d541b186ff08e2478c3998f9b253e158492d8bee86c711cc1c784e70a5613941b18435055a496c02c855f2a3642b2156c431055a10ca50fca1f031a0e3c1118bf91b3e31aa50fc4c9071e131c387833511b6057c3798a1f000e25e43344a1f9dde40442c1848d007246d45128fd908e6402250ec7110e124be250ccd1f12b5280e640958493df083c1098a8093d70e241c28b108a07417c87a8e8682bb057457744ad8896140c256922e9393236ca9b499390aa3cea185c767093a0c2c2fe8a750bbe4444a2144f18726182430588db0caa154c27880c50cba49a49a791ed270a300412e819906ee206a4c3c38d072612641d989168f9f33843e780a692e725c43b9861492e31784825470d8e1a2ec24a8c5c704e9028e114817302e2028a42bc8571ba911369da962f26fe5a7c1b9844c90af215c7dd89711f3e25447a4897305d63ed47d9830707ba0f647e58fbd0b52395c7d6962f063e0e5c58849739f6a3b940b3885712e23eb491b962f1ac9215e4b88f9f12a23d2406682f305ca0bc47da8fcf1f663b94183945910ae35e24b8c9511e9209a41ee8fca92a33f144a88fbd07b237524a8cdd51a7e3e7caf980bf0ade4a742da89711cca08a41ee8fcb10ce395c25d8fc71f6a30fc7728973285611e4240895109a925ce65d840f08223f247e6849f03864d6a4b8cd3f1f3e32ec6ea8fc507b23ef42da88671cae3f1c7da924b144630fc77249598b1630424a8c70f1f9d152e3a1854a8e1b19bc07887f911da4c7408a86a30f4e059c3864945892a479a478c76d0a6923860b9937691af1b946f248bda53a455453348b982ce2a0a45bcf6d0eda393a453d2bd282922862c5870f093a1dbcb13489380e230ec98292f6911f1044695486192ca4aea42ac8db0f7617242e789d08fd75564a51478d8f125c1a3b7c75d0ea21f9c83047478b02328a37fc8db0026006ca378ab08def2bfc5a682bd14811bb625d94d68d0f4c7c34346418ede19043928723142119ce01086731b0511ee23d92cc8d833fac4538e688d772a7c6f1469581ea492a320ce150edd186646d956f220916c62d88c90806700cca10915e8aef1f1492445419a3e078a1aad10305f60b5c1aa89c8889b012c9208b76884b1d9c52844178f7a162c3a786090ca6371c83043a18452111a1aec00727ae375a188c25106e208ec6b442e18b220b8446b910e85c309342c882e10bca0c4431686108623)))) (q (q (ReplayFast.packedGroup 6 0x344014831b1e8a18ec20e8ee927563b6451583d91e563ccca0e8f20883b10442bf8bfa869b0d3418c43bf884610f21a6c34d27563b621a6cdaf063631b40168247103a23947a280210c7618047998f2b07ba0f647a18f2119c24e6218dc00b06333d0c1ee8dae86170f747a14301a83a3caa13ec4232889081e315870483ff29d42fe8615221a178c5339269146906fe2c4932f0ba62ffca28406b84a20dc4a16805300ae382a012c00b00d61ef4304860b26da195446d876d004a09ca065c8db0a7502ae4fa84d280d701ac3ab88db0c16182406586550e521d3c4dd81bf0156002c37d92610b6a46c4098854080d71b140ff860b0c121ef446d80cb0caa002c3b982f100d609ca0ffc00b04e906fe06586550c12182c05587bd11b60e348e7965d14264862065c6090c16002c9b640ab91b627d435b859a804b09441b8849f004901ae12883710eda1d5c8df8bc8804b1d549038bc880170084005802500d64e5c005806b093a00949d5802121e233547b685d10b8e1624329865b0cb2236c7ea80a728de25c430a85fd038e06f429285e525ea1bb4158890b0f9e443c12c830080d7032c9d58cd50ba2171c32980ab00d5032e012800b2756008466a85890ca619647ea946f096e49b2055c8db0632132a035c00b004a4eac01085c70b12194c32c88db00d615c44b885e31ad501ae8788f6d083900969d58cd50016009424f93ab0b8e1624329865911b601ac34280f9221a298c7ea897103fa0b8c52e82e7129901ae2e886530cb2002c012849f084a4eac2e3806b14c60bec0e7853480d7174432986590016009424f84252756032c17d4025a756194c32c802500d637ec03593ab0d920c0a035c6590ca6002c9d580250ba21db488582ff0cb2174400593ab0b121db432980252216032c32d88db0b8e15c42f1806b28ce06fc0ce91dd188e4c0441087fb03fe4e9405541ff801619643298589275600947ea81fd863609aa0dfc00b0eda196446d80cb0b8e16242e893ab0ca6009488585710bc639bc0f781bf05fe0d348c883828197518c00540ab9b8a583c73c406b804a002c9d586530cb201aca318dfa80d7009400593ab0ba2171c2c486530cb61964010910d0b1201ac3b6910b11b63f5452086150bfa2d442f182ff05922d3c3d386cb0156151c99e82d11d0a2d2457f8b25168a0e2c4ff40ab969e2c4c3788803094e12dc5419263239e58fa035c8db06160c0a028cc530906337a005c00b002216249d5801f0032171c32d86590042236c028806b0ae2443453190f90bc625dc8ba91df0156032c0ff8fa4819746748ee89168157178c20083be80d7236c2c485c712e2002c9d5801900d61744329865b0cb217f405591df019607f41b89401191e336c69c8cbd007609f20fec5fd0042236c18c86830996307426c885e8197196c32985890042236c2e389710bfa19642b38cdd0ba2032c18c847f09a6132c09892be81970e341c98cae8157007c00c80110042236cb06901724e20e341c98cdb0dd6245a005c0cb0016196c028804b0a3202aa005c6590b12171c103856703fa17f435793ab0196194c32d88db08c24f1c3b1800a840f07f401080cb014e236c2c485c70ba2196c32c857114c6178c028919d0e42012c336928f092a15b48e7838283fb171c0fe8a630cb610b402841fd8cb2174426580210196029c9d588db0b12171c4b886530ace17f4373930308a2154c0fe81f5040e003c711826a819717442e385890ca6196446d89712756117426a84cb0446054447e8cd506322944981847f01961bbc53286a105fd23f62e8941f08bb04d42e385892756236c4b885d10cb6335423f88fd0446117247ec8db0b12171c4b893ab19aa11fc2e886530cb623f422ec4d30dde117247ed11f257d0ac625f9109223e4a2a065c02111b616242e389712756335423f85710bc64a7c88686530cb619640fd82010dda07544858c0f01960ac412c8bf908b91d8e24a872b11fa13ec50d81fb123e10dc94e826a8017002ca0984a488a325cc46d85c70b121744329865909aa132c8e78a0f08a20e0ca7893310ec525ce46d85c70b1215c42e886530cb2261c39589730996283c23381fd09f525ce2c486590b8e25ca4c3c5c70b1219644c389738c2a1abe46d86af12e5261e01088db0b8e16242e886530cb2132c507845114aa0c644cb898719c5295632c85d109aa473c32d85f3004253447308d98944b16244b844d995c646fa22ec0512756171c32995970b12196446d84d309aa117426c81350e421b9c50d919d2a8a0c6468f8d0894371cac0fe91888e43171c2c488db0ae2298c99544d991b619642c485c72756194cacb84d309aa117402884a509b22f943b48a5506ca347c637445d88ba12d425b85711f5e2b7a26cc6532b2e135423c80510b8e236c2528be50ed21acca95961510be1364589832b169d151e8aa8e9b213d014650d8a25201635842c486530cb2008446d95970b8e296c7d4909f14e21a142b8910d014e4eac2f18fd11d6a3e4c39082930a8e014484d4a71a13e48442694a5b8b123a6c12f91551c5e0f4c1ec909a9437289482d900b1ac2162432986590be60084acb85c714b6347c1d2919106fa341426981f103e63fec50d92e514e22e3c97e4a1ba21e4d2450d95f313a9296e2e386532b2e289482d8d610b12196401091cf1a4a) (q (ReplayFast.packedGroup 6 0x23c4671403388520bc463e8587075e30b401a8247103a2394410888910324474084838f0726104448d8479042232cca1d8cd700660c2c61d80710bae0fbc0ce8ce30e6a135c29742118b0e00d412388211112246c208881d11ca1f9440c911b17ae08444a44429875e499c3cb878f0f3a0e3431991c687930e4c1c6891684230844208915919ca3abc4a486050a3e1ea414e880b27a500260b38008874312741e484cd253a1bec1d043c9887a10a41df849d096a12f425d83c91006397c4078d350e1e209ca69870711b6111c3a8852b0876163cad14827893a1e5c93a8d6a901f12741df84b5087a10a425d88031cbe10ac11484471a8650d437d48039752445a3fbcf112c0a3c3a3e7c7cf1c7d1f8e003963c8f9f40640688ec08f9303c46174073896a01ca3d7cc4523b111be01f93a280e712446e9801f08dd011e02380730f9107b60bc874b101e278448e9245008e07b23b1c48d0ec51d960788c9a8ec7160c077867119051c861c78a488e0b00849ed46e19e32369a34cd1d9155258a455e46959b4a0f6478b468ba23603a43388c388b030f74789451187b23c22241c57d090e1cfc352447fac5214b218cc3191da600ac6dd43e584de0f940b38e0288eb14445754471906a13e42088d9484f71ebca30424989b617343b7847e8343160412441118d2a559a004d3f10012309a000c4030001013629485270d3100062f9800111ce3ab2000c00102be42e420690c708e23c9c026819d02223e3462388210ff6514a088c19d0452236c0af803f23563f2c0d090cf093a46ac7e585d908e23c9c01c857f0be610f4223863b0c5609ec860848301e204443fb88e50bfe1cd4ad18d6a84f7164c24e867f2c6219820d0c1d120fa06742388f27007215fc6ab848d0e82300c5789029218210f4082868b09222a7c382404d8dc2000600080a7081a431c00090b908e23c9c02690cf1aae431c714849d099a068470584bd04f5068610090c71aae06848609055187e351401f8f8c834312d413d404d881a431c85c81d120fa067400084711e4e00e42bf808d1aae12343a08af115ca43048148491020a1a2c23a84730e0a51e425a80ad14d242541ec92ee800342e420690c708e23c9c01c857f1aae037c06e8e29009a00040ce81d120fa0684867874115e22b94860902909221a2c38241a1893a2a1c0b39054809b355c23c848d0906433c860867f1446308a000d0b91c52037c20690c708e23c9c6ab85f307b210f484a84290e42433c000875709224304337804d0f0e06843dd876509a641f425391531156115a0d0c03f24f20b72026d0c70be6355c3ab849121821c84867804d0a62135c2a688a511f6454c83e91912441013601f90cf218e355c291804d26524a92026c73501e200e4863857f1aae35543ac83b120fa4c3c38a872522a629cc57888fb1202240c0d088a50ff615345d88115231a129c0a188bf253a47b44038fa70b86013442b47578e4214d429684d51a921eec3ac8a288e431274a0c875d0ea24612000d0b90afe103486384711e4e3e3401c824710421fec71480cd1e4e41540b38001184d11c66ab803d039a1c84238869581ee1a54a354721839a00f46ab80a28e0b071c8108e0a8e0708a4010938688bb253c22e430b8b020c2a376c3af11c118062bf86008dd7269c87346e78dd2538a288c51117b110fe3c3843e89b7002c26d4551875e15421f5c51307d51b2606195ca86b706441ad46afa2e200660108018814300f405081c1075e2d2a32cd057060517ae41393b68b6704a4422456d8022495a2a9c24d1c7915064f18e8489df13bc936453b8e1e442a285c22525b5136646d90f8887f1e4c21f43b79c8a0eda23fc8db13a10fa63da83e888c305e43d4838b228e0a54a80445d8dca2792228c1e713511096333800b0cc910769eb85d11a9d0fae10d92ea8033184c00c8ba307d60062205d56104e90fae2f2827504d616243f142719fe639ac7a88ff9081e552a00cc0190c2506a67b484d480330fac2f2828b00325584a12944f0b22099c13841a58352069474481a31e050fae2f2828b010a503497240ab923e02aa1b1c5e5280244021a6c0bd17d50c6601680371b4d0c0617f94ab195100a679983191e8a00a42018f2b1b5e0efc1ec8f20805336bc1808ed900520d3476f402986023b646d783dd1e8616341288363047200a463b83d91e4216a42e98ef70b52001c2278979283624ac9a791de86c73ba41b18edf1b5e3bdc14983d91e420f3c57f436386023b646d7834d87ba09a47a143019b5e00a463b83011caa0f747a183d91e4216a41a68f2b084643ec2f58c8b089d0d3618c8f451b5e102c1808e5507ba3d0c1ec8f210b52395c623881d11ca50ac23c80dd005e31dc61d8735069a382c29a434d86323d141b18f3e8603102c0668daf06323d142bf8bd707b23ba4790834d06010d8e2eb857f048e50ac40c881d223a239461d8af50a1612d41f5841507990d3618c834d1e890c6620e85891dee001c18c802918ee236c1b184250b5609aa212c9bb089d107618c826d00523d0c77b800718ee0f5c790929d10ce12ec3098de51462291c25285b286330c6477b802918ee55ac00390a0881700a4223434d9b5e28ac77b430b881601c49298c670bae102c019850f252900a66d7802906150c6e2058702805336bc77b834d1caa) (ReplayFast.packedGroup 6 0x290410b8b510c762c4c0a087ab0a8a231c42e8315062e0c9c1648b3529ce24dc4d24393803e444429e423987222a0c589814107aa001c1c783af07262d3411c804b276a5a2c1078b3504a21edc19394a510f221749db8b49249e130c5a343d587222a0c003838f169e0f541c98b4d2d16094412c8f4b16250f565a7838f07aa0fbcab18b1287df2d3c1c88a8307de2cd419687b3004229040a092ce87df0e4454183ef071d0f561c88a830042290410b838f0b72019c1ea8b3507df4d1492643d587222a0c1c787b3065a104c89e8b13220e2d221e7ce4d08790f269c4895d05921a3c17e43c5865a524a11cc36507260ebc066962f275e2d340258b3504721edc1b68b510e5238741e243af87260e441d795d707920e3c5418e47166a2c4c128825b003e0c9c112838f017a236c97188c72b1a217428593b716910f26aeb838f04b2391a1e2c38f169a2a0c5a78e470b82094412c892316250ebe1c98391071e001c0c0838f000e2a0c5898b4f1cfa5a2a1c9cfd3071e4d141c895452d3e001c5418b1316a2012c0978b4f07561f0c0f9953505665ba45924391871e0e4c1358259072209d42e885b927b208a45208b13169e58fc3698a6c8737007c1118d4087270e4c1c78391275609cc12c862d07362fd403d859103fe10f21cdc38f07224eac139825904b64f6411488db14822cd4b1f81e3079e03148d589191d16012c06893b32afa0d940d18a9d29e236821c9c38f07224eac13982590cc6060c1c8838f2bf64f641148a412c7e419a1c8c2291fa60e3c9a291cf17e24f243d287bf2d3e0dcc5a78b4d16262d44592804b0da625ac67a863f13210e3e1c8838f2a8a2d421c8c735071e0e44010863b29ce3fec4d243918dee0e3c1c8969f00950e461c7822d04522bfc5418b4d041e4dfc5a893590f120e8c1b283730a3633d459288c30e3a05e423081e902822344589406d8f62050c5df93cb1ace0f140b4806d00621f221c7cb3515fe0ae452080211b05092600f85c70016236c3de853904910e36211839a86e359e46f6433784462822185d3ad2176100486c42879b46080e18582031d9a0f641ee8f091e263c342d4858d04d21bec2e98eed2e164d946eb42039e1a0cdc1018f151e1a311c40e88e50c7618041438f0a86c7121c0144337888e0c2e6d1830b1e1a14441018f1508060efc785430b9e1a0c2c7668da307b23c24135942b10ce3c3c3fb8481074200a2185cda31dda0f74789962f04d2391a11cc2391481080e1018f0d0cb6392a101cf0d06163c2c1018eed1b4610f4223841500323b8ca1c88971076208c42783dd05263c4c76e8269188e3b32185cda3050f10f421185108473006433942039b46080c2c88eed000e236c1ee83d91e263c242d48f0d003e196c7414211acba02e43094203840629bc1ec8f0d077e3c22101cf0d04063c442008f0b0bc609f469d8f0907b63c4a101ceed0406111c32d85808407007c0038021289e184c13a8755211d07d646d87bb242e21546af8a1081731db4b0340718716316201ac03f017200d403840a99fc6266c5e2407184020b940388269063e163411c803f13b601440fd810705e602ec06e93ed298e007c05e80dd0c9a359400380b90452347c52b87090b9219a471a884715fa340cb5a897916863efc1c1873f052607447d4407184e601c405e80dd286631aa038c2e5047200fc4ed80bb017e03744c0826122aa0f546354051847200fc4ed8121127900d6b4f80a8806700cc5cd8a8680672e8455b401f803e16e42cc401f803e00cc01a8cd11a4e01449338c310422223a028ccd1011a1a7466a8cf300e2014467f4035803e0dc4128838f0f4200d4b478203050e1a740fa8cd4850f023420292670422335ca118cda84230e4c1c6800b1bad080e1c787a106e2094401a968f19ce330c6bd8d10806b0dc41c78393006a02349f9869d19aa07d46738cc32d2633e20fac371071e0e440fa830b196507d603881f5196a014465b41f586e20e3c1c98d7b05265a446784035803e19dc61e926700e2335200fc01f06e209441c68e470791007e01a803306e20e3c1c8839319a232cca1d8cd725ca5014144828719d630b42b3801f05c6332c0fa8307199907d61c78391071a2c3c588836706d2224a01ac0350422314c666820303ea2fcc0ba88b8806b00cc1c683af006a084463e8c2d188e01bc41087e525ee0674390403586e200cc01a82eb06e20e3c1c88cd10617332c19b8ccd060e2c3a108c371006b0a4ca87403399aa00d42cc803324ce01c61c9838d2756375a019c599006a00cc1b287970f1e1e741c6808d280a1a749d591c700e2316c0288c5680e30e341c9878f0f3a1e5c8e38d6500e2059c0288bf680e30e341c98371196e0a4c9d98afc80a30e341c98d6506e20e441838a57162100d6019859918a600e401a80510d3a335466582f319da4cc46668583091a4ff4a058bf280a3023433b8cdb0cb601c201ac03318a6166401a838f071a32ac1748cdf0dbe33b40788583229e221c4768433194a4c7201acc53006a31f4a59942b154a33b423c8051280e338a01ac2f3127100ce2cc83af085230b40198ceb001600d4038c40f080a338c66b876d182500d6214839303ea080c0198ceb06c632cc1d78c2d05e231f42c38035048e20843f28949033a50ac4448479075e30b417a8ced1306))) (q (ReplayFast.packedGroup 6 0x1ece20689b08f1f063c111962d1f7219661e9842f06990f9e8c5855f2316448c35e41e9a6de1bea0b6c067042e231c46488010c2e05b40f4804e855f001c21242ab8f1e236c58182ab055e001c942839507ce08a4543825100422d8412c8b171e962d8c12e86310d5918d62858d7c855f0abc010863504ba25646ef463580425a2c4c482728c6317b425142ab96061e3c46d82ab072a2bdc157c229055e08a488384cc855f2c5c1938a8685570e541b286592d160abc31a86311cee1ecc0c68abb05551ece1ca8e77017a3cbc6be465986ca02f4128825d04b2096c3d98d29044a545c32c47b386ca0e541148e772afe1ca458b8a872e1e00641418c17236e2d8a157c0bd2d160abc00c89648f432f4411c42ab817a5a2c15582ae8f3b082c39383f68f3721f446592e28f1f1e6c3c793b516711e6e3798b928f2f02f412c91632ac65a2c1578beb0b1a0aaa3c7cbb527022e422f8ca45241e293220bc8db082d14de29b92dd0ae2274c2f84785800e0acc6eb404996822a0459f804916211d5e10a804a803f007c3ab46a1803e1a82103c01f040d1df600f948482bb007c0ae4417803e105a065c01f0195074e00f81d289a3007c26841bf803e06fa051c01f01451dbe00f8aee8eb3007c3b74309803e0c223a9c01f1141186600f86188e7b007c9bc45ad803e16b22dbc01f0b6d081600f82048e5f007c3974721803e3512385c01f24651c1e00f91288def007c5a945b3803e16ca36fc01f1269070e00f81c28dab007c61944ef803e13ba119c01f04651af600f88048a77007c29d46bb803e382a21fc01f087d196600f86588d3b007c97c4685803e49b2341c01f20f519ee00f8dfe81fb007c07e41c9803e0722285c01f0a15040600f81008cef007c6814675803e23322f3c01f0bcd19ce00f8d8e87ef007c1fb4669803e2f9a319c01f23a518be00f87588c1b007c3a94605803e372a2edc01f2495175e00f8de28b97007c93845bf803e467a2ddc01f0f95166600f8d428b03007c6e44573803e2eda29ec01f1fa914e600f867a83ef007c0fb4511803e1c2a25ec01f1441128e00f8706892f007c56f444f803e2b0221dc01f146110a600f8a0a87c7007c4f843c7803e27521d8c01f11d50e6600f8682870b007c3f34363803e1f321acc01f18d10d3600f88de867f007c3cd4337803e1a1207fc01f01fd0b6e00f84a285b3007c4de42a3803e125a145c01f089d08f600f83c68417007c1d841c1803e082a02cc01f036a545c0e080588367007c0d9807d054609cc4aa8e01047a0a2c12e86ac854706cc03e823d28622e14606828b04ea093c12682f315760d6416c827283671c3c5c2962715da008460681b3014d061e16482fc82fb0b243478572828f146c10a8cf5234659a2032c48906c5018e1008bb8809f085c968400d97e21b94918800d009e0bb42cd404f80c6013c18186bd0d7200343e094fd11b61c3c032804f24620034b36806306061c3c3e088db29fa1af44e58e9b1419018e00f86e5001a1f0431d804f24622bcca7e822911b60bbc094871313da1bb429c85e715be0fbc74c89a4801b003438792310732003202fc01f044623ac19b400d8dca017cb36804f15e653f40fa800d098e4a7403183392b0a0f540be40639fea3fbc1ed8de0801b007c027966d04d20c0c096833911b653f450885cf03ea09843728c7300be13242638a1d0e2225142f3800d1b1214bc257405f8452018a027c229009e017c031d5d31bad017e00f804f000e48c417486e515e659b446d87c10a7a172c91e84a306720e0a027c01f24620b9c372814f278a0ba4a7e88db06722f0c6f2804f0a7227b2027d66d24620ba4372814f278a0b9c19c8bc30f7648f426384c908e63794a7e801f0452236c0af85cf1422128c31784450c1900362648b650dca2bcc59994fd0452293c10f966d24620c144e384c7253a00345b5847316b62f7c5b88947142100365908b6b001a2a440278b43043a574c1f18b0c809f10545b5805f24ee2dd2006c0b316421b940668143042e019c3ff88e30fd20364003800d267e2d94027923880bf2d6c0108a4f16d6017cb6f8b2080bf2d6c0108a4f16d64d14586804f16ca1cf45f88a90809f2c343128021149e0b6c0a184c915210036590805f16ee00341148a91065a09ec5a18b0d26864d62006cb77077a293c0068a910efa5182006ca4f16ee00345a193d9268a2dd491c8872801b2ddc4e2950b001a2c340c38b75057e21ca006c21d070a02cc36883bd0c4a4ae415c889d1146227c3f688b5108221fc3f88785232a546415282a3073e460c2ed8675009e051c225806f067e018c006405f96421b9402f8a4f069a2a447ba8b0d043e49dc0f58b750f724f645a1434d8166050c10b80670e7a238c58687e925b24d149a8918280bf2c844e2802104524ed45ba8a91168610a402f8b0d22c60964ab185cf0699017e0a1861f0f6e0864b9080b712de22744518899179a017c45a884111de16fc2dd93e1054a0a8caaa86d50fb110a6003802116ea0aec0c08b0c87df012c1eacc0921110ebe6f781671de9046e00f811b024e06e435d4391803e19a2088c01f02210e3e10790ae84db55d42e092c48473001c1c783d501ae0f541c782390ba22fd41c8825105c209b21c8c3d5071e236c00382390ba22fd403d8a7507261b2c1c88a830042) (q (ReplayFast.packedGroup 6 0x109421e8013040d006e2c18d968027004c36187bd038a082c3ba923f2cfa12dc2c580330d8a1ac419f847f05de47f459692011cbd004e36187bd038a082c3ba923f2cfa12fc377858b11b61d6435886c5067e1bec009812d023a05cc00d83fb0ede10a412d94f0803717bc26c96730b7d004e36181c5247e1bec3de820b0eea59f4377858b11b61d6417c8bf907c6006c00985ef12a1071646d89fa80271ef4361811d0036004c019804b074e00843ab89c90b72236c91f877504161a3c36285010d96132c2f884b705f2071416482d70a7e48344618b6f23fe4d5c59841f5a1aa3e5482f8f31187e38ca06ad6e101a9062646d89ca8267236c4e94033826649d401941338066017c3b487672275017e01986c500bd048677a84892031017e01986b900be135205dc03b2751017e1c0805f227502a6179913a80bf04a402f80330ed62a8202fc0330ea21d7402f858b067e02a49d586b90ba502a605d90f10446447c019875d0ea2017c19f858b037a51bc46d80a90d02456c171857105061cba054cb810065017e9cf80bb21e2088c88f803319c21d443ae88db22e2029403f82750b261ac429b8272809b255c807403380be04842948033039e04a4026876104aa0484294941f0065017e09085290066073c094804d0eaa1624005877b072206fa026c99309a900ce124838106f2093caa380bb02660dfc1248dd7024214a41bc838105fa0134778824d0a0200cc3dd8761015204843dd878906f20934294838111b631cc4f284d5029e017a054c0a9088e46647c7883081532e7c9d34033870200cc4c980bb02420924019838105fa0cdc0fa844702660dfc6eb852906f20134778824f049a17ccab594250312178c9858ca113421b5411188f8806700cc1bc824f07020924090852901521dc4392835793d21bac26740a9a89e151c2654033817604cc1bf82491bae0484294837907020bf40268ef1049a00ccab581890bc6111c4d08b9f015100ce05d813306fe09246eb81210a520e0417e804d1de2067430c877107c6506c1ab946f209e00cc3604249824214a43de838106f2076c1248503084909261bc93ab0702208c0edc9650f1a0922090c12103b60de61c0830283b757e41c08121086204cc1bc80bb1022076c01f82fd03121ef4a3783e28863048409980bb11b60dfcafc85910862375c00392610c121c2cb6d8c8c86f34c2c1bc937103b510c6afc81210176236c1c0894b2db60c941ef8269088e4172090c1212bf10d5611f887a82430e04408844306aa02ec2788431024216242d4936903690486218812112ee557a218c43708621fb487b412184ea0104090937504e513c605d8355088d110e09a8355017604cc1bf8dd708864c9c46d8381227634bc4a590112016121c93f879d0b2256621aac8db0f7a0d5427884250cc2009413a82f10a07166c21e44f19016302a1aac00b226d075611191fd03a90b863dd8640826713c446d83812bf22044099824f03060b8487b825d056626ec3b987bd284904ce27883811022252c99f88db06060bec4f98121026648d415a82b319d21dcc12e825b06aa1ef42ac8f7889e302ec281838109e1140e1c088410a0625942ef80072ac24172281c5270702236c1bf8835060620ec0e681290f761d849a1880f1a3e140a41dc30305f627cc09981c3066e0ad4159805704b20d5241ac527017621041c08735033a20d4127883b1d86509415948418f7a18b4212483ba32e08e4800900f112639c241ac03f28de060c8d5897512ca0aca293c52718a249a44d944f1888e10f4278893f247d092612488609047001c32a905c8c331ca4a8e41b5801635420c4c6af1886456a06dc14f073502ee41a8381036a036c15b88db044a0624acd80bb01ba027404f82290c323ff446d80210eee0bf44a58c4313ca1a8230cc6c5129631cc8d841b5856e0e0405d81b50bb6089441a80dd0c3204d4411483581760adc294809f11b6027406e86bb02aa208e11484cc856f08947ed4123856e05548f640bb81ca469404f95c511b6276c05d82011046477c326800702461724306c5cf0e120b6a091c2250452008426a90470a524c24091860d2381209ea2785892bba25c41c84823a34a02ecae28c6b07a216d4139480b8caa202a407c2391719202e003865320b9201699a85a282d70cac0a09393245e05ac1b288c70212217448483c88e271bcc6824679892e185208cc7130232236c38786788e27195408c858f09461784a6e45c599b210f208cc1190cb61c4c13a41198b8a476c08c45c58ca60e4446d85c514491f0635d942c8e271f04010818327561c4c70a86e519c24b7413947f1896a132a1c2c58b070a15c23a7cb21149e2ddc548859f2271105e2f18d3d1f1d0a8e20b82a311b6277220bd64b28a21fc2151c4170e9e0a8a3f8c9dd0b1657743f88570900708a493a47ff90fa1fbe3f7804e8fef1d9c24e84a329811fc62f082a28fdb00f47c74111881a08e2051c03d039a127c05181108fd3100c5af47e78cba1d84309428b8cb6162469d944f0ef6178414547d9896a0e321f6c3ed223218022dbcc910b6d166e3f387910e9e1ca4278941b0b361f623f3c60b0c1218ac46d820b0c6627d426547d9a616182c32d80210eaa1d3c3ec946f09721f9617e92cb04e51f66a0f81da8f9b0c7437d47cb8bda0e423e4c523079d) (ReplayFast.packedGroup 6 0xeec04382af0f7a1f14003800b2b3a4eac02f849d1d4a124424f8479004218ec2dc811f285600ec6238819103e22940c78d53082201d40dc81a1232636446d3806309ae15320dcc4792ca642f4014806301e2135c2928455285a06e20d0c8ed077616e4337892503423944791820300c6074426b942d08a606e625393ea834300ec3864075892242d403a8eb2831f00ec86a8e331e621c3486f411f8b8e015c72b8087055e1ef43e28007001656749d5805f093e11e4010863b06323e546a98f87047212446fc807580c61494a1691df27d613140c7406380fe14c41fc842f0d75015e2e88087000e002c653805f0922127c08f93ab1efa021c15787bd0016017c24e8ea50922127c31d831900ae0a44161806304725674a6383971ba22fe403a926b03a23d8a031c5d10016329c2e384d300c606e203acbf90341015e04393ab1efa002c02f849d1d4a127c2e882af0632091c40e88e51032211c71a84910f7a1f143d28ca70b8e18ec37d80571f7e1764b018dd1298e06ec269936f044601d20ddc4c110b2351a03ac021223608e465384d307060cd4579827f1a4a012c03a89a880af021c11c82af0f7a002cace805f093e171c3038f6300ae4dbc8fe822305b906e611c800b24d644c402b8f62834347f4935860705b9021e043864c823f588421b8bf909a5021e0058ca700be127408f87bd131644d41fb9199010d047e2e3800b00be4eac08f82ad226a1f143158e572b3a124401084c5031e06840ce81b927f610bc35d81c910620fd47f841b9893a3a94248849f08f246640dc8a5301e210ca0dcd42b1eb1068601084912b3a395c31591350f8a1314298818f8a4a58b4b11822f09da070208fc5c70016017c72b85d10042477c1e6929b098a047ca168831010d047e35d81c910624bec5c6405fa75617342e8800b0b8e017c21e8087031e1ef4157811f1061063e21e8ca709aa132c46d863b0a6a14ac88b82230b3207dc03184e508ce27348cb91932a5215c40e8802d0baa30844238e350e821d1a02fc1b90ba2132c2e6800b0b8e236c31581a10cbe063c1058633097609544a3805f0a5506e62e685c711b61cac4fd852a834318ac26584d5194e567489a83cb0f7a14d4295878f096a1394b6b4037806e06820dbc4ef0d0a113c3f984b71895068647a88210ff6206445288330a9a143c8a541978a0a145c5b84195898210ac031418f899612dc1cc84bd09ce082a043c23927563d5c2e88fa50c9a11e426584b520123f8c37d8de7010e30fc777411f855e199463d919880af08e49d585cd0ba2002c2e395f3087a329c15787c509aa134c08f8c890b62018c02b89510c0e347c4ce411f89aa124433691ad0615046e71c83d92149040e1ec8c3f2145028626585990a5d004e04385d127b22fe432f80070016171c01088db0b721a3c1c280130f4207542f385ef0d9649ac3ab82852829004e009853a810f021c0508657000e0712050c053010e068421e80a081933e0c1ec8dc08143127c0b884250f7a5872029c00b00a6021c21e892104720712043c1a102e617442e388db0c56021c25082ef09964554050811b020630dc32680c924d208f4096820482071744081411b8016014c05085d1010e128411c8921020714e417a84da8143021c31581a111b6046c0099168810f014c0d082690ba2002c2e38087020602840dc81948143040c0b880a103f6070c20341039d1a08e47f640a182e6236c2eb8573023e030c06489d709960d8c20382651d1a19643d08fec810f06840b988db010e175c2b980c329e1021e08180a1066a014c0d093d904d2002c46d81fb01ee06dc203819b226e021c042856d07de1e84138410381420cd4005862b034205c42e885cd0b8e236c0ca81fb032e063c0dc81310206132a050c1a10ba20284890800b11b617440ca81b903f606640c781970b8e173431581a102e2040e0dd810307e24a2402d94f0837710e425a8cd2837307ec0c7862b093e45a427684cb03b60a6c317419591b6171c2e6872b0c5606840b985d10bae15cc08f80c30192275c13384cb0dde082c3de91690e5613ec23388a88143002c02981a102e609a42e885c711b602842eb8573023e030c06489d704ce132c2038265226e12d432c94d10f422f4423d8fde8143002c02981a1021209a42e888db02ee06dc0508195080e44dc0b993d90212236c025875703720d948ce8131025a212c0d6825f23424a04462859f241106e69ec802103b6249c8ce81312dca126c9408d250e9a11ea0dbc1b9036e44ea050c17700422cc451e804b164a1ec416f4053834200840b881730762236c37680a100a6275a0d0c5d10042068457184d48343174426a82690ba2173400585c711b616e424f84a1226e134c24a849f08f206ec124849f0f42129c24a8479004208e44909679204611c468f874f1a0a034401787372cba145c75e82e709f239fc0d093e8837711e446d8c2927aa3f7c1c094e71a0e46740f781ba8703008431d8d1f026a53ac4d2437995c651acab3429984de08e212ac43d128e14b2124ce8d04724f520d3cfe71fd63f5c7f28eeb1fba10342bf80f3034d081e6308ae883673ee40d986fa8227174429c858b1962589c3358112836706cc533411380164024777900f006e0a6440c88a50226331c22b41c5a3c21bea009c00b0ed612749d5875d0ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x15c01c93ab00162a9420080f110ce57cc0fa84230e7238ac61f90c281e302ec55284890b0e174401b8007005200e42e6800b0b8e0084423865f010e046c0788519177902ee02b86fb0072002c05d8f3d1c7e41a461f90e110ce13e205dc057188e207447286fb007218ec30080bb1b523cb4b3c8f248177015c2e88037000e00a42e38587188e2074472806500ea11e401c86fb0c7618042e689cd017600846f440bba17e3cd471b906321a659e4081406591b618ec08940378df6015c0148039275617342e8800b0b8e236c31d80bb006e161c623881d11ca01946f590191de63f9c61f9013139a0764089c7350f7a0e142ea85fe80cb00e40058065081a013451b9679135d019602b80290072002c31d942b08f2048408987350c0500de7ad8db31eba3b247a7857f081a12240b383b91aa648ac4458f551e8e1ff490081150d022702014c0392756002c0148037023e01942068f8b1f060efc7ca40658c76002c9d58029006e08e4032411f8c76002c9d58029006e019411c83bb00164eac0148037081a0322032cdb31eba3d7c017840d0f66221400d4037a75600a401c8dbf006e014e1ec8f80806f4eac01480391eb6002c11c8f8b077e3e4a014c0390016008431d8c47104220743fd888911ca00a4300805700ca047c48d805302be00dc0d0818f1e4a0efc796418f9222063c75a8eab0fb23af20d0d0cb077e436a0c7d60f12220674a1693ed23be42fc21190d2806f50ac62388211112246c03287fb1b521e7c01b960f033a4162029c05700721744a5a802900ae019401c85d100a638bc1ec84d3096a426a029cc470052015c032863b103a239430080390b9a17442e388db0cbe195c1cc857109a612d425b85e700a5047e01c80572b1e02ae1d9823880cb01949a640539c4e0f6484940379d420f642384029801600e401b802900ae3cf2014c037188e2084444803b0052006c4c18057008b00e42e6800b0b8e394c3438dad1e6201fc1c684230cbe063a014c037275600e40298028806f311c40f88ed10421fec01c800b23e650ac02280ab080200dc08f90de806f100401b81a1205640bc81887d91f39068646085210f2902ae623881f11da20843fd881901d200ec71f8d6f21da40cc3b188c113561e546bc909d01de090c10787a7028207b2022c5d1008a3404055411f90120efc86840ab808a002c01c91f32856311c41087fb0ba202ac08f418f897619d208fc4f921da24443f890e0808b042401c85cd0b8e11e4252942b25a6011401c85d10016057c26984b509f210040af800b0042236c01c91370ba2134c33691c1096a25f442380670cbe179c715404588f200e408484a5188e20843fd800b11b644dc0028045096a116c50a84f8808b311c41087fb08f200140ce942b0072042425287dd0076002c01085d10a3213e471f804527da50b43e740ab8a320012043c8db139a124c019946b036d01d62e685d1139a002c39e8b85194e0d5c0d940638042017e01980a680af00e49d5805380a609aa01cc0390016017c24f805700c6311c410888908f201d41df8dad010e246c44a8d7e810f017c010805700ea10f421386570cbe174403f967b0416029c03f849f0a4a1aec0e383fd0ace0ac203ac05f08f200e4005849f00c650ac04380751c05021ea158695080636b2031c0390076017c24e8479001650ac62388211112018c043892f00ea202470f909907b238b2043c00b00be11e4248849d00ae00e401d849f087a311c410888900c6021c40c88a50cae197c2e685d10b8e236c31d83bf084e202448d8d9b00fe59ec10580ab09ae0fc48a0866b0ae102ae03f83fd0baa159c3a387350a621aec0e382b0810f38ec87483d91c3e429c21190c480c700e4005805f08f2124402b8c47104222243fd8819114a50ac21e803b0cae197c2e685c700c6021c21180751d7e387c48d8ea880eb015c21e842b0b8e395c0108074810f00ec6238819114a20843fd942b00c6222404380ab07b238942018e388157429470f9090810f00ec6238819114a20843fd8063103a239444488db0c76021c1ec90a512363a7c03f967b0416047c1f8857101560cdc0af82432049047e8c585d50e8e580c39a8aab20e5021e01d8c471032229441087fb00c62074472888911b618ec71c891b1b2601fcb3d820b010e17544a387472c061cd45558e10810f15c4055833702be090c6fa40638cde4504419914b09ae106201cc05700164eac02f849d0922127c23c85d1007202ec7ae8ec91ebe3d6407880631eaa100c70f8883114a2ec425384d302be12aa031c3bf1f0900e602b93ab00be127c03183bf00723b3c1ec8d9c8073002c2e893ab00be015c32f8063077e127424884791b8600e47bf83d91b7900e611c83bf010e03c401c82391d4a19bc2a48bb109ae129c9fd84d302be0324208811f07b20f0c6d882350bb2325c40a411f9cb21af41f3830503fa2a4c7b04087877e008445288fb1b8603248a98411010e3dbc7b68e58810f00841ec8d811eda36da031c0570472002c9d58e5b00be1274248849f0b8e008404384031b723e247c88ed1023e018c1ec8f7a80c7018c21e411f8042129c5d888a511f6454c7b68f70810f015c11c843d00164eac72d85c70042032472b842b00eb1aec05340639cae10ac3e093ea808b4fac269804528bd015e2e380571cae) (q (ReplayFast.packedGroup 6 0x3e84134905c837f3f640778251060e09cc6f38ccf0016059c0e2886506621bccad940c988f2563c8fa847a8173024c0254029a9c207b405c80c90ec2082c2ef85e51abe00a40df933d1bae098a105c1ed0eda236c3b0875519ba082cab594a6841727742b8826104e507b610580330eda236c3b087550ece182c304802519ba272c4f494a70dce09340f6420b8366082c108827504e316240fa42118ec21d9c46b8d5f0b121baa105c7670416235c134966c84171644108820b01921d843b684470b2200cc0d9894311b610ec97680290dd217942f18541014e4cf46eb89a1180d098e50f82728423177c375420b829e236c1ef40c98eaa1d84105802100ae1db498787670422098c064827d04e21d7c635427d81c6021c10882630ec21d5410580210c22178cb93943304e5098e071843b0eaa1d8410582290042098c90942118b221d543b0820b04521db43b3913f2395082e01085890ef60842064c2291a3d015e3b0875500ae03242c4820a819303245d542719886513c46d877b0c2210ec2f193950a81032606486550c16236c304843b123e015c01284ca8193111c071843b088e08a402b84d30976078a02bc0570ec21d9cafa81e3253a09ca02bc8db0eaa015c32980c880af015c1c84265967e532c5ba42638c261b9433488d684ab127c6b54249854659d43548bae848700fc20b423d8d9a1c5c34887a71aed08d601d883c843b157c2ab81f483bf086c3d88545118e22d49e588010da24a841ed942681a7077c0f281e700ce034c0cf8168842f37640fa42118722082e19f81f4840b1eec4c540138e221c2400942039f6e2c2a0fec39103e907de0198612805700c40158d8a83eb002c2e941eda91211cc17e41dba86609aa0ecd0850e7e42020e4c9790721071641280e910264d9a0dcce5108223cc20c7cf01031e3c1c0e2865b037239247758239080a460477f41b9837209d40c78f0705163c020dcc1b9031e3c1c45b8efb1e0200fc2c881830d5e3bac93c80070fce0844770853d0f220d840358edb04e61bec14991d515fa00cc501406b8f2249e403580df0bb60c742df406b8f2201ac3908dd70f9a4b720c7cda1031e100c77f8f0107b20efc77e41b99dd606e47248f03081e08e20e2cf0507ba36820dccf031e0206e4775823908023bfc13e8efd07b236820dccf031e0e10340c7405f80be184a0dbc5a9034106ce46d85550abe10d20d0c00b12b1063e11c8eea831b26a411c41578bf608e2090c02103de08948a1940d2b09022e8cb823880db2d64542832d166d00a684f82610a8d000e00184d302ae0084001800b29ce04840c695630052505491194f700da528c46188bb10d6568c1968b231f6e02c426a915505aa0b2484f826100660cb45a1871d026a32b459e8067222606148bc8507252e02341a4836507c209dc1818ca10116154a036c03329ce0084001800b02ae0634ab18029282a488ca7b832d16862c8c38e87a7133e3edc058838b037606742f98b350a8a098c92180672226231c1b286f90d2e023440088b5112234548b0806d0776158c59d4029a9ce008400192230016055c019818d2ac6063c2f981a11f6e0e2c05881b715022d0c59181b30f4e1c7441f81c5005222cc31282a511b209443689532805300cc00594e70006063c2f981a102ae04840c695631f6e008491181bb016206e40db8b23150206cc0e283650cba19548e584d3026a00a418141c5923a2d0c3d3952f0e9506de19681b68377087410b8a808373002c0d0818f0be6539c019818d03722d0c591871d166a490c37c900c837300cca73818d031e06842f9832d14fe2a44a90871d2a564b7a0d0d4e7000600cc0c68b771682562c5ea8b4e831f002c0ab8121031a558c0d093f32b4600840c741a18066539c0c681a1036f5484a9c8a80834300cca738003031a002c0ab95630cc609cc12881a10042236c9e68275049a2794911832d15fa02c40d9883f053e0a9413b8b3701860dc404541b380421fbc91141a18042488c5478b7716822c2cac582170f5a0e7c05887fe831f09cc13a8261049a093c7c783fb0dce219c6f6418d82ae002c0c695a32ab906360c6815702420dd4aae96612dca17841308aba82af539c0018d1e8243000ca738d1f001609d4001967f09a500e646d86b30d8e272a001c00311b6002c2ac85670ac2410a001c003007200cc53a4003801600e446d80030caa0e4c372803304ea164421e81ff04e5047e86c874121b5046e2d585891d35044e545801d1511044612f815682074dec1ba94c881e3002c33140c993f20e4205dc5d70ef9021e00c928480eb1f2c50840659fc6379c7778c3f2011015e3c58799092e5582029d539167d011608c803991b6107201bc7910dc616b2014c59114ea151c0ff86fa8027082c395867a8017174400585c70042236c2dc803900521a3c02286fb04a200dc614892117a2001c32f80132cf20e142f386cb2426405410f828508e2019c5474037847200da022c0370472011400593ab00a600e437d8f8b1f2a59e40644053808a00dc37d80392756002c02b8dbf04723e2c7c9967900a5015e0888036808b00dc00380290b8e161c623881d11ca02ec022934d00ca11e403a40458176174402b8037000e023401480390b9a002c2e3802101e2011479c89cd0f7a021a022c057008a5812078c0bb0df6) (ReplayFast.packedGroup 6 0x2a4402a80072d16096c1289285017a021c46d82910556144c11c8703237a231447f899914fe0a04055822915222a0411c87030a2600845468221237a231447f899914fe232447987a90c6a561c29a947b254638fc84590d915161c543c0834f256a1924a0e83db215502ae1148a91150208e4381851300422a3411091bd118a23fc4cc8a7f118e217445a8a890226052436e8c7103321ccc18b8449059213dc1af83750a6901a603480072d16096c94288db01be563466280fd04ea00fc05580ff817a236c01380ff1402070450b81230a4a13da055c0df11b6001cac680ab2509037e03493b5000e5a2c9428087044a04ac06f81bf050202241c181c304d244fc3d041bf800e4a1446d81bf038701a423c93b50de601541c480070302021c0668291098603140f18441064e4f9c1608b43167618fc32394a1109217e436e86bf118623b446a84f30e2e1a8a0dfc00702bb07249b0839082570894003928511b60394055c0ab01fb1c440e4870924c902ae2378274802714d400987a080d30a4405582aa80ab001c0c081bf163e4ed45888055072e08a453e928504ee021c46d8069009603f43dd807f0d720ddc1708b0f0a0248b458b93cf245e453458d40fd80d2012c0038181037e2c7c9da8b1100aa0e5c1148a7d00422c7410c928504ee236c590851b01fa04241f489d916362c3c0cc815d039209d207ec00703022c8403481bf163e4ed4b45825d04b64a1405e80fd03de057413a851102560c0a0aec00703022c84034804b037e2c7c94282772d16097412d88db04d20574a808b0e82bb093c14882810506386c4f386ad0ae240fc1a5932108d611b42328b191636342c15540fd80d2012c0038181037e2c7c94282772d16097446d958d2a022c3c14186ad08de52aa034c007030206fc58f93b5162201541cb822914fa08640108b1d2d16097412d9285017a236c01982250c6a35f4590815d0b66566c11c80fd01fe51ec2fd851700d22c6c499824f09ee1cac2318b0f03a2270a034c22914fa0a4417f82f90d1e1afc35c913305562c847cb8b0e80ab001c0c08021163a06fc58f93b516221edc1148a7d250a09dc04388db00aa00cc03487bb043201fc35c836506ee0b841ce8b0f0a0221d4104886b021e4aa458b93cf1635015600381811642236c0df8b1f045229f49da8b11043201543cd8912837f4e040038181045229f4588821928aa236c02a879b292501fe35c899280ab001cb45825d04b64a1405e8181010e0d9402a8b1f00fe06fc025836d16423ac479d86b510a906fe1cb82251afa15440c7407f86ca001c0c0968b04ba096c94280bd010e01fc0258225235e35f431a959b018a03f43d786fe80ab0e5c1b280070302008458e87b7045229f4b45825d04b64a1405e80870b82015403f804b044a35f431a959b1632031407e87af109a10e458a407f82120d941148a7d033a0db41b3810f16422c3c58b86c52646148c17e94ab06a6386a02ac0070302008458e85c1045229f41cb87b704325a2c12d80bd11022c6431a804b000e06040108b1d010e057c37994cb164217049d987eb06ca1a3c3bb9447031d00b658882bf1639006e11c8ff4803300b400c801b0c9a4174028c491096a52442748cfb0ac2395c9f680550bae1b7a016c019003612447778fe3038a0144239401b805a006c7778211201a002c1348fa11fc609fc0df406584ea002c387804d8b1656da016c02d053e4042016c01b1dde402c245905d1f4a013432685890509006e82e802d0035014625a864c805b236c6f3802f0032402c2c682f7202219342d48cfb03ea19ac5ed900f05e2134200dc0190516193200cd05d00320a6c8084019803200b46238f5680334024337868f003211e46f38211005e160c80681ed1dde127c80582f100363fc42ee87431565006e347847905e23fc400d807f13bd00b6016881901d21a3c8048211201a07b40e18eee805b207c476882111121a3c00c84792012379c7ab802d0b0a41740f683b91dde127c8058d850bba11f4b048ff08033417400c826b00ca193200cc29f202240241518eef09020844806801900a239c448d888301d2070e7f182eb04d23f644748fa080a30bc425c80511fe23d9499982ab2c5e0704148822505d6214cac1401985463bbc804829f20221204108900d1fc6163480782f1038612e40c180211eca0064175826910a6098c7ec89411f420c1c5cb41c3853e40441518eef20121204108900d05e23fc42c68de7005e19bc00d81c30e6a19342c685a903ea1c2418441c3a01240443378de7005e12047f8801b01ca2f8432685e30b52395c62481f52c225c2c0e085d7038608ba00dd0110b06402c6c28f370fa6006a151c29f03da417214fd05d053706dc326428b90ce09aa032c2850b12403c6f385a9034240447ab803b2be6219c8048065090219bc4c28bdb1f4a1cd43a0900b233220c47f8849f039e14cc1f985f6850b379c2d481a120223d5c2c381f50de609ac5738867103e402447684810af509fe2c6864d04c616342d481a104fa07b41758eee84fb12d4a4792d319520f3417283f1076d098e3268be3193108462dc905c83db40246f390110b0607b408480651eae1934105c58d0b5207d20f6c6f316d23f8a0e2c1bf1f423f640778de702ce071413a8f57001616ac2c393f1091a256480841c5837e))) (q (ReplayFast.packedGroup 6 0x50543d8806b0006088c1cd834d01b604ec4538d250572502459d88c711861b4445a88990df607a4258943314ea112466c95a31a96345a035d0592d3e093c010803f014a01e446d8ce1140200e48b8946f190e08e401981831f1e4eac0fb865d14ea30144b8849714ba09cc03592dd063a1fcc0808197207a06242f9824f04720084a3793ab09720d940e38b43147e2c8c10f871d24861a3c3f241f7ad3e08e401091710066568c54a873914ba14040e88721172a04ec0c48295038e28fc591821f067a0e2c8a241c78572486a0c4cafb161a0da457e4027804e096c50341838042029c9d5866303064dc42c889a3007200fc01084b914ba199c3de80210cc63e3c4d192e111b651bc53a85fd2092006411c818900064144200905b03a21fdc81c899b1136149424c4189844607a201cc627275641640198039180a198a01cc0210caa00e482c803303ee001c313862909720bf40c4958f095e093c96984a516c906261278021007e41640e39279097200e40fb82fd0c5a4eac0c482d50b5e09ca01cd059006607dc00386270f2600fc01084b90b260bb40c480390cfe08147c78d6b23ee000c0d34205806618520fbc1f70c4e2abc60241f7a7564e82021c4d5008647e203bc1c500ed07b60e29494829b05340ba41e58d6e08120eec2190789071601b8d6483870e5450141c1806e295a0dfc6430c7906a6168868c83030b4418f417f817229320b7c4850ec905766a6928682931c9c291817e8257145ca014125809604ac5e78bc6810708e4a7240418c2601040198dd7001e001c0ae8c8728d604948a8825924d21e140a48239010654b435c8767143105762f2954c8293375c003800f023a321c2f2840a8083375c003800f0b22010408e9425190d01062c89425008104de01081f68083001c17b80410be612e409b81491bae1e149348c871d86049407d835b0db6057402b84fc82bb0fbc81d4149829204dc25c80070b220bac17b804104723b9c0c086150bc205741599269190e3b0c0fd812501f60fbc27f903b11ba40da0aec4b9026e052411c818105d63b9c2f9949502ba293c51e8a3f0e3a0da410c8e81206e1024210415d897204dc0a488db20ce525425c82390302002c17582f70082042432e816f02b9060602b895a82df459cafa895b271a1404a76415da92a04242cf816e829304dc003859105ee010446d85e3029218542f1803300ae00943de894b09ea44aa0a4c5e3000e375c3c291510c1e49a464381fb0182097402b89bb07fe03ec27d4137800e164417582f711b604dc2f181491bae4544307933d04ba160468f41498bc6001c2c888db001646ec68f86a724c2185209bc4b90b220bac17b804111b60524001800b026e18242f0912507de08e40ae9563244a5924a0a9223017235ca0aec239000612e40208be901723a44a88840104aa3a520a4c4b9000e0bdc02088db00ee375c3c2915124d2096c99e8c871d8607ec060826904ba00b468f812501f60d6c02583271c2a2ce427f83d1167a344c286856a826f489c8dd8d1e825b187c150412b8a3e143c5e04127888a006208dc43d003100f62238018802b49bc8e6401398f24172008c00b04e9003e09b804104ea002c093800f1bae09ac01e80150022004c09684d4802716ac00580070b9e05741c892690cfa1cac4dd84450a5603f2007c04104ea09ac2d58007007a0054008800f04520c4c01b826709aa352419185cf0e220b6c08d95170025049e095822927b2049c8e787bf0c26111c01e81a88257010413a826b001616ac09581492bba06020d4d16901f906060958149007a134ca2384d5092a408c07e87a1084616c20a4d35d2e1504ae020827504d616ac00380150022003c133812b075607cc0ae82b28257003c00a80110351048e5278a9116ea4c945bb4113807624c207fc591048503f6490823881bf08f440b40ab80424ed45b94087ab3e48ec0108b3e80fb05b49dc405596e64a4c5a08055288100b60168a3a80ef4f0c546403780aa001cb45825d11b600dc3068007010e0604942968b00aa00dc134822926fe347c26a84d300fa08e4a6387c900ed01f6114937f1a3e001c25d823900ee18bc89f4077a64643f439c403780aa00cc114937f000e5a2c12e825b250a06040438275006e347c0f18bab07a2108c11c846f04dd00de13a8055000e5a2c12e825b010e08a446d87bb006e093c03b86b91a6e1f2463540378f764a7401b83112be901de26a80699a9201da02ad38100d201f40038181274a0154b45825b04a202f446d82290042134c31a804b04ca3d2c5bb94cb168101f69c0806904522a4403e808d00aa2a3c3698021151a001cb45825b04a202f40c088db1a3e02ac2858a89276e216c483898c81572a04548804b2b0e52e443c887d10ba203418a81e51a6101f605e8007030208a40ee8d7d1a3e2a04a65804a80d3001c942822900d22a44055807d050229fc05e8d7d01fd02ae055822900d22a44003968b04b64a1405e80df14fe03f407fc007250a09dca80804a81bf001cb4580ab250a08a40348a9104b602f406f80fd844a35f404f80fe81bf236c003968b04ba4a1414186ab00aa08a42618a890dba05249da8a8104420084546825b04a2012c28d91bd118e21747b4831729560b24134824f13ce40fcaa88465264102ae11493b500d22a041108021151a) (q (ReplayFast.packedGroup 6 0x45f459f8087163a22b49bf8b2f149605e40d58b4c810f0cac1c7407d841e129c0068b6100fa2c74043880129462324467861710fe45f459f88ad02924dfc5978b6d14960d1c6ae806701b2068c9394087801a21e4463917d0c422cfc0a48b6c80fb1b14006832b00fa0264195880110ba0e3c9c4810905920bf41be808681a73094007845c802b012c5ba851f167e1eb48a18213165e0e0c38e829d19fa05f43a4400d801a0054025969f167e01fc0698b7301ae2c7419384c91519035e0698b73002a012cb4f80070dca4cfc6eb80d7013e027422e40d7802a012cb4f800701a62dcc372933f1bae00cc5ba800d0d7e04d41e08b2f0e3a2c2459f80d70442381c5b68185277e230c43588d1052a4aa2069c0150157012cb4f8b3f00fe0cb41948a8d06722c7200ac0d3149600dc5848229151a085400a8395015658bc9bf82c716ea210c67a851b01d2231c46188c510ba21ac8d08373165e4c4c14e882919fa0a4c085939b1795005646d800701a6292c01b8b3f02062dcc03f8229151a07044868b75001a1afc3728c730f722c2410a819d19ea230c43588bb02024554191801516ce08040a981eb16ae10e41f08aa925322db43648f9b13ce0e0c17d410185920b4467e8b2e81a7003406680d3151a0404088812189922dca088cdd7167e01fc0068329163a04c4482911e8203034c54693c9239e1efc5ba80f3937241d4a6d40d38c46034c1b280d7167e5c2c06980d7167e2dcc1b289b907460e94b0381ef0f121e1c5ba9075165e2e241af8b1d0592218a06bc39700fd034e00680d302862d9c26180d302822c744dc8b732a1a2cfcaa288ad16ea41d459740d382be03340ce89b901a62dcc51688cf10fe077459f954516ea41d459788ad0241034e10a800700ce14fc46388c51192233c40091a10c2e034c0b481af019e4eecb31838b163a035c584400d96c203cc379800d2e1602ac5f895d706ca292c54681b1009500360798b3f020208a40068a4b1bae2c749de88c7116a131c5b392b326aa2d5a080cb3f00fe0e5c5b0954301e6001c46d8a8d064e2c7491786e5118e230c462933f116a469c45d91a11bae24345ba81010d261a6c0888b2f245a012c0b586e511b631cc169959b056d05ae8aa84cc82232c2437283352d9e53ac168813b16ce0c84128811102d612c43c186d903222db43998f9b2aba09dc02582a703ce19420c8c4e109ba079c4b182a682d71124225925d16d904463bf871b09622db4224925c8203236c00380f3167e01fc1938b1d121a2dd45b095430dca4cfc6eb922f118e22bc1cb8d2d02021c5438e8449165e123caae8704820348bc46288ff1a5a5c6c38e8b6d165e0b4492e40f396c22dcc0798103167e044411493c9239e292c1b287bf043e2dd408090c882232dcc0798103167e2d84546821b0222292cb17937f06ca2dd448790c9163a1c744568b2e82232dcc5468111024304bc58e411196c22dccaa18a8d043624a40798103167e26e4b4f88ad2a8a012c59792f116e9040e1ca807f1bae0cb40e240f396c22dccaa180371496087c49488c511fe03cc59f9345163a04bc54693c9239e0d943df8b75046e040638e94da81e72dcc03f8329163a441c265407f80ae01fc311804a80ff00cca8a8b7480af0e5446d8abf245e4e4c46383650312200402b8b1d29d60b44b308b67022209646eb81c50242107c08482f9049a307ca0681032285015e55f9393245e231c4848189066a217445a836504420e540b58a8d038a292c15c807f16e6257434780f316ce04042628b611c422dd4394805681e74d2c63880f30bd501fe1b2809522861ca403f416b957e4e4c91788c7100221740c48365000e236c0af814102d6318c5b98109039209cc12893b7061e2d9c16484c305fa128c0f187312be63fdc3564189872a5614597803306d22dd20c1c03316e904061ca87c716e60404546922f2726231c1b2803310022174484804b2a6253ac58e838f02120f22080c78b04420e54114959f2766375c1b28033220e54c458e86d3030647940c8810083071b4c16b810184522cfc46d959f284e375c2dc8a9d004e093413a405780ae1dc203fce1d0f761ae402bc0570ee5007659f958522860d941cb8b3f009601fc0f781f9003a2a34a41832716e65b3c58e407f967e236ca068b2d287a2c749f3832914962dcc03f85e51422111c05380c929b1007659f87b903f207ec0cc8b6d0a12315455f88c7118622d445d810116ce00745828b60803b12b426f801d07760f8458e8d6d0f320ef421c8b56820353ac58e8329098e2dca06dc4792d3e14d2064c0b9169902a63d5845126d5029617492c280f30764843404581fa006201cc021014e4eac0358101004200fc052807911b6338450080390306088c1a680450ac2414c2e24045807e008446d8ce1014a01e406d822314020d349d581892b4645c452e946f29ce01ac7c7804509720b8c0cb80a900660bf40e8929f019211dc252847512a62e7a054c24f2756062401c86612c6212740544197806606747f08feb031e3f5c2bc840301de45bc2198fdd05e62a9a0c4c0330306011401f802111b6197453a85fd180a33840528497140201e40c48223069a036c378418980d64eac080c0031bbd01ae010803f014a01e446d905919c2280401c917128de321c11c80331f1e01149d584b92d3e) (ReplayFast.packedGroup 6 0x9cc00f8441006e08a494e94330986034c38291b2803f09cc11d801f2be64a7402d80bf0c69007e04a8440802709cc00f801282470084091401f844a3f6c112823b01ba027c04e8ded253a016c16c4013812a09cc034812504524df46f68013253a130c00f842d1e99049604a827300d245741148ded10ce15bcb3c929d0ab6130c2b48125003e3d3204ace4f00d301a413986b901c60e4446d809480d3038c35c823b00d202541c8406984761eec07186b900d257d421e929d017e10e42f1966519dd01a603484c3253a37b403484c3253a00cc071802104ea5c9c11c824d24fa3212034c22900d1048e00e81230105060e3db87b11681047e64a811e82fb081c759416d8bb21a2a0b5c36f220505a6376837882a701bc99b8ce482930a04a78804d29550516893808a8287008401b9156826b08640a09319079104ce010801c8263527c7f141238bf654e45a1412184da46a2088c2290e062a0a087c4112675040e1938ae0820304a40ea40f386060bfc1b98ca880475c2c134858d074a4f24b0383a32c5e3fa43c481f1064a08740fa80230b52048c06d94ad095d036e00a8c350e260af453d812f15f1036610e828881af17ec28b955a81931ed430f864f252218e2026c70f01920084026962f049206842d2858b042e08a42b2821d0ac21d4c2d585a7036e09ac17b82ed0642035c4e68d1f034e08e400691570bf6413206bc80301910136387804c81931c3c06b804d81920bcc02640d781ae002c22340d781ae06842d285650e1e08742b087530016092400c80a701f9035e0d085a50aca1c3c10e85610ea606dc2c580d700665b6c4e692892276134a06bc4a1283d03260d085ab0df502ae24686e0809f291400e8bf12bae012c02780c916065c2c9a280aa81931ed4543838b01622d744d695cf1ace05e459483730289013e00e8bf1150e29140648b0301620af4ae788c90c2e013a064c01d2bae012c148970b1ac602ae1b2837d06e62ca45b2871d02f233d4b5c81472a02230c46289ad162e17d42fc8ce510d6468447f86d7222a4f0430d82cb11a502a6369832b0df90266a148132812b1c943918a111c29020604080890871021e2c4877b104d01fe2f684ea80fb191400640479682080c1cb804680af16a413840478c3e075a00ec057169a01f4023851d033a007400a8053151a043c10783a926fe0dcc5ba8b2f25d6468c14e4057969a01f4023851d00a62a34087820f033a003452580c90a7e231446491a10c2e463c0d54015969a01f4023851d00a62a34087820f002a2d9c0a1800d16e64ec459f931b1252493c462832b23422c744568b2f02f20a740d58b7526fe292a023c07d008e292c0298a8d041e2d3400680671572185c46495a4808f01f40ce8b4d0a3200740238053151a083c00a8b670a7e231c46188b510d6015c5b9931b010e0cac5df93cb28c20eec5ab937f115a4d6405f8b75165e1e2c21c871d19fa05e41f084e30599015e5a6807d0a3206749da801c808f014c546807d041e06745a6801516ce050c4dc8519003a01fc5ba8cf50f5612a446388c3118a0434085880110d623fc950809516e6015c1c3871d105233f4989817906d6451c89793e3008e23ea04ac20f19ea231c40092a1121222d43d5873a80ff01f40ce8b4d0a3200740298a8d041e00349bf8a4b02da14fa03ec04b01562dcc03e95d7167d01f60258b4d00662dd428b8053009601fc0198b7511b602ac5b98a8d064e2c7403e8b2f06d20034901407d86ea5984168955d04c2273c398834280af1f0ca9a8b2e803b2cfc00a8b67001a480c00e805680a702a402581830152012c03e8b61001a035c59f8053044604a42898369165e02545b980d9013102a603e8b610452292c00a8b67001a06745a680c901e604045ba80db1a1602a40a38b6d06ca2b6c597410180fa2d841d380f3802a2d9c0ce800d167e014c00e966a80fb01f406bc22b0452292c1d38b7507460dec079804a80fb01f40068b3f250621f4465822914965024090407d80fa2cfc098801516ce00342648b730b42007419482230133447c58e407d86ca4f2200ac00d01ae02645b0807d009614540808103167e00545b980d924522c746b68b2e802b00542638a8c8207035c00a83a71519040628a80d7002a2a3437786e3163a2dcc06c83a7167d0366194805681af2dd403e804b0f56005454682291496087c0068545119e21fc67b8b3f045603cc1d14099802a1314546407d802a2a34094815123d1005600a807d2d3e2cfa043cb1d025e2dca03ec07d16e600345f6407d802a0034aeb8b3f0f7201f45258067265a257c58e9107161101f600a95d7167e00342d0805327ba53ac0c44015809601f45ba8087167e005458e83270a36015a00ac09916e6130c03e8b75009600340438b3f19ee21dc47f887510d621f44068b6129d6005204cc07d16ea012c0068087167e33dc43e88cb12c1021e03e8b750096021c5b084c316e62584461886b118e242442e87ab01322c74402939a813304048aa4087809601f45ba851b041e0fac08788c7118a20048d0829d165e012c087807d16ea083c4568373163a0504129816916e60ea40338a4a80fb012c03e80872a8a2cfa043c08709862d82043c00d2cd648b41938b2f29d62c7203ecb730096003498d807d0a2a043c34488c7118a233c40091a110fe)))) (q (q (ReplayFast.packedGroup 6 0xc60d992ec8043008400582730022164494e84bb0c5600c446d80370b2218540ff8977006900de32e8678806b09344f2403191b6182c010862b0df6016c62e85ca804357cc37d401f806e00140728035009a011c1348021003a007c00380050062586c580861d11b608a40f694c71c6a3df401d85850462091441080550aae173ca7085c303064e9410188471f7e097c1c582bb016e2d0437a827b167632448aa94eb020a2c8cacd8279009627bc0bc805908b22a6c38e871f0fd1016609e813f0fa901560188035000a011c2d582690042007400f800711b656dc38483910cee19f40a18157108d011e010801f000e0014018961b006a4ccc46d822903da333c64c804d298e38d40e08d1f2672172438483910e22130426183c70e562ce48fa80aa806300d4002801f011a16a483b82250062333c0fa8021003a1ed402588db000e1c241c881c90cee1cac1f7939d0e3100c600280072be650cc12f929d2c1a1bbc018800f06a900c601a804d253a12d4a1986ef04d208a400f80050b5241dc112800717860c0c018862f296900d60038005006a09ccaf980bf105e011c07f8274808f001401a82732be602fc003960d24b250cc12f8229003e07b4010801d1c62527c13a88bd02ce00fc11f8db4806b0014635401fa6b21e1c9da822d26fe58bc002802126663d9407383592d3e08e4309803504d609d4af9821d108e5a7416e93ac80273c74076400580260014114801f14e6008400e818321fe01644638a81168224242e085a31622011ca7584d2808f007c02a827700420074002804b045229cc009805915022d0487f88c71212230c43581830b82168c58880690f2e2bf402380c880d317040ef902716761dfca75915516460b24535405980420074009805504ee007c11492e31186469c26980591a3e1e5ca75909f0406011c128812c80b308a400992e309a6231c484885d1002008400e8005003e29cc9d9812106ca01dc01b82bb03862c2ca75813515f1004e034801280ab004c034801301c64a140028229003e29cc010801d0096016468f820312f643fc30f88cf10fe01c4aba805480e308a400f80590026038c9428d1f12f6011e002804b003e008400e822904060aec5918179168229cc023807721fe230c4358d1f0be6004c93a84d309aa455416482d300e20d041a483650e3e1ddc291871880e308a426a847909a6056c87f88c30716033414a82790fae05840b196bf0776043cac495090c0a35fa02cc01f000a08a4539801301c64a140238021003a060c0258735024201dc03e94a1118e230c467890910d621fc02c82bb133e2d049a381df0e024c442be8b3b0efe1b343678b1112f6455459182c909aa05e41a484790bb2425a02cc18315fa2c2c1ce8969038625ec57c4047804200740c18229008e048403b94a100b2297c58540598c3e0aec6998b40808f080c30f8f291a66011a02acb31251a2d02018c94f1219007eaa28013800a0084009822d26b20eacb1793812cae1e941b2801f003a012c02a9149164a33d446288ff2342230c43588cb0a360854066838712d654040a3871d02f20a7467e808d00de474401880ef01c2025c05687df0fae446c0748ce517960c340384055842a008400e8b0d06762dda00fc00500960854010800d002658bc1b293590f121e94116965727020eac11482390a32150c46488f3003e09cc13a825100aa2ccc5488b77258e46dc04693ef1641015610a85fb025611343c08d32803f14642dc8fdb011a4b1c5998afb166217ec30f90b08027007c11c8037028600140258021001a08a453985fb00261e0430f812b06da2bf2009c0210452050c002804b19ea2324479897f001a29cc3248d330b72004c02a401f800a007c0998059045229cc04e809f16a2146460d8abf0c3e3f0c3cb8b0c813f00141148a73003e04cc02c809d0042184c04f8f2915b9027e1148a790f2e040c7f5409d8096146c1b6815c80b300844bf822914e6184c1478543119223cc9f2864a803f008400e801f000a08a45398059161a2d0c548861f17da361ca9c863916ee3f0c1f785b90dca06a46f64059800a012c2fd851b06a22cd200fc02102221e5c0028229003a012c06e80d32a9e2cd2002c229003e00cc010969f1c9e236c15b809f013a0014091805900ee54ac80c4059803e5a7c11480331c9e0adc04f809d0246236c00281251f8637cc05e851700b213e2092c09d013e26dc2ed8a0108ba097c0ac41238042007411480330222037422e880f271617ec9e840dd82463f0a002c09d013e0374010801d045200cc0e686bb027605544db8fc3000a0444091c5fb1be5001611480331c9e067401080bd00ee2a045448a7d1bde3bd436e925f000902f61148d1f004200741d780370382004c57e85b91e3d0016066800507ba1fd43fc901d0fb6207ca2c8c471f4609a47ae401fad3e00cc1128021003a007c06e809f013a04dc05e88db028608e428b85fb20d21aec0de815523921a0c82640bd826e008400e80331fd602f406987451669034e2fd840d157e2d0a05ec033026e048c7f5401fad3e00cc1148d7d03a602f41b283752b62007c010801d028608e410d8c4102561c74591401f8042007411491652416086c794812100d2361c2fd841a80274ed403480210026050c0068157003d025617882f7197d007e9da8013012a) (q (ReplayFast.packedGroup 6 0x8e40038041002a012c09e80b90a3208542e08d33240a435c30f807d00521c1c0b4808682d7007c139802100be41c4371929d18d5007e010801e82d300840ab4163804215da0b0d19b01a200120aec71d071621ac46a82972625056e02f8c6a82b3017c045415780be4dca0aac38b0162201a024c049014d05261bd805c80330064682414580324e5a021c8db008500de00c80368287236c0a440db8032036a027c019009d04fe00c8168804f236c013402d803200b209ec01902fd04de00c8f6a826b236c0e441338032454203ac8db00e904b600c8784824f236c170412591b6307a091c01915c5047e00c84b8823300641ae4113803228ca088c019262d043e00c91c6820b006452c41038032505207fc019140903ee00c8d7081e3006491c40ed8032488a074c01922f5039e00c8d2481cb00645f440e3803248ea070c01922fd037e46d891881bb236c35640d38032375a066c8db0e55032e46d81928193006494940c7803256ba061c8db13c902fe00c8f72817b236c4da40b3803224ea056c019149d02ae00c8a2e814f006451f409f8032293204ec0191479021e00c8a3880fb006452140798c5658f202ec019014d00f600c803c807f00849eb40059bc200fc6c58e0f000a08e42088e170042111a01fc07d04ea383c02e8079007e100c706403f807e383c0028f8e80bb017470b407d8016017c707407984723782039c43d006101a601093cc80bf0014223401f8aba021a00dc5f501bd006600f80050031005e00d805f002e420a02fd08d0042420c223801f1fe9005e00083bf002d0176010800500bd016601092ba80ab002c02a4057887a009202ac02120f101460598b36808b047c03c40419b2201041ee800b1d6d0106743804101ca0112020c0411cba161c089805d048e207c434805100aa3adc80183d706623a74182818a808b36440208e5d0b0e044c02e8247103e23b41ec8e9d008a0a2c03e4045808239742c3811300ba3aec123882111120f6474e80450156207c4768819104a0144379832900ae59d475c80591ca233ec0348eb31cc643cc94e873500320274262892c80b3010472e83d91d3a30fc8a78eb3232e01cc4904045815636440208e5d00ba3aec2c38113048e207c4348055065e0c1402883d91d3a50cc73183071cf60ccc80186f310e259d402b8eb9013e3a4c1738e51091a30fc02c8044815701540208e5d0b0e044c1ca8247103e21a4197830500a236441ec81db1d39027e1b2874102d50146a17805100aa031426184b5098e2a1c2ce805d809a536202cceb309224a02028d42f008239742c38113048e206445280c5094e12d4a6c8eb30082013402b8ebb0b3a01745d893e91ca20b9c73d4041a9b2013475d80411b22014475983d91d3a016c9f640418082013475d40418b1a01046c883d91d3a16a45f1896703e901067318d9100aa3a1c0208e51295239ec2c680511d660f6474e85a904f9014674380411ca2160c5b486f3015501066c8804d1d7601042ce84871d6a0144b82404184d2013475d85831b22010444388ed07b23a7410586f327c60162020c6fb009a3aec2c18d91005e163402a83b907b23a742d4820b0e221c2400c80e5013e0bc46ba8040813f465c49096110bce127c62485d7150d015604f80550de63644a6c80ab84165c1204fc06500aa3a1c75d90031cba161c0898247103e23b440c882506561bcc0af8d9102ce39440348e630b5602741388eb8813b00640078e5d0be6017407e81cf05ce54440be8e7a80d3002c75d936704ae16542a78e9d04e259d475c8cfb09063acc2ce8eb5130a50ac24f85fb16c1017675c8e930e82044c72e824b103a239461d8ea70b0e207c47690f31d6620843fd881901d2236c00c80fd000e1244b418e7b0ec605b47288e67001e03ec5548089004d01560af8d9100aa3a1c0b38e5129b239742c3804d1d762b9c40f88ed00ba1c4438480691cf601f46e6970480fb3aec759859d0af501a60268ebb15ce207c4768587005e19c49f1869f08f2121c2ce87351d6a03ec034800b039e1a7474987411d71017672e804d1d762b9c40f88ed0b0e017473d82fb27c611e4243859d1d6a03ec0e780698272003c00c405d9cba013475d8ae7103e23b41738e93288e3ad4243854a80ab01546c88e8702ce3944a6c8ebb00ba057c02a8d911d0e059c72894d901ca0bc40058269003201a4038814522a101c6005802280d30bc4020970b09a90106178804080bb3a1c24a8eb304d2398c458805985d639ea02acd911d0e059c17b8e50808f00843094043983e313a01bd34f024d00d6005924880630084331402581e2008601088db008e18ac01a865b0cba00dc305860913ee010c0128031099608cc06581510c6616ec94487271c0a47d402e82fc808700d401b865b11b627dc01284d4806f011c01a865d0c56008402a87790872031c02c8a75006e1e4437d82670f46484a01bc0710042011c02a862b0872080401a8a7500d2016406380c30cb6236c01b83930b22163ca56804280e3011c01a8a7500b218ac01080550872031c3bc86fb04ce5384ac486e5006d01a602c8047006a1974315802100aa10e432d88db0232134c37d85b708be4e7c54f4059808e18ac01080550872030c06388db29e22fe202ac5e329c21852023c43d006900ee2cb83dd215100d6010800b18d5) (ReplayFast.packedGroup 6 0xcc0e691d7008a04da007c017001e008400f80fd0116127c76b8023039e0b9c1359511027203d401288bd2dfd009624f8aa923b20aa41b9802e8047000404580fd000e005c007802301a6009407c8c870112009a012c04d05f5008eb8594468043000400f804d023e163413482f105d6008c01087110e121724005808b0266001c087807f10350086000804d004609a4105864d0002022c34c81328023000402f400b800200f2001c0ad013a0da40534001810600040058163008e00d400180310df6000c00880010c5a002c0218025004208e4040826e80070004023800b02c6008402b8003261a156cb1f8dde8063005c68f4003804a002c2118dec800300c400886fb00060094000800b004200e4a1995f30ade4a7403b907900b24554176901f27ca377c2ad86f9166a2f4c3a095388073000c0058dec80631bec001802500160dc2001c055004200c414c802100621e8400580790022005c029824d00d2347c00180c30eb60f9411c4031801601e400880170226001c02787a50a8a230c45d889900a6040c126805900d20f840188d1f0406000c19680c325fe37741f9806c8063002c37d80252cf2078a017c1cf0bae038405d40018016008401886fb007200048368e431d8a018c220802f00b616d41e988671cae009425d803f21ca59e4866840121d61aec1d080a30a6243bc7a084d702ce05ba000c0390df600c40058001010a020c6c64085acf2009201cc00b004200e4018808d076a43741df844080731044018c6fb0472002c010863b1bda0044018901d00ae59e401c8415200a0fb473a408380720042040d67903c616ac2c681fc80fb146c92a88c511fe4684461886b119e1eac1c396e319fa05e4b34871d2a02023c3a486710fa205543eb80af02a501ee03e836506fa01ec1d9808280f701f41bb837d002a1ae4093807b003a020406380bf03ca0514261802b13660562040c07d00f61ae400a812706fa00cc1b2935f028a539402f80e9008101f635c8015132501e601087e280ef008403c406b802e01da029c01703d900d69a18034809f00843304035804200d2023c02117e9010e01095a2807f08040ca403b80ce12ca015c0c51801005e0298021007e011c0219687006209cc12e825b04ea01ac0158017253a59e426285350f41005e0038043008e09d4126803f00a600c4010827304ba096c03590350566013c0158017004e02f48fe91b9279a00d4b4393d900fa132c7dc842d08d2028401d407d809609d4126956300fa020470d81a507de3904073919d1c2502061728383020e0a0c2328a6080fb124424e810705ca32fa015cb8b01be040472b92d7079d005e0218007206a0acc0448281008e09cc12d804f04ea014c03580212d0e4f641f78383000a005c1ed802b253a131429a89fd047100ae143802b002e0014010863b175a3a3c837857501a20c6a029c043000e0364029803f0086011cab1827304ba096c2f4804f00fa4a744338e57098a037c0258d1b019200b406385c10da653ec396407d808e056a01fc043008e001c01f84c7019609cc263929d1bf901ce31880dc8087011c13a804327b200741d380f1239e1e949e4807300fa012c10a8cf50a3623148d0965705e2033a03ed69f0087011c0698021008609d40358273067250cc64282388087011c13a804701a600849e695a3000e4aec9eb807304e6010c1b2947505e20e0c1729433029a4dbc0ba91fd255639b42b0814b02a22aa4040946d010a03fc04380b700f9010e023827301a600849e695a3000e4aec039809b07de2bcca19824d008e32fc04a814d0085026e002804707ba005a039c20d04560054023800701a64aec08c81030f62151446191a704e609449e695a304ea088c0f981ef00e651d48f8943304ee2aa421c809b010e289c03e409b808e0054003822b01a64aec111807303de568c13a91f115520b941c18365010b005408c81030f62012c0428b0705ba026a042c17b031901ce02391b9041a08ac00a800701a64aec08c81030f621514461827500d64f34ad18223009609cc0b981f103de01cc95682fd06be50cc4e683d50982005c002808501a20f6c7474085810e0274056810502b901ce106822b002a011c00380d32576046408187b10a8a230c435827500d6088c025817305920bb403983d5050e05848cd819f013a4f0405640738456034c0238015279a568c003827303e607bc579836128662aa421c807301a5011e0038085008e036681a82b2808f011c8e787a5074e08ac005805301e25a7cb2b804b042a146c67a88c52342036407b80cf823a59a4067813b1a35033e0bc83870a3611848a380cf010d0476162809c81ef4f241b2822b02120bc40d681770e5d03668e787892792053c19182e72d010216023822b2cae0212065c0c502ad0216023822b000e021400781710ede10a408e8026810b011c5f88007010a09a45fc82b501b102160239681009a0bfc0238bf104562fe400596750d41011e00580530b72001c0698047025a044415a8277005a0944134825b009a013c8fe808523b20bfc180843f09fe0e4418180c906ca07840538b23167a4aa4595886c810b011c005812d01a6001c15a825b04d2050a027c00f0252175c04280f7019604940cd4047801640d40694029809e2ce200ac047004217cc019816b188600f402f81b500ba))) (q (ReplayFast.packedGroup 6 0x6c08687df00810016001970b06ca575c02587c30de60004a9a9545013a02b438e963b12d615f400e800100761c74095851b02f202ac3da8cf524f658ec46188c510d646841a29313053a1944037810d0fc10006006801d0006001caa2800115222ddc3da80108003000c00e800f000e0004b4f804b09aa004c23c808100120e8c04a808903de09dc237826900e2021c0058067000a36ac1b585c11661002600180072d3e012c1b283730012007428d801514fa015453f4015803a146c0278b0f132a011a003c003003a5a7c02595452e160d941b9800716661ed40bc89a916a1002ea808a7e800f000c000970b0026002c1348037000e022a005c0032e160bcc1b987c3239609ccafa8e190015004e00e87a90025002e015843d18d50006000801f04e9000600e800306fa002c3da8a9100022ddc008c12f002602045904001803a1ed4000400b80ca000c00e87a90022002c1b9800f05fe0b241bd804b00c60d94004821504ea16e401e912d046a4104587899501d601f2005c01d09a6024415e800a802300743d48000801300744df8b3100a62a3a000c06500060eac0f981f1001e005407980030022007400782ff0f8609d41358009000238640118007057a017402d40158dca0074009808e80230e54001c003001b005c005400380220054001800d008a00bc00e8183001e063c02685b9043a00840168033007e1b4c896816500d62ad2010c0310072015c03c820100ea0604146400d809201a2001c015002217242e78709004201140188007001a04d4339802d0282010c0228c75014e000c9d94015803a00540768d1f004a00bc0228031057e024c0488b3b111a01b2012c015002216e468f80ed003a060c0099499012618740364015802216e400e85c90b9e1c243888015008a00c40038035001a04d433980cd13d603947e1802d004e06ec15f87a902822c8c59e8185003a43fc44888c307761f5c0468050802b00443888709009a003c2dc811b002a0034014803700b21bdc13482fe802b044c00e861f0c710046139806100e20214128801d002a0044098843d00b201dc012807300f5009602f802480f700440898061010a003c1398251003a01ec010802d008a010c0a090ff18ea231c053885d27660c3c035c365030d00460308085002a00740058027002238c2030c01d00fe002a006c0830019008603d8020804701841ec806a801b008c00640298052003204ad251001900ae015800c806f00dc0064093a61a0032048d1070019023e983800c8013002476a408d98020032045d353001902267f4800c810f386c0064085aac60032018c2910061020e8b1800c81034d14006407f852202fa03cd33d001901de934800c80eb0304006407184ba0032035c0091b6501a60048f4e80c300247a9405b8566003202cc6370019015e12c800c804f005c0134009801e0904004806505fd010605880b5012d009e035804480470264372807522d5007e02680688013090413a804d048201a400782e900123474979800b0292001c2d582510062096402f85cf0e1204d4339838303a2001c128803104b2017c09a8ca9014a2bd40134009802a007c02b802304823a941d9800b002201040dc80d10011015e0089186804b044c0124033803a0114017802d007e1704209402582420072011c0112b21007e11c800a80272cac02b400d80262bf4006837300262bf4b85801e80270e54030400d801a29ec5f88afb001a004c53d837f1286012c1b2801d010e05e43da89a915fd0036006954516190036011822707560032011c04b15f600741b5898f00a6021a00fd54500272c34006c087161600cc02c800d0026008c5f680248027016457e800d0066087c5f68a830a2e17ec06b8c7f0df2004a006c0590066003410f801f2b9e233c43f833915fa491c60a401f804a04a411190e3223e007a02cd69f001900ce006969f00610036006803300150036006800a808f0dac029400d8472024c0a3805b001a0afc02c815f15fa0474456804680b3005c02c405b803a024c02d80d680d3003c181403b843e086c055402181c6459401d8d86801f0084008800e804309d4005801705e20bdc005806904e60084038843d269e00c2034c269002a0bc408f800b021201dcb85944700d101de00e8031008a1ed4ab1802d02820eb483f806b80ce0392034c01101f9018e10a8a7f10de1512030c0310015017e00e802d005e3d2c022405382f21ea428d805280bb0cdc03a405b87ba035202cc0ab00ba02e4008804080a7014c085896c80af0af430f883f11ee245499a864e80ab495446288ff2342230c435821f0f6a1c74b3496e3053a540467e836b225e474404880ef19ca0b2c41c88370ff623b408a86a3009f013c8db4053a4aa23148d0821f00fa043414e404f8da60e2492a88c511fe231c484885d1002230c3da832b27124e44a8980a90b4619c407780610b7a3484416882b0ff623b442881170d4a0b3c0df96e28093082c7ff4029a4d2046a000c001005100de0008036808f000406d400d8002003200ec00100390116000806a805b00040164043800204da01fc001009100f600096748073000408840358002043a019c001193900c600080d2805f000406440278002031a012c001170d008e0008a98803f00045be400f8016000400f804d002e003c09181cb027e) (q (ReplayFast.packedGroup 1 0x187c1c580ab013e00ec3da80b32d3e5514456804b015a027407d89610a361c740bc896b1052230c462812b11aa49ec2fc91a10d961b3c37a829d11a2) (ReplayFast.packedGroup 0 0x68003003a000400280190102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41662 : (runProg 6 (evenMask 217) (s41662,get4 s41662 0) p41662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [30] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [30] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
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
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h40 h48 h68 h84 h86 h88 h90 h92 h100 h102 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s41662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R (R Z7539 u40 40) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R Z4592 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u34 Z1929 34),(R Z5988 u68 68),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R Z2776 u22 22),(R (R Z6823 u68 68) u92 92),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3620,(R Z7714 u40 40),(R u65 Z232 65)⟩,⟨Z1063,(R (R Z4941 u22 22) u86 86),Z1063,Z1063⟩,⟨(R u34 Z2144 34),Z6182,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u113 Z2947 113),(R Z6971 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1339 90),(R (R Z5319 u22 22) u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2348,(R Z6458 u92 92),Z2348,Z2348⟩,⟨(R Z3096 u44 44),(R (R Z7111 u40 40) u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),Z4160,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u90 Z1545 90),Z5443,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2548 49),(R Z6714 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3238 63),Z7261,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R Z7566 u88 88),(R u65 Z29 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4692,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6026 u68 68),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u63 Z2821 63),(R Z6855 u68 68),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3686,(R Z7781 u40 40),(R Z294 u86 86)⟩,⟨Z1151,Z5007,Z1151,Z1151⟩,⟨(R u108 Z2178 108),Z6232,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2988 u26 26),Z7005,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),Z3880,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1389 u92 92),(R (R Z5351 u22 22) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2368,Z6510,Z2368,Z2368⟩,⟨Z3149,Z7144,Z3149,Z3149⟩⟩,⟨⟨Z677,(R (R Z4270 u22 22) u86 86),Z677,Z677⟩,⟨Z1631,Z5636,Z1631,Z1631⟩,⟨(R u49 Z2610 49),(R (R Z6736 u68 68) u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3261 127),(R (R Z7313 u40 40) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3543,(R Z7642 u92 92),(R u65 Z69 65)⟩,⟨Z864,(R (R (R Z4790 u22 22) u86 86) u102 102),Z864,Z864⟩,⟨(R (R Z2079 u100 100) u102 102),Z6094,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2866,(R Z6880 u68 68),Z2866,Z2866⟩⟩,⟨⟨(R u79 Z340 79),Z3756,Z7805,(R u79 Z340 79)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5056,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2241,Z6334,Z2241,Z2241⟩,⟨Z3008,Z7032,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z518 15),Z3992,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1468,(R (R Z5371 u22 22) u86 86),Z1468,Z1468⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6588,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3195,Z7170,Z3195,Z3195⟩⟩,⟨⟨Z708,(R (R Z4306 u22 22) u86 86),Z708,Z708⟩,⟨(R u36 Z1772 36),(R Z5797 u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2664 36),(R Z6762 u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨(R u127 Z3295 127),Z7458,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z152,Z3578,(R (R Z7672 u40 40) u92 92),Z152⟩,⟨(R u84 Z952 84),Z4858,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2115,Z6126,Z2115,Z2115⟩,⟨(R Z2907 u88 88),Z6923,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3797,Z7838,(R (R Z400 u68 68) u88 88)⟩,⟨Z1280,Z5126,Z1280,Z1280⟩,⟨(R Z2318 u47 47),(R Z6380 u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3049 127),(R Z7070 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z568,Z4080,Z568,Z568⟩,⟨Z1497,(R (R Z5400 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2531 113),(R Z6638 u40 40),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3217,Z7218,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z727 15),Z4428,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R Z5954 u68 68),Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R (R Z6795 u68 68) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3375,(R (R Z7504 u88 88) u92 92),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R (R Z7546 u40 40) u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z755 79),(R Z4616 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1933,(R Z5998 u68 68),Z1933,Z1933⟩,⟨Z2781,(R (R Z6828 u68 68) u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z239 65),Z3639,Z7719,(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),(R (R Z4946 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u34 Z2154 34),Z6200,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u113 Z2956 113),(R Z6978 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,⟨Z1345,(R (R Z5324 u22 22) u86 86),Z1345,Z1345⟩,⟨(R u48 Z2352 48),(R (R Z6466 u40 40) u92 92),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u108 Z3105 108),Z7119,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4180,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5462,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),(R (R Z6719 u68 68) u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3249 127),Z7266,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,Z7609,(R u1 Z36 1)⟩,⟨(R u79 Z789 79),Z4728,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2009,Z6034,Z2009,Z2009⟩,⟨(R u127 Z2837 127),(R Z6860 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3703,Z7791,(R (R Z298 u86 86) u102 102)⟩,⟨Z1167,(R Z5023 u102 102),Z1167,Z1167⟩,⟨Z2203,(R Z6246 u92 92),Z2203,Z2203⟩,⟨Z2992,Z7010,Z2992,Z2992⟩⟩,⟨⟨(R u90 Z497 90),Z3884,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1401,(R (R Z5356 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2393,Z6524,Z2393,Z2393⟩,⟨(R u127 Z3154 127),Z7150,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z691,(R (R Z4282 u22 22) u86 86),Z691,Z691⟩,⟨(R Z1656 u88 88),(R Z5718 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2623 113),(R Z6744 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3266 63),(R Z7379 u40 40),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3548,(R Z7656 u92 92),(R u1 Z91 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4794 u22 22) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2083,Z6104,Z2083,Z2083⟩,⟨(R Z2880 u40 40),(R Z6889 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3761,Z7813,(R u79 Z346 79)⟩,⟨Z1235,(R (R Z5077 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u108 Z2284 108),Z6346,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3012,(R Z7039 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z531 15),Z4028,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1473,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1473,Z1473⟩,⟨(R u49 Z2510 49),Z6594,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3200,Z7194,Z3200,Z3200⟩⟩,⟨⟨Z713,(R (R Z4312 u22 22) u86 86),Z713,Z713⟩,⟨Z1808,(R Z5802 u102 102),Z1808,Z1808⟩,⟨(R u84 Z2682 84),(R Z6770 u68 68),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3317,Z7464,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3585,(R Z7683 u92 92),(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),Z4888,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2122,Z6140,Z2122,Z2122⟩,⟨(R Z2911 u88 88),(R (R Z6947 u88 88) u92 92),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3816,Z7842,(R (R Z405 u68 68) u88 88)⟩,⟨(R u90 Z1321 90),(R Z5158 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2328,(R Z6392 u88 88),Z2328,Z2328⟩,⟨(R u127 Z3057 127),Z7081,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4104,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1504,(R (R Z5406 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6664,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3221,(R (R Z7231 u40 40) u92 92),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z735 15),Z4448,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,(R Z5962 u68 68),Z1885,Z1885⟩,⟨(R u113 Z2739 113),(R (R Z6800 u68 68) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3392,(R (R Z7509 u88 88) u92 92),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R (R Z7551 u40 40) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z4632,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u34 Z1943 34),(R Z6006 u68 68),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6833 u68 68),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z258,Z3656,Z7770,Z258⟩,⟨Z1129,(R (R Z4951 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u108 Z2163 108),Z6210,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2966,Z6984,Z2966,Z2966⟩⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,⟨Z1363,(R (R Z5341 u22 22) u86 86),Z1363,Z1363⟩,⟨(R u48 Z2359 48),(R Z6482 u92 92),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u108 Z3114 108),Z7124,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4254 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5492,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2574 113),(R (R Z6724 u40 40) u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3253 127),Z7271,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,Z7621,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4736,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2024,Z6058,Z2024,Z2024⟩,⟨(R u127 Z2847 127),(R (R Z6866 u40 40) u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3716,Z7795,(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),Z5030,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6290,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u90 Z2998 90),Z7015,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z3910 u22 22) u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5361 u22 22) u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6532,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3165 127),(R Z7156 u40 40),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z696,(R (R Z4288 u22 22) u86 86),Z696,Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5730,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6749 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7407 u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3555,(R (R Z7660 u40 40) u92 92),(R u1 Z104 1)⟩,⟨Z917,Z4806,Z917,Z917⟩,⟨Z2096,Z6112,Z2096,Z2096⟩,⟨(R Z2885 u40 40),(R Z6894 u40 40),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z365,Z3765,Z7817,Z365⟩,⟨(R u90 Z1262 90),(R (R Z5082 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6358 u88 88),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u63 Z3024 63),Z7045,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4048,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1482,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1482,Z1482⟩,⟨(R u49 Z2518 49),Z6608,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3209,(R Z7204 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z717,(R Z4336 u102 102),Z717,Z717⟩,⟨(R Z1814 u100 100),(R Z5815 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u84 Z2691 84),(R Z6780 u68 68),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3323,(R Z7470 u40 40),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3602,(R Z7698 u40 40),(R u1 Z201 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R Z4905 u22 22) u86 86),(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,⟨Z2131,Z6156,Z2131,Z2131⟩,⟨(R u49 Z2921 49),(R (R Z6952 u40 40) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3828,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1331 90),Z5167,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2339,(R Z6402 u92 92),Z2339,Z2339⟩,⟨Z3068,(R Z7089 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4125 u22 22) u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5411 u22 22) u86 86),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2540 113),Z6696,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3225,Z7240,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z743 79),Z4468,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,(R Z5970 u68 68),Z1911,Z1911⟩,⟨Z2750,(R (R Z6805 u68 68) u88 88),Z2750,Z2750⟩,⟨Z3399,(R (R Z7515 u40 40) u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z7562 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),Z4664,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1990,(R Z6018 u68 68),Z1990,Z1990⟩,⟨Z2806,(R Z6848 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R Z272 u22 22),Z3680,Z7775,(R Z272 u22 22)⟩,⟨Z1135,Z4963,Z1135,Z1135⟩,⟨Z2169,Z6224,Z2169,Z2169⟩,⟨Z2979,Z6990,Z2979,Z2979⟩⟩,⟨⟨(R Z485 u26 26),Z3874,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1381,(R (R Z5346 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u48 Z2363 48),(R Z6490 u92 92),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3126 63),(R Z7138 u40 40),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4264 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1623,Z5597,Z1623,Z1623⟩,⟨(R u49 Z2597 49),(R Z6729 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3257 127),Z7282,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3524,(R (R Z7636 u40 40) u92 92),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4784 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2029,Z6078,Z2029,Z2029⟩,⟨Z2855,(R Z6872 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z3724,(R Z7800 u40 40),(R u79 Z328 79)⟩,⟨Z1190,Z5041,Z1190,Z1190⟩,⟨(R u108 Z2219 108),Z6306,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u90 Z3004 90),(R Z7020 u40 40),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z507,Z3980,Z507,Z507⟩,⟨Z1453,(R (R Z5366 u22 22) u86 86),Z1453,Z1453⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6574 u40 40),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3184,Z7161,Z3184,Z3184⟩⟩,⟨⟨Z704,(R (R Z4301 u22 22) u86 86),Z704,Z704⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5750,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2647,(R Z6756 u68 68),Z2647,Z2647⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7432 u92 92),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3561,(R (R Z7667 u40 40) u92 92),(R u65 Z129 65)⟩,⟨(R u84 Z948 84),Z4832,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2108 u33 33),Z6120,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2896,Z6908,Z2896,Z2896⟩⟩,⟨⟨(R Z378 u40 40),Z3773,(R Z7828 u40 40),(R Z378 u40 40)⟩,⟨(R u90 Z1268 90),(R (R Z5087 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2300,(R Z6372 u88 88),Z2300,Z2300⟩,⟨(R u63 Z3035 63),Z7052,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4060 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1493,(R (R Z5395 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6620,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3213,(R Z7209 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z721,Z4360,Z721,Z721⟩,⟨(R u36 (R u34 Z1822 34) 36),Z5846,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R u49 Z2707 49),(R Z6790 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3328,(R (R Z7494 u40 40) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3616,(R Z7705 u40 40),(R u65 Z221 65)⟩,⟨Z1037,Z4920,Z1037,Z1037⟩,⟨Z2136,Z6168,Z2136,Z2136⟩,⟨(R u49 Z2932 49),Z6962,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3832,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z5314 u22 22) u86 86),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2343,Z6438,Z2343,Z2343⟩,⟨Z3086,Z7103,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),Z4140,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,Z5432,Z1536,Z1536⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6708,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3229,Z7247,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z747 79),Z4508,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1919 u102 102),(R Z5980 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2764,(R (R Z6818 u68 68) u92 92),Z2764,Z2764⟩,⟨Z3417,(R Z7521 u88 88),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R Z7542 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R Z4593 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u34 Z1930 34),(R Z5994 u68 68),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R Z2777 u22 22),(R (R Z6825 u68 68) u92 92),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3632,(R Z7715 u40 40),(R u65 Z233 65)⟩,⟨Z1064,(R (R (R Z4943 u22 22) u86 86) u102 102),Z1064,Z1064⟩,⟨(R u34 Z2145 34),(R Z6186 u92 92),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u113 Z2952 113),(R Z6973 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3849,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u90 Z1340 90) u92 92),(R (R Z5320 u22 22) u86 86),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u48 Z2349 48),(R Z6460 u92 92),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3097 u44 44),(R Z7114 u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z633 15),Z4168,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1550 u86 86),Z5453,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6715 u68 68),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 Z3241 63),Z7263,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R Z7569 u92 92),(R u65 Z30 65)⟩,⟨(R u79 Z785 79),Z4704,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2004,(R Z6028 u68 68),Z2004,Z2004⟩,⟨(R u63 Z2824 63),(R (R Z6856 u40 40) u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3688,Z7783,(R Z295 u102 102)⟩,⟨Z1153,Z5009,Z1153,Z1153⟩,⟨Z2181,Z6234,Z2181,Z2181⟩,⟨(R Z2989 u26 26),Z7006,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z492,Z3881,Z492,Z492⟩,⟨(R Z1390 u92 92),(R (R Z5352 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2380,Z6518,Z2380,Z2380⟩,⟨(R u127 Z3151 127),(R Z7145 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z688,(R (R Z4272 u22 22) u86 86),Z688,Z688⟩,⟨(R (R Z1653 u88 88) u92 92),Z5700,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2619,(R Z6737 u68 68),Z2619,Z2619⟩,⟨(R u127 Z3263 127),(R Z7318 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3545,(R Z7652 u92 92),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4791 u22 22) u86 86),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6096,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2870,(R Z6881 u68 68),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z341 79),Z3758,Z7806,(R u79 Z341 79)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z5073 u22 22) u86 86),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u108 Z2271 108),Z6338,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u90 Z3009 90),Z7033,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4000,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1469,(R (R Z5372 u22 22) u86 86),Z1469,Z1469⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6590,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3196,Z7171,Z3196,Z3196⟩⟩,⟨⟨Z710,(R (R Z4308 u22 22) u86 86),Z710,Z710⟩,⟨(R u36 Z1773 36),(R Z5799 u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2669 u20 20),(R Z6763 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨(R u127 Z3297 127),Z7459,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3579,(R Z7674 u92 92),(R u36 Z154 36)⟩,⟨(R u84 Z953 84),(R Z4871 u102 102),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2116,Z6128,Z2116,Z2116⟩,⟨(R Z2908 u88 88),(R Z6925 u40 40),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z401 u68 68),Z3810,Z7839,(R Z401 u68 68)⟩,⟨Z1287,Z5137,Z1287,Z1287⟩,⟨(R Z2319 u47 47),(R Z6386 u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3050 127),Z7071,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z573,(R Z4086 u102 102),Z573,Z573⟩,⟨Z1499,(R (R Z5401 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R Z6641 u40 40),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3218,(R Z7227 u92 92),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z728 15),(R Z4436 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,(R Z5956 u68 68),Z1873,Z1873⟩,⟨(R u113 Z2732 113),(R (R Z6797 u68 68) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3376,(R (R (R Z7505 u40 40) u88 88) u92 92),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,(R (R Z7548 u40 40) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R Z4617 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1934,(R Z6000 u68 68),Z1934,Z1934⟩,⟨Z2790,(R Z6830 u68 68),Z2790,Z2790⟩⟩,⟨⟨Z244,Z3641,Z7728,Z244⟩,⟨(R Z1072 u86 86),(R (R Z4947 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2155,Z6202,Z2155,Z2155⟩,⟨(R u113 Z2958 113),(R Z6979 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z460,Z3861,Z460,Z460⟩,⟨Z1349,(R (R Z5325 u22 22) u86 86),Z1349,Z1349⟩,⟨Z2354,(R Z6470 u92 92),Z2354,Z2354⟩,⟨Z3108,Z7120,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z646 79),Z4184,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5463,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6720 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3250 127),Z7268,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,Z7610,(R u1 Z37 1)⟩,⟨(R u79 Z790 79),Z4732,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2010,Z6038,Z2010,Z2010⟩,⟨(R u127 Z2840 127),(R Z6861 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3704,Z7792,(R (R Z299 u86 86) u102 102)⟩,⟨Z1168,(R Z5024 u102 102),Z1168,Z1168⟩,⟨Z2204,Z6250,Z2204,Z2204⟩,⟨Z2994,Z7012,Z2994,Z2994⟩⟩,⟨⟨Z498,Z3885,Z498,Z498⟩,⟨Z1404,(R (R Z5357 u22 22) u86 86),Z1404,Z1404⟩,⟨(R (R Z2395 u102 102) u112 112),Z6526,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3162 127),Z7151,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,(R (R Z4284 u22 22) u86 86),Z693,Z693⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5719 u102 102),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2624 113),(R Z6745 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7399 u88 88) u92 92),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3550,(R Z7657 u92 92),(R u1 Z92 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4796 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2084,Z6106,Z2084,Z2084⟩,⟨(R Z2882 u40 40),Z6890,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z349,Z3762,Z7814,Z349⟩,⟨Z1248,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1248,Z1248⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z6350 u88 88),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3018,(R Z7041 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z539 79),Z4032,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1478,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1478,Z1478⟩,⟨(R u49 Z2511 49),Z6598,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3201,(R Z7195 u40 40),Z3201,Z3201⟩⟩,⟨⟨Z714,Z4320,Z714,Z714⟩,⟨Z1809,(R Z5808 u102 102),Z1809,Z1809⟩,⟨Z2684,(R Z6776 u68 68),Z2684,Z2684⟩,⟨Z3319,Z7465,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z194,Z3589,(R Z7684 u92 92),Z194⟩,⟨(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92),Z4897,(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1017 u68 68) 84) u88 88) u92 92)⟩,⟨Z2125,(R Z6144 u40 40),Z2125,Z2125⟩,⟨Z2912,(R Z6948 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z406,Z3817,Z7849,Z406⟩,⟨(R u90 Z1322 90),(R Z5160 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2329,(R Z6394 u88 88),Z2329,Z2329⟩,⟨(R u127 Z3061 127),(R (R Z7083 u88 88) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4112,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1510,(R (R Z5407 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2536 113),Z6670,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3222,(R Z7235 u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z736 15),Z4452,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1892 u33 33),(R Z5964 u68 68),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2743 113),(R (R Z6802 u68 68) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3394,(R (R Z7510 u88 88) u92 92),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z7553 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),Z4640,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1944,(R Z6008 u68 68),Z1944,Z1944⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6835 u68 68),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z262,Z3661,Z7772,Z262⟩,⟨Z1130,Z4953,Z1130,Z1130⟩,⟨(R u108 Z2165 108),Z6218,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2971,(R Z6985 u40 40),Z2971,Z2971⟩⟩,⟨⟨(R Z482 u26 26),Z3868,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1364,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1364,Z1364⟩,⟨(R u48 Z2360 48),(R Z6484 u92 92),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3119 u92 92),Z7125,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4256 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5506,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2576 113),(R Z6725 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3254 127),(R Z7274 u40 40),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,Z7628,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4740,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2025,Z6066,Z2025,Z2025⟩,⟨(R u127 Z2849 127),(R (R Z6867 u40 40) u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3718,Z7796,(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),Z5035,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6294 u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u90 Z3001 90),(R Z7016 u40 40),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z502 90),Z3922,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5362 u22 22) u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2399 u102 102),Z6569,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3166 127),(R Z7157 u40 40),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,(R (R Z4290 u22 22) u86 86),Z697,Z697⟩,⟨(R u36 (R u34 Z1723 34) 36),Z5735,(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨(R u113 Z2635 113),(R (R Z6750 u68 68) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3271 63),Z7415,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3557,(R Z7663 u92 92),(R u65 Z126 65)⟩,⟨Z935,Z4811,Z935,Z935⟩,⟨(R Z2104 u33 33),(R Z6114 u88 88),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2886,Z6899,Z2886,Z2886⟩⟩,⟨⟨(R Z375 u40 40),Z3767,(R Z7819 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1264 90),(R (R Z5083 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6360 u88 88),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u63 Z3025 63),(R Z7046 u40 40),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4052,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R (R Z5390 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6616,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3210,(R Z7206 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z718,Z4340,Z718,Z718⟩,⟨(R Z1815 u100 100),(R Z5816 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2694 u100 100),(R Z6784 u68 68),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3324,(R Z7471 u40 40),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3613,Z7699,(R u1 Z206 1)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92),Z4910,(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1021 u68 68) 84) u88 88) u92 92)⟩,⟨Z2133,Z6160,Z2133,Z2133⟩,⟨(R u49 Z2926 49),(R Z6955 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3829,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1332 90),Z5173,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2340,Z6406,Z2340,Z2340⟩,⟨Z3071,(R Z7091 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4126 u22 22) u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u90 Z1527 90),(R (R Z5415 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2541,Z6700,Z2541,Z2541⟩,⟨Z3226,(R Z7241 u40 40),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z744 79),Z4484,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,(R (R Z5974 u68 68) u88 88),Z1912,Z1912⟩,⟨Z2753,(R (R Z6806 u68 68) u92 92),Z2753,Z2753⟩,⟨Z3412,(R Z7518 u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z7563 u88 88),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4676,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z6020 u68 68),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u63 Z2811 63),(R (R Z6849 u40 40) u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3682,(R Z7778 u40 40),(R Z273 u22 22)⟩,⟨Z1136,Z4986,Z1136,Z1136⟩,⟨Z2172,Z6226,Z2172,Z2172⟩,⟨Z2982,Z6991,Z2982,Z2982⟩⟩,⟨⟨Z486,Z3875,Z486,Z486⟩,⟨Z1382,(R (R Z5347 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u48 Z2364 48),(R Z6492 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3127 63),Z7139,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,(R (R Z4266 u22 22) u86 86),Z669,Z669⟩,⟨Z1624,Z5601,Z1624,Z1624⟩,⟨(R u49 Z2598 49),(R Z6730 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3258 127),Z7288,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3525,(R Z7637 u92 92),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4786 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2066,Z6086,Z2066,Z2066⟩,⟨Z2859,(R Z6873 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z3733,(R Z7801 u40 40),(R u79 Z331 79)⟩,⟨Z1191,Z5042,Z1191,Z1191⟩,⟨(R u108 Z2223 108),Z6318,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3005,(R Z7021 u40 40),Z3005,Z3005⟩⟩,⟨⟨Z512,(R (R Z3985 u22 22) u86 86),Z512,Z512⟩,⟨Z1454,(R (R Z5367 u22 22) u86 86),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6578,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3186,Z7162,Z3186,Z3186⟩⟩,⟨⟨Z705,(R (R Z4302 u22 22) u86 86),Z705,Z705⟩,⟨Z1765,Z5751,Z1765,Z1765⟩,⟨(R u36 Z2653 36),(R (R Z6757 u40 40) u68 68),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨(R u127 Z3291 127),Z7436,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R (R Z7669 u40 40) u92 92),(R u65 Z130 65)⟩,⟨(R u84 Z949 84),Z4848,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2110,(R Z6122 u92 92),Z2110,Z2110⟩,⟨Z2897,Z6909,Z2897,Z2897⟩⟩,⟨⟨(R Z379 u40 40),Z3774,(R Z7829 u40 40),(R Z379 u40 40)⟩,⟨Z1273,Z5091,Z1273,Z1273⟩,⟨Z2313,(R (R Z6374 u40 40) u88 88),Z2313,Z2313⟩,⟨(R u63 Z3036 63),(R Z7056 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4064,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R (R Z5396 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6624,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3214,(R Z7211 u88 88),Z3214,Z3214⟩⟩,⟨⟨Z722,Z4364,Z722,Z722⟩,⟨(R u36 Z1828 36),Z5867,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2718 49),(R Z6791 u68 68),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3352,(R Z7497 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3617,Z7708,(R u65 Z225 65)⟩,⟨(R Z1045 u22 22),(R (R Z4937 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u34 Z2141 34),Z6174,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2940 113),(R Z6964 u40 40),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3842,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z5315 u22 22) u86 86),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2344,Z6440,Z2344,Z2344⟩,⟨(R Z3092 u44 44),(R Z7107 u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4144,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1538 90),(R Z5434 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2545 49),Z6710,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3233 63),Z7257,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4512,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1920 u102 102),(R (R Z5982 u68 68) u92 92),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2767,(R (R Z6820 u68 68) u92 92),Z2767,Z2767⟩,⟨Z3418,(R (R Z7532 u40 40) u88 88),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R Z7543 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),(R Z4604 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u34 Z1931 34),(R Z5996 u68 68),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R Z2778 u22 22),(R (R Z6826 u68 68) u92 92),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3635,(R Z7716 u40 40),(R u65 Z237 65)⟩,⟨Z1069,(R (R Z4944 u22 22) u86 86),Z1069,Z1069⟩,⟨Z2146,Z6190,Z2146,Z2146⟩,⟨(R u113 Z2953 113),(R Z6974 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3854,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R (R Z5321 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u48 Z2350 48),(R Z6462 u92 92),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3099,(R Z7115 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z634 15),Z4169,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5457,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z6717 u68 68) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7264,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,Z7599,(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4708,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2006,Z6030,Z2006,Z2006⟩,⟨(R u63 Z2826 63),(R Z6857 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3697,Z7785,(R (R Z296 u86 86) u102 102)⟩,⟨Z1154,Z5011,Z1154,Z1154⟩,⟨(R Z2187 u98 98),(R Z6238 u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2990 u26 26),Z7008,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),Z3882,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1392 u92 92),(R (R (R Z5354 u22 22) u86 86) u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2381,Z6520,Z2381,Z2381⟩,⟨(R u127 Z3152 127),Z7148,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z689,(R (R (R Z4277 u22 22) u86 86) u102 102),Z689,Z689⟩,⟨(R (R Z1654 u88 88) u92 92),Z5701,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2621 113),(R Z6740 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3264,(R Z7370 u40 40),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3546,(R (R Z7653 u40 40) u92 92),Z88⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4792 u22 22) u86 86),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6098,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2872,(R Z6882 u68 68),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z343 79),Z3759,Z7807,(R u79 Z343 79)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5075 u22 22) u86 86),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u108 Z2272 108),Z6340,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u90 Z3010 90),Z7034,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z524 15),Z4008,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1470,Z1470⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6592,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨Z3197,Z7172,Z3197,Z3197⟩⟩,⟨⟨Z711,(R (R Z4309 u22 22) u86 86),Z711,Z711⟩,⟨(R u36 Z1774 36),(R Z5800 u102 102),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2678,(R Z6764 u68 68),Z2678,Z2678⟩,⟨(R u127 Z3299 127),(R Z7461 u40 40),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3581,(R Z7677 u92 92),(R u36 Z156 36)⟩,⟨Z960,(R Z4875 u102 102),Z960,Z960⟩,⟨Z2119,Z6134,Z2119,Z2119⟩,⟨(R Z2909 u88 88),Z6938,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3813,Z7840,(R (R Z402 u68 68) u88 88)⟩,⟨(R u90 Z1319 90),(R Z5139 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2326,(R Z6388 u88 88),Z2326,Z2326⟩,⟨(R u127 Z3051 127),Z7074,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z576,(R Z4088 u102 102),Z576,Z576⟩,⟨Z1500,(R (R Z5402 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2533 113),(R Z6645 u40 40),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3219,(R Z7229 u92 92),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z731 15),Z4440,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1875,(R Z5958 u68 68),Z1875,Z1875⟩,⟨(R u113 Z2733 113),(R (R Z6798 u68 68) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3378,(R (R Z7506 u88 88) u92 92),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3456,(R (R Z7549 u40 40) u88 88),(R (R u1 Z18 1) u33 33)⟩,⟨Z758,(R Z4620 u102 102),Z758,Z758⟩,⟨(R u34 Z1941 34),(R (R Z6002 u40 40) u68 68),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R Z2800 u102 102),(R Z6831 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z247,Z3652,Z7730,Z247⟩,⟨(R Z1074 u86 86),(R (R Z4949 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u34 Z2156 34),Z6204,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2961,(R Z6980 u92 92),Z2961,Z2961⟩⟩,⟨⟨Z470,Z3863,Z470,Z470⟩,⟨Z1357,(R (R Z5326 u22 22) u86 86),Z1357,Z1357⟩,⟨Z2355,(R Z6478 u92 92),Z2355,Z2355⟩,⟨(R u108 Z3109 108),(R Z7121 u40 40),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4188,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5474 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2571 113),(R Z6722 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3251 127),Z7269,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7614 u40 40),(R u1 Z38 1)⟩,⟨(R u79 Z792 79),Z4733,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2015,(R Z6046 u88 88),Z2015,Z2015⟩,⟨(R u127 Z2841 127),(R Z6862 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z300,Z3706,Z7793,Z300⟩,⟨Z1171,(R Z5028 u102 102),Z1171,Z1171⟩,⟨(R (R Z2210 u44 44) u47 47),Z6264,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u90 Z2995 90),Z7013,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z499 90),Z3886,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1413,(R (R Z5358 u22 22) u86 86),Z1413,Z1413⟩,⟨(R (R Z2396 u102 102) u112 112),Z6528,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3163 127),(R Z7154 u40 40),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,(R (R Z4285 u22 22) u86 86),Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5720 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6746 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3268 63),(R Z7403 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3551,(R Z7658 u92 92),(R u1 Z100 1)⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R Z4797 u22 22) u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2087,Z6108,Z2087,Z2087⟩,⟨(R Z2883 u40 40),Z6892,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z353,Z3763,Z7815,Z353⟩,⟨(R Z1259 u26 26),(R (R Z5080 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R Z6354 u88 88) u92 92),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u63 Z3019 63),Z7042,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4040,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1479,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1479,Z1479⟩,⟨(R u49 Z2514 49),Z6600,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3203,(R Z7202 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z715,Z4324,Z715,Z715⟩,⟨(R Z1812 u100 100),(R Z5809 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u84 Z2686 84),(R Z6777 u68 68),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3320,Z7466,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3595,(R Z7685 u92 92),(R u1 Z199 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z4901,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨Z2128,Z6148,Z2128,Z2128⟩,⟨(R u49 Z2917 49),(R Z6950 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3823,Z7851,(R u1 Z411 1)⟩,⟨(R u90 Z1323 90),(R Z5163 u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2330,(R Z6398 u88 88),Z2330,Z2330⟩,⟨(R u127 Z3062 127),(R Z7084 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4116,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1516,(R (R Z5409 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2537 113),Z6692,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3223,(R Z7237 u92 92),Z3223,Z3223⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4460,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1894 u33 33),(R Z5966 u68 68),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u113 Z2744 113),(R (R Z6803 u68 68) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3395,(R (R Z7511 u88 88) u92 92),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R Z7556 u88 88),(R u65 Z22 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4644,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1977,(R Z6014 u68 68),Z1977,Z1977⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6836 u68 68),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z265,Z3665,Z7773,Z265⟩,⟨Z1132,Z4955,Z1132,Z1132⟩,⟨(R u108 Z2166 108),Z6220,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2976,Z6988,Z2976,Z2976⟩⟩,⟨⟨(R Z483 u26 26),Z3872,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1366,(R (R Z5344 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u48 Z2361 48),(R Z6486 u92 92),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3124,Z7126,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4261 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,Z5507,Z1606,Z1606⟩,⟨Z2594,(R Z6727 u68 68),Z2594,Z2594⟩,⟨(R u127 Z3255 127),(R Z7276 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3521,(R Z7634 u92 92),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4748,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2027,(R Z6074 u40 40),Z2027,Z2027⟩,⟨(R u127 Z2850 127),(R (R Z6868 u40 40) u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3719,(R Z7797 u40 40),(R u15 Z314 15)⟩,⟨(R Z1180 u88 88),Z5037,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2217 108),Z6298,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3002,(R Z7018 u40 40),Z3002,Z3002⟩⟩,⟨⟨(R u90 Z504 90),Z3966,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1447,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1447,Z1447⟩,⟨(R (R Z2400 u102 102) u112 112),Z6570,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3177,Z7159,Z3177,Z3177⟩⟩,⟨⟨Z702,(R (R Z4292 u22 22) u86 86),Z702,Z702⟩,⟨(R u36 (R u34 Z1724 34) 36),Z5736,(R u36 (R u34 Z1724 34) 36),(R u36 (R u34 Z1724 34) 36)⟩,⟨(R u113 Z2636 113),(R (R Z6752 u68 68) u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7426 u92 92),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,(R Z7664 u92 92),(R u65 Z127 65)⟩,⟨(R Z940 u20 20),Z4812,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2105 u33 33),(R Z6116 u88 88),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2888,Z6900,Z2888,Z2888⟩⟩,⟨⟨(R Z376 u40 40),Z3769,(R Z7821 u40 40),(R Z376 u40 40)⟩,⟨(R u90 Z1265 90),(R (R Z5085 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z6366 u88 88),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u63 Z3030 63),Z7047,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4057 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R (R Z5391 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6617,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3211,(R Z7207 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z719,Z4348,Z719,Z719⟩,⟨Z1817,Z5817,Z1817,Z1817⟩,⟨Z2700,(R Z6785 u68 68),Z2700,Z2700⟩,⟨Z3325,(R Z7472 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3614,Z7702,(R u1 Z211 1)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92),(R Z4912 u102 102),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92),(R (R (R u84 (R Z1022 u68 68) 84) u88 88) u92 92)⟩,⟨Z2134,Z6164,Z2134,Z2134⟩,⟨(R u49 Z2929 49),(R Z6956 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1333 90),Z5177,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2341,Z6420,Z2341,Z2341⟩,⟨Z3075,(R Z7093 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4128 u22 22) u86 86),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u90 Z1532 90),(R (R Z5416 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2542 49),Z6702,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3227,Z7244,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z745 79),Z4492,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1913,(R (R Z5976 u68 68) u88 88),Z1913,Z1913⟩,⟨Z2755,(R Z6812 u68 68),Z2755,Z2755⟩,⟨Z3413,(R Z7519 u88 88),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7564 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),Z4684,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z6022 u68 68),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u63 Z2814 63),(R Z6852 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z275,Z3683,(R Z7779 u40 40),Z275⟩,⟨Z1148,Z4990,Z1148,Z1148⟩,⟨(R u108 Z2174 108),Z6228,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2986,(R Z7002 u40 40),Z2986,Z2986⟩⟩,⟨⟨(R u90 Z488 90),Z3878,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1387,(R (R Z5349 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2366,Z6498,Z2366,Z2366⟩,⟨(R u63 Z3128 63),Z7141,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,(R (R Z4268 u22 22) u86 86),Z671,Z671⟩,⟨Z1629,Z5607,Z1629,Z1629⟩,⟨(R u49 Z2606 49),(R Z6731 u68 68),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3259 127),Z7292,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R Z7639 u92 92),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4787 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6090,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2860,(R Z6878 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z334 79),Z3735,(R Z7802 u40 40),(R u79 Z334 79)⟩,⟨Z1192,Z5049,Z1192,Z1192⟩,⟨(R u108 Z2224 108),(R Z6322 u40 40),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u90 Z3006 90),Z7023,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z3986 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1455,(R (R Z5368 u22 22) u86 86),Z1455,Z1455⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z6580,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨Z3187,Z7168,Z3187,Z3187⟩⟩,⟨⟨Z706,(R (R Z4304 u22 22) u86 86),Z706,Z706⟩,⟨(R u36 Z1770 36),(R Z5789 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2658,(R Z6758 u68 68),Z2658,Z2658⟩,⟨(R u127 Z3292 127),Z7453,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3575,(R (R Z7670 u40 40) u92 92),(R Z139 u68 68)⟩,⟨(R u84 Z950 84),Z4852,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2112,(R Z6124 u92 92),Z2112,Z2112⟩,⟨Z2899,(R Z6910 u40 40),Z2899,Z2899⟩⟩,⟨⟨Z383,Z3787,(R Z7830 u40 40),Z383⟩,⟨Z1274,Z5101,Z1274,Z1274⟩,⟨(R Z2316 u47 47),(R (R Z6376 u40 40) u88 88),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3037 63),Z7057,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z562,Z4072,Z562,Z562⟩,⟨Z1495,(R (R Z5397 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6628,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3215,(R Z7213 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z723,Z4368,Z723,Z723⟩,⟨(R u36 (R u34 Z1834 34) 36),Z5868,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u49 Z2719 49),(R (R Z6793 u68 68) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3357,(R (R Z7501 u88 88) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3618,Z7709,(R u65 Z226 65)⟩,⟨(R Z1046 u22 22),(R (R Z4939 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2142,(R Z6178 u88 88),Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z6965,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3845,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5316 u22 22) u86 86),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2345,Z6448,Z2345,Z2345⟩,⟨(R Z3094 u44 44),(R Z7109 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4154 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 Z1539 90),Z5440,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2546 49),Z6712,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3234 63),(R Z7258 u40 40),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4544,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1922 u102 102),(R (R Z5984 u68 68) u92 92),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2774,(R (R Z6821 u68 68) u92 92),Z2774,Z2774⟩,⟨Z3420,(R Z7536 u88 88),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3445,(R Z7544 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R Z4612 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1932,(R Z5997 u68 68),Z1932,Z1932⟩,⟨(R Z2779 u22 22),(R (R Z6827 u68 68) u92 92),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3637,(R Z7717 u40 40),(R u65 Z238 65)⟩,⟨(R Z1070 u86 86),(R (R Z4945 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u34 Z2153 34),Z6198,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u113 Z2955 113),(R (R Z6975 u40 40) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z3858,Z455,Z455⟩,⟨Z1343,(R (R Z5322 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u48 Z2351 48),(R Z6464 u92 92),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u108 Z3100 108),(R Z7116 u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z643,Z4172,Z643,Z643⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5461,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6718 u68 68),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u127 Z3248 127),(R Z7265 u40 40),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7603,(R u65 Z34 65)⟩,⟨(R u79 Z787 79),Z4724,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2007,Z6032,Z2007,Z2007⟩,⟨(R u127 Z2834 127),(R Z6859 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3701,Z7786,(R (R Z297 u86 86) u102 102)⟩,⟨Z1155,(R Z5022 u102 102),Z1155,Z1155⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨(R Z2991 u26 26),(R Z7009 u40 40),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z496,Z3883,Z496,Z496⟩,⟨Z1400,(R (R Z5355 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2384,Z6522,Z2384,Z2384⟩,⟨(R u127 Z3153 127),Z7149,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z690,(R (R (R Z4280 u22 22) u86 86) u102 102),Z690,Z690⟩,⟨(R Z1655 u92 92),Z5706,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2622 113),(R (R Z6741 u40 40) u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3265 63),Z7374,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,(R Z7654 u92 92),(R u1 Z89 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4793 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6102,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2874,(R Z6883 u68 68),Z2874,Z2874⟩⟩,⟨⟨(R u79 Z344 79),Z3760,Z7812,(R u79 Z344 79)⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R Z5076 u22 22) u86 86),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u108 Z2278 108),Z6342,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u90 Z3011 90),Z7036,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z525 15),Z4020,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1471,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z6593,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3198,(R Z7188 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z712,(R (R Z4310 u22 22) u86 86),Z712,Z712⟩,⟨Z1783,(R Z5801 u102 102),Z1783,Z1783⟩,⟨(R u84 Z2680 84),(R (R Z6765 u68 68) u88 88),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨(R Z3316 u112 112),Z7462,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3582,(R Z7682 u92 92),(R u36 Z159 36)⟩,⟨Z969,Z4886,Z969,Z969⟩,⟨Z2121,Z6136,Z2121,Z2121⟩,⟨(R Z2910 u88 88),(R Z6939 u40 40),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3814,Z7841,(R (R Z404 u68 68) u88 88)⟩,⟨(R u90 Z1320 90),Z5147,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2327,(R Z6390 u88 88),Z2327,Z2327⟩,⟨(R u127 Z3056 127),Z7078,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,Z4092,Z579,Z579⟩,⟨Z1503,(R (R Z5405 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6660,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3220,(R Z7230 u92 92),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z732 15),Z4444,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1879,(R Z5960 u68 68),Z1879,Z1879⟩,⟨(R u113 Z2738 113),(R (R (R Z6799 u40 40) u68 68) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3380,(R (R Z7508 u88 88) u92 92),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R (R Z7550 u40 40) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z4628,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u34 Z1942 34),(R (R Z6004 u40 40) u68 68),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R Z2801 u86 86),(R (R Z6832 u40 40) u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z249,Z3654,(R Z7769 u40 40),Z249⟩,⟨Z1075,(R (R Z4950 u22 22) u86 86),Z1075,Z1075⟩,⟨(R Z2159 u44 44),(R Z6206 u40 40),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,Z6983,Z2965,Z2965⟩⟩,⟨⟨Z472,Z3864,Z472,Z472⟩,⟨Z1362,(R (R Z5340 u22 22) u86 86),Z1362,Z1362⟩,⟨Z2358,(R Z6480 u92 92),Z2358,Z2358⟩,⟨(R u108 Z3111 108),Z7122,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4253 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5491,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6723 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3252 127),Z7270,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3506,(R Z7616 u40 40),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z810 u112 112),(R (R Z4735 u22 22) u86 86),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2016,(R Z6054 u92 92),Z2016,Z2016⟩,⟨(R u127 Z2846 127),(R (R Z6865 u40 40) u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3710,Z7794,(R u15 Z305 15)⟩,⟨(R Z1176 u88 88),Z5029,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6280,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z2997,Z7014,Z2997,Z2997⟩⟩,⟨⟨Z500,Z3902,Z500,Z500⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5360 u22 22) u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2397 u112 112),Z6530,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3164 127),(R Z7155 u40 40),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,(R (R Z4286 u22 22) u86 86),Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5724 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6747 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3269 63),(R (R Z7404 u40 40) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3553,(R Z7659 u92 92),(R u1 Z102 1)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z4798 u22 22) u86 86),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2095,Z6110,Z2095,Z2095⟩,⟨(R Z2884 u40 40),Z6893,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z356,Z3764,Z7816,Z356⟩,⟨(R Z1260 u26 26),(R (R Z5081 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z6356 u88 88) u92 92),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u63 Z3023 63),Z7044,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4044,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1481,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1481,Z1481⟩,⟨(R u49 Z2515 49),(R Z6604 u40 40),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,(R (R Z7203 u88 88) u92 92),Z3208,Z3208⟩⟩,⟨⟨Z716,Z4328,Z716,Z716⟩,⟨(R Z1813 u100 100),(R Z5810 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u84 Z2688 84),(R (R Z6779 u68 68) u88 88),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3321,Z7467,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3596,Z7697,(R u1 Z200 1)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u88 88),Z4902,(R (R u84 (R Z1019 u68 68) 84) u88 88),(R (R u84 (R Z1019 u68 68) 84) u88 88)⟩,⟨Z2130,Z6153,Z2130,Z2130⟩,⟨(R u49 Z2920 49),(R Z6951 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3826,Z7852,(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),(R Z5164 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2338,(R Z6400 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3063 127),(R (R Z7088 u40 40) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4120,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5410 u22 22) u86 86),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2538 113),Z6693,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3224,Z7239,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z742 79),Z4464,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u33 33),(R Z5968 u68 68),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u113 Z2745 113),(R (R Z6804 u68 68) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3397,(R Z7513 u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R Z7561 u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z4648,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1989,(R Z6016 u68 68),Z1989,Z1989⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6837 u68 68),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z270 u22 22),Z3670,Z7774,(R Z270 u22 22)⟩,⟨Z1133,(R Z4957 u102 102),Z1133,Z1133⟩,⟨Z2168,Z6222,Z2168,Z2168⟩,⟨Z2977,Z6989,Z2977,Z2977⟩⟩,⟨⟨(R Z484 u26 26),Z3873,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1367,(R (R Z5345 u22 22) u86 86),Z1367,Z1367⟩,⟨(R u48 Z2362 48),(R Z6488 u92 92),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3125 63),Z7137,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4262 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1617,Z5591,Z1617,Z1617⟩,⟨(R u49 Z2595 49),(R Z6728 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3256 127),(R Z7277 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,(R Z7635 u92 92),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4752 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2028,(R Z6076 u40 40),Z2028,Z2028⟩,⟨(R u127 Z2852 127),(R Z6870 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3721,(R Z7799 u40 40),(R u15 Z320 15)⟩,⟨Z1181,Z5040,Z1181,Z1181⟩,⟨(R u108 Z2218 108),(R Z6302 u92 92),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3003,(R Z7019 u40 40),Z3003,Z3003⟩⟩,⟨⟨(R u90 Z505 90),Z3976,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1452,(R (R Z5365 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6572,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3182,Z7160,Z3182,Z3182⟩⟩,⟨⟨Z703,(R (R Z4296 u22 22) u86 86),Z703,Z703⟩,⟨(R u36 (R u34 Z1725 34) 36),Z5741,(R u36 (R u34 Z1725 34) 36),(R u36 (R u34 Z1725 34) 36)⟩,⟨Z2645,(R Z6753 u68 68),Z2645,Z2645⟩,⟨(R u63 Z3273 63),(R (R Z7427 u40 40) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,(R Z7665 u92 92),(R u65 Z128 65)⟩,⟨(R Z941 u20 20),Z4831,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2107 u33 33),Z6118,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2891,(R Z6905 u92 92),Z2891,Z2891⟩⟩,⟨⟨(R Z377 u40 40),Z3771,(R Z7827 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1267 90),(R (R Z5086 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2295,(R Z6370 u88 88),Z2295,Z2295⟩,⟨(R u63 Z3031 63),Z7049,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4058 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,(R (R Z5394 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z6618,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3212,(R (R Z7208 u40 40) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z720,Z4352,Z720,Z720⟩,⟨(R u36 (R u34 Z1821 34) 36),Z5838,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R u49 Z2706 49),(R (R Z6786 u40 40) u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3327,(R (R Z7489 u88 88) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3615,Z7703,(R u1 Z213 1)⟩,⟨Z1023,Z4916,Z1023,Z1023⟩,⟨Z2135,Z6166,Z2135,Z2135⟩,⟨(R u49 Z2930 49),(R Z6957 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3831,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1334 90),Z5186,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2342,Z6436,Z2342,Z2342⟩,⟨Z3080,(R Z7094 u88 88),Z3080,Z3080⟩⟩,⟨⟨Z618,Z4132,Z618,Z618⟩,⟨(R u90 Z1533 90),(R (R Z5417 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2543 49),Z6704,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3228,Z7245,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z746 79),Z4496,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1918 u102 102),(R Z5978 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2756,(R Z6816 u68 68),Z2756,Z2756⟩,⟨Z3415,(R Z7520 u88 88),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R Z7565 u88 88),(R u65 Z28 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4688,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6024 u68 68),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u63 Z2815 63),(R Z6854 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z284,Z3684,(R Z7780 u40 40),Z284⟩,⟨Z1150,Z4997,Z1150,Z1150⟩,⟨(R u108 Z2175 108),Z6230,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2987 u26 26),Z7003,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z489,Z3879,Z489,Z489⟩,⟨(R Z1388 u92 92),(R (R Z5350 u22 22) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2367,Z6504,Z2367,Z2367⟩,⟨(R u63 Z3140 63),Z7143,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z676,(R (R Z4269 u22 22) u86 86),Z676,Z676⟩,⟨Z1630,(R Z5618 u102 102),Z1630,Z1630⟩,⟨(R u49 Z2608 49),(R (R Z6734 u68 68) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3260 127),Z7299,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3542,(R Z7641 u92 92),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4788 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6092,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2863,(R Z6879 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u79 Z335 79),Z3741,Z7804,(R u79 Z335 79)⟩,⟨Z1202,Z5050,Z1202,Z1202⟩,⟨(R u108 Z2225 108),Z6326,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u90 Z3007 90),Z7025,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z3988 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1456,(R (R Z5370 u22 22) u86 86),Z1456,Z1456⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z6586,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3194,Z7169,Z3194,Z3194⟩⟩,⟨⟨Z707,(R (R Z4305 u22 22) u86 86),Z707,Z707⟩,⟨(R u36 Z1771 36),(R Z5796 u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2659 36),(R Z6760 u68 68),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨(R u127 Z3294 127),(R Z7454 u40 40),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3577,(R (R Z7671 u40 40) u92 92),(R u36 Z150 36)⟩,⟨(R u84 Z951 84),Z4857,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2113,Z6125,Z2113,Z2113⟩,⟨Z2902,Z6915,Z2902,Z2902⟩⟩,⟨⟨Z394,Z3794,(R Z7832 u40 40),Z394⟩,⟨Z1277,(R Z5118 u102 102),Z1277,Z1277⟩,⟨(R Z2317 u47 47),(R Z6378 u88 88),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3045 127),Z7067,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z565,Z4076,Z565,Z565⟩,⟨Z1496,(R (R Z5398 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2530 113),(R Z6632 u40 40),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3216,(R Z7214 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z726 15),Z4424,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5872,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2727 113),(R (R (R Z6794 u68 68) u88 88) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3372,(R (R Z7503 u88 88) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3619,Z7710,(R u65 Z227 65)⟩,⟨(R Z1048 u22 22),(R (R Z4940 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2143,(R Z6180 u88 88),Z2143,Z2143⟩,⟨(R u113 Z2946 113),Z6967,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3847,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R (R Z5318 u22 22) u86 86) u102 102),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2347,(R Z6450 u92 92),Z2347,Z2347⟩,⟨(R Z3095 u44 44),(R Z7110 u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4156 u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1542,Z5442,Z1542,Z1542⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6713 u68 68),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u63 Z3237 63),Z7259,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4548,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,(R Z5986 u68 68),Z1923,Z1923⟩,⟨(R Z2775 u22 22),(R (R (R Z6822 u40 40) u68 68) u92 92),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3432,(R Z7537 u88 88),Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41662 ok41662)
