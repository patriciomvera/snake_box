import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s29122 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 113254932701208) (lf 90117) (lf 90117)) (node (lf 270365) (lf 981870486714220572) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 936849886690082824) (lf 1663051) (lf 1663051)) (node (lf 136905775554745) (lf 134148204068912) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 92368641532038) (lf 878307492936286266) (lf 92368641532038) (lf 92368641532038)) (node (lf 15771984011) (lf 9150566940944269787182) (lf 15771984011) (lf 15771984011)) (node (lf 1540295949585891350) (lf 882782497342455820) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9445859000902036996286) (lf 1098986069003108412) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 936828446616682632) (lf 7895990169053459496976) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 105012756545548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 9002893894868871446548) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 120960238583900) (lf 3424565) (lf 3424565))) (node (node (lf 1946378259) (lf 113254932578328) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311931) (lf 1098999268176199772) (lf 68723839311931) (lf 68723839311931)) (node (lf 202317522337840) (lf 828760191729549360) (lf 202317522337840) (lf 202317522337840)) (lf 3342701))) (node (node (node (lf 873778601320824964) (lf 878307490923020316) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1876101) (lf 92364614303784) (lf 1876101) (lf 1876101)) (node (lf 14832672909) (lf 8117450172732132589576) (lf 14832672909) (lf 14832672909)) (node (lf 8255135803) (lf 1098992670234017842) (lf 8255135803) (lf 8255135803))) (node (node (lf 9887580933094851559428) (lf 113262784577614) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 105558753935412) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2031833) (lf 972892977628856332) (lf 2031833) (lf 2031833)) (node (lf 3244301) (lf 7248609340) (lf 3244301) (lf 3244301))) (node (node (lf 14161436819) (lf 9150404794865009737744) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136309) (lf 105014769451050) (lf 66524279136309) (lf 66524279136309)) (node (lf 2007269) (lf 9002956945263654748180) (lf 2007269) (lf 2007269)) (node (lf 3440961) (lf 1098999263142936668) (lf 3440961) (lf 3440961))) (node (node (lf 14698373275) (lf 963875879145439256) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 6567707497755597504520) (lf 1581247) (lf 1581247)) (node (lf 16309182643) (lf 101162049536048) (lf 16309182643) (lf 16309182643)) (lf 3539321))) (node (node (node (lf 1613957) (lf 1116985074618228776) (lf 1613957) (lf 1613957)) (node (lf 1035927981531660455) (lf 9298023796645367906344) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027448465) (lf 945830695786921992) (lf 14027448465) (lf 14027448465)) (node (lf 68727329366077) (lf 936856486981173304) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1140973579) (lf 927820693310210064) (lf 1140973579) (lf 1140973579)) (node (lf 32439284424723) (lf 7084387493895012302902) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956382669815962) (lf 945837291111579668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490073) (lf 945863681135755332) (lf 3490073) (lf 3490073))) (node (node (lf 83418980840614172431630340) (lf 783712100156669976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279021593) (lf 120959097602096) (lf 66524279021593) (lf 66524279021593)) (node (lf 860201) (lf 114360349753382) (lf 860201) (lf 860201)) (lf 3293515)) (node (node (lf 121506572230805) (lf 9150341751067296202780) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 7231871349203642138632) (lf 565315) (lf 565315)) (node (lf 112434676557187076642734132) (lf 990899676335603760) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 878287698908119056))) (node (node (node (lf 13745036271623) (lf 13086916660) (lf 13745036271623) (lf 13745036271623)) (node (lf 89464347826477860678582280) (lf 819750795330633774) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1089988771729391762) (lf 747674507178983436) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1007735) (lf 8117513249515194957880) (lf 1007735) (lf 1007735))) (node (node (lf 26939175854093) (lf 6420223621556246741008) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538661834773) (lf 981890277923520576) (lf 33538661834773) (lf 33538661834773)) (node (lf 138553297944732) (lf 828743702544842772) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326247) (lf 118760544206918) (lf 3326247) (lf 3326247))) (node (node (lf 5838921751) (lf 927833887449874456) (lf 5838921751) (lf 5838921751)) (node (lf 94902964506261946789871642) (lf 115461539381308) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 909419) (lf 118758396723238) (lf 909419) (lf 909419)) (lf 3318163)) (node (node (lf 10551816850932691550222) (lf 1116978477548339228) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 56630687883271) (lf 909801896485978120) (lf 56630687883271) (lf 56630687883271)) (node (lf 16712130791) (lf 120960238452784) (lf 16712130791) (lf 16712130791)) (lf 107212852920344)))) (node (node (node (node (lf 155659) (lf 13086916632) (lf 155659) (lf 155659)) (node (lf 4362346513) (lf 9298275991627431346204) (lf 4362346513) (lf 4362346513)) (node (lf 14698537163) (lf 891787497708158984) (lf 14698537163) (lf 14698537163)) (node (lf 136905641107641) (lf 9002839868166017318962) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2885787659) (lf 1116999922454822970) (lf 2885787659) (lf 2885787659)) (node (lf 1392780) (lf 927841584031383604) (lf 1392780) (lf 1392780)) (node (lf 135804250415303) (lf 7748515293456293724172) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304157634752) (lf 111057654333500) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1812111379) (lf 819734300642934800) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 860285395295158292) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892547) (lf 891794097059708948) (lf 1892547) (lf 1892547)) (node (lf 3178809) (lf 990910679370924114) (lf 3178809) (lf 3178809))) (node (node (lf 3959644179) (lf 138546787024920) (lf 3959644179) (lf 3959644179)) (node (lf 35738221977629) (lf 5460866824533992112136) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852679219) (lf 114361155076144) (lf 7852679219) (lf 7852679219)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 1116999920441557020) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 7084369471799921393704) (lf 56628540203047) (lf 56628540203047)) (node (lf 120960239304844) (lf 936857583271591944) (lf 120960239304844) (lf 120960239304844)) (node (lf 16980598971) (lf 118759202029618) (lf 16980598971) (lf 16980598971))) (node (node (lf 1206980094371930116) (lf 117660831105108) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 3288719401) (lf 1135012667535654964) (lf 3288719401) (lf 3288719401)) (node (lf 50033349713947) (lf 990868890815528972) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375377) (lf 972886384317087812) (lf 3375377) (lf 3375377))) (node (node (lf 29138736029715) (lf 837748701165731856) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339772715033) (lf 105014769844266) (lf 31339772715033) (lf 31339772715033)) (node (lf 16040911047) (lf 1098997066267262996) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 51129505521677) (lf 119852807913496) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581121) (lf 7305577260705321746440) (lf 1581121) (lf 1581121)) (node (lf 68727329415221) (lf 111055640952880) (lf 68727329415221) (lf 68727329415221)) (lf 3416479))) (node (node (node (lf 4765048839) (lf 878301994572759086) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 1134999473396285480) (lf 1384489) (lf 1384489)) (node (lf 47834460741651) (lf 118756383490056) (lf 47834460741651) (lf 47834460741651)) (node (lf 14020088513050675347516) (lf 882806689014251576) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5301985295) (lf 1116971880478343184) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 9150449851752004452406) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241869853) (lf 1098959680723877908) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 118760410021956) (lf 3440925) (lf 3440925))) (node (node (lf 85771907383428) (lf 864776894657298456) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 860288695843356722) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315742763) (lf 1098969576328527910) (lf 7315742763) (lf 7315742763)) (lf 3457359)) (node (node (lf 720662262378037388) (lf 6862972507520915324956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1614019) (lf 747672311913824264) (lf 1614019) (lf 1614019)) (node (lf 1135043461982863588) (lf 114362497417264) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 878301992559493136))) (node (node (node (lf 1677795333) (lf 136347495456820) (lf 1677795333) (lf 1677795333)) (node (lf 101716168335497) (lf 837765193840148526) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132995624981) (lf 76969840869388) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105595) (lf 9003002001051137835064) (lf 2105595) (lf 2105595))) (node (node (lf 10035172900632860393480) (lf 7084306408210998558736) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 963883575726997582) (lf 64325524332597) (lf 64325524332597)) (node (lf 2883676) (lf 118757188403220) (lf 2883676) (lf 2883676)) (node (lf 3260715) (lf 1098987168515031110) (lf 3260715) (lf 3260715))) (node (node (lf 14429642887) (lf 1134999473395925016) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124557991190806554) (lf 12818677820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7449731119) (lf 1098969576328986662) (lf 7449731119) (lf 7449731119)) (lf 3473761)) (node (node (lf 1564833) (lf 819740899725983772) (lf 1564833) (lf 1564833)) (node (lf 1035945575865442498) (lf 990866690986606600) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577880247) (lf 118761349333040) (lf 16577880247) (lf 16577880247)) (lf 107214061027352)))) (node (node (node (node (lf 1204357) (lf 138551552344088) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 7084333443002902364200) (lf 12953329821) (lf 12953329821)) (node (lf 14027415749) (lf 990866690986704904) (lf 14027415749) (lf 14027415749)) (node (lf 9445854497302812229816) (lf 118759201669170) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11476770955) (lf 105558753960000) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 864793387331960884) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8191327264458147414166) (lf 882782500026875916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227907) (lf 13959528508) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 79170474770448) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 105013293449236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1089999768121016514) (lf 118761215655956) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3391803) (lf 990907373722501202) (lf 3391803) (lf 3391803))) (node (node (lf 10537361555) (lf 1116992771199516696) (lf 10537361555) (lf 10537361555)) (node (lf 11658630518499585720348) (lf 7231754255613330292744) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16577896691) (lf 97863514603568) (lf 16577896691) (lf 16577896691)) (lf 3277173))) (node (node (node (lf 9463472261) (lf 92363473453096) (lf 9463472261) (lf 9463472261)) (node (lf 100617059377319) (lf 7084387486198430908456) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 9002902895471056437256) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250171) (lf 882806686598266936) (lf 16846250171) (lf 16846250171))) (node (node (lf 86321394720901) (lf 1135043458626453624) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416572945) (lf 117653516222516) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510733439179) (lf 747678908983590932) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490065) (lf 909834884116725828) (lf 3490065) (lf 3490065))) (node (node (lf 15944596496389) (lf 7896071233846752313360) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953542169) (lf 12818284592) (lf 35737953542169) (lf 35737953542169)) (node (lf 15503777959) (lf 81371109064724) (lf 15503777959) (lf 15503777959)) (lf 3293509)) (node (node (lf 51131384569869) (lf 6420223628153316507676) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806208975238779502624) (lf 972858892499451912) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 66528306045013) (lf 6979813424) (lf 66528306045013) (lf 66528306045013)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 107214597963828) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 819750793317351470) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438002440724053245970) (lf 9003001974662858768392) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139105067245789) (lf 891813888269008952) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13892722831) (lf 702640710196887568) (lf 13892722831) (lf 13892722831)) (node (lf 102266796662930) (lf 963872580610719802) (lf 102266796662930) (lf 102266796662930)) (node (lf 6241820701) (lf 936846588960456724) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 9003002007648207601732) (lf 3440927) (lf 3440927))) (node (node (lf 10470203524) (lf 981870486713761816) (lf 10470203524) (lf 10470203524)) (node (lf 136352328261814) (lf 990896933328093234) (lf 136352328261814) (lf 136352328261814)) (node (lf 16846250187) (lf 91266444918822) (lf 16846250187) (lf 16846250187)) (lf 3391829)) (node (node (lf 990878240020267148) (lf 9297942725255005323292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 7231889363602151653384) (lf 1613893) (lf 1613893)) (node (lf 138555110105316) (lf 108858899480624) (lf 138555110105316) (lf 138555110105316)) (lf 878307490117713936))) (node (node (node (lf 2751602697) (lf 138551552344116) (lf 2751602697) (lf 2751602697)) (node (lf 32438747488267) (lf 864786791604420654) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327672045637) (lf 118756651433996) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105535) (lf 891820483057057852) (lf 2105535) (lf 2105535))) (node (node (lf 10035244966473436856328) (lf 9150341744470226436112) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 11363716797751741530132) (lf 860280996443275272) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2883616) (lf 1098959680723976212) (lf 2883616) (lf 2883616)) (node (lf 3457327) (lf 118761350365266) (lf 3457327) (lf 3457327))) (node (node (lf 31337759285257) (lf 864786790262095896) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260044443) (lf 1098986074036666436) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911023) (lf 93465468076074) (lf 16040911023) (lf 16040911023)) (lf 3162467)) (node (node (lf 1826971) (lf 9150422815860589019164) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 7231925392399170682888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2039929) (lf 120960775323696) (lf 2039929) (lf 2039929)) (lf 100059182293016)))) (node (node (node (node (lf 1597575) (lf 85766403686428) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 9297942731852075089960) (lf 352291) (lf 352291)) (node (lf 14832722061) (lf 7305793433487435923464) (lf 14832722061) (lf 14832722061)) (node (lf 2056315) (lf 972885283597484082) (lf 2056315) (lf 2056315))) (node (node (lf 7453250302387237781643) (lf 981890277923381312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 981886979388424244) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777878) (lf 990906276626792460) (lf 1777878) (lf 1777878)) (node (lf 3318163) (lf 14496366652) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 1134986279256490000) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 105014501408806) (lf 1515577) (lf 1515577)) (node (lf 7852630117) (lf 1098992668220751892) (lf 7852630117) (lf 7852630117)) (node (lf 3326269) (lf 1098999269853921372) (lf 3326269) (lf 3326269))) (node (node (lf 12550627475) (lf 102260219002904) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 630578721601978376) (lf 532543) (lf 532543)) (node (lf 16577880275) (lf 891813885987192880) (lf 16577880275) (lf 16577880275)) (lf 3375481))) (node (node (node (lf 10000375941) (lf 878307491728326696) (lf 10000375941) (lf 10000375941)) (node (lf 127005875314855) (lf 864783493069537320) (lf 127005875314855) (lf 127005875314855)) (node (lf 8191291231262545068174) (lf 114358336978952) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727732084845) (lf 101162049568824) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1187981) (lf 79168327057424) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 1117010363385823284) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 882786895388868628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277077) (lf 1098992671441977412) (lf 3277077) (lf 3277077))) (node (node (lf 46732801187861) (lf 1116971880478834704) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119897) (lf 14966980656) (lf 66524279119897) (lf 66524279119897)) (node (lf 8121032805) (lf 828753594659766310) (lf 8121032805) (lf 8121032805)) (lf 3457353)) (node (node (lf 85837127663781805736280076) (lf 7600815248872875294748) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 9002677715489687502856) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 112434676557187077582389300) (lf 909834881834975280) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3539327))) (node (node (node (lf 13355901063) (lf 107215269134388) (lf 13355901063) (lf 13355901063)) (node (lf 57728186064937) (lf 95663149187118) (lf 57728186064937) (lf 57728186064937)) (node (lf 120410953375891) (lf 666609713886167052) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153060609606975708) (lf 909828286778523704) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892706439) (lf 7600761199080276983824) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322962) (lf 9298276008120105762874) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16980353243) (lf 828743699323617300) (lf 16980353243) (lf 16980353243)) (node (lf 3211559) (lf 972888583474593862) (lf 3211559) (lf 3211559))) (node (node (lf 3691192343) (lf 92362466721816) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 105015709335608) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389501035) (lf 114360350212134) (lf 8389501035) (lf 8389501035)) (lf 3359067)) (node (node (lf 270351) (lf 927827290380206108) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 828737101985349640) (lf 1630279) (lf 1630279)) (node (lf 7986896951) (lf 990902974870536240) (lf 7986896951) (lf 7986896951)) (lf 1116999919636250640))) (node (node (node (lf 92918464454789) (lf 107214598209590) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745452171) (lf 9298023799943902789678) (lf 11745452171) (lf 11745452171)) (node (lf 12544200348022960848916) (lf 7231952416195958210572) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023663) (lf 118760409694268) (lf 2023663) (lf 2023663))) (node (node (lf 114909770817677) (lf 6862972500923845558288) (lf 114909770817677) (lf 114909770817677)) (node (lf 65424767508519) (lf 891817738707189768) (lf 65424767508519) (lf 65424767508519)) (node (lf 942187) (lf 972885281584218132) (lf 942187) (lf 942187)) (node (lf 3195187) (lf 1098993771758911570) (lf 3195187) (lf 3195187))) (node (node (lf 10330428896601853558792) (lf 1135002771930857496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998013082) (lf 14497079400) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7449976881) (lf 882798992432857130) (lf 7449976881) (lf 7449976881)) (lf 3178861)) (node (node (lf 1318945) (lf 8043645193033766928412) (lf 1318945) (lf 1318945)) (node (lf 7046995977) (lf 801715507442368520) (lf 7046995977) (lf 7046995977)) (node (lf 1693419988264583224) (lf 120953259130928) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 105557411520536))))) (node (node (node (node (node (lf 155653) (lf 113262784528408) (lf 155653) (lf 155653)) (node (lf 2214797329) (lf 1116978477548601372) (lf 2214797329) (lf 2214797329)) (node (lf 58829979639883) (lf 828737105206640648) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905775325369) (lf 134148204101680) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 92368641532036) (lf 927848738104918074) (lf 92368641532036) (lf 92368641532036)) (node (lf 102816082649227) (lf 9298276001523035996206) (lf 102816082649227) (lf 102816082649227)) (node (lf 1540295949585793046) (lf 114358605021196) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 17249050873) (lf 114362497417276) (lf 17249050873) (lf 17249050873))) (node (node (lf 936836693155233932) (lf 8043564121643404345360) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101717107957927) (lf 105012756578316) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876163) (lf 936857584076898324) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 1098999269317050460) (lf 3359031) (lf 3359031))) (node (node (lf 1946378251) (lf 5637570584) (lf 1946378251) (lf 1946378251)) (node (lf 33539064504349) (lf 12818677864) (lf 33539064504349) (lf 33539064504349)) (node (lf 202317388120112) (lf 97860561813552) (lf 202317388120112) (lf 202317388120112)) (lf 3285391))) (node (node (node (lf 1089541) (lf 85767544397852) (lf 1089541) (lf 1089541)) (node (lf 15302197380) (lf 981877083783725096) (lf 15302197380) (lf 15302197380)) (node (lf 120960239354052) (lf 882780300735184904) (lf 120960239354052) (lf 120960239354052)) (node (lf 16980599027) (lf 972892980178993202) (lf 16980599027) (lf 16980599027))) (node (node (lf 1206973497100812292) (lf 963883583041880142) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1071961176664227982) (lf 963875879145439284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 9002956940865608237068) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 134148204068924) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 9297978747454954586128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 882810541734133802) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876165) (lf 990910675210174484) (lf 1876165) (lf 1876165)) (node (lf 3473729) (lf 1098999263142969436) (lf 3473729) (lf 3473729))) (node (node (lf 1286173) (lf 1116998268757737496) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 6789068426640514777096) (lf 1564859) (lf 1564859)) (node (lf 9224480056519836713138) (lf 101162317971504) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3187075))) (node (node (node (lf 1105927) (lf 95661001654307) (lf 1105927) (lf 1105927)) (node (lf 1035923583082487942) (lf 963862685006069800) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027440272) (lf 9002956938666584981512) (lf 14027440272) (lf 14027440272)) (node (lf 68727329235005) (lf 7748515317645549535288) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1140973575) (lf 79170474541072) (lf 1140973575) (lf 1140973575)) (node (lf 63225878470707) (lf 837769591886659638) (lf 63225878470707) (lf 63225878470707)) (node (lf 1810525) (lf 118757188304916) (lf 1810525) (lf 1810525)) (node (lf 3522841) (lf 9002956971651933814852) (lf 3522841) (lf 3522841))) (node (node (lf 83418980840616371454885892) (lf 85765396856856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94300641405253634983526424) (lf 12818645040) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8121032745) (lf 945847186716229670) (lf 8121032745) (lf 8121032745)) (lf 3342667)) (node (node (lf 88521223348365) (lf 9297915703657241051164) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 7748380183268449107976) (lf 581699) (lf 581699)) (node (lf 139104933028083) (lf 107759119401008) (lf 139104933028083) (lf 139104933028083)) (lf 878294295977984016))) (node (node (node (lf 22541129293831) (lf 117660831105076) (lf 22541129293831) (lf 22541129293831)) (node (lf 10920940896786848227336) (lf 9150404811357684154414) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1089990970752647314) (lf 972868788372684812) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1007727) (lf 118759604682808) (lf 1007727) (lf 1007727))) (node (node (lf 26939175854089) (lf 756683905725431824) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524299827) (lf 1116998268757901376) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827035) (lf 9002839851673342902292) (lf 1827035) (lf 1827035)) (node (lf 3424553) (lf 118760544239686) (lf 3424553) (lf 3424553))) (node (node (lf 12282159251) (lf 92364614205464) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 120959097602108) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 909415) (lf 118758396756006) (lf 909415) (lf 909415)) (lf 3375457)) (node (node (lf 1319067) (lf 1134992876326256668) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 114358336487432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712130775) (lf 13959495728) (lf 16712130775) (lf 16712130775)) (lf 92361661374488)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117660831105048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 270353) (lf 783718697629237288) (lf 270353) (lf 270353)) (node (lf 15772278987) (lf 114358336585736) (lf 15772278987) (lf 15772278987)) (node (lf 141303956054201) (lf 882803388063383602) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5033271307) (lf 1135014320964337722) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 100061195714612) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 972885281047347212) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 14497218620) (lf 3162371) (lf 3162371))) (node (node (lf 3422724115) (lf 837748699420852240) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 860288693830090772) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990891) (lf 972888580119150612) (lf 1990891) (lf 1990891)) (node (lf 3211577) (lf 118761349513298) (lf 3211577) (lf 3211577))) (node (node (lf 6107127827) (lf 837769590141796376) (lf 6107127827) (lf 6107127827)) (node (lf 68723839311925) (lf 630578717843881992) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986896947) (lf 945853783786012720) (lf 7986896947) (lf 7986896947)) (lf 3506545))) (node (node (node (lf 1409392645) (lf 1135014318951071772) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 7600878305864728363048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 972886380290555912) (lf 1695823) (lf 1695823)) (node (lf 16846315739) (lf 1098997068280528946) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731940491) (lf 136352529055828) (lf 9731940491) (lf 9731940491)) (node (lf 35737416622097) (lf 113255335444532) (lf 35737416622097) (lf 35737416622097)) (node (lf 12765696388745191374922) (lf 1098955282677825548) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3408145) (lf 8117459212916736180292) (lf 3408145) (lf 3408145))) (node (node (lf 46730922074131) (lf 9297996761853464100880) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279136297) (lf 1098983323848310826) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040911015) (lf 990873288862040084) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 33537050976269) (lf 136347495596056) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222010417) (lf 7453151213295266594824) (lf 35738222010417) (lf 35738222010417)) (node (lf 68727597867109) (lf 13959135280) (lf 68727597867109) (lf 68727597867109)) (lf 3506557))) (node (node (node (lf 9597689991) (lf 878304193596047406) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061863) (lf 9150566937645734903848) (lf 31339370061863) (lf 31339370061863)) (node (lf 63228026200147) (lf 1098997065461956616) (lf 63228026200147) (lf 63228026200147)) (node (lf 14020088513050675216444) (lf 882806689282687032) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9731956875) (lf 1134986279256260624) (lf 9731956875) (lf 9731956875)) (node (lf 133603213631667) (lf 9298023804341949300790) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398294557) (lf 6789203541226405904404) (lf 51133398294557) (lf 51133398294557)) (node (lf 3490077) (lf 1098997069488488516) (lf 3490077) (lf 3490077))) (node (node (lf 10470203538) (lf 927827290380009496) (lf 10470203538) (lf 10470203538)) (node (lf 136901614297257) (lf 105015306321970) (lf 136901614297257) (lf 136901614297257)) (node (lf 7181262891) (lf 7748434242956652068902) (lf 7181262891) (lf 7181262891)) (lf 3490127)) (node (node (lf 8117288054694580748428) (lf 7084333436405832597532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 747672312182259720) (lf 1630403) (lf 1630403)) (node (lf 138555110105330) (lf 118760543928368) (lf 138555110105330) (lf 138555110105330)) (lf 878304191582781456))) (node (node (node (lf 2751537157) (lf 136352529055796) (lf 2751537157) (lf 2751537157)) (node (lf 12416524425) (lf 9150422825756193669166) (lf 12416524425) (lf 12416524425)) (node (lf 64327135158341) (lf 882782497342357516) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105591) (lf 101162318364728) (lf 2105591) (lf 2105591))) (node (node (lf 10035244958226898321416) (lf 7600815242275805528080) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64325255864341) (lf 1135026961187029076) (lf 64325255864341) (lf 64325255864341)) (node (lf 23623073824) (lf 990873288056471572) (lf 23623073824) (lf 23623073824)) (node (lf 3309867) (lf 118760812642378) (lf 3309867) (lf 3309867))) (node (node (lf 14429905047) (lf 95661001654296) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 134153237332028) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040943823) (lf 93462515286058) (lf 16040943823) (lf 16040943823)) (lf 3490145)) (node (node (lf 1269911) (lf 9297978754052024352796) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 74773770403848) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781975) (lf 990907372917112880) (lf 16577781975) (lf 16577781975)) (lf 3489947672)))) (node (node (node (node (lf 1597573) (lf 878294296783290396) (lf 1597573) (lf 1597573)) (node (lf 12953329809) (lf 7600842277067709333544) (lf 12953329809) (lf 12953329809)) (node (lf 14832771275) (lf 74773770502152) (lf 14832771275) (lf 14832771275)) (node (lf 1121531563521802424) (lf 97863514685490) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11476787339) (lf 107215269298240) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 927843783054671924) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061571222) (lf 9002893890470824935436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 134154378182716) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 963849490866274320) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1098983322371915796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315726437) (lf 990906277163663380) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 9003002015344788996178) (lf 3506491) (lf 3506491))) (node (node (lf 10537361547) (lf 1135007169977434136) (lf 10537361547) (lf 10537361547)) (node (lf 11658900734477227950108) (lf 7305541231908302716936) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16846332147) (lf 1098976173398310960) (lf 16846332147) (lf 16846332147)) (lf 3309941))) (node (node (node (lf 10000343173) (lf 107213658423336) (lf 10000343173) (lf 10000343173)) (node (lf 96218610196615) (lf 837761895305265192) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967751) (lf 945870280084570120) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846119099) (lf 114361557811256) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731940485) (lf 702640708586242064) (lf 9731940485) (lf 9731940485)) (node (lf 4362477609) (lf 119852807913524) (lf 4362477609) (lf 4362477609)) (node (lf 121510733439131) (lf 801722100888240148) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522833) (lf 118761216049220) (lf 3522833) (lf 3522833))) (node (node (lf 29139004497941) (lf 8043645186436697161744) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023605) (lf 107764957872176) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108016365720617126) (lf 1098959680724336660) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342661)) (node (node (lf 85835946946058649289785356) (lf 756690502795198492) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806208975238511067168) (lf 8117233999950018412552) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 66528305913909) (lf 7248248880) (lf 66528305913909) (lf 66528305913909)) (lf 3408255))) (node (node (node (lf 11208351879) (lf 107214866432052) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 837765192095268910) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 74774039298056) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141304224719069) (lf 891813888537444408) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745222795) (lf 6715317483540607893520) (lf 11745222795) (lf 11745222795)) (node (lf 133053390700723) (lf 1116994970223018042) (lf 133053390700723) (lf 133053390700723)) (node (lf 8389369885) (lf 972875385979420692) (lf 8389369885) (lf 8389369885)) (node (lf 3490079) (lf 107759388131396) (lf 3490079) (lf 3490079))) (node (node (lf 1237015) (lf 1116978477548142616) (lf 1237015) (lf 1237015)) (node (lf 136351858475176) (lf 105015306682418) (lf 136351858475176) (lf 136351858475176)) (node (lf 16846250155) (lf 882796793409601574) (lf 16846250155) (lf 16846250155)) (lf 3424597)) (node (node (lf 990879889489035404) (lf 819740897712701468) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5704818693) (lf 7305676339897124077576) (lf 5704818693) (lf 5704818693)) (node (lf 2023543) (lf 1098987168514752560) (lf 2023543) (lf 2023543)) (lf 927848735286345744))) (node (node (node (lf 2751668233) (lf 878304194132918326) (lf 2751668233) (lf 2751668233)) (node (lf 10994736874783047434250) (lf 7896071250339426730030) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132995510293) (lf 990868890009862156) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 909834881834975292) (lf 2056439) (lf 2056439))) (node (node (lf 114908697059469) (lf 9297915697060171284496) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 105012487651336) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 7305793440084505690132) (lf 942181) (lf 942181)) (node (lf 3506479) (lf 990907380701823058) (lf 3506479) (lf 3506479))) (node (node (lf 84626873552489231146975240) (lf 927837185984806936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 855786745484361882) (lf 108864469794886) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040714415) (lf 828755796904312874) (lf 16040714415) (lf 16040714415)) (lf 3228003)) (node (node (lf 1237135) (lf 9297996768450533867548) (lf 1237135) (lf 1237135)) (node (lf 7047012421) (lf 7305712368694143107080) (lf 7047012421) (lf 7047012421)) (node (lf 66528440295481) (lf 14496366640) (lf 66528440295481) (lf 66528440295481)) (lf 100060054863896)))) (node (node (node (node (lf 1204363) (lf 107212853116956) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 819747494782468136) (lf 417827) (lf 417827)) (node (lf 14832771269) (lf 936856483759947784) (lf 14832771269) (lf 14832771269)) (node (lf 8389615707) (lf 882803390479368242) (lf 8389615707) (lf 8389615707))) (node (node (lf 1155085) (lf 981891934036115520) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 1116994970222805044) (lf 131403384938639) (lf 131403384938639)) (node (lf 16644776150) (lf 114358605381644) (lf 16644776150) (lf 16644776150)) (node (lf 3350935) (lf 134154915053628) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 6863008529720864587792) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 105014769352746) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315693637) (lf 972892978165727252) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 14496399464) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 1135009369000722456) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 6124985639985762959368) (lf 516155) (lf 516155)) (node (lf 16577880243) (lf 114361557778480) (lf 16577880243) (lf 16577880243)) (lf 3424633))) (node (node (node (lf 1155205) (lf 92364614205475) (lf 1155205) (lf 1155205)) (node (lf 100617059360903) (lf 7896071247040891846696) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297806) (lf 1098992667415445512) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727732019293) (lf 101162318004280) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537246853) (lf 819734300642705424) (lf 10537246853) (lf 10537246853)) (node (lf 32439284441139) (lf 1117012562409111604) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191345281055680184474) (lf 891794094777827348) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293461) (lf 972892981386952772) (lf 3293461) (lf 3293461))) (node (node (lf 83417800140907063963435012) (lf 1134986279256752144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953443865) (lf 115461539381296) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047258153) (lf 91263492030502) (lf 7047258153) (lf 7047258153)) (lf 3162443)) (node (node (lf 85837127663780156267462668) (lf 756690504942682140) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922720) (lf 747672308155727880) (lf 140750441922720) (lf 140750441922720)) (node (lf 112434676557187077582258228) (lf 114362363183152) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 13086654499))) (node (node (node (lf 13356032135) (lf 113262784528436) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128457) (lf 1116988373152989230) (lf 57727649128457) (lf 57727649128457)) (node (lf 133605092909203) (lf 6789068428839538032652) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754468946140) (lf 118761215950904) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 13892968591) (lf 702640712344371216) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286643) (lf 927847081992372288) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832853149) (lf 936849887495389204) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 118761216065606) (lf 3227943) (lf 3227943))) (node (node (lf 5838675991) (lf 819747494782369816) (lf 5838675991) (lf 5838675991)) (node (lf 67624059232307) (lf 105015709368376) (lf 67624059232307) (lf 67624059232307)) (node (lf 8389501029) (lf 972892979373686822) (lf 8389501029) (lf 8389501029)) (lf 3391835)) (node (node (lf 221207) (lf 85767544537116) (lf 221207) (lf 221207)) (node (lf 5839118407) (lf 74770817613832) (lf 5839118407) (lf 5839118407)) (node (lf 7986798647) (lf 111057654333488) (lf 7986798647) (lf 7986798647)) (lf 1135014318145765392))) (node (node (node (lf 756683911430455428) (lf 963877534855512118) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15772016811) (lf 963865983540953134) (lf 15772016811) (lf 15772016811)) (node (lf 12544308438262509879316) (lf 936849886958518284) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023615) (lf 990899676335603772) (lf 2023615) (lf 2023615))) (node (node (lf 114909770817673) (lf 7084333429808762830864) (lf 114909770817673) (lf 114909770817673)) (node (lf 65424767508503) (lf 105012488110088) (lf 65424767508503) (lf 65424767508503)) (node (lf 106994141370981130044981282) (lf 8117450179329202356244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277107) (lf 14497218664) (lf 3277107) (lf 3277107))) (node (node (lf 10330428900450345598984) (lf 100059182432280) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 14967046248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726385) (lf 882798992701292586) (lf 7315726385) (lf 7315726385)) (lf 3195245)) (node (node (lf 2214830105) (lf 9150449837458353291292) (lf 2214830105) (lf 2214830105)) (node (lf 180324605132808) (lf 828737102253850632) (lf 180324605132808) (lf 180324605132808)) (node (lf 1693419988264484920) (lf 120953527566384) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 105557613084696))))) (node (node (node (node (node (lf 90119) (lf 5637431320) (lf 90119) (lf 90119)) (node (lf 4362346521) (lf 1134992876326518812) (lf 4362346521) (lf 4362346521)) (node (lf 12175328513094792527882) (lf 828737105475076104) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 141303956283609) (lf 828760191998033970) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1006739467) (lf 107214866645050) (lf 1006739467) (lf 1006739467)) (node (lf 1053944579064422538) (lf 837769590141796404) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 119311441748167) (lf 76972793757708) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249050817) (lf 118760543928380) (lf 17249050817) (lf 17249050817))) (node (node (lf 936836693155217544) (lf 9150368766067990708240) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101717107957911) (lf 860280997248581652) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925351) (lf 972886381095862292) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 134154378182760) (lf 3424567) (lf 3424567))) (node (node (lf 3959660571) (lf 119852807651352) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860085) (lf 134153237332072) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990771) (lf 882803388063301680) (lf 1990771) (lf 1990771)) (lf 3375473))) (node (node (node (lf 872488965) (lf 85767544659996) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1116985074618105896) (lf 1368103) (lf 1368103)) (node (lf 114362766885004) (lf 882780301003620360) (lf 114362766885004) (lf 114362766885004)) (node (lf 16980599019) (lf 945853785262669874) (lf 16980599019) (lf 16980599019))) (node (node (lf 1206980094371930122) (lf 981897981551394894) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 35737416622121) (lf 981890277923356724) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133398278219) (lf 118756651892748) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293453) (lf 134148204101692) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 7084387473004291375120) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 945860936517435434) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892455) (lf 118757188763668) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 134148204101736) (lf 3506497) (lf 3506497))) (node (node (lf 15944730714125) (lf 1135012667535654936) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 666607515668217864) (lf 1564855) (lf 1564855)) (node (lf 2007157) (lf 1098979471933243440) (lf 2007157) (lf 2007157)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 95662008336430) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981128999046) (lf 981877083783987240) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1728595) (lf 990910674404868104) (lf 1728595) (lf 1728595)) (node (lf 68726792364093) (lf 972885284000137272) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3154255887) (lf 963849490866044944) (lf 3154255887) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 864791189650931766) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241869909) (lf 990873288056373268) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 990910678431400004) (lf 3375389) (lf 3375389))) (node (node (lf 83418980840616371656237060) (lf 819740897712504856) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94300641436780481642561560) (lf 12818677808) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 7449976939) (lf 118758396264486) (lf 7449976939) (lf 7449976939)) (lf 3359055)) (node (node (lf 121506840682645) (lf 783712100559470620) (lf 121506840682645) (lf 121506840682645)) (node (lf 614467) (lf 972868788104249352) (lf 614467) (lf 614467)) (node (lf 139104933028069) (lf 107759387836464) (lf 139104933028069) (lf 139104933028069)) (lf 878297594512916496))) (node (node (node (lf 1140924423) (lf 119859854393396) (lf 1140924423) (lf 1140924423)) (node (lf 12416524455) (lf 9297978763947629002798) (lf 12416524455) (lf 12416524455)) (node (lf 51132995625029) (lf 747674510937079820) (lf 51132995625029) (lf 51132995625029)) (node (lf 974959) (lf 118759604715576) (lf 974959) (lf 974959))) (node (node (lf 18143082815497) (lf 6715371526736136437776) (lf 18143082815497) (lf 18143082815497)) (node (lf 64324987412501) (lf 1135012667535818816) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827031) (lf 882786895388966932) (lf 1827031) (lf 1827031)) (node (lf 3162411) (lf 990900776652734534) (lf 3162411) (lf 3162411))) (node (node (lf 14429642899) (lf 963862685005709336) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 6979838012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 909391) (lf 990883184466690086) (lf 909391) (lf 909391)) (lf 3408225)) (node (node (lf 1319063) (lf 6863008536317934354460) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 945830694041813000) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712130743) (lf 13959528496) (lf 16712130743) (lf 16712130743)) (lf 92363473354776)))) (node (node (node (node (lf 1106053) (lf 119859854393368) (lf 1106053) (lf 1106053)) (node (lf 532513) (lf 6715398561528040243240) (lf 532513) (lf 532513)) (node (lf 13893197963) (lf 945830694041911304) (lf 13893197963) (lf 13893197963)) (node (lf 1153058410315284696) (lf 114361155158066) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 2885902347) (lf 927848738507571264) (lf 2885902347) (lf 2885902347)) (node (lf 26941189349415) (lf 1116992771199516724) (lf 26941189349415) (lf 26941189349415)) (node (lf 118211661586583) (lf 8117450174931155845132) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 120960238452796) (lf 3187075) (lf 3187075))) (node (node (lf 5570207763) (lf 864770297587728400) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 105013293056020) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925315) (lf 909808495569223700) (lf 1925315) (lf 1925315)) (node (lf 3326265) (lf 118761349546066) (lf 3326265) (lf 3326265))) (node (node (lf 6107127819) (lf 864791188308672536) (lf 6107127819) (lf 6107127819)) (node (lf 68723839311901) (lf 6789032397843495747592) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255332403) (lf 118759201587248) (lf 8255332403) (lf 8255332403)) (lf 3539313))) (node (node (node (lf 4630618117) (lf 878297596123529256) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 819747496795750440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1504262753983479822) (lf 8117459179931387346952) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16846315707) (lf 1098976173398753330) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537246859) (lf 138551552344148) (lf 10537246859) (lf 10537246859)) (node (lf 4362477615) (lf 1117005965339246644) (lf 4362477615) (lf 4362477615)) (node (lf 12765696388745191374874) (lf 747678905225494548) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3440913) (lf 891820485607211076) (lf 3440913) (lf 3440913))) (node (node (lf 29139004465171) (lf 7600923328666862616592) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279136281) (lf 105015306240048) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577781959) (lf 990873289130475540) (lf 16577781959) (lf 16577781959)) (lf 3227973)) (node (node (lf 51129237020685) (lf 138546787287064) (lf 51129237020685) (lf 51129237020685)) (node (lf 35737953509409) (lf 936830095480487944) (lf 35737953509409) (lf 35737953509409)) (node (lf 68727597867093) (lf 14496006192) (lf 68727597867093) (lf 68727597867093)) (lf 3539325))) (node (node (node (lf 10134560903) (lf 878307492130979886) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 9298140890235679752232) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033483997203) (lf 990866691792273416) (lf 50033483997203) (lf 50033483997203)) (node (lf 14020088513050138345532) (lf 936857586492817464) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 9731956871) (lf 6198808649475800924176) (lf 9731956871) (lf 9731956871)) (node (lf 133602945163411) (lf 864793388674187322) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718605853) (lf 801722101559345172) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522845) (lf 990899677141106756) (lf 3522845) (lf 3522845))) (node (node (lf 10000416900) (lf 85767544340504) (lf 10000416900) (lf 10000416900)) (node (lf 136902151184553) (lf 882810542271004722) (lf 136902151184553) (lf 136902151184553)) (node (lf 16040943819) (lf 828753597881057318) (lf 16040943819) (lf 16040943819)) (lf 3162451)) (node (node (lf 990879889489084564) (lf 783712102706954268) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663171) (lf 9002758780282980319240) (lf 1663171) (lf 1663171)) (node (lf 136355885498596) (lf 990900775847247920) (lf 136355885498596) (lf 136355885498596)) (lf 864770297587589136))) (node (node (node (lf 22541666230281) (lf 138546787024931) (lf 22541666230281) (lf 22541666230281)) (node (lf 101166412513416) (lf 9297996778346138517550) (lf 101166412513416) (lf 101166412513416)) (node (lf 46734814781461) (lf 891789696731316236) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105583) (lf 1098979471933636664) (lf 2105583) (lf 2105583))) (node (node (lf 10035244966473436872716) (lf 756683907872915472) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 64325524299797) (lf 1135043453861691476) (lf 64325524299797) (lf 64325524299797)) (node (lf 23623073824) (lf 81370840268820) (lf 23623073824) (lf 23623073824)) (node (lf 3326251) (lf 1098997069891141706) (lf 3326251) (lf 3326251))) (node (node (lf 31337759301641) (lf 819750793317302296) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260109995) (lf 107764958167108) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040943791) (lf 114360618188842) (lf 16040943791) (lf 16040943791)) (lf 3514795)) (node (node (lf 1269903) (lf 7084387479601361141788) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 74774038839304) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781943) (lf 115455700910128) (lf 16577781943) (lf 16577781943)) (lf 4496719896)))) (node (node (node (node (lf 1138823) (lf 878297595318222876) (lf 1138823) (lf 1138823)) (node (lf 105563922071696) (lf 783718699776720936) (lf 105563922071696) (lf 105563922071696)) (node (lf 14027415693) (lf 74774038937608) (lf 14027415693) (lf 14027415693)) (node (lf 1153058410315055288) (lf 1098976173398392882) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11476885643) (lf 963877535526600768) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 102260219002932) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9076798002144061472918) (lf 972886380558991372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3285391) (lf 115455700910140) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 981863889644191760) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 105014500917286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852597349) (lf 114359142252564) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 1098993765584797778) (lf 3522875) (lf 3522875))) (node (node (lf 12550643867) (lf 864793387331960856) (lf 12550643867) (lf 12550643867)) (node (lf 11658900736126696718364) (lf 972854494452875272) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16443662547) (lf 101159096746032) (lf 16443662547) (lf 16443662547)) (lf 3342709))) (node (node (node (lf 1122437) (lf 864783491727163427) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 9150422822457658785832) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858267791) (lf 118761215557640) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298289549712696230074) (lf 118759604322360) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537279629) (lf 756683904919994384) (lf 10537279629) (lf 10537279629)) (node (lf 3288670225) (lf 136347495596084) (lf 3288670225) (lf 3288670225)) (node (lf 121510733373595) (lf 828743699055116308) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178773) (lf 114362363478084) (lf 3178773) (lf 3178773))) (node (node (lf 46731190542357) (lf 9150449830861283524624) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638497305) (lf 108864469516336) (lf 31339638497305) (lf 31339638497305)) (node (lf 8121032807) (lf 1098959680724369428) (lf 8121032807) (lf 8121032807)) (lf 3162439)) (node (node (lf 85837127537679366701088780) (lf 6862945485923151052828) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115624272032) (lf 666607518621007880) (lf 106115624272032) (lf 106115624272032)) (node (lf 68727329169461) (lf 134148203708464) (lf 68727329169461) (lf 68727329169461)) (lf 3473791))) (node (node (node (lf 13355835527) (lf 105557411659811) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 864786790262145070) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222074355730) (lf 1098953083654569992) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153060609606975708) (lf 7748542339243313807416) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892706443) (lf 6862891436130552741904) (lf 13892706443) (lf 13892706443)) (node (lf 133053122240658) (lf 1135009369000935482) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725718556701) (lf 801722104512135188) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522847) (lf 1098986069003403332) (lf 3522847) (lf 3522847))) (node (node (lf 1677910035) (lf 1134992876326060056) (lf 1677910035) (lf 1677910035)) (node (lf 136352328261800) (lf 105015306715186) (lf 136352328261800) (lf 136352328261800)) (node (lf 15772246187) (lf 882796793678037030) (lf 15772246187) (lf 15772246187)) (lf 3424599)) (node (node (lf 270363) (lf 837755296490618908) (lf 270363) (lf 270363)) (node (lf 11953940565910645915652) (lf 765686710423339016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121147479) (lf 114362765885488) (lf 8121147479) (lf 8121147479)) (lf 963877532305375248))) (node (node (node (lf 79790579942186610048679940) (lf 878307492667850806) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380117200906) (lf 8043645202929371578414) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045589) (lf 76972793659404) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056431) (lf 114362363183164) (lf 2056431) (lf 2056431))) (node (node (lf 114908697059465) (lf 783705503489703952) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 860285394489851912) (lf 31339772796967) (lf 31339772796967)) (node (lf 876647) (lf 936856484565254164) (lf 876647) (lf 876647)) (node (lf 3522863) (lf 115462680412242) (lf 3522863) (lf 3522863))) (node (node (lf 10330320810210796666888) (lf 95663149137944) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126004372998078634) (lf 108864469827654) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1076488969238724782) (lf 93465468174378) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3309923)) (node (node (lf 1564815) (lf 7600923335263932383260) (lf 1564815) (lf 1564815)) (node (lf 4765294601) (lf 7748434226463977652232) (lf 4765294601) (lf 4765294601)) (node (lf 66528306077753) (lf 14496399408) (lf 66528306077753) (lf 66528306077753)) (lf 107214597963800)))) (node (node (node (node (lf 1597579) (lf 878301993364799516) (lf 1597579) (lf 1597579)) (node (lf 1384581) (lf 837761893560385576) (lf 1384581) (lf 1384581)) (node (lf 14027366541) (lf 7748515291257270468616) (lf 14027366541) (lf 14027366541)) (node (lf 8389615675) (lf 882803390747803698) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944059559947) (lf 1116999922857476160) (lf 15944059559947) (lf 15944059559947)) (node (lf 855780147877691534) (lf 1135009369000722484) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16644776150) (lf 114358605414412) (lf 16644776150) (lf 16644776150)) (node (lf 3326217) (lf 120953259130940) (lf 3326217) (lf 3326217))) (node (node (lf 12013756563) (lf 7084369458605781860368) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 860285396771553322) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852564549) (lf 8117513229723985657876) (lf 7852564549) (lf 7852564549)) (node (lf 3375425) (lf 134154915053672) (lf 3375425) (lf 3375425))) (node (node (lf 12550627467) (lf 927847081589604376) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 6272559592575707807752) (lf 516151) (lf 516151)) (node (lf 16846315731) (lf 945857082320945200) (lf 16846315731) (lf 16846315731)) (lf 3449251))) (node (node (node (lf 1220741) (lf 92364614426664) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 8043645199630836695080) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125265038) (lf 972892977360420872) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727732019261) (lf 1098979471933276216) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1286285) (lf 837748699420622864) (lf 1286285) (lf 1286285)) (node (lf 32439150206995) (lf 1135026961187029044) (lf 32439150206995) (lf 32439150206995)) (node (lf 9224371956933029675162) (lf 909808493555744788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326229) (lf 8117513256112264724548) (lf 3326229) (lf 3326229))) (node (node (lf 83418980732527781374738436) (lf 9298275985030361579536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524816023593) (lf 14497079344) (lf 66524816023593) (lf 66524816023593)) (node (lf 991337) (lf 882796790993518630) (lf 991337) (lf 991337)) (lf 3244363)) (node (node (lf 85837127663781805736230924) (lf 7895963154052764991516) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231119008) (lf 6789149491433807593480) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 112434528969722038816768052) (lf 945863679390810160) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 107214597963811))) (node (node (node (lf 7305658333200028598407) (lf 5637570595) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 1135002771930906670) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970954113218) (lf 7231790286609372577804) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139105000128732) (lf 114361558171704) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1187857) (lf 9150287701274697891856) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 9298086860234290741312) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103053766813) (lf 8117396136133673811988) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260711) (lf 114362497695814) (lf 3260711) (lf 3260711))) (node (node (lf 3691175955) (lf 837761893560287256) (lf 3691175955) (lf 3691175955)) (node (lf 33539064422427) (lf 1098983324787834936) (lf 33539064422427) (lf 33539064422427)) (node (lf 1639378441399517284) (lf 945847188192903206) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244381)) (node (node (lf 221199) (lf 963856087936040988) (lf 221199) (lf 221199)) (node (lf 6912860231) (lf 882780298319101960) (lf 6912860231) (lf 6912860231)) (node (lf 7986667575) (lf 115462680231984) (lf 7986667575) (lf 7986667575)) (lf 85764256006168))) (node (node (node (lf 79174032212100) (lf 1116999922186387510) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550758539) (lf 1116988373153251374) (lf 12550758539) (lf 12550758539)) (node (lf 12544308438262509764628) (lf 8117396131735627300876) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1958111) (lf 107759119401020) (lf 1958111) (lf 1958111))) (node (node (lf 720655664502898824) (lf 7600842263873569800208) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93694038668630720082395158) (lf 105012488142856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892581) (lf 882786897804951572) (lf 1892581) (lf 1892581)) (node (lf 3326259) (lf 14497218668) (lf 3326259) (lf 3326259))) (node (node (lf 10330428900450345582600) (lf 102258474123288) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738222026805) (lf 14497079404) (lf 35738222026805) (lf 35738222026805)) (node (lf 202317522370664) (lf 891806191687614506) (lf 202317522370664) (lf 202317522370664)) (lf 3244397)) (node (node (lf 2214830097) (lf 9298023790048298139676) (lf 2214830097) (lf 2214830097)) (node (lf 180326886850568) (lf 7231952413996934955016) (lf 180326886850568) (lf 180326886850568)) (node (lf 1693419988130267192) (lf 1098999263142838320) (lf 1693419988130267192) (lf 1693419988130267192)) (lf 107215269134360))))) (node (node (node (node (node (lf 155655) (lf 5637693464) (lf 155655) (lf 155655)) (node (lf 270361) (lf 9298140883638609985564) (lf 270361) (lf 270361)) (node (lf 12175328519691862294538) (lf 882780298319200264) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 141303956283577) (lf 7748461271151486107698) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1812045835) (lf 963877535123947578) (lf 1812045835) (lf 1812045835)) (node (lf 1400973) (lf 864791188308672564) (lf 1400973) (lf 1400973)) (node (lf 119311441748119) (lf 7305793435686459179020) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249018049) (lf 108858631045180) (lf 17249018049) (lf 17249018049))) (node (node (lf 1204243) (lf 9297942718657935556624) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 105013292957716) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990887) (lf 8117459186528457113620) (lf 1990887) (lf 1990887)) (node (lf 3506487) (lf 134154378182764) (lf 3506487) (lf 3506487))) (node (node (lf 6107144219) (lf 136347495333912) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 134153237332076) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852679251) (lf 891810587452260400) (lf 7852679251) (lf 7852679251)) (lf 3457393))) (node (node (node (lf 1409359877) (lf 963877533110681628) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 1134999473396023336) (lf 30239724216359) (lf 30239724216359)) (node (lf 120959836651660) (lf 9002893888271801679880) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980599003) (lf 945853785531105330) (lf 16980599003) (lf 16980599003))) (node (node (lf 1206980094170578948) (lf 1135020368882270286) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189333009) (lf 1116998268757737524) (lf 26941189333009) (lf 26941189333009)) (node (lf 67626072694859) (lf 1098997065730392076) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326221) (lf 936857587298123844) (lf 3326221) (lf 3326221))) (node (node (lf 15944596496403) (lf 7600896307069098344464) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023607) (lf 105014769811498) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047274535) (lf 118757188796436) (lf 7047274535) (lf 7047274535)) (lf 3522881)) (node (node (lf 33537051025421) (lf 113255335444504) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564847) (lf 7231790284410349322248) (lf 1564847) (lf 1564847)) (node (lf 66528306159701) (lf 107756703416368) (lf 66528306159701) (lf 66528306159701)) (lf 3391869))) (node (node (node (lf 2617368583) (lf 107214061076526) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652230) (lf 1116985074618368040) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50033618231379) (lf 118756383457288) (lf 50033618231379) (lf 50033618231379)) (node (lf 14020088513050675347548) (lf 8117450199120411656248) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5301739535) (lf 981863889643962384) (lf 5301739535) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 7896071254737473241142) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8389369947) (lf 81370840170516) (lf 8389369947) (lf 8389369947)) (node (lf 3391773) (lf 118760409989188) (lf 3391773) (lf 3391773))) (node (node (lf 85771907383428) (lf 837755296490422296) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115288719529) (lf 134153237332016) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315742795) (lf 91266444820518) (lf 7315742795) (lf 7315742795)) (lf 3440975)) (node (node (lf 121506572181645) (lf 6715398554930970476572) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 8117315064743311228936) (lf 680003) (lf 680003)) (node (lf 1135043461982863588) (lf 1098986069003108400) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 107212047810576))) (node (node (node (lf 13745036271621) (lf 136347495333923) (lf 13745036271621) (lf 13745036271621)) (node (lf 11342766217) (lf 7084387489496965791790) (lf 11342766217) (lf 11342766217)) (node (lf 64327672045651) (lf 828739301008605196) (lf 64327672045651) (lf 64327672045651)) (node (lf 1720442135784570942) (lf 990893080339775544) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 26939175837705) (lf 6862945479326081286160) (lf 26939175837705) (lf 26939175837705)) (node (lf 33538930286613) (lf 9298140903429819285568) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827023) (lf 114359141892116) (lf 1827023) (lf 1827023)) (node (lf 3244331) (lf 108858899759174) (lf 3244331) (lf 3244331))) (node (node (lf 12282159239) (lf 1116985074618007576) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 12818645052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 909359) (lf 91266713714726) (lf 909359) (lf 909359)) (lf 3440993)) (node (node (lf 1319055) (lf 7084369465202851627036) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 118756382998536) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577880279) (lf 134154378182704) (lf 16577880279) (lf 16577880279)) (lf 107213658325016)))) (node (node (node (node (lf 1138821) (lf 136352529055768) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 6862972514117985091624) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 118756383096840) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153058410315284664) (lf 945853783786094642) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5033517067) (lf 105558753935395) (lf 5033517067) (lf 5033517067)) (node (lf 61026184060967) (lf 1135007169977434164) (lf 61026184060967) (lf 61026184060967)) (node (lf 9076798002144061571270) (lf 882782499758440460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 13959495740) (lf 3195139) (lf 3195139))) (node (node (lf 5570453523) (lf 927820693310439440) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 105013293416468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990851) (lf 945870280889876500) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 1098997070428012626) (lf 3359035) (lf 3359035))) (node (node (lf 6107389979) (lf 100061195714584) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810909) (lf 630578718649188360) (lf 68723570810909) (lf 68723570810909)) (node (lf 7718199347) (lf 990889780730806320) (lf 7718199347) (lf 7718199347)) (lf 3178869))) (node (node (node (lf 4630683653) (lf 92362466721827) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 9150404808059149271080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1504262753983447054) (lf 891787500258377736) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16846250203) (lf 1098976173398786098) (lf 16846250203) (lf 16846250203))) (node (node (lf 1155211) (lf 1135026965952036954) (lf 1155211) (lf 1155211)) (node (lf 3288719377) (lf 1135020364117164084) (lf 3288719377) (lf 3288719377)) (node (lf 12765696388745191309338) (lf 972868788909555732) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3457297) (lf 9002902928456405270596) (lf 3457297) (lf 3457297))) (node (node (lf 46731190509587) (lf 864770298930003984) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953542185) (lf 105015708942384) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577781927) (lf 9003001981259928535060) (lf 16577781927) (lf 16577781927)) (lf 3260741)) (node (node (lf 51131384569877) (lf 1135024762163740696) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 7748299118475156291592) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68727597867061) (lf 120952453562416) (lf 68727597867061) (lf 68727597867061)) (lf 3359103))) (node (node (node (lf 11208302727) (lf 1135014320159031342) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128487) (lf 9298275998224501112872) (lf 57727649128487) (lf 57727649128487)) (node (lf 63228026183699) (lf 990866692060708872) (lf 63228026183699) (lf 63228026183699)) (node (lf 14020088509751603462204) (lf 972886383511781432) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 11745239183) (lf 6420169578360718196752) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 9298023806540972556346) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369941) (lf 7231925398996240449556) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 990899677409542212) (lf 3359007) (lf 3359007))) (node (node (lf 85771907383428) (lf 963856087935844376) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897448) (lf 945853783786119218) (lf 105565532897448) (lf 105565532897448)) (node (lf 16040943787) (lf 118758396362790) (lf 16040943787) (lf 16040943787)) (lf 3277139)) (node (node (lf 990879889489084556) (lf 9150368772665060474908) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1728707) (lf 765686706665242632) (lf 1728707) (lf 1728707)) (node (lf 138554908754148) (lf 108858631045168) (lf 138554908754148) (lf 138554908754148)) (lf 864770297789153296))) (node (node (node (lf 1677860873) (lf 138546787147828) (lf 1677860873) (lf 1677860873)) (node (lf 1400875) (lf 7600923345159537033262) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 114358604922892) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105567) (lf 1098979471933669432) (lf 2105567) (lf 2105567))) (node (node (lf 10035244966473436872712) (lf 7895963147455695224848) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 11363716799950966136882) (lf 860264503768612872) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 23623073824) (lf 81371108704276) (lf 23623073824) (lf 23623073824)) (node (lf 3359023) (lf 1098989367538286666) (lf 3359023) (lf 3359023))) (node (node (lf 31338296188949) (lf 837765192095219736) (lf 31338296188949) (lf 31338296188949)) (node (lf 138001260109979) (lf 107764958199876) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911055) (lf 990885382684278826) (lf 16040911055) (lf 16040911055)) (lf 3539297)) (node (node (lf 1564827) (lf 837755298235498524) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 1098953083654111240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577650871) (lf 1098993765584617520) (lf 16577650871) (lf 16577650871)) (lf 13086654488)))) (node (node (node (node (lf 1204359) (lf 85765396914204) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 9150368779262130241576) (lf 319523) (lf 319523)) (node (lf 13624713357) (lf 1098953083654209544) (lf 13624713357) (lf 13624713357)) (node (lf 1153058410180837560) (lf 7305793456577180106802) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 13624500363) (lf 981890277923356707) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 963872580610506804) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 891789699013197836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 1098993765584617532) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 1116971880478572560) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 105014501376038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258181) (lf 114359142285332) (lf 7047258181) (lf 7047258181)) (node (lf 3277117) (lf 120960775422044) (lf 3277117) (lf 3277117))) (node (node (lf 14698127515) (lf 927843783054671896) (lf 14698127515) (lf 14698127515)) (node (lf 1564735) (lf 8117197971152999383048) (lf 1564735) (lf 1564735)) (node (lf 16443662515) (lf 882806686598234160) (lf 16443662515) (lf 16443662515)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 864783491928686632) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707719) (lf 7600923341861002149928) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532717255) (lf 114358336946184) (lf 131405532717255) (lf 131405532717255)) (node (lf 2072701) (lf 990893079265771576) (lf 2072701) (lf 2072701))) (node (node (lf 10537279629) (lf 783705503086870544) (lf 10537279629) (lf 10537279629)) (node (lf 4362477585) (lf 138546787287092) (lf 4362477585) (lf 4362477585)) (node (lf 138003407855819) (lf 81367887380500) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227925) (lf 114362363510852) (lf 3227925) (lf 3227925))) (node (node (lf 46732801155093) (lf 9298023783451228373008) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279119913) (lf 13960208432) (lf 66524279119913) (lf 66524279119913)) (node (lf 860263) (lf 765703203097755686) (lf 860263) (lf 860263)) (lf 3424585)) (node (node (lf 85837127663781805736280084) (lf 7084306414808068325404) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750441922744) (lf 666607518889443336) (lf 140750441922744) (lf 140750441922744)) (node (lf 112434676557187077582389332) (lf 891820483057057840) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3506559))) (node (node (node (lf 11208417415) (lf 105557613084724) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061833) (lf 927837185984856110) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605361377491) (lf 1098953083654602760) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754468946164) (lf 8117477220718175928376) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 11745222791) (lf 7084252365015470014480) (lf 11745222791) (lf 11745222791)) (node (lf 133053390676114) (lf 9150566947541339553850) (lf 133053390676114) (lf 133053390676114)) (node (lf 12839492372788973043740) (lf 9002812830075578630164) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3162407) (lf 1098986069003436100) (lf 3162407) (lf 3162407))) (node (node (lf 1677910023) (lf 783718697226534936) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 105015708975160) (lf 1531963) (lf 1531963)) (node (lf 1126030764498567338) (lf 909818391173873702) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490135)) (node (node (lf 270359) (lf 864776894657495068) (lf 270359) (lf 270359)) (node (lf 125357547602052) (lf 801715503818473480) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121147447) (lf 118760812396592) (lf 8121147447) (lf 8121147447)) (lf 981891930814890000))) (node (node (node (lf 92918464454791) (lf 927848737836482614) (lf 92918464454791) (lf 92918464454791)) (node (lf 12550791339) (lf 9150449847353957941294) (lf 12550791339) (lf 12550791339)) (node (lf 64327135043605) (lf 828739301277106188) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056383) (lf 945863679390810172) (lf 2056383) (lf 2056383))) (node (node (lf 114908697043081) (lf 6715398548333900709904) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772698647) (lf 105012487749640) (lf 31339772698647) (lf 31339772698647)) (node (lf 942183) (lf 7748515297854340235284) (lf 942183) (lf 942183)) (node (lf 3162419) (lf 115462680445010) (lf 3162419) (lf 3162419))) (node (node (lf 10330428900450345598996) (lf 1116988373152940056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126004372998078618) (lf 111063493050442) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449976937) (lf 7305793452179133595690) (lf 7449976937) (lf 7449976937)) (lf 3342691)) (node (node (lf 8191210140627507527822) (lf 864776895999770652) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047012361) (lf 972875385174114312) (lf 7047012361) (lf 7047012361)) (node (lf 1693419988264583272) (lf 134154915053616) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 107214866432024)))) (node (node (node (node (lf 1597587) (lf 878304192388087836) (lf 1597587) (lf 1597587)) (node (lf 1876137) (lf 864783491727261736) (lf 1876137) (lf 1876137)) (node (lf 14832771213) (lf 972885280778911752) (lf 14832771213) (lf 14832771213)) (node (lf 8255332443) (lf 891810589734125618) (lf 8255332443) (lf 8255332443))) (node (node (lf 15944059559941) (lf 1135014321366990912) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 927847081589604404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16644776150) (lf 1098992667683880972) (lf 16644776150) (lf 16644776150)) (node (lf 3178765) (lf 1098999263142838332) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 819734302656217104) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813337) (lf 860288695306485802) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443547845) (lf 945837292588253204) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 134154915053676) (lf 3408193) (lf 3408193))) (node (node (lf 14698111115) (lf 105558753935384) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 666607514862911496) (lf 516143) (lf 516143)) (node (lf 16846315699) (lf 118759604289584) (lf 16846315699) (lf 16846315699)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 1116985074618007587) (lf 13221666949) (lf 13221666949)) (node (lf 819750800968704134) (lf 9150449844055423057960) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8781650092016033906830) (lf 945830695518486536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329366109) (lf 7305793459875714990136) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1171471) (lf 864770297587499024) (lf 1171471) (lf 1171471)) (node (lf 63225878454323) (lf 1135043453861691444) (lf 63225878454323) (lf 63225878454323)) (node (lf 9224371956933029609626) (lf 114359141793812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424537) (lf 945863680867319876) (lf 3424537) (lf 3424537))) (node (node (lf 83418980840616371656237074) (lf 756690501989793816) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524816023577) (lf 14967046192) (lf 66524816023577) (lf 66524816023577)) (node (lf 8121032745) (lf 891803990382477350) (lf 8121032745) (lf 8121032745)) (lf 3260747)) (node (node (lf 86322065875085) (lf 8043537106642709839900) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 747672308961034248) (lf 1597507) (lf 1597507)) (node (lf 112434676543674628493180980) (lf 118760409694256) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 107215269134371))) (node (node (node (lf 1122313) (lf 5637693492) (lf 1122313) (lf 1122313)) (node (lf 10920940896786378440712) (lf 7084369475098456277038) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 981902380672499858) (lf 666609717644263436) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140754468896988) (lf 114361558204472) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 9346855575561) (lf 9297861653864642740240) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864371) (lf 963875879145603136) (lf 64325255864371) (lf 64325255864371)) (node (lf 16980353181) (lf 828743702276407316) (lf 16980353181) (lf 16980353181)) (node (lf 3309863) (lf 9002956972751445442630) (lf 3309863) (lf 3309863))) (node (node (lf 5838659603) (lf 864783491727163416) (lf 5838659603) (lf 5838659603)) (node (lf 67624059232299) (lf 107764957872188) (lf 67624059232299) (lf 67624059232299)) (node (lf 1957999) (lf 9002956955159259398182) (lf 1957999) (lf 1957999)) (lf 3277149)) (node (node (lf 188431) (lf 981870486713958428) (lf 188431) (lf 188431)) (node (lf 5302181895) (lf 891787497708060680) (lf 5302181895) (lf 5302181895)) (node (lf 16712130803) (lf 14497218608) (lf 16712130803) (lf 16712130803)) (lf 85766403489816))) (node (node (node (lf 92368171745412) (lf 1135014320695902262) (lf 92368171745412) (lf 92368171745412)) (node (lf 15772115115) (lf 1135002771931168814) (lf 15772115115) (lf 15772115115)) (node (lf 1761367) (lf 828739304229896204) (lf 1761367) (lf 1761367)) (node (lf 1958079) (lf 107759387836476) (lf 1958079) (lf 1958079))) (node (node (lf 7674566190327676371080) (lf 783705505637187600) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407855638) (lf 1098983321566609416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 882786898073387028) (lf 1925349) (lf 1925349)) (node (lf 3375413) (lf 134154915807348) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 105557411659800) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 14967046252) (lf 35738222026781) (lf 35738222026781)) (node (lf 202317522370608) (lf 9002956957358282653738) (lf 202317522370608) (lf 202317522370608)) (lf 3309933)) (node (node (lf 4362346525) (lf 963856087936303132) (lf 4362346525) (lf 4362346525)) (node (lf 180326886834184) (lf 7305739390291907379208) (lf 180326886834184) (lf 180326886834184)) (node (lf 136905775554777) (lf 7248609328) (lf 136905775554777) (lf 136905775554777)) (lf 113254932439064))))))
set_option maxRecDepth 524288 in
private def p29122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe8c1b9445f879e117a1f7c3cb07dd125e2728496892b139424a449389ca124a187c3a5061d0c4e1d283129e8b0e8c7a243f187960fc21f6c3cb07d90fa61e583e887d70f2c1f54463879e118a247c4e5091d12462728490876f0e841db43b587420ed2260c4e3098112f627184bc8977138c25d44bf89c612fa814c3cb205141062908fbca07f08447e14f7789ca3dda7c0c3a51f0140f60bb903b8ece1afe3ce86bea073045c0a746e38f3a1b8a3abc76d0ead1c163ce8704a06f09dc1b95035832a0722819c23f0482003427e8222a0631cc43c9502f84220eea816c6bb0f2540ae297860e85371a0414d81f6a053016c29883f0a04f035c0698020a04b33146d781ab18e53cde0ce8f36a03f134409a900d1f62407a810c37f2041408e811846f08d633e2811cd1b08ee3aea230c3cf08c140862689012a03f07fc1bf901d830a06da75ec46f1d79406e23b846f1d7d40660eb8480a02f1344806901584021dbc0db86cd8e521b32809c20d2009353e0c78621195f111c25643d78c520dd201bc03707ad318e6578d4f0356318a808c4ed0bee403e3b3879b8f3a1e6a806c20109a213b2805c0b503a13c4e6098b9903562ed25d9cf13176606bc0d88b8897672ecc0d58b969e272e945c781ad18213b466978ed108da3c4a230c5a108c140260c980ad03913a5e6788e9708da3a02803cdc7199211b46f7446182421182802c4ed1f3a0ec2801c3cd0aaa14421bbc3a306ed1bb62a4808909f609cc3bb871b0dd9400608b84629fff005c03d4ffd809e09127fdc52f0a561a027fcc27706e90b1610d82c49fef0abc53b4ad394062b4c1bf8ae29feb0f3c08b84609fe718a41bb43b98d0a0ee27f8c3cf08c13fbe019807e9ec70c540b3807e8ddf16047b186ee9fdb031414a437987460de27f5c3a30c520de27f4c195039d3f9e2d7864a9fcb083c05a810285470e9c1514fe3874208441da4fe1853e3f7e2b8856d0a213f7610c808904e93aa67ee8ec707ee3aa27eec3f907ea3b827edc2650626091a564cac91fb63f74543833f15193f76192832d154d3f6e564898712f60c9c4bf4fd9807a051a7ebc6730cd21852632c25b049a31927eacbcb17da093c6294fd39a7a09546e14f5d878a152c7ae8fcc9fa300b47e54fcf8746164c2cb83749f9b086404782749f97146c1ea47318ec21cc27e4c5230082088a7a3c5210b911aee3b086ba8d7b1c6c35e46358a0a141c31a477389fe140431a46e78a623d1a357c139036d1766342865a82bb082c2b3839f018a0d5c3b187690f621e2436786ef0f5e1abc3c38fc7052a03b4077857f0b0209bc2938045011200942a4851304ea1bac37387610f2e1a5c3b986db001613ec116815d0bb20784333817f0c320de27e3c567073e0abc06282929f8b033c0814fc38d0a0eea7e0c21307753d7e28c8f5e9f7f3eb434186808def023c13941058f461bda080c10503ce04027dec03d04453eee15482b311f503fe06880fe85ff0e7417f4f9b87323e6a7dcc3cb00aa036c1f842cd80423d3416683129f6f13947a78021032207da7dac7b10ddd3ece27781b51f631d947d7c7a90d8d3eb631286230a2115362a68574877b0e84343834907793eae1d083bc9f53189c26e865a9f4f061c2574fa58ace0aa42c0443b89ce036c21d4fa389ba19727d0c0cf02013e7e1068f9b09de3e76392876b8eda1daa7cdc20d07653e6601c8f6500413e5e310818f06c93e5627183a30c661a027c9c5a102420b527c8c0cf1f1f084c07e41d38b2214442f085cc83a307440f181d29f1313ec7c4855c9eff02542848505050a066401046179efe398a309c6170cd6184a7c6c1a3028d3e2e31f855c9f131de43d187709f0f037403e4f7f9efe39927c2c03500f939161f98e448efb1e5c3be4f838c8216fa34ac6950f2216fa7c0c5ef02d60c4a7bfc57b1b3d3df600a800f00f93dee28e802f08ee0f527bcc46f021a050a7bbc5ef02d6124a7bac20103c213b436787b10ec51ae63c186b88e771cec3d1869e9ee706b40544f718bf60546360876d0f3d052e0f381e5054619e418a408382a200440a54081810600340404f6f86123db602b82449ed73d940a34f698a8e15727b3c5110aea164c3404f65822604440fb47418dee1e8c3c7443b8ae610ea150c3a70541197e2738573087d197632e86690cbd1b86273843a8d371a6c37046e58e821b927b1c7b10f091cd63d1873a8d1b1a3439a4f618f461b927afc6410ab91c3634d870c8e9f1a543a746fb8d2a1bea7aec4050d321baa7adc55d0e761d063d187788db31e9436c429d874e0a7234cc6990e811b5e3d186d68e131b5c3d187089eb30f241eb4f578f2e1b9a7aac0f11ea71da47a8c7890d5d3d3e0b2816900413d360b3816300410eee1d083ba9e97189c0cb84bc9e93031415580ee9e8f016c1224f4584220eea1d8c39907613d0e08a82d48ba301dc03c80208b97174428085ca95933d0c564833906422632564cf4315920c7c4d14f4386660c6c19889909e83045479fc59705a93cf60f281eb039d3cee0f381ed039d30ae1f983f918553ce628382cb048d3cde338866904fa0de279ac6710cd206541bb4f338f8a1f44157884c9e630ab4797c2b711f13cb61988333101d1f1615682b70f893cae029805703ed3ca615682b7120919be3378669034212f2793c20d075d) (ReplayFast.packedGroup 6 0xe6c04d81a310d2219c26d841b05122aec55a85cb04de063c25684af213e0da4226844b0116176c323846b1b89176e2ac855b0c82176c6e3869f220b00b405350fda1fa296a881c553050944063188378a1fb245c35480bd21f943fe04d90fda1f613c27fcc4c3098e3fe40e750fb8ec63ed47e3826f051143e606285671f6543de2c885cca1eb0e341d850f38c660de2878c0c5055603b2354c91713c21aa451282b503fa261c036808121922f6c0d590ef81062e7a876c2770cd219b41bc81ed0f59434e3b487871ea21d8c7da82b5018a159c7d2878904aa03ba354c91721a62a9c12490e10d522afa85bc4c30992196c3138aba8d53245c0fe886910ce0adc85b837f1536439c52d80c502ba41140d884c901da2aec35481a11f6a3fac1378fc6a1cf18a413b8feb051207b420f87ad0cda196a870c1fd071a134c85650d3930e438455f868521a60eda870d0e103ce078c12481fd09a6439c27750cda19a05ea873c7630e1e3ed4434886721ce43b41c38a9b02ba43ac52d415d855e0572876c4d31b5e0abc52d90e5153643ae13b90e98f5a19d41bc50e589a6061483c809b21c9439e20f90e5070e2a6c144827704de3f1c52d50e5851209bc7e38a5b04ee2a6c0c290e38c3a0d9a870d0d50769437e7c98376a1bb147c7ac47398e721da2241c7550905436e03780ee897f065c25f50d9a17e296a86bd0690afd43564c390d386320d1c546815921a3082c03790cf89e240ec0bd50cd82b22a32356c6bf0d59432e4c390c980de03c4863cf5309e143167e390c39f6a1aa2860d099076142fe067821d217b0c645648231053a0a8c13c867921773d3418a50b9819210ba85bc917056e420c392876b03fe13c285ac633098142ce0c081b6a16302cc0558020a15f17740b08482a15b0adc80245db820a13ec16285db0ac61dc283ac56520e942ae3168199059e0dea854c0cf0f5b09dc15046cd8d9a1eb2853c18f095d42960678fe4a14702fc06882930ad22ab2850c33b130d427e261861d09b62aec0c783670e261dac276509d881212ea84dc1fb130d426639290978ed613c284ac5650859424e0c384cd2123186c25744bf881212fa83cc20120f141ee83d842ca11f102421d508d8406261a845c1a10c6612fa844c135036d421e05c8102a10b0804277508383fe0ec2830c44120c142063588724a0ff033c150507d806a088a83dc401084d41e68228fb1037141de3b586f2a0eb031c2165073a0d21602838c7870b0141be05c8428a0db15941ed842ea06f40dc076506b8d161caa834d05d09e1419e0be86bf0ece13c2832c6c10e49418e0c3861b195d418655685410aca160282fc4ef20bb1dac3c5505b8e8a1aa282cc57305413e7e0778f9f0b01415e01a807ea0ab186c256505389da4146326904f8f221d92826d04520973d4c0775037818e2ab27fcc19715753fb634b87629fc308447d54fdb809601340fb4fcb80161b4a7aacf5520893eee0f087749f6703b42bf8f9f8d661e327c5c01500f53dce06380ee9ec7134c2764f5d88d632e238ac7150edd3d2609085a105ad3c9e0068017029d1ee632585190c9905761d1815c85370e9c14d46ed84321bb23dbcfdb04850b361d282cc8f6b0e947b147b3874e3f823d8c2011f651ea68118eca8f4f00ac7b947a58a323e2a3d1c3991f3d1e761d190368f2f023c7ae4789873e3fb23b6c3a71ff11d8615a8fba8e970f047e546f78a961bda0a5c1e902950ece1cc83b285270e7c1494275843209d2139c21904e51ca61048f4886030e74180422d842e08b2115c217045508be10b822e852b0e7c14a4405878a101217ec39d05f90d8e1cd836285230e7c14842c784360b1a228c3991e4d0ebe1cc83ae87ab0f041ea43e3878e11421e1c3c307c511561e384548da31ca436847278e521c9a38ac7290e291bd639486f48d871ca436146b38e521aca0f0c76d03c11b2e3b686ca8e371db43a546b18eda1ac2360c76d0d811c6638d87188d4f1c6c353469d8e361a7237ec71b0df9002e3b0800a8d4b1d8435247878f121e1a3a4c7890e911ce63c487388de31e2437847538f3a1d4a380c79d0e011d563ce87548e6f1e7439b47918f521e9a3adc7a90eb51d463d487508e231ea438847718f621dc234bc7b10d2d1d663d887588e8b1ec43a2470f8f621c3a381c7b10e051e0e3c187908ebf1e0c3af47178f061c5a3aec7970eb91cf63cb873c8d431e5c350470b8f4a1c2a27dc7a309f51a2e3d1868a8e9b1e8c3a646678f6a199a3d7c7b90ccd1dde3d986668eeb1edc33347718f5e199a27dc77109f51b563bb84fa8da71dd427d41e18da60782368c6d503c11b3e36881e08d2f1b3c0f0400b8d2e002a349c69300151a46348800a8d1f1a3c005468b8d16002a363c20109de1d943d486c7030a06dc3d3861d0c961d8c3d8870f05ca0d92824c40f086210a21b4c39b06d10d861cd836086cb0e6c1b2436787360d9a203c3c5080d114e1e38452a08f083427643d787460f5a01bc3c9006d0ee61d083b89fe70e8c7f95001879e4002822c20b09dd3f362a58fcca087084c7e24f7b87823dea7cbc39b1f2d3d2e26e8f4a853f0e9c14f443f89ce10fa25cc4e30971103e1e6840e8873139c21c443d89ce10f2188c3a506210c561d28314862f0e9418b445d879e11721bdc3a306f50dd61d1837486e7)) (q (ReplayFast.packedGroup 6 0x28923adc36704be04041099043076a296c18c82a9144a0d1c4c38a8d02b2219a354c9e121361aa405c83668d5327847b1836704be1d8c3b78fb50e4e43d4553904314b60d9c109825f210e3f046d590a30cd20e1c13786a88d63065413783788adb1d6c3b2443b818e03b21b3c367154e245c21d82b70ad91aa61bc8a9a8adb02f412f8dab154e21ac2b68a5b0d522a6c1c08abf04be2ce426f8de1085219742918ab50b9a13142ca8f4b157515b612f8c6f211a43fa21dc367154e245c15b89e106ce2a9c48b908d04be36ac1c6837f157e2a6c21d809b1906296c13b8d6d1fd607b40d0819d05422aec2af856d0ae6103c5568dd5018e100c7e680ed1f663d8435887790f16157428985809907245c4f08367154e097c6d5838d157e0dfc54d843b013642348788f510ed2448c277443b84be36ac4f08c6f035632fc01e814f033204547f94367922e0d9c108903f1fc60c64846843b056a0abc5128a5b068e4184546898715360e740ac80bd157e3fe482287670ec61afc3ac8c8304be326455f861d09b62aec55a85cb031e12b464f846f02ed320e07080e70d2e05cc0bf8125039110ee81f825f157e36ac2e58de70c8237921b3c91713c210ec15a8a251906026c81b90bf14b6418454d908d04be411485b8366a0c343b413b83bb03c6079c874500b8cea1eb21b3d0450ec6097c746907906ce05fc0c3818520c22aea641d037217e296c15a8a2520162a6c846825f208a320c85bc763216e1d6406390cd1559402e876900b21cb079c1dd50b7873606141c38697157e1a144c383b702b20d1c546500ba1da09dc1db82650539320e8228763056a289485f8a5b04be320c74680e718160d9c805826b03ce0ed21b3c70f1f6a09bc13b8a9b030a43941b38abf0c42136455d443b93c2438c85f8a5b087640de26990b68877026c846825f208a37843b484191ea210ec81b50e384be36ac4f08c6f0356020c65f50cd887615cc06d840108121eb455d8a9b0c423e9a85fd08d04be031415790bf013603b47a88769208a3d8c85bcabf0d0a42da85fc2af1b5631bc87d81b1208942f611d90a185920082830d0f31535402e133829ca00b0ab452d857b051209dc1358a9b06fe38e20c9c191032617427dbc2771fd531ce0ab8155058a1bec3494ab9830a4012433c05f02f5176e0c881930041097e12f8207130d097e2ed886b10ce402c4f0820f016e097c55382b3055a289452d83a7019e03f402f807700f2261c85f84f10ece1afc0bd817d02b6049455c90091f6d097e2ed900b13c202dc107903f157e3fe427787670ec61b8c3a285db041e0eec3368fe3063202dc2208aad18e602fc06480fd14b6017c151822504d228942a0825e98e731cc2ed500b8bb621ac8058aa705660ab45128a5b217e13c43b7872708a20dfc1c68a9b21ce2afa805c5db08822ab4109911b07762afc3368f630ec61c3c83080bf03ba03248058a5aa0c3176c88d8abf1ec61d9c3b187450dc631ce2208aad0aca41b42178ab907b231ca805d0ed05422a6c1379005870e438a639c0b904260eec336866b076a0c646398a250552150452d80cf1f220a8c02f822504bd31ce109826b01fa07cc434c4a10929219e2ed8441155a21a405f80c914b6219c4f08c73154e176c05b90eb157e137c32e900b217a4102639c5db016e083c07e8fe3207e0eec55f866d1ff20a8c27782690ed228943c3906090cf21a405f85db08822ab40648a5b18e62a9c433911f157e439c54d90bd06fe28942a08db090cf176c05c84c3200a0a241bf886698e7176c109911b076a0eec55f866d1ec60a8c3b4878720c20994512486998e642648668aa70766176c05b820f10d621a479d81cf01fa06440c985d121422892434c5db016e110455684c309be13bc55f82890ec621a41378fb52196296a866c5db016e083c2208aad0aca3f8c81f8319157e3fe427787670ec61da435f87450f0e10bc2c0906107ee28941a390cd130d44760ac817aa237084c7e14c73a23627842ed80b9223a2a9c88f8abf0cba4484639912389a22ad2890c5db01720a241378aa708822ab489090cb14b6439c54d837f217a40145129041035a150467650bd819e2a9c435821d217944863798fb50ed61c7427781b10761447e269838d1b5d44762ed80b9223627847e08685157e134c0419024a23727842ed8441155a1594261841f083613bc3b187690e8a1e1c217858107e6369c63581ab010632e288cc197039d445e3c2857e9f3f15040388f9ea22b40ec0be51138cd619cc32d50d58d4e1e02354d09f03ce444a2edc5db122e1aa415b82b5154e289486a8fe2a22706543ce909f0392045401e9026a223179c340510f8ad210b2886c62d06ee43f62cd8680a19715a414945db8bb6245c84690ca8bb7026c48b908d21fa1aa443585db154e43ac55f84df03a23cec32e803d208242f685e910ba1320eca884d049084d441e33682a2a1d721a479d909f15360e04860509f832a43aa434c4c3200a0a241c0886784ee2a6a2edc09b122e423487e86a910d2219c1088fe3207e0eec55f866d21da3fe454d90450c3a1d8c3b287690e1e1d643c887870bb6073c0e88f3b02fe065c15082a3157609bc25684af06d2163c045909f0afe191c2c185610aca158c28a84050d321b4a84fcdaf0c8209948208dfc8bb71d643878abf0c3a) (ReplayFast.packedGroup 6 0xa1457b8b0d0b0a041c8d4917b0cee19c432b822916462c945c38b2084530bac57c8549045219045af85b9051a2cc22dcc477005e0bac1d283a7074229448168a5484532be410b83a5074e0e8452e8aa9151e21bc114832709f61e3c2dc4b0d95f219dc33883a7160a195c5868b0705d22d8257bcb0321362bdc583857b161d2bde1d183a505a20b4c28583a700360a1408391551606468c8d4917b15f219dc3388af71646195c5af918716652d86320828d14b92bde57c86770ce20e9c32b8af716762d845929187851a0bb43208a5c95ef19dc3388657170e2d5c1358af707f22d9a5c3c477005e0e8c1d082ed0c823e0c54e8aa90f260dfc8c34b03a3462e1c84d8b6f16222c0c8d78b5b05d62be41d183a5074e0e84169850b23422ca45b491ad168946be8aa826b15fa0fe45c151ad851a46ae1d58a54a35346a428e851916dd46a61d183a5169a146c8ba8b86a34f161416951a58e623dea8d1c3a3074a45d27c1c46f0b0e3e0a5a6c2b91699426e1d183a5213546861d183a72315467e23585bca33b17d42de518588da0f528a8c08b094a101a5bac4cd1ed12cd61f98b34962b022c2024af995f22c548bb8b6c962b2c548a8919d162a46145ba83f715f9467658a9151230a15ec59a83f715e52dce37586a522dd2be658a9151162a46145b98af8a3370abc15b897096e72c548c283f907ea2dca8ccc5951fe1465e31f8f68a2a3099c8a8519582b644948c9c15102ed464615b82af14e1456e8ad8a1aa31f17d412f4ff58a16172257dc5951fe92be657d83f315f14636006801702992dc600b8246969b0e8c1d28b7122ea2d328c5c091050946262aa80970509461e35d8142a12f09947de4707a12e1c1a8c2c3a5074e460e298805b048d152e02883ee811f023c2a58406a303022c053517f890a12628bec5950b8d45ee1d183a522f304842d082d8a2ef01042918f58a05b0c9c1928141205a16f28bac59705a545ce1bf8a9ca2e32aa41568a5ca2df02240534fdd87562a4258cc01b02992c5e2a48fdc962b2c6458a857b162d45b601f90dca2d70e941d091698c120d428b3c9d713aa0e044f15165890a3fd28b1c58f021e0f8a8b0c117029926164c284c71311457e01f8f58806f147c01b515d8b1216f2800c5952001456e8ad8323065225fa8adc959064a287a8acc03522af1484111515587460e9416982d10a02454e0088222a2a30e941d3804f047d438e2b390e2a29f0e2c1d7514d873618743b850b783ce07b485b514b8a0e0fb48a4c45b092d43f62cf90fc8c9b18743264c998042409c64c514785420a8c13d82350a2145162ea85f6a21f032488750cd8416031c86684f0a28702dc10781cea283068431984bca27f081c0379066a27b032c0668020a10342041d9513b830a44e630e8364a26f17b418b5135898e13ba0d2c1fd0ec61da434b8f51034a03a221dc20b087544ce10584f0a263084c827c34d225d373e6e783f51b85193e827864ea25f1a1c7d5512d8ece1da43cd87870bf619942be4f9981223e62895c32d03210c0619681590bae0c0280cc5d5224a1e7c3b58757203213c2894c16b092d449e103817aa24b17542fc419182b2433a08fc1910391046e08f811b03ed448e2a083fca243003c00a807ea19f081c867511f840a0e2c19883aea23b06541bc511780de447288ac57301b610f2546c1611519443610683b0a14f188485350ff89be196a879c1951fe543c62cb85cc9fdb1dc488b46939ea603b2229c27706f10afe0b085dd03c21c1c17f42bd857e0af4349874f08a519be334866e8d9f082c86380ee8d93056c7f684f081c306141cd81fd0d9206cc07080e70d9e1afc0b946c98d921b1435f869701c605ca86fd0df03360b42876c04504593fe62b98ff8a1d701bc0bd50df9f26437c16950e7826607ec0db50e3855e15fa360c6c10e0d37566ea81b6a1bf167c25e50d9806601f2187c163061d433621687498e921da285fc0bd1fd142de05e81c8a1670aec7cb50a385760d92850c4cf040e416a84dc11505a142360b58494a0b713b482cd04f0c95410e151823304760d4a81bd027054540161e783cd09753fe606d82a29f8b05ec0ef80ee951b177417f474782b22a32241c4830e8d3ece82d80ee95af187430d8ad698df0d1c7d5866b0cda31ba6eac6cb0e2535b635f86ce993f01142938fca8d8f134c3634c9984f20a8259cc231053e0a7433c8b389907104c2604c6f84620a8c59cc1f3062919be0d090df0cdd2afe298805b07dd2aee13b8ab581b64162556c6a70e65098e2a08262954f09d40228a9b80161baa096c12d21652a3618f90d094b7017c112826c944b03447f249e18cee196a07fc0b701fd261e318827f06f1219e1d1910c8f173a6c67484771cf11aa635f872107650d9e1008135222a403212fc3670d5202d412f88670d521e2c5538367041e3f141568a5a922f04540a6486784be12846ef478b8d520d9c05a820f04be3f940f681c90202261c0928f3b0986017c1da8319040e445427746a986ce02e41b3825f10ce0404354911b154e2784159878b144a40141358e5e90d713fc28585cc90cf0d9c05c90e28d531aa455f475b84fa4282354c9e10eb61aa40f681e304be421c1b3475ba1360d9c05c875b154e1e2c1c683af0e4a1dac7b1475b9ec640ec3ad478b954e21ac15982ad21b2))) (q (q (ReplayFast.packedGroup 6 0x274c09a8a8a8c93192433085f8a54319b433c834d0c1d4a7e26784ec8907120c217529d888e120294dc20f09cd4a66269838d208d15f6103857c9a0b33e468283f31a494a5e0ed87b0a52b05649124301840e0c02754c15902ed1c1e29e857c86031c1c1804c1f9d52307a949c5d7065a17ea2bec57d09e14a46623857b189135b66b681769cd319143208e68a51f18e43b8528d8712411a945c1a10332118a83dc16b06293b9e81f85ca8e37489c00b807c83ab314c76983f51dcd06f63b5871b09d213c426181d920f506ee2238f0e82fb06ec0ea81bc82f305f40eb8178a513076c0db52878306002a5dbcbb71a614a162698f631f6206f2941c3ed01ae0a72940c4c109c149fe0cc85d098f331e493f88b9064222ea93fc32d0672242263cc92104be0c7c4644b8d971a31fc1fc8c789a9b397c2bd8e5c977b3534601824f1779353612d824d1a9949f60ad90cea4f7013424b527989b2195293bc1a106f549d602d82429ee3175c7b891169897312c78e83f91d9530ae2eb91a0983f311c6158c1e986330c462a83f3184d49ce02c848b07dd49c610385d702b213c43b3926f8d7e1c143cd922502ee0b942fc526d8af63ada935ccfd183634ca68bcd170af63452934c137125d499e2218c18a4cb16bc2fc52638bae05647dd5261809e013418b525f840e13c292ec43324b7016c1f647398e7213c292cc2052131495e78e8d2505ca38a292ac13324a740f42785251826e05da927c17703b606ca926c20d2131492e0f980fc9d5b0fdc1fc8eaca08f411c7ce8450a1334264228524984263eaa5dbcbb707f233fa7eac25b1fa9491e8e684f0a48b1a8436d51c18c121282052c0a509e102a62eb85fa814b1d9c2eb91c0800302a400080a4a37300b48dc5243a01e13c2920c20f016e03f291fcd69049a315291ec0cf053915f63b487870af948ee14c8574a47314f412f4af795ee050a91bc1e303da03f291ac20f039148ce02883eca46310cc90c4e738a8e39ca917c20f01f9478e08591f49d730c0c8f18b8698773ae41fc8c3aa45b140427e8303170e005c16c46d5878e1b528a3cfdf228d419e10390668d93081c364504381ae410a87cc2af21f1432610190c8859b143c166519d8a2a46728fec4c523f9476e28c91daa30b00bc8c24f5b8a323d6a88bc203222d1b1e1c286c6a42704749095209841648228ffc4c923fd3de60158f78a45700b41ea4f698a363da2856c20b2159418e26590629d4f059c75340ff888203fa8a4c25516c144ee2f39148a1eb0e1c89d4fd183fe43d27b1c2011ec512fe26d84be9e970f047e846f784321bda271c4e31e9548a60f181ed020509ce044854904e5489e019814ca11b17bc84652258bae0bfa911c277235148862778749085d487e0cb84bca43b01641f5514b802e05948a5521b89b6118a90cc52907d93b7602a81f69d4f08dc18a4c29841e03340fb4c1b88e211dc6954c199832306c76e83f71d69306e6148c1a98333a9c60c521784d6020260ccc2918313a9e76e8ea6a42b149c1154edd87f20fd476e4c29986e0fcc614521383e207bc908d0fd05ad139e27380d103ed483e1e585311f59202e4058510a417482c9068aa10266267a906c139026a25fa905c94913ae04dc4fb49dd86fa0dfc4ee456b8ad61442904c2af018a1a4e3499044a40f031c2b2842ea40b3e0c2158442a4071a0c306508788820344109908681ff083c07f52018aca46f28ffc18723ed47f66a791fb8ada13aa8fcc201036d47de10081b8a3eb162416251f3856a03ba8f7c52123dd47c6290803b23df099411151ed84d601fa8f5c501044547a62908b20a31f0bac8c751e788de16f28f2c26722b1478e00b82d4a3c309ac01a91b49ffb09a47fe51df86060b4a7aac20b1ea9477605e8082a0cb05dc83283ae8dab043c2c786d4a3b718fc2db51c384923f225bfc01b029d2dee08a8146967f2cfc8e18b7e955b0f5455680a6967f2dec2bd91c3167d4766293804504aa08aa227c68b089e13ea8ebc0c70d9d475601982692369474e2cb91d1822a0b5a8e7c26b20f93f768b78aad0e951cf61ac8fdc8d231a4439e8f82a39b403c2fd51cba07a13b234ac6950e5d472657282ad14fd471e04b8555081d47162cb82d6a387139424c51c18f3617ea865c0c921952dee272849916f546fe8dd84eea0e341c41d951bda08a46ee82e8580a3731d2c5569128a36f1a843485071a0e21c8a8dac04f00fd46ce146822aa36304547ec51af822e117a8d6c05107d546ae50284c7140146a631981a106f1469680784eca343133c2d684ed201e17e27bcc2ed03563de28c3c627097145ee2838244a253022c051509b832e1302816c4a10bc612627c1c08b080b151c2024f5b85da3e0c0d587930d763de25c3c30304892dae314865696c3149c876468f8db21a3a5afc30305a92d762f79128969b022c2a38f5b08092cae17a8b5a964b00241634b238a921572586cb0d0b9d2c8630485cc96271c9c3d046d5858e1bf436a4b0d8c6e157235cc1430d722c0e39783d495ff0e8c1d283a1150a2a1c1bf89d295ef1a2c35a477fa34a1dfc2ae422995f20e8c1d283a72136468c16882d322aa006c285828504522d345898b2b16d62d1c14685b916ba09ac57f83f9170916e61d383a105ce46aa114d09b23462c0c1d283a305a6142c1d382d10036) (ReplayFast.packedGroup 6 0x24242eb85f925fa16949908918a6f71e4432352af840e19d433692aea6a30adc9a852afa55e4de6261865aa55b04dc2da847aa397081c95641b5836a472a9bbc2af12d54dd615688cea6e704842315371a6e24dcc49a8339117d4dce198833311914dc612f890d067e22e29b3c055092d4d8e15789caa6af0abc53c5329a65224729a8c2af14bd4d3e2d785b31275237e46f838b071a234246fc8df071224629a2c2af139e49545315329855a23da7fbcff711e9493e15b82af14a93fde156890c924307ec099924e91bb466c46e892124aa097a796c2ad120d24067fb8f2d12013fde1578ff6a597081c951c5d5248d3fde15b8a729e5b0ab44984f299e5a3ca47fb40a5814a082c27887670f3602a4157896c814b22cc05288baa33725dc15788c89eb3466c45f82ad116d3cb679489349cc74ca49514e5b9f56079418a4c35986a4d9c72d4e4f8cea19e49654dd585763752722ce4f1c8a398a2becf590cda15f413592488afb02e42be820f1eb201e49ab8ac91e5a064c9a28163029a07229a2c6792289026613e8098a4ff067493f53239c7615ec71c514584d64dc22bed34501723d6403c807726ae0c647968ac926a215f49a7934b0a7a13c43b3879b26464d2c4a489a526aa16bc26985f70cc2416a2becf5926ae4d445648f2d06324d1405c807900ee157c19c92390afa4d2c27887670f364514991c6750cda19e4144865704ce4c8c9b18310a28b4d2c27887670f3648e433c8aa9228a099c74c907b093d4516320914504ce41ec55153579eb209ac2508e64a68b4d149a58f5926ae017c33c906706322b2427887670d7e05d40a9937184ce0c5239cc4a10c2d0ff639c83fca6df14a41f8536d9d2215ec747534584be4d5c0999344a6c71d6c9b1936a987330dc2bd8c38a6bb034421c405d819a01729a8d35126b94c2619c93089eb33d649a4534b841a080410389489eb311049a59343043a3d629a5c0b92695303e74c8e7907f2303a9b5c54f05094d2e2508c1f0a5210cc9a54edb986a3bec1fb8edaa6d330d475983f91df54d9e0b88d10a6cb0a149b1c01b05ad3996731857b1cc94d8629483e8a4970794925535f819a059c02e535d84be0cc49ab534389fa4d0a9adc015001a08dc7a6805ca6b32b8c1568a7c9c130b847044e059c7a33641728e04a68b4d144fd535793460ab44bb534fa69e25fa9aac97f12920e3c4d253538b664b0c4d65351867e0ccc9a7c2ad12d521a633c8868a69b27f42648ae6a69715d42a78288859b3a9c16652d9a5c64b62796d34b1e5a097c19f87eea697216444e83390ff927ce1be8389071627ca832c15b20c94d2605c8100a68f0a241bb8284a68304549a05345855a273a9a1c4ff0ae94d0689e850f05a94cfe4e2838d14b94cf61c4837d13914cee156933587120e2c4e8467d8cfe19d433e866d26693b9677283f51d994ce62cb8f4680ab01541f65337a0ba13a299acffb048d4cce295826ca6630ce450f4b9587f22e52997c13509aa4a22988c1e526211bfe09981fb0b5e464a177c6ff05dd4cb626481871ee94cae1968a50836b1d940ed8faf03694bae0ad85d506724baa994c133026e27a2993c13514414c9681f87e0a64716942cb85fd06320c42990c6750cda195a80bd03d03b604d480b526f82b2175c937525d8a52497298fc3db09e21d2485c41ff83fe0e241d7528d86664a3298ec13304bd4c6e283850b0ae94c661328316a32705642eb9192a62f11f41fc85fca62b0c4c188816704854c4e09984d325114c460f98102a61f128424940e187060382986c1e307754c2e099913e8d9b1354366530984024be2983c21b0da94c1633a866d21fd1abe0c283830d5d4c0e1038137099e472a980c20f01a202dc2208102a5ff081c8d052fd840e175c26984ed0ece1e6c29e85faa5f700e40a3500fa01e17f297cc38f25f14a260fd84ed0ece1d9435f8faf251205da97cc4d3259f16bc96784ec9bab43d41c381851ba94bce2d684cf25e617f4330857b0c8d4bde29e85fc8ad715bc2b552f589423dda979c5ad0bf14bc6268813509d640ee81d8174a5df0cc483252ed9a4e15ec6925065840a4192975c1370b66464a92ac159040e0c7c92a52e98662097a832c13307124192973c231069609b2972c493091e05a41f652e3879e0f2c24752e1879e168428852df87a21092637c29904d9052e1a38c6f0462052a96ec30114b644aa81ec207026a40f480652db8c42063c25652d99e9e125296bc5ad0c954b462d792d0a5ab16d409c847aa5a716cc2d78a48a5a313a4967c7670eca1e6c3c885f90cc23f9a360c6c105fd4b3677d8eb307e63b6a965c4c103d6125a964c13713754b1e09b813513894b1610381592395120e064816109054b0e2d685af13051b3632586cd036d4b062da825ea57f16bc2d68a20a57b1e6c3c88648a4b30cfc92c46498b5e1922241c3db0bba120a726ce5d1c9a0fcc72040a584020292291c5230a423b5a95dc207234216b433090a0a57346dc0535193a32617e295bc319068e17e42eb88baa50b04cc94252b58ece1d4c23d52b389a2080c19c92af2563039c1b352af82660ce4956d29724a54aae0b58316a55304cc1c78f6309a61d9c3b286bf1f5e05d40ed91f8a50b0e3c942464f8b5e193a953c1610901193e2698f63071e193a80ad01509dd4a961a4860ea547)) (q (ReplayFast.packedGroup 6 0x67c0cd53db8ca6172a9ecc21307694f5e1a48fe0a43f164c2ca921ea7ab068431983768337066c01052e588ae179c9724f71865a3dc285ac1a1216912e626c84b88c5f18ac3178510a7a7034421e4b7f801e2dfa9e8c28b23054f3e133807ea3db00d48f6519d85d646729e6c5e30c19024604880208313045c010408d9ec2023413a81890d154f2e2c782c4a793137c32e53c58d0a0eda3c2c547080d1bc62e185c50ad5199e1d285e50d0115fe3798fb50de21dac3c28667208a18ec2bf4f2b80b64f126bcc5e30c1d35de795824697a335dc6bc83f717a132566458c9507e632929e3c8e300de25629e2c53107d94f0e0398071117122b687e82d2915722ac45688b10b6621c2455d2c1115616bc43052c18b5a4b022ccc59d0b321a029e0c5930b221a029dfc5210b9d416626785b50c3a416427451178bc2177c28846a984120c943549116a77b44a439d8f82a7770adc1d953b98d0e4922834d0691f4943ae10190eaa76f089c65646558d0619522fbd1330ece1da43cd87870bee4ed63328580a767170c901475d88ea3dec3ae84d6a753159c0628f9ea5672f9c6f983f91b7d46468c892b2a6c30fa49b092d38a5a1a02927d2d327513fde9278ff6a7634ec415b82ad11c14ec650882af11d14ebe55f82a30ae64d829d6c2b710b14eae0109027009e0a8a9d4c25f148e16d452753a7947e0adc47853a5879a0f2421353a3870a0e2c56643b184120ec2840d08101d9303673b8e9507f23032681cd031a294e8676684691d7d4e7e28385cca73b3d7476a5039a07236fa9b9c50700a937069b98dc11bfa11dc662539b88e636f259acb33166a2d0a9cccdc11bd611b46625397817a07420a2c26506a904fe106910a80070514001813ea72b08048df539393620ab44db5391835a06c465b4d0399ea0fcc681538787964e1a6fcc9b714820e1c5184dcd9bf237341f98dc0a71f15042c14f5b80563d6a91dc54f247539060e38e40a52b0cb494a50b98ad242e28a5c5e7229541ee2f7907aa4eb14c493a513b82ca44ea227c3c7089d0af61e382bc98e70564639538d9b424e2e6cb83f31b3149ee028927aa71301440268497093d4e1e2948510a077081c81d53858022005c03f426184c21b8c390538380a248629c0c529086e48ca3aec75d0e5932262378c88a00f29a4538837f13993d7678a846d1a65373e6e78f5d200d4dce9b98cc908e232e29b9c47508e6371a9adc0cf01f94d5e2958240a0bf417c2bf535192be0ab44ab523b8a5648ea69ccbd91b42095469c45758a5210cc2ba53459b42365c1fc8bd897272e4c1f98b989dd30fe41fa8ee89f9701247e54c1d942a0ab451c4bb9983a2e9c5d7846b1771307660e847708da310a60ecc2708de307281ccdf708ee330a720c0392071373e803846f08ee36f26e5cdcb17ce0fdc6f94d4597ce37cc12a8d4490730aa44b8482d905a0acc154884c905b20b4156883897c72f8c6f183f91b752f7e6e78beb17be0fcc5ee4dcf9b9e0fdc1fc8db69803390460083f91cb9302e6058e8f07f239d298bc4370a994c162d093728dab08641ac86d4a5fb36ec6e483f31bc54bce278853d2375347668e846b19f54aee6e58df307e636fa8fcc187099247e27aecf5d1981417682e8582a56f367c6f985f51bed325e1fa8c96a55f083486052859f3a443221cc4090871490e05c8424a44b09dc88e44ad8c36061c26684ac8e2b3d8c38a8ab8a33716bc85bd24322494226589933b071e4d8a80bd22503b60d92589c2b726ad248e2d684cf20b523762d7911f162617f23bbc15901c11c0649b838f12190bc610382f08afb3d245ae42f1a50a039c95440a5814a4c142be866d014a40bc7ac82f11e52080c336902f056e4d5c27887670eca1e6c3c8924f06724bcc8c842f1814a4c142be866d014a40bc9b88f290cda40bc7fb8f5924e24ca4327870105e20e1495d92b28e0319b48178f330cea06541bb82cb059244742a7827d0cf2087410f80211e9a14448a2852926b6053485b40a58cda02943808347076d1c062be8f590e021ddc92782b726c604cc794833920ce039c95747778afa1c047ac8f29249e0adc9ab930926c51c4626a90888e0315f49b88f590e021c443bb9017125d1dde2be87111eb2496479447119eb23fdc9b88701071204cc794892f06ce134480685b30ece1d4c3cd93168e034dd446b42f19e6224920fcc339262505de2698f7481c71c443bb40a58cda029418c83b7159102960fc81770afa038c9bb80a51eb1038e0bb80e303f305dc2be919b268a097a0bbc57d18f223749a88177116622e433683bb03f20edc2be92b682ef19b41dd81f909e21d947d787670f361c0435f81e30cea4bf493888d30266248c0bb93210bb2076c2d284c323f20bc41c182b91fe6246a9a8cf59265249c47fb48dd8afa2372994d35126514dfe1c1838513f94be60998dd4a56724bc15688fea50f131c4fc512b94f229541c28a669e5b0834278464f9e5a24da052c0a5041613c43b3879b0cda40bc157857b128225b432785d712f24dfc2fc40e381c60abc93889c725662982071c20b09e21d9c3cd87050ec60abc4228843138a29441ce815922560c0494a80a924a6038c030806723b2042c34b92870dbd4ade97c84f111961d9c3cd92b726ff16949904923840e4be49388922a6fb130c2ec52fd91a2) (ReplayFast.packedGroup 6 0x1f44224820b28c22084a3293ad113e3d8c3b28faf09a60f241e683cf28c610929d6c3c9079a108c21284c309b2026c44d8893030e1ec409c93aca8cb515c2215463813606e444090b5113621641c791fea8c3082c1e483cd017a51842618426a8c302f41e483cd09de1d943c8842709be136c42c889f1136224c30d85b50c960e141448277110111263e8946328c1057e0af84490901518e03787fca8c31f44a2b91d7111919361c3864ca8bf3d44a2ec769226512e61e683cf0c4e12e2a2dc4db2009515e2b99456a8b3220430d90b51135515e1e583cd01b610faa2ac019002601f2788cf1108da34aaa29cf091d8a11ac78c545187920f3405e8426a89f11a42328ba6a00b065c8024eab87ee3aaa454c3cb079e05640ad88a88cbf036c32f48a990f22d74454544d86920edaa25c3490bca0c4c0f283bca32716b48c954498dce3fe28b9c38d13d927ce4f689f322e5511e1c08922a88b1814344544384260ef2a20c59908c550fe8c48426a87b0ccc926543b862a50e629685ef0a9502660ce8098a86f14f41fe4eb39d663bfc23b8d10a86b080426490148a87150c1fe54338d06126430a5431888248caa17c52d0bc6152a82bc05120ad50b6a168a1e94530cc418f8a28a85b0ab4505542b82b20cb4893542992ae0abc45a4b25964a0eeaa0bd417056a0acc45f542794420ad44885425a84a243415a8a1ea84b0acc15b88e2a8470acc49754218cd2168aa0fc5e5283b1a0c30a541b896213827fac4ff1fe950660f3866d0541505e45a82b712bd50560b282b0a827165423154118cf219b430a540f8b861714288526da4da3ad29f4c68727d150364d283851329502e18f8a62a74f4e9c15a82b31269502637382a2a80f0ad415b8a38959f0e3c5674ca7942e0abc4784b6b8d0a2daa650cca108d6329aa02c26b0c25024602883cb00620242a01c26b22b14af695e8f588563178c24942a785660aa453842a585620a9c152892e856329c415888fea7eb142c9fa4b2583ce0a8a4cfc269133d09d61ac8b2504e950067a48f80a7ff033c15153fd856a46f29fdc7492265448e27887670e6e448a834c54120d14aae2f792aaa7f312c49824b7396e62c5a9fbc27f0c620dea9fac27b0f654f8e9f19028a7e710c479553f184620a8a74fce9f08ee39ea377c6ef1f8d420e1bf90828dcb15743728fcc837306141c381b88afb15f47c0516789fe142c2e74b7d856e24425bccb7911e60adc5204b7985660ad449b4b3d96fa2cf42bd8b7893db459c4f9937f13d94f06238922aa2230a348ec44e5967e4f021b1c4e522210bf615d87670ec61c14387836506c6076c13782fd044a0a7a9dac38904bd4b3e357825ea3ef1b1c12f4361830a0d8287dc16b0bde3e0418b823106a907667b2814c831343cc1bb862d0b9d03c6019818881d703ac0ec80f08e471c84391879b0f0e41e69da85fa9f670acc09f49a9873a056436845ab8b56156c323480789da11f43a8c7510ec915b610482b7018e3ecc90344af89de15b42574805869240ca134c269129a4b3c46181fd135241e4275809b21f625d44c19061133209a44a686c7135a0e0c40289ab0d0e0edc40383490576263a83cd2cf118609a44a681fd135213ac904876512ea3ebc8308999030a47dc1c18982935320144d5868704d2253426989ad098613244d486270cb5201640289630be24b3c4618081094201c42a18c46900b41e44cc82690492253496788c303fa20147b184eb135a4d4e26192c38c52176283cd353068e263c4c18269129a0e0c96182bb135a201e134894d259e230c40384c30992176431389a8900f061482290790ec6026c387828904de0d82402d2cf1186201c402906102ba25d29a9d3c5135a17c496788c304d225344c185cb26a60e3c961899920c225d41578db4a58709a44a6898307064b0c30e905aa7df3cac84652cfa59e446c4d652cf84d22534967838f13054b3e96793ed8d0e3f02967c9ab27da084c134894d076a0c6410092cf13054fb613484d312994fae5f78e0107f2371a134c26913564f5e343902ea0bb13f428385ce8aff41748224269842240fc4d6857f11863f0405a83b504d20d1c4c1898f0d6226640ca8f350392045410e814c84d315fc461826912ea40fc4b182a912c614fc2f889ad0b964b0c700426984220ed47e0866d016a17c481f89ad019e4d6c83082a31306172c961899904d20e144b1853f1d4515fe2f8903f135a15fc830899927ae258c15a89830b964b0c1c28db4a7af052c4c789830d630e14177457fa05e19a410883b50be240fc4d68975073e159c15793d7068e260c2e592c3131e36d42eb83850afe26643588fc6a7af25d44b1853f27cd430e34393d6844f0ad411380c50ace1e2486180eea7d30d242f28614a7cf0abc2b391bba37644ca95fd2bf144d4f2e08793caa5c74b8c24981f7022e44f29f2c51b0a2e147479253e39eee1b9a9f0c5e506254f7e2ed81c88d1f1a3c1154b6f81ce028a5b6c02b0356029a599cb6f166615ec5b653919eca489a786cd271d9211b4786521386de484a241c569090531a69c88c59035e31a29eec21901121a2a95ec31f26513f2e10b8fca8e3f0ccc1d78721257a1c7a80bc8bb117a0aec45c42ef86420aec30e85af05de1c0c3879016a0b7134c100905a9f3b44cc7ce93ba833f0e9c2b886808337)))) (q (q (q (ReplayFast.packedGroup 6 0x52441086370f7e143c1e483cf1e66159c2ad855924123f1c2c080ef0f1202242938025008a136c1fc916f11364efc761844f0d3d108e44981491042108c070884d073e0f241e583cd079e1bfc2b381f909b6109444d8441111a13a40de87670ec61dd43a987450ba641b484a8895092e1ff40a981eb040e1a5c91a84a9024a11ea37fc149016e2082224c3c9079a1eac0a488210e22130c37f80b707964d7444680e1109a159c1e793110ffa081c98f92cd089222523d5c71109861bfc070884d0ace05244108423079202dc220888d112606f43d586470e2716d442c471182922084802889b098e1bfc0a48821200a226c263820f084642fc440885909d20e1482846ff81c221342b387d11e66082c82f46c596ba21d40ac87fc88470f341e7861d28b10bbe0708567109907e6070884d07960f3406280c90fa222340b0c44126b9052610083cd079e224c0a490b5110206141c3861d0d9a21620a4c89309a608040d18637003e0f2400983cb079e226c2708161112a2d7443a87fd0292056409a8d0719f60fd4978416189a608048fd906281c303840b0842303f221640708161084607e441083cf079a0bbc85a889b030e227c1c78201099a405409987fc85df03840b0842303f2220444f86c7104107e600f801307960f3c1099061028e0eec1da866d0d0e0c6483f826f0dfe07e441487e110561b142d7820716ba42dc41341f984260eec336907f04de1a1c83081f9071e0e0c44541f9a0c20bbc445888903f21fda177c71505de22c237fc81b10e21c5442942ef9156143c28185c920c20f2c1e782ef110a1fdc09c833903f6465437f8b5d110d0bbe287801f20c20b5c177871128d22042388c18503f604cc66b82bb10f221fc30e86cc8d8b207c41586b11039108e070911b08451abe24c8449a05a125a211c1611042080407083c9079a0ef444080b9084e130c9d6876511263ebc3578858877b033c287801f0a06004c13b829d07ae088c11882d482c30ef433c80e102c202d49d284c328b6226c067909f1102083c9ad805f07960f3c44984e90ece1d8c35f87591a9e22545ae84970ffa21d40a99127063e21621dec0e1016a033c107935b0032004c9e782a285fb0f241e680b709be109a0b0c503002651ac28480cf1f8249047f1866d1ffa0a8a070d4570892108c26183bd01c2058436282fd10b615943888833056a40bc34391bd0a7e097a388c3bd05fa0844261903f209e21c412f85d728ae216c2b2906110a645343b1904485fb0bcc1de84c328ae0f341e790611fc640fc81783190cd219b4343909b114e1c444448ad7208a0e1417e47118d6249c43fb46cb9fc640bc34383528d8b0ef440d87470fc11886124946482f7080c03691f282c303842248423077a130c0b0817b0fc218847f1430b86160912310c21120c20eec3f78687041641143b287910c4221fc439887d0c3a0e147f346218632143c281850d0a120f2c1e78b5d101620448cd880e82f74c940b0c1610c4251920b0c161077a080c26183cb079e1b145ae814b207e206c41388130672056c036817b0d7e1d9c27646c5a07e2072310c14b103a21f40dbc211209d0586281906109860584009946a82c3207443f885110e608448178385076a1a1c18c92d110f903862248423077a130ca2b83cb079e07f4310906102c2038438882ef10ee214443980c7070a04cc1cd81850c3a06dc36286cb0d2e1eac0a9815b1fce21ec43e85e3092d1c46281801328d621fa070c16120c20ef4a2b801f0a1e0bcc16c81a30e22038444547118e22214c1c7831f265e2212388c159073a07f42618185070e4be442d80c70d2e1b14388886082c30ef4a2b8161018e200a0b0c3bd02c21fd4177c14b28c905868308161030a1fda0b0d061073a07f440887f7070e05840f0871321ea0aec3f741618a1e140c286850907960f3c0a981611016125c2f1880f05de1fba310c4490d0a0eec0f293c50632418421183bd03fa130ca2b84d90f82007c0d18013029218843fb87c311091886063839b030a18844cf88a91ee918861cd801f0346004c0a481fd0a1e140c286850907960f3c3e1880d23fa18842b2904510161d8c24b85d30ee11f0e18c81fd0a1e0f241e7813509d6472c3b386bf02f2039c6e791e919851f061e583cf1106229440188a123fa04d445192c516ba21da1dec3bd0f820804a2b87d309861594277876b0fb61f6434383cb079e41843e5839b0f861dd42e9944d07761f240f285dd092e1f523edc4c3077a1f0410094570fa613bc3b5856507960f3c83087cb07361f0c3ba85d70baa1f5e3e48b5d0fa91f0e1e683cf0c32187431087db0fae1a1498684c0877b515c3e984c3079a0f3c1de87c9073a1f0c3ec85d70aca13a43b187710c32426c3eb861b09be1f6a3e1c211209e51921dec2110f860ef43ec47c38f8e0f2c1e78b5d0faa17540a587c3066e14fc8e684e8a8d7052c11154698d621fd2931cf3b054544be108912e915f08441dc48a79116229c45788b1102221fc2b2839b031e031c310820324c51bfe43987f71112214c37f888a8847515c1e483cd0886108aa33c3c907962f7aa32c5030026088a8c3c3cd079e461a659c56521ad038643882bb1056007c0098811028e0564099831f01c232caa31c685261a3fcaa30d00511354eb626184ea8d9b04e42da86cc8893) (ReplayFast.packedGroup 6 0xefe00e90cf20ce04dc454416187b6110ca329457077e02dc414834d02c10f6e41483db016e44c4a3243db803a0bbc92682ad07160e241be83db109e20ac44580cf213d0f6e05c880f09be0a2440a8277103d0f361a693c4877f1f1417743ad8f5a07b43ce42fd87920f2c60c42ef803a04fa138ce3f1c920fdc5fe418b97fe0fcc601417787ea0fe47284161880620a2024c5dd105900760c5887902ee012400c801d0a1a004c138807d05de03dc10690c105121fbc0b08389050a113c3f042ef82ee0f241e592fc84e305dca33418b82ee00641e48013079601fc5ef4177863220a443a83a903161f041d680490a1e140c286850907960f3c3f3880304b2095c19183fd0fea0f6c0bb418b8092058415687e882ef2d74405416180920c64414850f003e1fbc18d87f504620bf422640498092058418c88290a1e007c28482d7110217940bb80e1016e44c498a41778632143c0b0801f05ae20a444093e103e611340bb8049040a0cec198883310a608c442382ad21820dfc920881a82ef012418c8829277202dc198832502c20064009807f04ce20a4287801f05ae11344284049a8ca058418c88290a1e007c02480e1064a062c0bb880c83170384a2b8019002601f41e583cf04e21e14177879516ba031c0c542ef90524b9c43d427181c2515c13888770f920f6c2b642719052143c00f8177846205da0c6c2df097101260c680490032004c03e83c907962f7c0b088290a1e007c16b827128960aac05b418d831a012216cd285226506360b088290a1e007c16b818d108d0af61fc8d7c84e30584414850f003e0b5c3e3818da8960cc405b417785ae1132024c1610632063405b8049063e1f1c18c8161031a02dc024831f108e0c640b0818d016e012418f815910521a1c3fb83191fc2031418c885310364f140c2817710e1012600c8509048e007c28782d9003a1434142801300fa21cc40687c910920efc17786ab1f5e20740c282030f7a007c1e4801307960f341e78851028e0e0c0998b9d21ce2e6c5d58baf17522e840d98271289e1294024809f05790efe897882885df21440628203003e004c40e814702662e745cd828d01dd0636192880d0f922124a2f872883171f2410282b722661da47a8880d01dd058643c832510fe21e4198833b0632062c3e3883302c20bbc42d83cb079e2d7443182050f96211a0c5c87906620cec0c580dd0032004c419807d25ce20a20c5c88310fa21e41988847079e0f3485a83cb16ba0aac431815b10ca22140c5818d077e432c3ddc6f30ad31dac89943bf86ae51742b487bb077e3d448668fcd0e521bac03080670015221610283990d2e1d8c899488390f20cc444188470556037400c83c900260f2c03e8bde9107515c42d487d90fa220643c832510ff0cc4428487d90f20cec198887d06320bbc419487d90fa0314423487d8f8e211c064816110b521e618c882910eb100c05b48618bca0c5242cc5d7065a4bfa426c61d041a511a425c53d1ee120b622392a6905312841ee48278716097a410cd1908d633d2409c46b1ded20466108c2d07e63132407c3c9079a02e4213480d80de1f223fec20724a51fde1cd839f10951f6e10780b526b51f661f98cb88faf0e2c19984508fab0e3c98947d3866a0d0412f47d1819e4fc23e5c569263d1f0e2a08fa48f83515c41647bf856a3e7a0b0c3cb079a05823d5c38720391e561e583cf10ee2d74451478587960f3c3eb4713a6f61d92388c2b30f4507c60f886808e0f21445ae88628dfb328464544b98a3a16249e586fd0f2a467a226c5e50621108e2118ec687bb0f741e48ec71b7e108e2bd8ec887bb0f2c1e683dd1db20fcc77543dd87ba146c28b8f1a87bb108c00c83c900260f2c383946504ce4aec7c385470972022c01683bf07960f3c05193bd0d3e1a9c39a87330f0a48ac2bd8f0b1dc23584225844d07ba3f2a383c3cb1dc60fcc78d46c5832a0dca25cc6c509711bfe74283f31d311b1621183c90796325407b92cc8c3f1a7c39a91508973515421144a9a2e627ca253d0d302b9108e1e483cb183d100e34383b685fb0b5c177c277167107e6252808e837b34a42368f0e82ff183c0a4c6730cad02de07083bf07920f2c1e787bf109a0e7c0a4889f084602dc17e8821040207e41778441097205fc05c888d113613242789221263e3dd40de876307ba22540a98745092e10b42e985e308061dd444e861f094e1c1c29e8ebf0a363e22227c20f003e004c05a814d20690bf60a4889f05fa108a05bc3cb08460f349ae888d01c2213406485690292227c1cf83cf097205fc05b889b1042132410084eb0ec61d1434b842f07b61b1444a40b78792137c05b842882ff052444f84b91136108c0bf81871042137c8a144238292227c22791871136108c04d80e1109a1f4490484c9017a2082227c42301361f44070884d09864822211c7d101c221349d284c32412052444f842309b2226a211c7d101c23ccc105884d0ace130c82f8423208a05248de8513169a1d8c7da87890a4e3f1c2a48759113e1efc1df84df1f12208430f8fa688471f4410580e1109a159c79980c5098641148de92210ed23d441fb80ee829305242118713112505260a488210986131ca30442382922084211945088930a14144442388461f4410584ef0ed21e1c7a887631f6a038442680c50892)) (q (ReplayFast.packedGroup 6 0x3b422f5c12300410d8e1b185eb0a213f6e00b8f849f9b243445c832512113f2e2508d79093121f6105887d0cc246827dfc4c5099e2b9a7dcc207117d3eb61d388511f713e9e1fc8f249713317c5c483f918b912c625891c69f3f471c26c84289f3b1a0c6bc4ca388da11dc6514f9982363fc27bfd41b0849280e57684d3140534262678a0899e711dc23a8ec4975321441f64ba7974e33f45da83f51a112e9e5d383f907e62ea25d3cba707ee33ca2f4c5ed0bd21442756d03b24bd3a3e30086070d013a0e23b84751d9d39869ff8e609ceb048c3d44e71a69e244271ac6030c161a02652cf2b0031122e1f5923309163dfc0fb4c8b9c6a3a642fa8e9a985f39d474783f31d052f4e3fa921c97a320a41bc41d583aa3ab461283f3185d0af65e88c8b057a2f4a645c3f307ea2f52604c82d0c1d006600c8c091ce12e566528b9519153e2e1da83b703ce441a297d23724690c2e297830a9f0f1a0c32b4e878ce619a43074c099d0e0fe46044f75859e1442592c68516493dc62728510990300445d741038426040a5c7cc81171e0fe46424f6b822a00827b3c63f0c8a36d27b2cf651ece22e409c88b29ecf04d409b88d09ecb230c488813311b53d3e24f907b15913d3612f932b12d53cce3fa84969def066c25e4eeb83d207d40814ee3a28212f48c4867527fd3b8613f85569afb01346be807c9dbb06bc32289e29db320ac5644e858c8a190c7834e6180fa005c4274baf975e0b522a8c551081d1b962a486e49ca30dc41424e3f833a06640104d7d81724c425b7c02516dd35de97e938317c5353e0b181229a5f400c2124283850606748744d2189aa4b5a02bc05700a607da68ec1210b422d7a442c587110906fe0df81f69a0f124c0b2814c9a0300cc56b4cf79a0e3404690847119ed340623284671a01341e68e8d2e99b749d48c1834b1f01054694981512855335e04a81f6994317949524c998a7e0d042fe4c958c3a0e1c82d47bf818e15943df4b3f842240d202ccb3f00b1214659f885087932cfc1e448ad967e22b2639cb3f2881076659f81d898d32cfc971419f967e067a616cb3f272130a659f92108b332cfc2cc4c07967e4d825ffcb3f1aed199e59f866697fb2cfc6144baf967e43f240dcb3f1035046e59f811a90cf2cfc4334bab967e3f6a14dcb3f05352e7659f8ffa90172cfc4054803967e200a56bcb3f1ed527ce59f8f648d032cfc34041f7967e07da4dfcb3f037e3daa491cb3f00b20fb246ec18728691d062c482f523c61d048ce48b18a2e4612455cf59026e4642454c8bb063622fa453caa5098e2aa2452c06d0001228e05c8080914300cc0a3489d898e26fa398c7311139227e2df84f91ebd227628b802f07a9226e05c8f8e912b056c3fe4893855a4cf2446c4630b2a188c32c488b8b6a1354325488986722372443c00f1f1509d62c485190c8215242df878f1ec2041413a4885821a11b41f146958a3a11c431f86950e95220e34f916e899b061c26640ed841603b2440c3f7240115a62b4872480b3016476e487f834218cc8a0846106ed072e2ed81ca81b30364010487d8416248a058c0b1246921ee19383ae90f316549458ff290ef061c10084ae90eb082c826487382b21ff2438c6270cad120e52a8a9f150e120c551457d8afa3cac83d48658cf219b4307486384ca48b4111485b807e4582429c5970a42471416980110462088a428c52925a5004e009940e909f004c81b484980264fd2078c01301e118be009862e8337004c0cd484780264f7a419c0132755176e00985da905b004c88b482b802642ea378c0130de11d6e009875a9053004c93f41938026064a2b5c0130ad520860098c98903f004c89e481d8026451a40dc0131f3120560098fde901f004c85e480d802642c23d9c0130f65202e0098fbe83a7004c0e9480980263eb2401c0131ecd1fde0098f4c8feb004c7a745d180261742010c0130041144600985108fdf13e43d247e98b6a133c325450f8a1e10920f8c1ef03e112a61d484a88fcf081c83447e18a0e4b923e4c20d1f391f1e343944c8f8b14749e047c184124eea3dec5df27651ea600990268f3b080480a479583f64bc23c2c32124dd1c1e10092a88d57086c6394621867e4192166c5e905990afe1ce82be8bbb0df49bf456d867249c2287c42909b6103a286c4c72121133626690e68a130d3420145038422446225cc53f0b01129633690e4889f134c80943dd826601b40bc4173840601b40b943cf890a2afa1e5c20d0aca41c21e4c5ff0c0a1a021dfc47308da39821dec6790cda183217ec5e10a6506f681181bd0f510bbe634902482c30e1c55440e18ec24ec205bc0b707160e2450240b7956e0e344ed401f8942423200ed407284623b200cc019180e0fdc73e401987ea0fcc60940138c42007c00c80e1016e0584009801d10520f241e587c71066211c9f3834d2715058600987c7055e211a00cc01f041a006200fc621002620a400f80b7226220ca00fc013003e1fbc009801d07960f3c867819102b61c1a00fc01305de0ab442380cf003a493402f924110364a641bf8871077a214a00cc013003a3e743e34013877e05841ee801f05fa489c252844f02720064009807d0fc202d49149234894b20241dfc161077e0f241e5805f1831113e00e882907920f3c6878cdb0c1220821edc20b21f1) (ReplayFast.packedGroup 6 0x1404338868324364b42442c47f18b242ec6d18cb51b4a365c3a5872b0e9a22146ce848527193bae040807b145e11046cf85a11dd5367e2d090391e364ee485d8d9e9e3716841a78687279a3dfa2d0c07b074a3c6c24c816b228e3f9483d8f811e5616845ae4fe5874a01ec78d849902d6451c2f2860b1fca426e93091ec9fcb0e942d0927b16ba48c49098ba89e3701ec78d8f7fa35a4aea7b7c33b13053c6e1d2816b1eee41b42d091469dd703ec30583bb069d3b3607d80f5074a179485f91471bef0b5c1b58288945f12848ac8df7247237ca4c8cf3f0b2e228608e811921360b4a18ec31d1321221e3e9831f145d103e65a8da505ca3602081c335065e0c744c6407b9f920204081807a80ff0ad47b2407b9ede3f9482b803520fa13fc290807b063241a496688651e364f4c7669121081d01ee83e84ff006a3f9482b8f6f00f63bac914931125ae10a42619121114201fc5fe934b081e445490884eb1a061dbc3938887285a04cc9a84887896a04cc0ff8838896b0acc1548a54881f10a420784d9205a3dfa03dd07d09fe00d47f2888701c24ba403d83a70a1e12d492950b18d06183a7f2c035216201fa766cfe50196143a60dd26b18363b3297cc5970b9d4bc600984e0a5d3415c88a80e0a5cb173c98d84e4a4a708545d54179826605e2858c05125f93166929802f005a3162081d385006a040a7f7c20f206922869c288a101013dbe7e4842491433fbc5fe88a08537067c7b7829aa0d342c483492e525cf0cfc97452e5a66228fa643c667190d4b8e2e2880aa5af415c96652d5a5aa238c1578a0aa5ab0ad415488f49cb71a1c2f28e5a8a9f154c2a78e8ea21f0cbc19a899e86570cac4bd4f2193ea443c4e54c1ba4d6306c2398f2098131a0c60452d3a8924452908d21105664e4a8fdc4dd03a13dfe9888f7f0851393e13d91fa9a5f07dc14b88608cff141427f8d2e896719fc20984e10966393a7bfc4991efe125a60ecec71a4a11dc78e42a7854e30721b8c28507461a041b89146a5a337046e7849909c212ce24384b3228d4b1e0289230a55319cc334860ca54b4a948c44103903e040a953cdb5196e11dc6d352a5a7aa471a258c425096210a2515c4651e1d25864b08a2b064a28da8cdca41055a286285dd0bb23362b14194899e879715041e54f1b910e3c6c41980e0a50f27bc502838113ed49de0f481c8994f49dc6535285855e283293fc2a9056a241a93bc2a9056a2412938c815054549be38c8390a4a731ac0158cb8a4a319cc33a8532a45b150429e8a3ea4234e4c15489ca9d9b3b5423a8ecca4034aac24d47b5a36a1ed28fdc23d0a213ffe2f4882a9e3700447ff4d639e36093c6b14df79b5a37dc1768cc29cb70d2472d51f383ca07223a0c2eb0e8121de264887689ab135496a427585c609d2445c38f11153f861039250909313fc4244fdd805a3f72141c03d1fc1034e0698282973b08945ce468f842e1a3a8c9c32d23251b361c786cc831306540c4408d8432023282cc38520b147ae15a93a8959f0664567513b9d8a3b2c23a8cf8854b0a9489d4d2f8a1634ba89dca3911da0aac50a44b5896a1092091c597024542fe93090be893b44ec24e51d18fee0c4a7f0d1eb23a13b0e2348fe11d85478e572838f13ed16862d0928b1e91473619c8ae2a3970ccc19889aaa33f09f41bd4acf959e0de28cec11d03ed42ee85d8962a3370cec191898ea32b066407c4c819902088a69cce391b2a096c5fd4bbd977a34e27bac2d122960b4a768c8291da12b3e13f8f7506ed05860b08a908bbb1774567518792fe4b1454342cf84fa0ddc16785d0a30b1fd42495173850e3f3c9df4fdf80f217443fa811b092d3b4604a82849d7b3b447ef8ebd19ed37e62548df88e271c4c27751518bc650728a3c0fb01ea07da1b1c3630d011c7e1c5871ea27b0bb46e341238b2a048a88cc05704850cf6197833d04bd445e33a865aa20f11dc2378e76a1fb08941208b9d95f22e7287cd2ab24ea2d72165c2cb069d43a60cd84baa1cb11840de4baf86f206645d78374a17f0e943fb802103ee047418b50bd82b24c0a85dca39064a28b2858c7d321620cbc19b89a2a163097c1a0833d12fd426e1d181f6a12b004c32b509180722b5a741c4731d05281e2628a0698af00dc307401f803e127a25ac40f096a10a2620cc2518ae11ac62050719cfe30541fc8ea0a0db4fbc955506992b2257c1998966a0cb0fe45f64d3b9b622f6c1fc8da6997736c45ed82551a7531b663a8c6b07e631b23ecccc70fb232ea831c5170a26371281dc5e90625314603788cc984305c423b84751841309e0b88c5108e6309a7a6cf4d20760ce4a05503ba07625da82dd2c7128204e44b55051928a0c844a1504f905a1832826c4d3250d40ae815860f0bca091a81dc32112d940de3199276a04f01dc8f6502591ca0c7c45a46e19f022afa206c40d0dc140168028bae83eb07a40fa80fca04750047bb501d869a302280ac4e51e8d32863438ca0a00b0c34183826ca0073e4c7604ffd807a4d0207cc0f901e607da7fdc3a7053e0a840298c869fe7014c1224c97806a01ea5c9cff907d92e465c88b9307f2325a02cc05907d53f9e1f78c1e9893312476483f91e353c8e3418666991f22d419288e4990f2e741224b91990e323c1fb8b909d073a0c7914fe188e633da7efccf708ee))) (q (q (ReplayFast.packedGroup 6 0x2a5c4ee8aa2998b37ac662846f1bf9346668c8ef908d23c0a784cd231e3211bc7844cd1846633428cac4cf100d42ae11988208bcf179c6834e799042091a37fc6ff1cf12e1e0088b5f0a0e2e1a82ad2510a2130b613c87a8881b008406a840c839330b40e4405989ce016274dd05518d538ae1d191949c1b0ab452c4d2981b6460a68ad37711712fce1f98bf2962749fc50c82af11e5193e589864e99eb47cc0e840db956a34a206bd3af01ae036c1f547b38f6642ac3d44bad99ea34541fc8bac9acb31341268d649a53467479584fd2505129614e84a5053d33a66748e9b1a520b847154ce793a60c044a147a98f520a72668c29910412b661088846941333446738e9305ca38324f8cad914120e144f852498f0a1d9a5e6c24f04b62f32918c20109e1342652784d31381280e50184d11a1133a667482ed05ca3842674ccd305c633a290ec8c3056e267a90dc1171fb142267fb90890e01484e9cc8469273547ce0a68113039d2df65be8aa0a3db07047935007a00e0ab48d451e3957e3ddc8c14a6994b20df4534489391260ab452c896b14a6407c4e251b586fa26d25d2cce519da0fe45d251a995422b341c189f6a33b2ad479587b326e60a72710c03d122d33468ce8cd105da38828cec2e105c634628bcc0b702c21674419515ba2920094922916e9e0b46c47ec8111062d090e123834b0485305e60b8ea307f23a0273ac59d02c130ee14e81ed03e639d24f6c1ed03ce07224cdc7a905411dd658c814d0fee045418b45dd87420e8c0b0423fa81a0df41c5899a82c305844f684a90bb9014e93a823f26ae014c21f4161895205844f640d98ace1dd206ac0d501b1071661d8f04838307140e081f69deb0d242504ecba2023dda58cc00f16313ad675a8ef508d63c121b7c1f706de3b0a73dc7f7062d3176242859897672ecc73d8c5d07f234ac654c1ab19512e260d781b1171139ee6088e7b07f23a72515ca2b28a53aee55b84c715652b569d18ae506fa2b52515ca2b08e23aea515ca2b1d95456626284cf15790d8e33583629d3f25f44c4838112fd16768d4930506ea0dcc2ce928a99d73a7c67551218a7e160a7d2c53f1f49446631488ac86c719cc33c8362a2034c148d48f48a17f0b4c98d88aca17719cc33c867b06c5228645082d49d77119c75d436d812e0db4142501b94aa29dc19c89709dd328744d9837f143d3abe9ce901b1a3e11ac67e4c3198623ba475783f71da9328e31784c09927493c95f825e9913328c6448c9299e324dc26988d6999b039c9de48a991520bac16f8ccc915333c416e8e14910f219c44388a89e3745e4319930499af202432b49ab89a21e8a049c09319ad22a64338f1a84e326ac4cf83331305062e4548fcc82ef09c40bb818aa1374624144508b89322ea424b4f1d8bc23c72718ce3117f72fec1fc8e389cd301bc105904b24bd399e7348e6f0c86399a647cc8f11d136ce6da8db30c7e36ba82bc06f12bd1a963528000a0ab31d41fc8b8a91bf4934474470191be1c0446b4ccb85c60bb46654a138ce614ca195ca1f14620e14520432384160804459431d86460c74195489d89a6227205dc4eb1ea603b421d80c5142502b605d80ad105516662cc845c910f09fc2884323910e0caa081c1030646456a7f2cb9d22313e7e795907b07d2487429683149e3b178c1f74f1ba20214422f4c5e90621170628b851b1cd516ee845930489e7170427985ba9dd708141d9495b898e44d443a876303ba1d6482a4887910e259c190895a910f0ce4443432394523f92081c1031dd625fc191897a9dd70cec1948a869d9b14f44b34ec78ace435a761c11905ad0c763e9833706392b661c1838f15b1281e26884cf140d02de05b91e315413af667c8d1b08ca348a67dccfb250e2b941c38acc9cef11a473b4cfba50e0e341bf8ad4991b15949104c5d99f632340d78c5c99f706c40d58cfa9bef3e7c21248a38ae64dba0f5c1eb23e501ee451807a8337066c2604d9d8c5e12f2195c25f0656097c50d832d12b1358e4158cf78cd60eda614c2d7263630a241cc1af1ea911262249350823304648ce407b9b3a3f2403d48339d7a33dc23a8ec28b4317943064449856620e203dd1590b4201ec250808101f6358c2d0807b0942448481684990102415c419803520fa3b343fa84ff0a020d3c24b8f7f228e4a2c22448338b4212849c29121010200d47668833069e21923dad24d143d16868ac85a10f6a01ec04080fb0c260d3c6b1c6870775168604087b52886168482b908d0bca184c1de909b060643949ff82a68f6b1ed41a98f1a8f6b45640408eeb1ac6492433580350f69358e7758081223601ec2d09057211a3bac18c8ec7270a0e9404080fb006a41f48f691b5217614045d5924f1bee358c2bd92569d8f097c91c8d251d8e3c7423b826925962ac285dcf1d0af63c7a775c3551dd53f964ad831b12bd3dfe33d86710c1d3b369c2912100f600d483e91b51d99368e6d1893e9d9b1fdc2808ecc896b12d4a16432b86820caa78dc0811e364f648344f1ba0ae3912775d05720d239126d1c95912ba1b1c4b44a29866a28a26cfc23d05f916862d08d9da70a489a2d0cfc90b4128be09f8a1e8b4345642d045518ca2189c2a88426910b32e42328cc08b4328bc040807b270a11042d08d9f205a126477593b9110a373c6e0907d0c1e) (ReplayFast.packedGroup 6 0x87c2d4842f0c16180c845849907a6154c8a582850a220d5c29280dd1d360004351871707264fac1718bd71b220fe46c24393997247cc1c993110c8215646f793071b2510bea0a862287a716a470593c9043e02e4144820f246e073c20984c300ba00f402c9161083648bc40f834b1ffa02fc9258bfd04ca4d6c07f9131024a0c643058603211612642a9914b22aa14441ec852514ae0f4c5c791c918823034171842f07f238725c7c38b171e16d46208c0d9f4e3b5a1e9d31107a647242bd842f1daa3c547778d691c5a0f042a382170b1e3e22217c2e31c3611ac71243d381ba0e2c3208b8f09d21d9c3b187530e8a11f41e9857b0af23bbc655842f27792e3e56292c5133d295e65c9187055a323452b45a99c16083c05c9237039e106c607805d1c16083c05c93c9246e073c20d80591a76087c144803d245e207c083841322c20d2c7fe80cb24962ff49ad80ff034644c43058603211612642a9847f22960a1428883570a4a03748388b8f181a4c44000869f0d4e1d343c08ee30b52305c2da846b1ce615722d4d1c907c6458c2d48e149dc745c42ac857b260e384a705c08300b937ee335942080b3017405c8dfb01061284109924b246e40bc01e91770cd645846838059183d37f68328dc49bf702e402e810124961104132803d06a212848bb918d122e0fc460f4d0f8cca491a65ec683264244647c345298a524c5a551cd0f154532e6103820d12fd317e18188a09137033c44d4c458af6313202ec0b900b92e963218f671c052e466fd86411bf9284e9688cb8940706ac648466fa2923552317c02500562e7a273cbdd07ee36da260c48517bd115e293822c80bb48dc91a805d249648dc22b8213068e3e4488d83bb01fa139c0668669020245dc91b821d0512207c2608427231219bc8e344c189c2104c26084590c470fac60f445780ba099422b834b077a4ffc8bb821f05124aa47c38101246e188c22084272312471c2aa866f209d188e270841309823e4c9ea8161181d115e02e826522ee0d4410f84570c46303c62280b7140614f460d46238d120d448bb84e1181e05849598e0b2446029222bc28924964c849ff84570cd6492c18b865d26424ffc080841309b24c140de8c0f2566317c68644578cae335c31286230c524d9489b405d8942182c301810122ee099418c84410932115c213924b246e08741448097238e01742428ee280bb017424b84590041115e0808413098612648989177246e087c22b84851426138464181610c5d284e06e93211f0e4ffc314862f197a224c803920b1d5e15ec5db462fa65e2e9222bd24b092e284c270862f08ae20545c84a13a642284a997d04724154cae26f81cea64b4db46d54c1da472307298fc613283a173a98ac85107dd0fc6955913707e14a0e94189c097733abc12d8bb8a5970994143829ca0df1944837418d85ea0632728d2a5084d32b66638cad173d07c604a81f10aa6394289ec13f245938363208d318a921dfa5c8cbdf174e00646188b9103560bb44e282ad13ad34367068aa098bf037462f853d26b1317e6988d0d18bd32f662c8e9b1b9e45649658cbd22794c4e6588d5d08da354a73bc4731ced391e72383bf19b94c469f285130a323b52986c4fd273d4bfe5d382e70031320e3198c8322812f2e629824f17954ba69f292e91daa146476952e98a26145476b4f5b9eb633fa96bcdff18a609346b349e18ce22782968ccc707f22e7a965cbb705da380a7adc2ed1dad1dfe28c877e9d7f07d49654d0d9d7e3d2c01687330d4e44a400081ab1a193afe67e8ebf1eb63b5265ecf4b0e661a9c8948001035632f289ed13d19714b2e91b80589a633a8469882ed1e49317e62f82ed19551c8e29e8722a51f2034925505586ee4fdc82a4fb98aee4a3a740c20d1f71283e50782af11cd382e7ca830727a933967408e0b05ca339295fc03b04454a2e12a8e00a4c324cc2638936a09b41349a64a138cae284c66b40bb841602ea6b2cd7b011232425e3cd6504b6093c5e351ab84623fe28acc7a315413ee61058fb89f5b3eb41514d4384aa350a630cb8b04aa3182721c4691c85067e009882d033d2b3e00d8acf050917ae2ed85ea9e2f304c1268d509df3115c651462f8d0214cc3174ec59df2097a622cec5188a0fe478b5155829a45849305005943a289c1c08a1e9a270b246894ebba2b23aea4dfc1ef137d367e2b88d9e86db15541b64fef816a3fba245c051091532063359004859f0b3c1bc4c27a2aa3202610cc21184d4076343901c937f078c4df50958d064252503ca0723554a1e2b0856309f54a0e2648a4a89e71e0c2794ac7a58a2b1a93dc3b728320ed2935d061194d316e63b81b1035e316a63bccd91c6e06b463b52618222125a92bcf4d055e31e2191c2070645494e16a82d3023a3faa928c2af12493cde79b825ea3e704fc7638a54a17719ac85d4ef384162432702d1f31de522a64548e049b4b0b5456782d295af00f456b4d819b2a36941718d809d973b2c7c0524f84720c528f9d1f319920b9c6da51f385d20bac65b519d9e520ce47ac4f37a0360cfc4b54ef993ae0cfc4a14ef39b2a36941768cb49bb304641684d1980da433a2ddc5bb1e911e5e6b787971bb1343e68c847508ce343a6f5c2b726c532b612a8cac80a71b9c32f80529a273cdc0104aa39a323bcc2378d12952f)) (q (ReplayFast.packedGroup 6 0x32025d7c3a3175d167e1d38d2e859f18b416743dd866a0f721b7c59f06dd12ae30d84c70955140e26d80bd0a05004e00986549b67083c05a932b1b43064c91b4d8f840e13b26c1d23b04d9360602c834e99bb44f46d04c7d8912035a2e0c5c11482289c1c489c298ef3ce4288823905a9316e62d8c7718fa06ac66e4d6fa17620b424f4d35a28246248744d33819e49c2296c0cf1039124624984910a5a0fb2590c50709fa2c8267bc20b218e03b2664cf8504d904f60158b6d0356002409e4c57886248ca606c28b23c52e966648d330af634d25c8c26700f52e16209865e847f08fc74f4b818c36131c8294b6384ee3fda5acc3f918652d466d98ba517212d066c18db505be3652598ce191c520fe45fb4b1b868e3f8c5bf91b1068e33dc8e84aff9b5e363c1ac8d6e8eeb36fc2328de88dcb146c372468da50a239232ccd8105b60ba45d5465787f238922eec35106aa09943ba445d9bd6235a13ac66b0ce619e407841ef84ea39040e3868d0cee19c40f784190cae4a021edc2f515fd09d604d917704522ccc3468677074619c41d283a707420a1c32c80b904ea4ca43278ff708ba134c1ed80bd0bba303446a445d97022d441718b6287b70e8c1d383a109a611746f542758ce219dc32c83a3074e2d1c5968b4116362cc4238864306b209d449583db14d92d161ac8a5296772e143208b828d1b0a1c01c8ebf28061a3405a80828d1b0e947a091611d961a345ac8b5b0af62cba346caf90ce20e9433d83a707422b242928c5716862cb458d8b451676418c29382db0d193b2e1d283a707422d5c2928b309d7f410457c822504da45ac59e4e6787460e9c1d08f2f14cd38f67338e3d1c6e18fc71d4e6b84f20a6433c821d1055397e73d83170166492a56bc3a303c607b40ca8ad6955b00b45564e59835e395e23986b9805e1ae272accc308e637c2729c0bd0a1d38be809892e9c5b3b0476b846f19fd382602c83549407280c67f48679c7e219a6c9ce3f1fd535ce6b992c9136535ce09993268c8f130c3234cab91c64824505476da0161db263fcd3904b2095c609448f8b0e479a130c073040a150413083b286c70d8c24744f39ef60bac279872e98cf02e41444c5582e2250a188d43906212f362f290b0975738b4717857b1b252c8e135807a937f3c9c025800d137e070c5d549e181123d5c350877d162e029c1c38b228ebf09ac02c45c18b820e3c1c68a1e8b8326cc1c589b689c74fac618824909be49d406d82871862137c795842b038a4fcc2a08f2518aa3bbc655807100d64ef226fcbcd247d135e7a48b5d1ee903c634083c921ed02b605e80ad1d7e03c47258b5b1cd6397c26b820f07f2301403d819301ea072226bcebf015a03c47258e6b07f230141f98e5300a23e12078c0f1015a3afc724857b1b2d03c605e80ad0b8218dc0d180f118fe00b44578e591ad235cc9e48e0909be074479e9113012e155475f84a10d063ea476540f1851202b431b81a301e222bc2bd8c6681e3137c70493c9015a3afc88985a913c23cf40e88b1901e2400425085c5101614142718ecb09ae119472a40f1a79238248c68b19015a3afc07844e39c124f240568ebf22263cf40e88e57012e3b2c8c680f189c6487c078916502ed135e05685c11c124f2475f84c322263cf40e88b1909ae3b2c21344d78c6e068c25184e309ae1d7c8b04ecba0024124250849728653826056861699c721ac2e681d30b2a4612665c03d22c122be0458f6921aa441226ec8a908bf332c7048ce2833f2c6480440ad915e02b45648683033e05fa187ca91214e2a920cfc8af015a040c564819f1d7e0c3c314865108bb02f484d8426861f22bc056830f1591067e2e185c50d06207405e8f3b0512194413d819e859b3cdc80d8333066225da056c4df115e02b483482cd093641ec11c8f810cba21ac2cb85210a2102b634185e50c1e17141878651101202b411c904108b902b62f280ad1e7a218222ed2bf03a10c3e34190fe859b507c05e82cd1eee3b9c45790691d7e073c0a68917061e08e4133918d1fcd0b364579069043a22bc8349161043e3b2c26e845d08be006c16644dd89ba3e8c90f85cc9d973b2c7c0828723f64c12773c8af043a41a2771d0771f8d09c61388ee323964732771c25f067e2a8275fc0bd1d7e073a76ac81526d53afe8b693c89d73403c92f41498cd6052236ac1ef24ed1a362a486d487871a341e14e73a61a14847b84e15921a49a445f4b038cba196c986852110111d7e3af80231605382e30490f09ad345bc86a8b229973064c03d471b80661c6a657c50109fa3ae2646cf932282437a620c187195d305e1128af925c51c8e15b87230f81303615d8b4a977f43440ef86ce971f056418f8fe087670acc19d83b295bf01ec5f34a5787ee481a079c0f3137e03e23e5c7cb27da128240fc3ed183d1f2e01e917700f6084c1d083bb0cd6307c9b487cb249648dc6348ebe8f97084c1d080f3016a424238bcee701051a8e19a91268c472b7c3e58ada8c171264301c5e31e6516a633691168a4b4af47fb442fa5222f9a1e9c5ad201e4a7a1c9c681060e22b2185cff90885073e26f81d080af015c18540ff9faa4b5a02ecf1704b6093c5df405981720404705820f017248dc0e7805d007a01648b0841b245e207c1a58ffd0196492c5fe935b01fe068c89883190512) (ReplayFast.packedGroup 6 0x2cd4028807b043e08a407281ef165e07d48d18b2d05ba2be417a83db02162ccc0cf8517072e159c02386f90ef60b1427c85850b1a162c5868fec808f0e9407281ef165e07d48d18b2d05ba0e8457c82f5150e0f6c2b385f10216067c59983f304a6149c28b82250db21c2c1168047068605bc66482bf15124abc72c9220857f03942208b3684530e941d080e503de2b2459741f581ca07bc597819f0a462d1a0f7cb2301ca067c59981e987f22bca072c19f01ca2c8c0fa40e583d2039404d81ef04520a1c1d283a707424ca47fb83a3057e2c141738b1e87472be45ab82f5169507a6072809b03de08a4143819f016a07a433840e5833e19bc072867107420e9c59e83a30b72020c2bd8b111126482a338c57b16d116e61d18671074e16e40568b191f96459c142468f8bae17e2337cb23033e07d659983f90af62bf2072c1f5033e0e941d0866f159215ec7bf91a315f20e941d383a1165203941468a5f14a20cc44b6466f83ea067c2bd8b5a8a473dfc8c743db95f20e941d3852283eb067c5998b2303ea0fe457841f59646067c57c828d0a4e2ccc28b83c107460e941d383a103ea3fdc733932905760f6c5778afd15ea469c37643db833e0fe45994359870624920f4caf9057e2c1458e8b1f05c20f6a0cfc66f16660d64593828716020e9c1d1918916ee2e0c0cf86370d1e22ba0cfc3a316ce0e840b08b3306b22c9c5c183a7074646245bb828716022d9c0f481a3115e2cec8b3819f050919be1ac83a707462c9c8c48b77050e2c045b38b33074216e458781ab170622bc31b81608b7302f436a435984de0d640f7828886b309bc57c83a3074e2d0c5b38b0f051a0a2404d822906b22d4a291c2f505ba294215fcaf9051a0e8c1d382bf16162d241acc2e116890afe57c83a5074e0e841d585b914be0bd4584422b88ee1d02072caf916562d5206bc10b02750286242919880ab17349c38e8e808742ec8c240279da639fc01380550a4608ac021911d0cd23fbc050803b1b8a455c7a28f5b284902863628d7b19222cfc03d834f184a0bcc18180d71aa9010e1158043017a3242021c0551af639fc18c80270a4608ac43183591c3a3d2438b86a506ba3b5c760858719fe043471681a304323b4c044802b1ef22bdc35a86b700861b5c3a686a107c6028406e80c3192e309403180e50cde0afc50d435990c608ac02a8d7b004e39fc1ac86a5943a371415a8289016a242a115c6a50456218e2918cff004e39fc1708f5b1c3a1c5e8ab8011238908ae1158c250d4a39fc01380551af6148c67f8ed30e2e280c0d781ab0076371412d8a1d1dd20e1c1ac8a271c3a446c431915726420a7c65547179366096c6e246a5804e01ec2918e7f1aca280c02a8b6119fe3b2438b860905da1a944ed4d658a46309402a8e7f004e3b4c01d8dc522ae096c7ad86a514412d86764852319fe39fc38b82ed24723b4a58dc943136601b4468471780aa3b5c7e791e88db74afc144466f85e60c0c33746a58b3a38b2291c05523ba0a2206bc1a322b501560138e7f1da60a1c64880551d62025c1158c2501ae00f47de85010a46371412d80e70db60b8c70e8caf1e863dac6aa82f30086149c11686df2362068c35246db91c61f2c25a82770fb63ba206bc22b004e0a1c76980d71cfe280c6128c911b8a096c0738e9e81af3b2467f80d71cfd08ae013807a80ab3b241438c9101162c8c01382871cfe3b4c0ea822b19fe3ef427e852324e60154347c1a3010501566128c911b8a039c12d850109fa009459980a10d3e1b5c02a82e31c3a32bc7a18d5505e62d8202ac9b311c648bc91b929b00a908ae6128287192237140738c911cfe06ac0928c25004e3b4c12d8e9f01af0bb41708f5b0a46382c70e40279cfe3b4c124826504d637146aa8c25008a149c38b8125004e2c6c36d828b04561b7c93681d51d92035c2428ec1078e04343478d651d62022c75f8c909acb10546488a030d491b6e36d8d7b163609ac38b82651aaa092414381251cfe280c6488c25004e3b4c2938045042e075475b80010d3e1b5c87682f31aca3ac41e2808b0d16042c08690031c39359604b8555082610c48248c8d25491b6e1358c250e2e3b4c1328d551b8a39fc137828d22221b6c9368f570dee3ac42098ecf035e359420a8c9096373b4c1328d5504d630946e280e719223adc1438b1a9d7f3554145822b0db63d5c75f82871af53afe1458ebe963735ec14691110db63d5c75f471799fe087c58d8b331d9200f4304871704ea177258dccff01064f241358c251b8a33fc599875f23ba324407382891dae00f473f83191c42387417189190c863b2c58d8909258a22e2765c90d07022d8c4854ebf8dee10547584d65804a039c04d8d7b1aca444492280a095ef3b0471683c7021a2bda74fc9b30a5e238a74bcf7b05da49bc3994ca9995206bc0d68c84995332a474e4e41a20e3a5a679cf0908ea11a4787489fa27633cc2398f188a33190428c889e9c33066c2704d8f9b1e13e43bf4db58a362ab26c7c5190b7e40c47a54c41803230c41768ba6937f3f648d8811127c10a562b38294901301ec5cf467b9012196a33bc1ef137d0ece10283b28997132c62040578cf6015a1b7c67706dd206e0f7881a8387133c6c7419d833a467a0dfc1c303de06fa697d02d211512ce96384b2894f082c2534c818cf2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x444c299867a88cf331423a8cc108ce2e923d3c0e70f4d1aa6550891113061aa454543659f2e0d940c28a00966b33cc7848ba508ce346a23accc508d211d46f74b33826613e2597c5a50cb9011e0238d8080ab011c02a4275808e09d2596c04725352cae0238e088127011c0494b29808e39ca078c04701e11d7e023875e81e7011c0794363808e0d8a02cc04700b12c9e0238cbc8727011c1c94b1f808e4c5258ec0471bb12c4602390be8393011c0e44b0f808e47b2586c04718b9070602381c08b33011c2cc4b0b808e34ba584c0471fc92c1e0238ec28233011c08c454f808e153a582c0471f312c060238c2895fb011c6434af9808e3f7a57bc047228d2bd6023901495e7011c64040f9808e03e2578c04717512bbe0238e8e95d7011c71a448b808e122a567c0471a01248e023892290a3011c42843c9808e0f22456c0471159286e0238c7283b3011c0ec4a07808e31a2272c04709c9280e0238c0693e7011c5ff49eb808e2ff208dc04702351ede02387b69017011c4054803808e200a4f0c04713e51a06023868083ef011c0fb42d9856e0b62490ca07099213442698aea914b02d403d87cb0a5d218e26982011ec63ec40dc458b88e6162a427c5b31749203e1c184f88fef07cc9b347b3808e024c142477f8406436a1ebd25307ad1dee204865e8edb205483f47418e2e2eac1768ccf17420fe466a471785c20b8c5d2470b83f63aa237cd2f30a7a343a377c00f003616da350c00f0d411b66067826b24811b56132821f043a0f6a362c5c50b8614b235bc3831241148e06785228d6b2ce41188e6b27fd1a8600d8c2c8ce33cac60c45b7a156213a2a2c06f0e0d14661a393c489bf14f475c42c980220b248e84259808e4b9212bcb9d04d9094608582dd1cad092e1368609045108be99f8a5483630dcc0b0413da312105414440ff881210fa02ec413087d008e124807b000b008c12881b1049603fc09e8023179601745e4809b04923d2c39986a7000a137c8208f13056a0002051c2f31e7d00167a5872d0efa1cbc3c187330d4e1cac36b802d049214641278f5f05c62ed415a82a909ea2fe47de80a30a0200147a182f3045d06c6125813d01fe008c12d824d01ce06c2127c2ed0c82363a0d8c02d1ace3d2c39986a7000244a46ab805d03622f1c2098d58849704f401182490496095c12d824d177a093c658803d2082137c23591611ab9093e1e8812508ee4c4c26f86911ac1092e09e8023049e2f241258bbd04b22ed423b846d09be311c3488c3e84b3092401e904109be11ac8b08c3e849f04f4011824904b2093c5de8545173600f482084df08d645845e1454588ee11b426f8bc50d222f0a07fc0ff027b008c124813d04b609347e48d52827b008c124813d049e3f245e0413d84923f2461140ff804604f402e80ff0a8a2e648ee8bb481ff04f401182490a8a2e6401d80ff22ae137c14386411a622f522a2c02304a315ec07f413d80460924632825b049a00ec6a88d6722ae0a1c26f8d370c8215248ee877f1961008e12480231f923f4c2db813d18ea0a1c01d8dff197635c48ab85490ce219048ee877f195904f62db8dff1976008c2db8d47008a09247e48fd304a200a428d8f4b0e561ccc397872d0dae1af435387830efa278409e8cad007a3ef482085010ce214647af82e309ea15146c88f43022a0bcc11786ef0d4e3e34000413d827a06ac45245b7804609247e483f91fa509460118251177a1a84656847708da19c46a286910b6d1a860118249007a4104338846b22c216da128c25d04a2351a2dbcd431bd9008e1248bbb17d6094c5de8fc917ba16dc5f79041195a008c2368be717ca1a462ca91e880472fb45f58249177616dc5f79157007631848208cad197609247e48bdd1e961ccc35386bd0e561b5c39691570046004428b85270356278409e8b6d0002001400480850d720b845eb8f3f05e608bc862817a8b6f16942db8cad04923f245ee8bed0d222e2c1438bcf1c1a32ea348c24917da3f245ee84771e961cbc39687830efa32ec17685188b6f09245f58fc917ba19c401e86a117da47746308f4b0e5e1e0c3488beb0a2a161c65d86410a7e16da352cfc925651a865ee846b0d2345845f2467197de4a2c6a4466f84fa008232cc265195e088a2dcc75b046e0e922c6c511050a18b4567458b88e22e9227ccced19de15ec65b40b3875212a4069858b06320c9419d833f09f2170412f85e51d4e02cc05c821d043e38fc4c3858d0fee09f4144458d8bca3a9c4308313059231da2c5c0d3075202cc99f82ad1dd60666392876b1e59034e4c4838d128502ce0b080cf04ee1db406982a10cea0de40f1819901660b5428080b901fa0e8483e40b3819e09dc14e880f046202cc03d92368a4709dc1508675074113e627c8523150e0e345474523871e0e2456544f993ce274c1c589ea87b709dc3d943a7856e3f421d2c27f04fa3ffa06cc39f01b10dce13b837303da1db21d1c41f05110e8613b80d306f2066410e8021072f08cc3d442c58cb22d0215fcde31b36379c8c78cbe8453011c3af826c81db0abc06280ec83eb09a40f7c93f03d304e44ac419f8116151c64f416f878a022c34840e5882210fa023d177033e039459981e901ca011c58380e5166e2cd402890d900f607bc59783a507422b247bf80831b664174a18404781ca) (ReplayFast.packedGroup 6 0x4a3a446ce910c7e3a32227c39d07320e6c560438d871a113a2b8d2e120750eb666f8ce10af632d20cac21103290a962da8ba4848304d4268857080ff1f1c53e802304921b9c120856f0d0e0eec0f3843d08063f045ce84fd00a640bc20884130812309c1118fbd20660eb4008828b0c6a19744468b2100fe3af415242418492008c53e80530d0e40bc1228241001a005c793828b0ae64b4c1db84410822104c20491ef143620cc152c2a5284d29f6124802300f64fb47958fc924cd29ee18c821d04ce3b62538c01f183d29a678086411e052986430810288df3bc477f846f1a2129660ad929c942b1944329868093bb118483d8f92939b26e4466820b1965053e01e93bf039e053a4d3cb85088526462b980db2706360a4bad3370b0105a658281bc82cb492c0b48164890f121c24c41e99ae624fc0f4896291ff16549df489b8b2e4efa442ce551b7d21e633985e3163d2146025843e909721247ff47f7892e10d43fb480d8b8a170c40a8f22900b4c1443c43059bd64dd216bc2b500da0d045df40f99dd203e44db8383146103e61c491b480ab14842cb830503c6079402a862905ae477c00d8d33220603e4402405580aa20168e7934886d704cc1c484f880ab165c2e6836b1c160c140f181e515ee165c2a7917700aa307a1b5c30503c6079407cc0f905110c162cb880513222c1c182862903ee0dac40680b9246d20365e8807a900b02e406691770b2e446c14491cf100a18a413f8511101a1a0c3048851183d20361a88355043a1d6a402c28903e6165c40287b30a9e1732402cd33019e317a3bbcefb1dfa15ec6ef472192a6252419989428dc739dc27c45dd818a33da0e9d06919b9073e05693c9207e073c24e803d0a4221ac0e985dc893b4f2405681cf0b8a425c0e793c9015a2c642e185c5093a477487982891daa153c57782850ca2498a0e7c0bd039d1b667b591d08d6b40a47d646ada42622149cc46a1a276227c2c58d228ae34a5c81e449189220faa291c6e11a5112768e985971e821484820803d277e2b5c878834b0b723faa1cac3ab07290736037877f0d5a05d20cac1950399124e56a8aa1152a0e0455b435984124202153c8d706b2243200ec2a7003a00161458004854b072c00e81cb054a236c15a89ba854b020c03d83a9133e072c1259061054a4f14249944b1cb6214c6504493826607ec249849d17460cd418f8a2c893b01b451986c71491124e494891f1276134c6ea42a58752267c041807b06920c6409982a5092623b2152c2a50045124e0998a330eee28b2152c6e71f922e9a125c8ff049625d4249849d142a0a9403d806d00461a1c81789cd01062964099910f100a2e8a24ec493039612748c8449392ea124c2918a7106622962291c493093a28548878a58893b14241254493839623fc4ba83cba266098e03782030ece1da435f8f511f89098618c8fe2849729f40e588ff041625d4250806f286e0f64125884b14f64234530424b839623fc29e820b25460ce452c41cb83960ea4125849d000a25d4153826282cb05944064005849601ec24e81cb01723e842208493000a09844d382b30795098611282b304c1127612581cb142a033c03d9241093a258c9268331144112764dd83891441124e1978f6e84c70ecc19d87210dc601cc131429d94d2263c18d89828393313c6228be88327083c0c980f70391092e36c81cb0752092c291889b053a33ec24e84930a46184c1388ad31cca4ada249c3a9053a148c44d8cfb093a1b14986827122ee124c7fc826d24663912249c0cf0752087c40e85950a46226c67d86c510d6074c56982710b4a0a7424e82670ae2492c9a58493216e27745684571843a087c8bb930d01560a1c6718ab507d205da24ec75f0d8a1ad214ec523019e226c67d8a7f1ff24ffc14e88490d4219d42b890950d6a087c40e8d83246612742e846b58d6a0d4253fc23114fe47841a88609008d29fe291889b19f6128424c86c51f39226e067820f0fb602d46d081c884971b64125889b04ce1f6a534c331064a2a2a44dc24b04ce020c36c824b046608c411a889b019e087c10e8265103a29a405c80cf043e207410e924b246e048c668828894d3184c432849920fe39e41438b3b2295092e44d86d914d2092c8bb8c0e94d34ffc5348ff90d42174406784992296087c40e4a698cda19e413586149137072c1d4827124991ad635a823127fe1a8433c821f043a1d7c8788e7a8db31b640e58975040a296419890988db31b640e583a914b229a41c4838b139a472410780b5206a388487946d98db2072c44d89cd1b6629641c58a7e91371b640e5838914b11b660e58975040a43020e5c1cb0db2226c29e8a7c8397072c88d8ae30db229644cf889b14fa0ce42e58a7f0ebe2b32571c6d914b2226c53e81cb142a01ec7e4802324ea446c2e58a7f0b5e30c244dd3ed03951b660e5889b03962c8c9ec41cb933e29c40e5827115c61b644fb8083241607ec25092ed0df11b660e58ae304e2033c550924100f61b646d9853d0b962b94566c5af1cd9072e0678aa1133e497c3b28791168227dc05a9241041e427c02f807b00ee01e465c8acd1b6607640e581f715ca2b5426181530c3a433c32582eb1d592d064cf925f0ece1afc92a8ac5167a28e41a586b4967b01cc19a8178967711047d04b37937628e494c8a4888eb)) (q (ReplayFast.packedGroup 6 0x47747f444398b6a18741c290a0860b3d8c3a884d4809f0e24a1e4015801a005411d882a806300c488a804e857f0c1422e404f857e013c60c4031857e3064018804fa5fa485c02782bf1fee30647be8e4d233a14942f28035172220aa018c439009e00c415f8c190cfe37dc7be850f04ee05846174439946a0afc60c8fdb072e3e121dac5652199013e027866b25fa285c7268c1917220ed457181e51119013e50b83b680630afc60c8f7d0062285c726843925fa01f40278d6315c510e660c82bf006201f40278fdb0962340c1438c2f25fa1ea421c8ff68963306415f867721b110e660c82e716463932002c0051a190afe05c82890852306415f8a250cfe12c49e980d1260210e42b792f110c912c660c807b084a01e496680970962182c5124a3580f63062512c4a12599285e5918c1893f746942fe40e580fa039422142cf80f609ac5c8803513f621947308509059d228607b8288859f01ec13589fb1d0e39bc7018f1f1d4a3e1c50b85251e0e064c07a80fb02c220a416788a106ed285e1358b9120f612624fdc07b04d639bc5c88f1f13f63d3a425cb3904f2212a4fdce6f1c06127c83d8ae29383184c08e44498892484409984b487d7040c30b41ef9ae607ba1f4c3e907d6141c53e46598cb200345c348a983be412a43bcab313b62adc30d887688bf117c454458b8b1634b24b3c82d0c2907d66b981f492b7416c125495386720472478c789154e0a4a452c79503be21d2265c4cb0cc2296244fc65109c122368a2807a890f121c57b487994c241a2420c94309a6262241fc88d1d25209e8d291248e274b0426791a10cc21c4a14dc431084d015e02b829a84a70e0c129410585be0412318c6311dc113361c784cc89e700946664397801a0e5a232c125113d117e590845e8593006c164424b8396092a0d0c1a119050dce105895a85370a6c58440f388ee13ca01cc03901e505760ae8d2b19fa119468f415da74211cc788411d904e270408e8a4f02ba47dc51a415d904e04744a9883f1082209c08e8d0902ba285c109880311e1057608e882720c2254a08ec11d02ba28fc4528373104e21e4911928313824ed48094879914a04744788841107e2cec50b415d823a23c44528629108220fc8308a1702ba4df48224373a4d64e9a08ec8a5104e270488d8a3f12ce27ec156807b142e0dcc7db825f10f20d5408e923707124bec66c49fb92ce446c51f8827138208048854967a23641a2452c8271382080452384d1146a229447890450eca3ebc96748a5948e28d441389c12236259c80f8a3e80a7014c7fc4827914a28fc4fd81cf104e4aba452c1cf149e2294478820b144a285c05e850314960a2489a826f1dc527ee4fd88a5194e289612f81cf149e418451a9059148d27ee51f93a7055a285c03d87da904f209c51f49e187164aba413c827149d254e4e08a3f149e259c973929890f3259c98e89c090a3477427c47758eea37c240dcc172161200e0ae90448f97254c19889fa8f67110c01946e18dc21132184c8e7056e28c20fbc309052e07da3c9cabf183d1d7e8c18c1e8e6311048e3470b97e62fe2360c083039e459a2e8c4fd0a0e178498f40d581aa110a23fc5e510550eee24f8616829f0f140a7431189ca4efa17ac683157e21e460b8d7881fb278440d85d101f9084e9ec80b9210e0afc91b8f911f1e032c17a93ed06a6084c1dd86691f92492c1888377060602e415f8f8f210e48dc7c880cb05ea084c1dd866b27da0d4c72f911b24963f243e5831126720d5c1d48ef518962e549598c0f08fe06ac74b842288ff2ec467c83f91a490c4614487b30a0a248c53842f5a2360d343af93391fea3d1c2c99346857f409c03d42bb826605642eb82bb0d821c2a129c185214508ae7a282b91e69067e5648616831b1814329917c820b041436b82f504a647d4003845681cb014442840d581aa03920a7c0250a26067a019c0331bbd045e08b8595029d00de29092be80670c441e88be3164645dc6cd8033197e36ec6f1818d1b1200dc6f3822b1722350201bcd9b006632fc0c68521006a088c8f28036831b00cc15f8cbe80671c6c3988de71bc645dc03d826b1b3617d46dd8b911a8200cc23f91611b1206346ee47318a42020c13a81cf214a2894250916720ba1814401447f857e32fc08a9226857f0afc03d4037806e3502234c47f157d00de6f18d89006e379c1158311a2ee36ea01bc319044a09b42348d8905ea0b7401b8dbb07e637241888a8a88d3377c01b8dbb08da37748bf92fc857f09ac6cd846904d6366c15f8dde88d3099c135846905ce36aa234cde108d2378409293971b563b746f24469839e36ac4ee81af1bba11a44ed42bf824a09ac39882bf0a4243c2398d1770e6214842cb85cf0ca20f243788d768e63378c8bb8dbb0a2e099c6a085f104d6379c175822b08ee36244ee8ddd091e1cc43c94b4591a2246448592c119292d0e041920b0759064e07a81929683172c9608ba49677129c8994b2185d20b9c5d24b05853a2b5c686831f15892b8e9ec84031f16495a56bcad7055a267a56bc1cb24390efe72383bf1c85260e4c18a211a3224423bdc77b08852b567b282b724152b4604184f887630aac1d84acd9ea61dfa560c06f12fd12469e193c6886b10d42484a7f8606353a427d1911e523fdc455884e94fb005c7f8416382c6) (ReplayFast.packedGroup 6 0x12640c984b30621089e8bb80f7084e07640e1905d0bfe315c03d80f701ea03ec144809715f212620ecc1c320ba1104919807b226245dc1358e45044e070c8bb92bb00f601e407a80fb03b24efc68284230b2a11b4786857b1e15089e0e5828b038641748bb844124664aec56b8b05055a081c8468622838703dc07a80fb00f601e40e190dd172217142e18d33027a01dc14482270cde09f4414827f02324d1a113c1c3172201ec13585c301ea03ec583844d01ee073c567807921ba1714699813d0d06196c261911b0b4a01dc02f844126962bc430184f9075a10fc27787670ea61f6458283ab08f634142228b0b02a61e54113460381ee482c4ad82ad20261e8c63681ab087d04f63288629027a109a0e1d11b094201ec435821f21e209ac10f8b91036706cc30b4145807a020c0a68917039e04443278145038624040ad930306324f8429241c3828a020c0e7864f007a332c58c89170c06336c95593290a4a42f20a2ce810106073c3278f29007a245c09b919325d64ca44808f81028a4aaa0aec15d0c9e073c15f84d1026e34b42bd8d2a82bb04dc2da8e810386133c403844507a205742bd8d2c8c1718a47c341c3899e16d495a81c28b8f3cc49288a66854b04dc152457184ee40da2a2c6a1037a43940b590230ae24fe43184527a2ee1514293456f862644042dc8f488a4f1e2c30b8b210a4d15167f180828a4f184c60e40d19622034458e44d599ca1c5c5d582ed199d05fe041817e887f10fc4eb8943064a274a21fc43f12920c6c4a2443f86620c7c4f342959d8a1c8419c87ca83c307843798294877f255c9f388b486c331ec0d58e328653107c019428f877e0eb2113c97f070626520d9c5e91591069605c844282e706f40e540a3a0d20eea009c0a30752267c9eb81730026276c4ff815b22661d9c35f81b3034a26ea0d9c06d0d45069689987631f6a276c1d4899f051e1d1c4f440138752267c051806f27ae0ea44cf8323014605cc04181b302662ac489987670eaa1d8c7da8227051e398c85783d9073a0d340ad81a5018a031c1258aab222a2ad413a865f0932269c3bd84010aaa3f5c0098876851f052c72d824b044a159c1578788844f4f5c1d4899f0646028c0b98083036604cc55891330ed23d443b1870f02b635cca13898300da0ca486991d701d6398c125843f0356512c8308ab505722a54137836083670ea44cf81b306320d3444a8527148506ce28483ad0752267c89987670eca1da435f8faf1ea206cc0bd8a21063e1f1c51641b383ba077c0ba806d01be28840d987b10706130c2648a3310fe29120b9c0a30752267c9eb817313b614244dd828f0c1505ce9eb808301460ea44cf832302e6135412583cd0b8e04cc2b784f906920e0c2a280c5055e01b4113887526a62b0a2e3c173079a135412580a327ae0c8c8f58a208adf0ea44cf813309f20eb41c1910f0a8b28cc41e883b2586130c40144d582e6028c9eb80830752267c1e6906109aa07d4510880f1465135603d828f00da149c5ed81ab107105ce9eb808301460ea44cf83230a121354125906102e6171c2938a4882e705cc0718387152913561d4899f0106142426a8f6301c6434c51044d581060ea44cf85c7156e2924036910f044e13541d641738be2134c7b187670ec61d943b786bf0e1e3ebc3c8854502e6061430e86c70f561c5443190f50f72192c42f8a8b0262049c8ae89a90f1e030c9ee4173952a2b0c099831f02b205cc1d6834d146515167b187630e1e0d247c082b921ea151454a40a3a7ae028c49d80831eca15bc27c40a38c7a18a49eb868701063d9448883cd20c223b4125828f221e028c1a4891f21fa4eda31ed3d71252236c0418f65101e244221fcae9087e2aaa305d10f0795171e5028133156d15be46d838f1221149e14784b089ab0d241a6891f145a0ad4258c06d1011115e24c8616887f443c93e43a584161a4a1cac5d7065a17e21c8c20b24be22a475643458cc61602147c07f003909d611a8ff882ff324c0fa8ba482771b9c1e78a7e8213014458f41078c6e2d02071c38f1665035e341817e8147020c7b283ac81430284039807111850286476806f12c502463438966800701ec01786bd0276041c0038009000611b423b80d70d4e1a6c09283d1049202840518bab09623d741338dcf1abe149c8d98d7f08da11dc1e880e31dbe02448828c8881c711dc09283f31eb9028e05180a1049200bc35e813b0212041c003800308da035c38c869b04d6099c01a827501c6135447f40e39c4a2d3c6c58d4b1c0e149c22b921523660be41478e0f1c4e0eac1ca83910c7a038c1b442758a42226c13a8f3f238a3a9c1d28d928147028401786bd0276041c003800308da11dc06b87190e1a1a6c09283d10c16092413582670ade10fc1a28e231ab6028c22b43458c2e14842ca89dd1c220eac1ca83450c6e17c42e3460b975606f4258c26b04ce2772050c02f0d7a04ec083800308da11dc06b83d10142312c290856f07f22fdc2588c3c8adf14847148f0b0963226c2cb91990b9a3cfc1a5915081431af4001802f01ae04ec258810708da15bc30580a107eb1c2c1fa83f91c3d182e32b8bf48adf226c26ac1cf128512c62368477024a2eac2588f5d07f2310a258c3d108c21214618443f9b1a27746f4443d887a105421f445d82b235b20cac211032a))) (q (q (ReplayFast.packedGroup 6 0x256078809300aa084c0558c67012e1cc404a812102760594646810327aa05840b3cd951a7206920b2c0f1012602e4925903b062a46c411e8531027904ee02a85070b921cc404b8093042645dc3048607069e04ec01181638b82303a09dc52b047a3e5414241218a0e01542e480f1012602e4925852d02c6048204acc670e62025c055850701e2024c05c924b012a14b409d8121850a32349ea409598ce1cc404b80ab01e2024c1098095008e0484181823d02cd048604982130156319c04b8731012a2cac023850701e202e4925805522ee34cc7828317050a0db48a0812115d615d409e40958a0e03c404a8c8d02ca34cc0b3d3d5050905968bb821302060154049852b206642a40b08e30812b03c404980b924960154109903b062a46c411e8095096a48442248c5b164213e209ec21322ee024c5d3844917bd04860908b5f06321a8409e41638696493a09dc059249d02ae07880b9012648dc28880ab0b2a36743988288815703c405c82890a2205940418093246e01541099177012a04ec8c48161051613e40b180ab0396133c2688c2112a904ee0418055042645dc316837725c2068441980b702750596049923700aa084c18c805902c6058431682cb06ed058e041821309f24934905413d80462cda09dc21322ee4c1441981cb055a482c4fb88dd15c103c605c9177084e155414440aba2ee024c27c8daf182233ac71b817115ad0156055813b00aa18248bb809301e2307c09e85750a9e319a09ec0ab027601548bb80f115de02e409e40f1827601542e185c50156084c362876d102a093c1a74055842602ac1aa835102760154049816702c64c62055c0ab042603c4834917701264d14055821301e241a40568164834b03e499141658426020c5a1801d075a0acc0f740f18156084c056813b0b8a170c04180f1102a06941d6844902c9069609d85c501e202ac109809302061bc40b186db247621e20b2c13f072103c609d80ab042603c42f285ff07d503c6056813b0b86171434180ab042645dc34086db0c4a189c314889f01e2093c0818391027e493415980f881e3462ca1f40ab84ce02ac34186150932024c0b2813b01561b142e2868304ce02b48bb861504da087417a84970882069407893330a9a48ec1d1842681e303c4144856f0c4e227c78d8e5085eb3cac21983e707ca0bd2055c267012604ec8bb826d0a420874189816501564fcc795843307ca483c3408653261e14842ca8511084e0a1c2ab40ab894202aa0b2c09302c902ae049849501564b62189c49f0f25099e335813b22ee024c22081670bfe178c13341678276164429085cc827704ec18c821302ce035c5644167829204ec18c81670d06182c30883710931059e0a4813b039e020c18c821322ee024c834827102c60c4c1d58f4908c24c140b38870875712840de413b888204ea0b3cea71f020874689413ba792059c109865d2642130c041813b16860eb438887a3208e112485480f8827702e404992372496197426c84c3264205249e4816704262cac341860b0276411c38880f88277024c1098047010645dc90584f901f246a42a08eaf260a166450d906d062e04ec5d341678126016430b80d70941058e0b381628723073c5a140ab8156492a1b8c4410af90d8e2b289748623128c44e84c913850bbe2a3861f22510a067638cb314dd09f629e85410239099e60f8fd71405093e72793fe844f01bc1c841f19d0a29a20ecd1770325070e8e181928367022454d8272833700f47b54193a4da00ca0b9d05711d105a623b824e823f41d43a49044823712843bb411982c20f6c84440959c0a025207ec57b006503ee4b4838b12b103de06282af10e903d65478325155102669768cc2812722848bb8092812b2d4417789e2812703ec07a80f700f601e403b81c303b2104c07e80950502087c13580930326121c2508c091d0e3862049c07b01ee09ac133821301f603d403c80770386076420980fd01320a0410f861301263d240d9409381fa01ec0e180f704d6184c1338213012603ec07a807900ee076420980990502006c0b9821f08820d8c08c83bb0bd22c1c580850726361a240e78acf0a8a09c2049c0fb01fa024c0b98441038601ec03c80f5091646b42468f770426501408ccac906a2185a07ec17300f6087c220807700f203d407d8021023203f433986690cea154c88181f106e2099c4338bd320a903f607d80f500f601e403b8021023605cc220811f0cd603f42459185235903f608f866b038603ec07a807b00f201dc10f8173004203f41138af9033612640b4419b81f601ec08f866b01ea2be403c80770042046407e81730386110407b826b08be4744109884703364e343ec8c6d090610fc0d592ae8337084c002411f80f601dc07d80f501ee01e40ec84130042046c0cd827d0a0a03ec07a807b00f201dc0e1821f01ee076408f8cd709c1047e03d807901f603d403b802101fa03dc08f427d81f603d407b807b00f201dc0b9802102323b449a342278a0e142c2c6417380f6070c10f844100ee01e407a80fb051609ec13c852d004203f408c811b229637ec11385a31ade05ca113cfc1038601ec07a86730cea0a8c3e891e10c1e2b241dd41d98882109c0ec91c70c5612dc69a821f0a5907662208427012e471c010811b1ded070e0e185cb038601ec0ec8605044e) (ReplayFast.packedGroup 6 0x12840188b9100f609aca1d819e808f00141e8803100f609ac00280b907a2011c4c885290849011e002807b00f201dc6be80b9245209ac10f804707a2015424c848507a2001475a80330af6001440982ce80ab001430283c909ca41bc9df4047a85e184c2e89411263e48cc2a5840d024616542f3400d8172003201cc361075900360808005800a19e43398059014602cc02b800d012a02c4854819d007a051c7de8113022238ac034400d80ae028c02c80050cf219cc33580550426024c2f280470206003401190fd2152058469c400d80ae084c04980050bca011c02c81030166028c33c80550b821ed400690a9034a0b12006c00d044213fc00285e50166028c33980b516fe051c089811100724d1a05ac0590426040c0498057008e02cc05183ad0892103a006c0570426024c00285e5008e016408185e10bbe02cc05186790ce619ac11192bf1f7a1444006923715fa261c01184dd034a28ba02bc059000a19e4339866b00aa084c2c88af500ae17941e483ea8167016400286790cd601540598af50a42179461340b3814646c402c80050cf219ac1099177012602c42f28047020622b41d690a908924d12058c0a300b2001433c821306aa41a404a83ad215211240e940a380b2001433c86730cd6084c049820f24821f6c06580cd0162066c7f780a301a102c602c80930fb6001433980b5246e490406580b3007a02c2059c22300d313fc9a34059800a19cc3359177012602cc02c822904ae033c10780b524821f6c91b80cd13e640ac03440cf825a024c00280b300b208a48bb80cf01e204847248d970af6392a096c093000a19cc33580b300b2095c114821f0b360c34579852d16e1048604980050ce619ac059805904ae087c33c8055042604840b0888706ea0a1c91b4121800a02cc049822900b2033c078809317f503c6109809322ee01a456440cf84264d2c04980050ce619ac059805904ae08a410f85d300aa45dc2ef85e50a5a091c8c18f27019e13c43b1876b18622f7c5d381d505d645c42bc86390ee203641cc8a54819f00142f28093016608a410f85df0a5a01648c1917702ed02ce10f80050cf219cc335805522ee024c2c88af500ae14b42f283c90ebe09b2051c3930bca17bc0514095842601540b08093165641a40b340698bde0c4a02bc6011e8d001604980b9246e492c00289eb165a1f6c107809500aa084c8bb84db00d219b433a931b268648642e780b300b2015c0238b2b062e183498286ae81673f2c60f40ab954a4b6c5484069800a025426d8055042601a4055868901664c1400280b9041e024c91b924b13d62cb402a8213019e3cac49183f120ba011c2e840cf812604f2059c0050172024c91b924b13d649048bb8435183d02ae03480b9000a083c0499241019648dc92589eb0fb6015434080b31fde18b401e8f6b19964efc50380ab01e102ce00280950172024c26d9237249627ac596805522ee18d440f4069800a025405c809309b648dc92589eb165a1f6c02a821309421264034868101663fbc3b9863504b20fb4307804709ae090c18b40b3800a02e40499241019648dc92589eb165a1f6c01e8f6b199605348a580aa80d3001405c8093093249040659237249627ac3ed866900d200f47b58ccb268e14143fb4069800a02e4049852e800b025420980050426015404180cf047a04840598069267613e2034d177012601a2059c00500aa02cc04180cf09f101a613b80db174d0016109934b012a130c02a84ef0eca3ebc3b187450106048406781ef0882068400281cb016e27dc56d8891111e2b9485c879d02fa04b438383df030601a48db8b6e834302540418121019e07bc109934b0986015427787630e8a1d9c3a984e1047a0684222844108f616941178aa9153e041c12784b504ee42a42b8923d1a3a2192127c21322ee024c02c88652152295485c83d9174d08be109934b00aa13bc3b387530d7e2e3c95689fd167a08ba11ec16109f108be02a821322ee024c182847b14822b2c2d280591f3e2e9a0f7c21300aa4d5427c416594aa25c409989ca82c74cd4117413da2ee307a067c13d0242025405c8093246e0154109917709c2482c22082b3055a256c0e580cf03de087c40e85070fc2328c1f48c1e827b048404a80b9012648dc02a82130932138490582b3055a256c0e580cf03de087c40e85071df104860418095017201548bb80dd18b204846dc8c6b1b8a022c2a391290d3e1cd420384a309c1048605c8083027a058c8bb809301ba0594090846d093213045f24165812a130c05c808322ee316404980dd07f2376c74d8dff06c64ef20b1d1770126284a09ec08322ee02e462c80950986024c06e8dd718e237d46df8be7277a0fe41b1412197162fb48dc8be081e3084c0498b2b07761b645644095817245dc21380b9012648dc8a18094815701549df821301264aa47438499008e016487c409581720a2404a80ab043e024c10980f1165641a439c40f18e6201541099177012603c433a86332312058409e40f18e6202ac04980b9246e492c02a821322ee12f4078922302c23d24090813da7fe04ee9f980188243084c049829910ca0c5c02340f18e62024c05c9237097a025c04a8221043e03c49258055042645dc14293471f261d6c09d935f0a52048209dd1b124ea04f2090c31500462bac0b140ab8a42)) (q (ReplayFast.packedGroup 6 0x2452028c00d118d0136006893280970c4444e8a4c806b45dc006805f006a01f402892bb009a1abc006804b1fb61654a09804b0a4201a402f800d006a1ecc2b5840901c9012e03c8035001a01f4028805f00b23804034921700963f6c2f88865020201746e68dc30a3a11c43d9843d18da37fc915872f0e5a1e0c3be87ef23b50166034805f001a485c01a807d00a23f6c7be8b9100b2374c03c847f10ca3a1c08082fd00ba3734006805f006a01f40288db708e2145490b8d990bea2e4469f804b01021ecc21e8c6d1ba248ac395872f020a1e0c6c391db043e16146d24079894201e202cc00d242e0164048866d076d024602c80f5001a485c1f9806900be00d403e80511fb6035404840f5801a485c03c86871f950166034805f001a485c01a807d00a23f6c7be8b9100b211fc432805d01ea040643280d481eb3a1c1f980511b2e371c6e68da70caa0ba432180f513110176034800d006a01f4025805100ba110a02cc3f300be003490b80590123365c6e385f504be0ba46d3407980be003401a807d00a245dc95d405980d2003490b8081006a01f4028804d1fb63df406a867910d20162034c00d006a01f4028806880bf00d4006807d00a201a40068b910616003490b803501023df45c8805f043e01e423f941102020244221840b01c90406292861680f3003404080a5172200d403e8fdb242e017c10f8051088603540728e45081601e492b405f801a020410f800d088600d403e8051009a2e4402f810101ca102c6b785330a22164c2ca83c9271104062b585950d5d017e02f800d0102040495080a482030034221803501020394205901d0941017e0069217006a01f40268b9100be41ec430849e80bf00347ac805f0a4a064499440f3857e46442e38139101d03c632e8e0516a22ada06ec051001a436204bcc1517b615ec001408ba2fe0062043d16d181d02161978333023901d61fa8e1b1c2e0fdc5f840459b8a19046e34009866a0eb2003c29d133e2b1418f8aa0800b085c0a74003800a38e459180031d3a3a8406e93251826104c744808b01fa1a9c0034003800a38e406e917701364c94261800309f200248ea813b084d002675080dd00123a8c31f84c30cba00346a880451b62008c03d88f301ce304a022d1771cfa03740048ea30f8a1cb43be87330d4e1a7439586d70006001471c8ea1005a2d94124826b1b62304c5b780e7008a1e940438085000201d427a81a908ba08b2004c0051c7245dc8e09403181d000e0018ea3000a38e475080dd22ee39f42398f4b0e661a9ca0180091825000e75080dd22ee39f4239809b098604942138ca91fba35d42aa809703a21694001863f0cba1d7425189e32092310206ed325190a105499280dd083a39f206ec287264a107c4288e9d1aea36c40028e391d4200bc239874b0e5a1df43958f610a363a2499280dd0dee3a8c14691f11aa100263d38db0800b3a648bb8e7d1d42146c07884f901e632140028e9d195211cc08086b900122ab2080c0051d3a45dc73e80f109f211cc0798ca903a2253407884f905d63a8c2908ea101e645dc00284271cfa321474e847319523f746ba85550a3609447098319001a05c4609803517223f6c03c8f3e800b3a840798c85264a104c74491771cfa03c427c802f02021d2c39587350009044e0068442820303c427c91771cfa03cc642932508263a24750802f01fa1a9c8c0813901e213e48bb8e7d08ee3a8c290846d1d2a06340798c85264a104c744808b063200346d883b716de304c5c884431ff23fda07ec743000903ce992841f1d3a3a848bb8e7d01e213e401784730e961cb43be872b0e6a1054744851b050e35d40fc808f1d2a128c9828e1316ea0942078c319024203c47508c1323ba321401293251b6209b407380f31d3a03f47448411027503f68ee8c850a8e44a417786a71d2a1e0408b87a51d4503ce8ee8c85264a03cc20d8e7c81e7304c99283d108263a24279842b194903c6090831901e231fc6d840f1824245dc00c8319208203f400693251b624774144803d063203c4070827718fa09e414191d10dce0c2a078c4030941001e5b78db08007040427c91771cfa3dec39586d70e6611dc28e802f05d6046c74e811301e206b475080030d721a5431f800709ee03cc5c88341065a08b46a8411b8226048408d84f88243003438d411b9d4245dc73e8f7b0e561cd4078800d082648147444113a6da36c2080cb231c7103f664589c081e332148ee84f90a3a3dec396877d01bb107c20a8e9d1d12465c75040d184be0c9c54240cf83e220fa066d3db019721ac59440b984ca196205acc9b01fa3272059c61d1a4102c62b186ec81473fe43d94095818a1ebc7dd86f505ee1e22049c8111dca0fe475540799efa3ffa03bcb910ce101a68bb803080b329ec1dd400b82aa055c0054057a78a3f0c14481e7054200ec8f7932080ab087410f82311095011e92f87650f221d9c3cd8339070a16bc324857b1d71001600292048073390427c400d800a0764002800d27da046a006c00507a200c4006807b04d6001401980791afa2e4401c8861008e01541e89243270239845824055800a353201cc005008e01ec5c8826b00f235f405c83d101ba0154a1d8ac918f63974016851707aa1ccc35380010346020c01c4055800a00c2023c07b000a01e46be83d1008e) (ReplayFast.packedGroup 6 0x5408e925f0eca1e443b3879b0672073c1ed85af008e49942fe83ed0cc215ec323819480ff093c00a811d006e0f7c92f87670d7e0dc419c820b136246c4178813302f20f6c27c80e7070606d49a983ec806f00dc8cd8a11049e005408e91330ede1c9c3eb8a0a806f284400a811d039e4e4c0278a0a802b00540708687076e0054070807f07be0d24207815906320dc401b81330ff900de00a80e100fe4f5c4d882af045d00560f38015039e103406d8037002a02e49549224806f079c00a81cf081a148401b80db897a0c141c2838b06120ad4110403784ee1b6a00ac1e701723f2400a8037022a06c4a018c1f0222036a0d8c6010f7a171440a8289239e2bbc50a827904f6307c3139108822b00dc144827703ce02e495482d4806f079c05c8015022a00dc14392bf25520ef47c3829f195e06c208ac03703ce045405c8fc90f16007208ad21b00f6410405c8fc9183e079c1de81f3022a4f8c3418111053d07ce05c83bd25523f2460f81e71ff22ad437382771e460b4a0f3c015017201ec7e48c1f06921b9c7fc807f27ae07d404181131a2d045630692a9077a178c35a40b99f92005430480b900f64f5c03f8ca103ea020c68b8ba70dce0c2a05cc015060a01ec3048fc9003a02e40e7840d0b6a138c61880db04ee12f41c283088173007400a830500f618247e4808301720e4c09c8bad176e2e9c185857b079e3aba05cc0231772138c05c83cf05c9044613b82d282070f2430b401583e600540f3830d060a007409b8103075a00f448b8083231a05340e7811120ba4f843738b928207079c00e8305061a045400a833502060cc4406840d045a10e41788309244a26da0f3c1f3022a00547f193c50d0e01fc7d581f5010641740f3824328224fa4a044243879215cc92d830b1a2d07ce03d80151f9241040f98fe300fe07d45d341f3860a0c3400e81371f92090a0f6c4110cbe044a08ac07b002a19a433a8593022a212415181e703e63eac0f682fd0a2221e428f817683db04541859177022a3fe40118675054607b40f383d90cd23eac14f81f30b3e01ec600896107464fec903424380f62e9a08ac015022a164c9df41158cea19cc00a81cf278a305c2e2920f01060c34182845d1b3e28a41d6401588062194743801500460a7c151827703e621840818243097a3e1c1954015880604545e6840d10ca179400a849f060a0c34152801c822b100c4328e870dce0b4401e8103022a3fec335915508ad045620182d1022a040c0e7840d052e3ef427e8e3d048a3db458741159d0e2194168803d022a100c16acf8705a7058425e4115a44a09dc793899b1c7e04541bd42d190ca3a1c16882770f5a07b47f9837b09fa141c8a982d485a3100c182845f05a20b4c00b917a872708bc15b89b685cb01d41728ba684870c1415b8243039e10341c58392848708bc1c48392840b0c3418280e1023a0d5483484c1056e081420681cf045e04cc9778621075a056412891b121f6090a260d06906aa01ec91681731805081610288890af61c7a25ecfc9000615ec73f8035096f0fe404b44b5812e096c00144b3873e0314368449f807a208400d86d8892b15847c44491827213e2246c297103911d62d484748917482c8d484f8801b003417740f3909a0a32006c00d01e5028e00680a282e700340b9418b801a062a0a2c00d02890efe00683be890f00342e3415d801a057208cc00d0231004e0068012890700343d94309801a0c2223fc00d18a1035600680d488ef00344274473801a1242238c00d168911760068ad4889300344d34443801a1dea220c00d16c510f600689cc886b003435442a7801a0a9a050c00d01410c2e006830a8847003458d440f801a1a3215fc00d057d10360068b78881700347174407801a38521fac00d0a490fce006926087e3003474043ed801a283a1f5c00d1de50fa60068fda87cf003432743e5801a34521efc00d28510f6e0068b1287ab00345be43ab801a4222191c00d06450e8e0068c8e8727003446f4391801a33c21bbc00d0e010dd6006942686e3003496a436d801a49fa1b1c00d194d0d860068fcc86a30034738434f801a409218bc00d1ec90c5600688aa862700349d34311801a1d82186c00d282d0c1600694248607003480b40e1801a038217bc00d26510bd6006919085df00347fb42eb801a4dc2174c00d1eb10b3e0068f288597003463c4215801a0852162c00d11850ab600688f8854300343e7429d801a1f3214cc00d12210a36006890a850b003448c4283801a2432133c00d12110966006891284af003445c4251801a23ba127c00d11c1091e00688e284870034472422f801a2332116c00d11d108a6006891a844300344924217801a24aa109c00d11cd083e00688bc83f3003448141f1801a233a0f7c00d11ed075600688f483a7003448341cb801a23ea0d6c00d124d06a600688ea834b003447e41a1801a23020cfc00d1259067600688ca8337003446d418d801a24ea0c1c00d123d05f6006893882cf00344974157801a24a20aac00d121d053e00688b6828f0034482413b801a2342096c00d1189048e00688ba82430034464411b801a23ca082c00d12790406006891c81eb003446b40e5801a2352048c00d1165020600688d280fb003445f4079801a24c2034c00d1269017e00688d880bb003449b4059801a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c3b186bf0eaa1d4c3a28759171e11ec222808114ce297c537811f240e10041ec90b516ba29d42658a7281030abc03cc0c5159a13aa02fc323057e04dc27587670ec61da43a987451ea211f403c89f505023c84457843a8013037c02c85c30b8a056c40a856b0abe130c08181cf0b4a002402f80f5057e01e619887a280bf0c8c09b8389054e072c0cf84eb24aa03243b38763020248843a9874507b211ec2168445080242d45ae80790099002606f80590b8617140ad88150ad6157c08181cf0012069402f8383201a06b43b183cd029e3ed400a81a904de0cd414981df2079002606f81cf00b2040c09b80830986054c004838301010026072925504520f341a480090425054e2e185c502b620542b584c3029e48ec0a94081864613ac3b386bf171e1f1c0404153879a005413781532196008c12741538de61dac274414f8b860f5c7f5834903c60ee206fc0590b8617140ad88150ad6157c2618103039e169431b80df062e02440a781a107120e0c064807d079a005410084eb21ae1d8c4038fb50e8a432c372842c81bf170c2e2815b102a15ac2af84c3039e054c4a0894b041603dc9f380c501bd054e02c85c30b8a056c40a856b0706054c3ff880112e62cec4cb4153818e07f402c8383020604e41c485c30b8a056c0e78083102a157c261816b02a60f3400a895723ae0e948de809b02a9054e261815b0abe054a0aac25504ba0eb4304834926ae318a0a9c2af02a501662e185c502b620542b5855f0986073c02c894304ae0f944b5898102a707f406291bd01ee037e1fb922080b3170c2e2815b102a073c02c89c5039e04ec1578819102e1944261810301ee2cec21180df079a275a02cc5c30b8a056c40a856b0abe19e426181030b4a04d40fd81a702aa07541cf80c909d61d9c3b192210eaa1d4c3ac83d908f6111426c8059265a132c0a9849704b1069e2e285c302b6040c40a81a7079a04d41778226834f040c00a823882d701f44b887f90ff6094c4ca415b8ca22bbc0ad8683076d056e328868302b6171413f415b82f205ac32886830d02178c2e983c915de199c08181cf0b4a113c8ba8a970c2e10fc08a91330ec6069c9768d271a4a334c0ad857715220d6c3b841a7826a483422e82d282f3073c041416b8b8a194434183c915de199c0e7816b06fa0e2413f89e50636185a0b5c6510d061a042f083c915de199c2e185c5039e36940418b4324160b6c669410382d61a0c0bc80130cce001c0b5817915de040a0bcc16b0d064de400985c30b8a205417a824b0ad6157c0bc901308164fec07b91bd14ae2b6a0bcc5c30b8a205412581a70026073c10a819b104620944fb820902f2094e25384ee842b004c2e185c5102a092c0d381cf0712223c8d48891042a059a0d3c16b0026170c2e281cf0d06276c55081a706fe2a5413f865b0986094a13fc6670d022ebc13f882c84a7217c42e8299102a092c10ac4a72109069e0098aa1053205ac3419379215905ae009816b1542073c4ed8629152a0dfc3138ab305321324856416b8c52004c0e7816b02f246a20b5c1cf15a2004c0e7816b0e1e1c7431481a708ba44320b5c013039e18a40b581a78106122a0b5c1cf0c4e18a430c817902d60c64926416b810613e410a836502d6069c731898e842b266409989ee834f0ae416e8f8108ad05e61be838913dd05ae12990b31401037e0e7820d07521a0c957813f0cb605e40b580df152e27548fe84d913bd05e61be83890662251a06fc1cf255e0ea40b58a97042a037c169415ba042134479687670ea611ec22384d91531037e268839902b604d43ca817901be069c364421582764084146416b827e0c642e185c5039e0ea434185e302d6196c34084c30ad620542be811505a601fc113416b9e5a1da47a8813f0632073c1d482d5027608544a1843f0efe3e040b580bf06dd0b56810828d047225f2169c943204225f2168c9db21062a5215ec5411d9902ce1c380b2802f005c1cb4203802a0c4a052c0a5006d02ee01b80ba839b080c0e6401b8036163215dc32105750aae1e88e8285530ad489041c5838a2eb41768c0a849b1d0426a84b70005042637f8109181d09162f1821f1015090e1a5805483c30e7c17c82fb03c1064e0c981c51d6a11ac5ac4239826a089a110c2ef07ce16bc16741f388ba13e203cc44700f1079e03a82bd17be006416d873c836b0f5421a4195806a307a0c5c5ed0022006c1118239105505e63d881dd074905462b9867c822b0d840c58331063e0402088c03504d903862c98e868173345c019407f87e20c5c905895b09d60aac3b492af027e17747a882e7035631543944047a0c212948ef927a806f00dc15480e107be0dc4023837101c200541b183df006e0abc03f8319045e02e408d8133112a094408884f907060fb45b585a509bd044600a807f06a600f490d8b7b21f102e605c83de80ff00dc157801506c604540888151045a3f8c117807f07bd05461548036822b044408a8311278a0db208ac11b278a08b2088c3a901c100de01b82b5002a0d8c01b814f068204440e783db06e216bc26f4111806e00541b1814f068207c41b8813300e6419a06dc53f02a2093418040b9802a0d8c03fd30906e100de00a811d006e0dc412783df0672497c3b387650d7e3ebc02389b100fe0bc40bc83db01ce518c35b83ec808f) (ReplayFast.packedGroup 6 0x44143801d23ba008402b85a9083e010200ec32923ba003c290801d004e00442e6859522ee1ab2013c329001e00748ee917711fe1ab200ec027017a00cc8bb801d001e0a1c01d91dd083e120c095842b156a092c01a8567005e226c0238645140a06bc509402f805e053c8ab402f802e00449a592f315a500768bb812b050e35ac2a491dd09f2369c28d802f0e9602f4395872d0e6a1df42ae8637003a36bc49084a3011e36a4013c4150065007627084190946023c6d44017802214840a4400f817a0a1c00b800f003a026c0138b51135a0634057801315da33dc16b80c51492008412540af801e005c00e802716a226b450291dd15ca0dac55b4027802e0ca2007c017001e0076194865c801f45dc8ee80172072370400e8287004e003c250401da3ba005c00e9177094240e2023caff0f2d009e2ce8dcf0842119a00ec017050e477428480f108424a9c73a8dce802f0a1c01d91dd017a007402380af004e142422e8153047a005c36a8e3f1d0e0de2013c0af23ba0a1c05e801d008e00ec01380170042015c22e8675047a38fc2294027a3ba11dc01384a10a4d009e8ee80b7083a107c60d857b004e0aac2c540b7a3ba128475984170842033c551859d0b76282452e82af08e102be8ee8287017a0074023865d0022108420f80ae80af008414f845d04ca08c456483ac808f011c00880472642015c010829f08ba09c413283ac80af2b5c17a824b278a2dac157834702ae066c14c817d0576060a023cad7008e008412582af033606340718298808f117405b84f880431294132927a803b02f414391dd006e005403d92bf003a14042529061008e015c0bf84b500420dd415a89f10e2e0d445d54021a3ba00547e48021015f12847594021817a477400e8015050e00dc252805702fe01ec7e48bb924f60d4c11d803b015e107c01086a11836126c12d84591242072200ec203003a0c142d98ba502720e4c15a82b301e9054e17783ab09220afa078c65d23ba026c8bb81531b8203c45a8831915ca06341ac80bf018a4b2c1254153a2ee197414391dd02a647749cb4153a2f207ca0a7c5090b961a1458141499f9e173209bca5d055e0a12095d177006a37f46ff411f92be0f2c116410989ca032c00893be820708b4039807c81d3030c07740e58b661c5c5d540df93120a140368a2681af36e41fc8be08193086c2c786d28177301405ccbd90af6300a046c57b1b2901862b380c5073e082c27886cf1d8e4f9c67b87630ede01840338fb51f8e1e242a48089001602340558882801726a434b914900161b7a055c0c5030a06044784081850625fc04082272416068c5508283010201bc36780c10186089c864802b10aa215c050c12b2571024e29e80930f1a1e8483c40938d661b0c3bf81df21d5022e31483a081030a0c56082ef060a0fac27880810ece1d8c54f86bf0e1e1d648d58abb156a2a1c137808b13ae25fc0ac942b032205d412f8319024a024c01a8c388127073c1778ab504de0c147fc82330ae61bbc55d80bd0142229c04940a1897e065c26d8409088612ec1e78fd681272a440e78aa90c3a2a94055818f088a0da40f582b9043a17aa045ca9107d61c54554801104be50dc1ec91150cbe110c2008aa509920c3a040c3eb09e20a0c3b48f51018e03a404d842b02260ed42009177084901fe008825e80f32204903405989a641143b287911f5e1d8c387876f0736193487a81850372187438a809d0c96162435584b300b21a5a02fc0090d0649e202cc0c30365010622e80b8802300440208009039e020c1a58b2704d601648bb824c80b345dc00480411f0e18a40e78011069a19740a4920301061a0c438834b093209ac0da8059269613c43b187592642091402f8dcf0326003413a811280bf130c2228b0d01562f7c01884491125016604580388083002406b4011839e00247c3865d0c52003e00a9177010601ec0078d3b010601ec00880a11b9e3d24126401197de0bb45cf400f80f611cc0198bdd012e2fbc5f68b9f083e05a45c54009a2ee17140078223079a0024081868302f200442d4865b1fae47bc02c81b1050e0a7a008c0090d06196c34180090b8a170c33d860902f2003c11183cd006a040c0e786750c52189c008818b00822c340bb843f09a2024a020c6750d0618a430485c50012170c33d81cf020600d40078223079a05e43138011031622b4147843f051e18a4020828704da483c0f340118b6e118c008404197662e243714011801a1ab2007c009008200f408180110b861a0c32d862708c6003c01d805f0c12073c31485c50cf610a42138551086211d41db86ad002a08d4006405f806a0024341865b0852109c2a88431183d016644282ef02ba0ba2004c05900121944341841b02261bc434083c90bc6042202cc059002a00ca02cc0090ca201641e48e8a80b3002426185c30b8a073c40a808309f2073c1e6807e8013016406f81cf0106056c004805f00f2170c2e2856b039e03241918103026e205426185a50c6e0f3404089b9017610f41da88af100d02060648103026e12c203cc05902b6017c064800901be073c19184c300f20202064c3cd002902060e783230206170c2e28815098613ac3b386bf07ba2e3c3e383cd1419017e00480df039e0c8c02c8103026e170c2e2815b102a15ac26185a50c6e017c1c4838309d6)) (q (ReplayFast.packedGroup 6 0x3aea054c07f099e0a2c01d808105de02a4062820d0ace3cb436791bb1d8e33dc3b180250a263ed46b48fc6815302dc09d407f8ace0a2c01d807f01020bbc10687a3202613ac3b18fb5012a04ec0548153052102a611280a8815f4bcc12f40a986320bac08a800d019d025627587631f6a1dac3b7856720be46fc90480f721a63f1c3c4802516e60d741af84b301b202540b685f306861c248a4407f89d21d8c7da803b00fe02a409d407f80fe097c27487690f0e3e943b18fb5011202a60a98fc68113084412382571fc63f0c1038319068e0a14615826680ff00ec03f813b225e095c28490c30632099c239819080ff03dc2848472807700ec12f801109a200ec12f807f01520804275812f21a602242848a26811301fc268812f01ee00ec10084eb21a6159c3b48787055e16041fc80af04be02a404483870a122872044c4d101ee080427587691ea203b404f878721c61d8c7da8fc70a92022410c90d3055e159c3b387530346041c09a85091b4504be05784d1040213ac3b28faf034604dc14240af89a200ec12f807f015202bc28482570fce091a057c35709a201fc2b3820109d61da43c38f510ec63ed43b38753055e3f1c06280ed01ee438c2c08219162e02242a480250a263d841fc87790aba39a40578107025e1fb4478410789a21e7423c83c7015502be10081ab1ebe4652054c28b040213ac0d1808105de404c1c6801106ee21bc43684a7095101fe10084d109d61dbc393807f015202047cd84510f82041a054c0a900fe00ec12f820109a213ac3b48f510ec61c3c008906102920d241a68015025602bc09a8367258a4a2406f8387150902be100898912fa095c3f687eb12f625640c2838722722ae443180630582027c0d940a98076097c0ea80110152297203fc0af00fe053409e415384de029a09ec0810076097c10084d109d61dbc39381a3027a42b415b83a701a6229419280df04862a3a09ec1a30106020418c8285062e04547e8823d027a0c120a6c319029300ec201825e826f0a3418b87aa81d301b4452407f807601fa057c03b04be00440ea803b04be297487080810153142450580a900da25aa054c4d103aa00ec12f90e10102142400a88a512d5018e03180e88077080426884eb026e02bc054803b02920c642f887631f6a029c13782cd0ace011c14840af815204dc01d8149063217c410084d109d61d8c7da81a3278a05342e580b3015e2972059c56701ee296c3c440a98076052418c80a90402134427587650f22054c04093c50165054e01d8149026e015c2f8902101a2053e13b80a6826f052418c85f1034604dc175814d8be24f142e580af050904de01d8149063202a42f8820109a213ac3b2879103460adc04093c50b9602cc05781368167052c8308a8f01662a1201dc149063217c410084d109d61d943c881a300760c1401b93c520c211c415a8a270166287201dc1490be200ec12387d304ad00ee268814d0076053c29c85b10bed053629a8563272900ee10084d109d605240a68831105e1d943c881a3016600ec50e9061094e282a0a7c20109a213ac0a4814d106220bc2f8814f247217da0a7c4d10b4e17d42bf8495272905362f887690f0e1f4c29f82a9097217dc2b185610b5a169c2d887ed0fd63e220a4c2010df205242f88201029a053c14283d30af61c4a0a7c1a302a617c40a7414d829202a49e2814d056a054c1f28959029625ea0a9d2b104810536054826704ae0d1c23983668293080426884eb0ede1c9c04089ab02920eba054c20109a213ac3b3879b034605340ab853d01520c640a94157829a080426884eb0ece1e6c0d185d705e617c4041831d06a617ec1d681558a7e07d20a9c5f1278a4b740a7c5cb015e26220a6c20109a213ac3b7872701020c9c4d5887b02931f24083c10706fe0a320a2c21d0cdd04f62208b38820f1104053410589b6065c0e884bb10b6109a078d25f1311033e430844d1c4207aa05bc1cf050902be04185f1020e0c5c9608637247217dc05782b502fd02be04185f1020e133c1918317258240449f385d712b6052c731897a814f003414440958ace0314157839f03c20252047c567055e134c8de400597ba00cc69e8413000a36e202bd1ab090501060e7808f020a015c18c912f039e0102047c12b090610ac03790c90d9e030411381250056026c01981a303a2029c209869f0e6a3e0c01a8be080af073c1e5813f27ae0172023c2250221010602e8331050900ee50f838d1365009e5a68d0a8037020c0e785cb27ae009c00d81cf2382148444d8189092636b2013c1cf0b9618048e08027007a045c6834027a082006c0e785cb23820c641a5803b004e130c0e781251b5a08fc3d18895158d00ee57d801b238245b43ba402f828a0ba200dc03d029a47048b081cf0b96180468380150c0e1b0482e918d23ba087c144801b16460424451813c804f073c29092f9031100867e4800e803b10cc089400f801e00d450982ed1a75003e8bb800e802f0bbc1f38385090d003e01a93ea801b02f400e800f0a420a1c01d91dd004213e40138011002e17342ca8597005e47bc61d800c805f4f1422e4027801e00ec8ab800f23ba008427c801d0b96142422e4021801e00ec01091570b9645cc28481608043003c01d9157050e003c00b8011003a4774010800d814a003434280ca8043) (ReplayFast.packedGroup 6 0x1d9c3a9847b088a1e6c00985f10346020c5d285cb251a08044fd9011066e174c2ea8057142a00ec2b98123014a17da02bc4a11a4500ee50a843316ba259428c89a080270c84347400b80760a64009800b05de0204105803b0496015c55b90e10ad2276c1d887c1092602542618ebb272e38849ea4057802600ec125856700160bbc1058011015d002e00580a704de014e3dd8fc68017002c0098a5d0022097c4b582d724be282c3b385190f362944030839509862cba005c01300a600dc105812b0ab2015c1cf8567018a016403384d31ec6023c90480f70ec61dbc869809f013a3ed4418882f01561e24005895880b3015c31b805880cf015c029820b23d626ca02cc503014e09bc7e386f30ed6411492f898480af004c01d824a80a7014c06c405580b2049c3ce4047855e159c37980470f11014e009820b00a63f8c033925f25ba1d8c3b2870f1f5e015c1578843108a29444e284d30116294c1c3805480af019c92f87650f223ebc3b18fb500a64b747f180130416015c26980b3108a294403f808914a6022e1db866b01a501fe105866525e5019e0298fe30c6e004c4b583e5108241143b18fb50165014e31b8013068e014c1f2897b0256175c0338763208a2104281898480cf004c4b58567073e1fac3f6820b229a1dc44be863b04a5014e009803b10be092c42e805280c3004c01d806714a1015e0098819102e2714029c2af00c1004e0098053098602dc261803b13b613242698ab3156e189c2ec405380ae014c045856900ae073c04082b700760b4202bc081056e014c09580130f920b643228057014e2a3c13b8325047d014e02980110102004c03f80a9098e289c05087c10e4a1dac07840a98026020415b8a23027e028619d898480ff488c04087c9019e0b64040405381020adc834813e8027004c04090ad208a1dbc393805300fe053c0409005076608fa009c3a900a600ec510801304be0b5c4cf407f80a600ec1ba8a2100fe004412f82d704d101fe01d808122b2004419e405380a6052c04082b700ad014e01d8a8b00a6020415b90ad0f460c94193825f0022029c13b823e80a701fc050805300220d4c9e24053a08a1da47a8820b144e0ad40298aaf01be3dca029d061153a41143b1875900a6100485384091579028603f86cb20c241143b187590ed2082c05089d50152276402984010812429c4ef40a993660ad47a884231ee5028603f9061208a1da47a887630eb20a2c01d80a1143a02a454980c702f625f2054c053080210248498a98814341143b287911f5e1d8c387820b0c3a06e432687ab0e2a43d41c387b90c96027c085827305861bac37486bb0f0605042de806780ce0c0202cd0450eca3ebc105805902621eaa044c70f0372187487a864d229a0e1c38a85ab0c961624058407f81120364180807e81131424145803b04be019c03fc03b04d1019e2eb839d208a1d943c887670f361c1435f8763065a4a54a1592c5072a4a4c2c4810b00ce14e48ec86df0dba1aec3c186fb028616fc1638fb90c99015687a87ab021606e40158058808315642ad90450eca1e447d787630eb21d148fc91ff0c3612b4849802b024e0274325848f0b0e1e3c39a874d09f61a2c20283e307c2481a01dc0a900fe0224040820d09d61dbc39380410076075416687c08077053c01d81cf0082097c044808100aa03cc1424055807601540e7804104be02a40448081041a13ac3b78727056e1f041938057151e213406840558082022404080a9060a41a43d140418076022404080a900fe127402081d5050a015400a87a320260e04050828c80ab01fc02081d50076127414280a9011202040538277051a0e04823831900aa0452020c03b093a02a40448081041a13ac3b7872700fe42b43e0804114ba0e04529896b07660c945058a510bca0c64069c2c91d4e0514053404181520224040820d09d61dbc39387c1215a0adc01d849d0be2034c02b80a704ee08fc020832507022a12069c0a90112020410684eb0ede1c9c3e090ad0076127405080cfa00a0cec11f40a186324894334867502123a1a01dc0a90112020410684eb0ede1c9c03f803b0276271485682b70f82028400880d3087e0ecc02b89b2814304ec15b825f067a0c9c4d9805713a50226054803b011204ec82287691ea2082c40c88170106250c067825f01da26cc00a842300f6018c0bd80eb1012030431780a081db033c06cc50904bd033e01d8089128602a409d90450ece1e6c03f89c505ae26cc0a589d319ce2164196868f044a278c2d29321164902260e780cf01524f5c27487670f36097c142825701124b0464c40cf9fc60c649eb825f019e03644c482d7144d036605484e90ece1e6c12f92c125ed033e10580bd019e02a49eb84e90ec61d147f1902f0cda410c053827b0cd60c642e5825f0296099410f821d1ff22b648b089171bf6144429983d9240e2abc6158a88819f02a403f81d514ba25ac10590450ed23d440678a0b0a123f8c12f8319068e30ac52840cf85ae01b40bd825f03be44bc18c90ce816f02f41089397007a33d2054c03b0986133c26280a901b202da054c4c5099e00ec04080a90276278c4ef87c90c4e017c14a40a9839e0a1475d80bd020a100420483b5155d01fe01d807f0986131405480cf01b3176431381cf13bd033e054807f099e00ec05bc9e30a06))) (q (q (ReplayFast.packedGroup 6 0x441495c869f02be0f0a000c3f109d21da43c38f510346007c00a802b000202343e180bd039601f405a802b22460f64224807b172d023603880ea800313a43b487870ec61d6400f8015005615049c790730aca022c150829d00ba0004040869f0e6a4a1c7c184ab0896059a045c54120e615842b284e90ed21e1c1a287670e6e01c436783ff03ba030425791050e762c52040c53b0ab6160a034c07d0116007c00a808d23ae082c040802b09e21da47a880ef017e023c4fa91230ae601a2047c01f002a022c0cb80a3090600cc26d8443213a0f3c56f408b811a082c040801f002a00ac047848309e212fc3b486751ea203bc05f808b01fd023e4e580c50d9d0236015808d03961f9c023408d803e0054015854107e20ff483983d90119020600f80150056068c100808100ba0e447b187690f0e15041fe87c3272a0f640e5808d8aca110c847819e8103007c00a91d7040200ac27887691ea203bc062808115ba29e4204865f01170f64891408180561504269801f002a080427887691ea203bc05f802b01020ff4034c3d900d10226445800a8103157c9fe4069803e005407f8482803f0fc403d802b00d2080c15a830d00fa150c06d842f07b2007c080406987e2020403489a309e241a41314081801601ec015833706aa02ec03ec02b00e2040a015c22d005617c4916807d1482073c9f38a110102053c07c4081805617c4916800280fb01f401585f1040901f601585f1245a08b42fb80558b5e002a015c0550346257c1018835106e08b41138e69219200ac06180c1257204a40054055845a20dc41a895f00fa28c40408a41136e37e40c284d30d8e015203ec22d00fa257c1018e69018a488c508407d840608b451e8a39010229040b9837323ae111c03e8a368103004408e407d947601f4116820307b2257c0b9807b023e44cc11383190ece049439b83fb010230d42428c3308da28e2040c17307b208b44af91330ece1cdc1fd83d10406432404d8e690182030c10583fd044e04740088a41106a20dc0288081147a136c4db8135147102060158373021a41ac458407d845a01f4101811d002229044af91331cd21d8c0ee80c50eb2284432f9115088610042868a3c80fb05cc2f8807d00f601fe2508c4680fb17c413e40678006023471d405f82ee30c416f807480a30a6c089404f80161f4c4a94047809e0144162805f033a186c0238091030e0c8c366800a80bf0044090801300150166363800a809f013c0ce80470122002c18b8083071e13e2027c627008e024426c805f0bb2048403e8049809e002a023c0470092002c03e81cf13c2067202bc9e100150126005804700fa073c0ce838b287a048418682e9249a090c08a404780164f5c09082c5002716cc2f880590026011c0248067088a118404083bb00ae022489980610ece26843cd834700fd02262d98013008e019c22285f100b21184040901880af015c096408185ba073c2e58baa80af17542fc879f0eae12040e781d723420672024c0130b6617c402b812d02460b2c892879f0f321d5c3818049151a014415c93d50605015e2d980812266015c3b383210f361a3a040c1cf008d019e02385f10026126c02c8125039e172c03381bc80ff17f429f896480cf11bc20d8b34808f004c02c803b0b660244191894f00c244cc90590b70ed60c6419b905103d2052c0238940802700ec2d985f100fe019c04891330ece1e6c00992f51289019e0e7806680ff019c0e7806700b200ec2d98091226601843b3920b0f36004c4a2807f1e923e0418c834702aa17f203fd2c316d61364402406780b200ec03f806722661dbc39380891e9202044aa87dd0fbe1f5c905906116762502040c5f100b2172c040807e811316cc03391330ece1e6c00980570ede1c9c10585f10b9601640928bab01ca3e0416e887d075e17f44d2853f068e25a2040c1250942020426d930519d102068bb846480cf0164092803b033a0244033876f0e4e1f5c03e9059041e003459f407f8be216cc97a805706421a3c3cf876b2266019e0ce84cf09d1015e09187f10fe6264c030905900ae263202cc5b300b2019c03f83f109da1d9c3b787530f361c9c23d8013088a02042f880890fae4bd44c64089a5ea264a040c5f100b201fc24d85b30b962e94041806707e213b43b3875308f6111440383d11456071c01d808880ff16cc2f880590b962e94041807f0102126c096850300a246bc0dd408180b201fc0ce80670b6617c42e58ba50106020409182cb0d62175c3478c2b041e1e640eb870304560bfa040c4e90ece1d4c23d844525e901fe2d98067041613b43b3879b0026201c1e0808120b201fc3f8805793162cec02b407f80ce16cc10584ed0ece1d4c23d8445100e17c402c85cb174a020c01d807f038e1284044c3d11e3e1bf477f802d08263bb407e86a7230102062d98067041613b43b3875308f611143cd80130be201642e5899325ea126c4d788270632149a03fcf1925ea126a033c5b30be201642e58ba50106130c267819d00c202dc4d2406186661f2202cc03b0be2016426184c5039e02444a886270bb2252414a87c880b317c42d9803b09d21d9c3a9847b0f36004c0e784450106251497a849b129e348c22384d912a100ee2f8803b0272068c04184a11a2100ee089853d0075015e830896c807716cc09c84d1201a) (ReplayFast.packedGroup 6 0x94201dc1cf001600c400893c5023a013c1a9808303ea13e41c189bb112a16cc4de8ba501321a4497a40318062011c3f287e3007600444b48045127e3d8c02c895d20c2129c009404580624f5c01dc031008e047415e91330ece1e6c01d893f1fc6073c18c8969000644b432092f6807700c41df906112ba000c1c1800a8063011c0008031023a41a439140318002011c00880fb05b100a661b84491899006697f8176802700ec31b8019002600c401480450bca0d2c06940458076004c01880290a12002c02481cb12e21d1c52f403b809200ec53c80110089012602a804500910156106805500ae13ac3b7872700160e2c88f90ad008d015e030805580aa0ea40e783e712f20136026813e80ab015402b805d00be2744030c4cf0495017e02e84d10495017602a8057041a13ac3b7872700ba074c005911f008d017602a80570752058c85640578012182a02ac01100310136198800a803300ec00c804d14f201541be800a80ab00ec0268a7907ce4aba026c03b009a072c023800b0332447a026c0190496133c02683812159013612584cf208a1d943c880190c3a00ec005912b0fd101260268048807700c40148509007601140244019803229ac156820b0076299c243800b06661be200cc01114da002c15680550032299a02ac03100520d3402a912f1391015602a82ad09a642143b28faf12de439c09981dd03b60bc40e64055806200a41c781b7139101260098a82808b00c40148045059a14647a640458092011402a803b12e2073c0b2913e80ab015c4bb800b26160112024c04907520b3c4bb8045059a0f2a024c1cf008a0154024894080ab0cfc3e4404d807601140098a7900c2002a01dc013007625e402280130076082c018802924be1d9c026834700161e14532404d802600ec7f189d1001604cc19c802e8077002c0e7804d00762502026c0310052073c00585191e9a0114985856d138d011600980310052051c0e9800b008a073c0f8820124621d9c28c81ef0f0a011a022c1470016072c199804503e206640ff40458026073c0e940138026051c02281cb008e002c1c59258808b011c022804d03e24c24005404d806200a40268fe30016011c1a381ef249213b2009c03100520154009805d12ee3f8c18c83470016298c0ac930304950176009897714ee4b9c3e4401380ba082c005801306721be2009c0130495017689987670f3614f402a863700ba088402e82cd0bf9017600585af04c217f202ac05d139e14f402a89411d720ce4005405d8016134c82286c70eca3ebc02e8a6b12ee13340718a8123624f5202ed309007700ec1254057839e273a022c4d3098e07c428181f8806309240188041005100c6018807b006e0112018c031006e4f5c03d84a117cd01361058207008d01164ad90ee806300a4000800b065e3eca017c617000a0eb2014c957049e00dc014811d009e024a014c029049e00dc01789b112ae01ec864806f044e06ac04b402f849e00dc897895706320f2a014c0370002004402b8a18804b09f45f5401987160b62002c019004a020c7f180050046044400a8204804b0064710800b23ba00140418b19004a12841a6802f22ee0c2c7fc88490a1d009600a920106a50066002803d0032020c132918d0bb600541aa8353006e08440fb80a6803338840058019006a45dc02f852300b62afc298927309121edc14b804d0105006601a91c1208209b4250917723ba002430293bf09ca00640188425086e01da00cce21001600d492e817700ea0b6c00c401f82a21392002d1dd006a00148bb801f17bd00160198e2123ba00d4095841b1d362f7c2418413085645fc0028beb1b8636446f68ddb0052086c08793bd00ca05ba002c03508362f7c241917f0856104c8ee8e9b1c4204ac83180d7000a0f142a38f8307f21a6429b8be501922f5a002c4830856418c71091dd006a04ac6dc8bdd18d636142738f83169a00943a1873f0c6e1a9c3a791810346138425180051b7a045c0228da6800b00d42c7810f000a11a422a402f805e0bd2026c1bf0382007a020c07100e6011a016c2070df100ae000820d20d2002c0cc914e803f014421440018002004400f4001805a0004034904d003e00ac02089fd15ca01344d24041800201a49a5904d09da1da4015801f002a1e1c3b28791008227e45708541068a0222020c02d000201a4826801f002a00ac020934b09da1da47a8808b01190106000934b00d2413427687630eb2424c1e2802d0ed23d443b28faf0ece1afc00f80150be200ac02e899f111e01b4266817b1eaa077c0ba81ab00822e0202ec001269601a482684ed0ec61d648498401005a1d1400f801500560134869805d133a25c432f83d900fa448a02ec07923ad013600a80e8805b000407a934b00d2413427687630eb2013402e909308021da43c387651f5e007c00a802b005a10ac3e1938f0396197c1ec912300d64ef4031402d822601a4026800101ea4d2c82684ed0ec61d6402e909308021d947d7802b005a026c031c37723fd00b696f81c28003068c034801f002a00ac00083f31f7e44cc2a080710ece1da436787371ea21e1c06083ff011a36d49c74001834601a400f8015005613a43b387690e6e1d547a8878700022b9c026889711321504040820b00e21efc031808d20e61b3c89183ff0cca158c060802d155a)) (q (ReplayFast.packedGroup 5 0x46003801701ba006c01e800f069a087c9599097002200b40308012802f45dc0078195001e001c005834d006a4da413280170c0e00740844017809a4aca007d177000e099401a800500160d2c1a69169001e01ac0e2400f800a001c005834b069a45a4007801100a5001e0038017024a00ba00bc0070c2e001c1d6801722ee00ac025800b000e00d405d800d268a05dc5c68f2b00ca01b4073806f1036100c0338045080d005e00383ad22ee002c01a8007268a142402e40078a12001a009c057014e011c02480710226394c0418076800f002c10e821f006a029c015801700ea01240348013008e017c41680e10d0245dc01580070032001460f400780222afc3fa845b000e0ac40029445164200e200bd1770016087400880350056018c2f2823700fa01e46078c1f256618543708d13002d018e03193d117bd01f6005821d043e00d40538011137e006437085b902c208f402e8d3a80f302b400284991f02226c029800e809b005410e821f001a0ef4008804d00ef117408c84f8809b27b4026805380a6013c15280608057044401540178516005a01bc28b006d004e246801280eb090c009407383da004a038c0a3002501be55d801280db2644009406b8616004a034cc6f0025019663e801280c70a2c1fa406185160f9a02fccd100250176145831480b3214c00940579ff2004a02ac28b05ed014e14582f4809f0a2c174404d8546004a025c2350025012613d8012808f09e40094001810a000201fcb19231a457c01f885b1e3a13f48c283ee808b0e2c1be82168083307c0289368807701040124031807e0f4406a81d8805b303c6258641189100ae0118024805341840094025808a01ec015803b0062081c012803720c200a4037847f023601641094029802a09f408e8037187200a41ec94368053110c0258028804b00c403d8047023a09f40128df3005a05c40028cc6808f011c015803107960c64201404780561a1c018804500f600ec08d822f008e002c1c780e3069e001404385a0808f00c401d811b0faa002a022c02b007600c410380450236011c9eb811d04c21be2023d25f002a3f8c08e827d0632137c00186412259011603d8031008a005413e806f00fd011601593d700f600c40378024805700ec022801500561032022c001009a00c201dc031001600ec02383550089011e0008331040e005488540458062002c01d80010662073c02281330f9208ba022c03b0062002c0008331005d00ee0058031039e00ec008804f008a26d49858212808b029c1378031002204747e181e5278a0d4c027820720c24b0c5b594630026130c26c85a5060e014c4139305261e) (q (ReplayFast.packedGroup 3 0x146078c4b05c62cc47108009a2ee0022007cc0d157e011c02140098012003c0068035000e4da460f80130082044c32984330195004e00780070b95004601a803322ee2f7c8bb80070906014421980cc801f45dc004800b001a00d401681c51892312c9748b95181e0bb40208113082610ac01340098942001e0078007002a00d47e48bdf25660024304802a801f001c00a800f000a01ec352400f8016001c00a8020801318140048609157e016c795889b277e3e0400f4007800e005c00d8125001e0d341a58319077a00440ca80191b963b6c0ca801300e500661f480308023005c007803f0021004e027887300a9) (ReplayFast.packedGroup 2 0xd000a002401b800b0026009403d803b004641045da8001005201645fc82e100050006005800d000e001403d803b18a60d5400080b8801b0014003827c8013004c0068010800b00140e7808300110016053821f0012001401e8007002645b400d81171fea04440078194802745dc00580350012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29122 : (runProg 6 (evenMask 217) (s29122,get4 s29122 0) p29122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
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
  intro h36 h44 h48 h56 h76 h82 h86 h88 h90 h94 h100 h102 h106 h112 h116 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u56 (R u48 (R u36 Z2047 36) 48) 56)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29122 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4091 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z5173 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1871,(R Z6822 u40 40),Z1871,Z1871⟩,⟨Z3101,(R (R Z7565 u88 88) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4472,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1059 86),Z5501,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6982 u94 94),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3263 127),(R Z7696 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4807,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1366,(R Z6090 u116 116),Z1366,Z1366⟩,⟨(R u113 Z2527 113),Z7136,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3566,(R (R Z7828 u40 40) u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4971 u76 76) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1504,Z6698,Z1504,Z1504⟩,⟨(R (R u56 (R Z2884 u40 40) 56) u64 64),(R Z7489 u88 88),(R (R u56 (R Z2884 u40 40) 56) u64 64),(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,Z3817⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4148,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u86 (R u82 Z909 82) 86),(R (R Z5228 u90 90) u106 106),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u102 Z1968 102),Z6844,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3140 63),(R Z7617 u40 40),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4624 u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1179 u88 88),(R (R Z5535 u90 90) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R Z7022 u44 44),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3375,(R (R (R Z7730 u94 94) u116 116) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z452 65),Z4836,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1398,(R Z6306 u94 94),Z1398,Z1398⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7162,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3616,(R Z7850 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z660 79),(R Z5006 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6735,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2958 113),(R (R Z7509 u88 88) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4247,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z965 u81 81),Z5267,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z2060 102),(R Z6872 u118 118),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3195,(R Z7645 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z302 15),(R Z4743 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1247,Z5587,Z1247,Z1247⟩,⟨Z2347,(R Z7089 u88 88),Z2347,Z2347⟩,⟨Z3437,(R Z7757 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z483,(R Z4906 u76 76),Z483,Z483⟩,⟨Z1414,(R Z6386 u88 88),Z1414,Z1414⟩,⟨(R u56 (R u36 Z2666 36) 56),(R (R Z7313 u40 40) u88 88),(R u56 (R u36 Z2666 36) 56),(R u56 (R u36 Z2666 36) 56)⟩,Z3668⟩,⟨⟨Z704,Z5071,Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6769,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2991,(R Z7527 u88 88),Z2991,Z2991⟩,Z3980⟩⟩,⟨⟨⟨Z146,(R (R Z4396 u90 90) u106 106),Z146,Z146⟩,⟨Z995,(R Z5436 u106 106),Z995,Z995⟩,⟨(R Z2133 u106 106),(R Z6918 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3237 63),Z7674,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z356,Z4769,Z356,Z356⟩,⟨Z1294,(R Z5733 u106 106),Z1294,Z1294⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7116 u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3506,(R (R Z7788 u44 44) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z531 15),(R Z4929 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1468,(R Z6510 u94 94),Z1468,Z1468⟩,⟨(R u63 (R u56 Z2808 56) 63),(R (R Z7389 u44 44) u116 116),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,Z3756⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5113 u90 90),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1785,(R Z6798 u88 88),Z1785,Z1785⟩,⟨(R u127 Z3049 127),(R (R Z7548 u40 40) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4096 u76 76) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),Z5192,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1899 102),(R Z6830 u94 94),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3113,Z7577,Z3113,Z3113⟩⟩,⟨⟨(R u1 Z200 1),Z4508,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R Z5513 u90 90),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,⟨Z2223,Z6995,Z2223,Z2223⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z7709 u94 94) u116 116),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4813 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1375,Z6118,Z1375,Z1375⟩,⟨(R u113 Z2532 113),(R Z7142 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3581,(R Z7833 u44 44),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4978 u76 76) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1512,Z6713,Z1512,Z1512⟩,⟨(R u49 Z2921 49),(R (R Z7494 u40 40) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4184,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,Z5236,Z935,Z935⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z6849 u40 40),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u127 Z3154 127),(R (R Z7624 u44 44) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4652 u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u56 Z1189 56),(R Z5541 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2313,(R Z7031 u116 116),Z2313,Z2313⟩,⟨Z3392,(R Z7736 u44 44),Z3392,Z3392⟩⟩,⟨⟨Z462,(R Z4842 u106 106),Z462,Z462⟩,⟨Z1402,(R Z6342 u118 118),Z1402,Z1402⟩,⟨(R u113 Z2632 113),(R Z7166 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩,⟨⟨Z686,(R (R Z5037 u76 76) u106 106),Z686,Z686⟩,⟨Z1606,Z6739,Z1606,Z1606⟩,⟨Z2972,(R (R Z7514 u88 88) u94 94),Z2972,Z2972⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4320,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z970,(R Z5297 u106 106),Z970,Z970⟩,⟨Z2087,(R (R Z6876 u44 44) u118 118),Z2087,Z2087⟩,⟨(R Z3199 u64 64),(R Z7649 u116 116),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4749 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,Z5606,Z1273,Z1273⟩,⟨(R u48 Z2352 48),(R Z7094 u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3454,(R (R Z7761 u44 44) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4910 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1427,Z6402,Z1427,Z1427⟩,⟨(R u49 Z2707 49),(R Z7319 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3684⟩,⟨⟨(R Z718 u94 94),Z5090,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6776 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z3013 u90 90),(R (R Z7532 u40 40) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4000⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4415 u90 90),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1004,(R Z5447 u106 106),Z1004,Z1004⟩,⟨Z2143,(R (R Z6948 u88 88) u94 94),Z2143,Z2143⟩,⟨(R u127 Z3248 127),Z7684,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4773,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1301,(R Z5817 u106 106),Z1301,Z1301⟩,⟨(R (R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48) u64 64),(R (R Z7123 u44 44) u94 94),(R (R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48) u64 64)⟩,⟨Z3522,(R Z7795 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z556 79),(R Z4936 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1473,(R (R Z6526 u94 94) u118 118),Z1473,Z1473⟩,⟨(R u63 Z2826 63),(R Z7396 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3761⟩,⟨⟨(R u79 Z745 79),(R Z5120 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1812 u100 100),(R Z6802 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z3057 127),(R (R Z7552 u44 44) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4120 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z5211,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1951 102),(R Z6835 u94 94),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3120,(R (R Z7583 u44 44) u94 94),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z226 65),(R Z4527 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1151,(R Z5521 u90 90),Z1151,Z1151⟩,⟨Z2237,(R Z6999 u118 118),Z2237,Z2237⟩,⟨Z3321,(R (R (R Z7716 u40 40) u94 94) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4819 u90 90) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R Z6162 u118 118),Z1389,Z1389⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7153 u40 40) u44 44),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3591,(R Z7837 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z645 79),(R Z4989 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1521 u22 22),Z6721,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2940 113),(R (R Z7498 u88 88) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4199 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z948,Z5247,Z948,Z948⟩,⟨Z2004,Z6855,Z2004,Z2004⟩,⟨(R u127 Z3165 127),(R Z7633 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z284,Z4732,Z284,Z284⟩,⟨Z1199,(R (R Z5566 u90 90) u106 106),Z1199,Z1199⟩,⟨Z2326,(R Z7065 u116 116),Z2326,Z2326⟩,⟨Z3397,(R Z7746 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z470,Z4853,Z470,Z470⟩,⟨Z1406,(R (R Z6358 u88 88) u94 94),Z1406,Z1406⟩,⟨(R u113 Z2636 113),(R (R Z7170 u116 116) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3639⟩,⟨⟨Z691,Z5058,Z691,Z691⟩,⟨(R Z1630 u64 64),(R Z6743 u44 44),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2979,(R (R (R Z7519 u88 88) u94 94) u116 116),Z2979,Z2979⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4372 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z978,(R Z5418 u90 90),Z978,Z978⟩,⟨Z2107,Z6880,Z2107,Z2107⟩,⟨Z3209,(R Z7657 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z335 79),(R Z4754 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5687 u106 106),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u48 Z2361 48),(R Z7100 u40 40),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3463,Z7765,Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4916 u76 76),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6434,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2743 113),(R (R Z7350 u94 94) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3708⟩,⟨⟨(R Z722 u94 94),Z5101,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1712,Z6783,Z1712,Z1712⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7537 u88 88) u118 118),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z4008⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4420 u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1037,(R Z5457 u106 106),Z1037,Z1037⟩,⟨Z2153,(R (R Z6954 u44 44) u88 88),Z2153,Z2153⟩,⟨(R u127 Z3252 127),(R Z7688 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z379 u40 40),Z4782,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R Z1312 u18 18),Z5970,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R (R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48) u64 64),(R Z7127 u94 94),(R (R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48) u64 64),(R (R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48) u64 64)⟩,⟨Z3540,(R (R Z7818 u40 40) u44 44),Z3540,Z3540⟩⟩,⟨⟨Z579,(R Z4955 u76 76),Z579,Z579⟩,⟨Z1493,Z6566,Z1493,Z1493⟩,⟨(R u127 Z2850 127),(R (R Z7408 u88 88) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3765⟩,⟨⟨(R u79 Z750 79),Z5136,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z6808,Z1817,Z1817⟩,⟨Z3071,(R (R Z7557 u44 44) u88 88),Z3071,Z3071⟩,(R Z4069 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4135 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5221,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1959 102),Z6839,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3124,(R Z7592 u44 44),Z3124,Z3124⟩⟩,⟨⟨Z244,Z4535,Z244,Z244⟩,⟨Z1168,(R Z5527 u90 90),Z1168,Z1168⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R Z7018 u40 40),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3326,(R (R (R Z7724 u44 44) u94 94) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z446 65),(R Z4825 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z6286 u118 118),Z1394,Z1394⟩,⟨(R u49 Z2546 49),(R Z7157 u40 40),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3604,(R Z7845 u44 44),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4995 u76 76) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6728 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2952 113),(R Z7503 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4212,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z952,(R Z5261 u106 106),Z952,Z952⟩,⟨Z2025,(R (R Z6867 u40 40) u118 118),Z2025,Z2025⟩,⟨Z3182,(R (R Z7640 u94 94) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z4737 u76 76) u90 90),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1235,(R Z5575 u90 90),Z1235,Z1235⟩,⟨Z2342,(R Z7085 u88 88),Z2342,Z2342⟩,⟨Z3417,(R Z7753 u40 40),Z3417,Z3417⟩⟩,⟨⟨Z478,(R Z4887 u106 106),Z478,Z478⟩,⟨Z1410,(R (R Z6376 u40 40) u88 88),Z1410,Z1410⟩,⟨(R u56 Z2658 56),(R Z7308 u88 88),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3656⟩,⟨⟨Z695,Z5065,Z695,Z695⟩,⟨(R Z1655 u94 94),Z6747,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2987,(R Z7523 u88 88),Z2987,Z2987⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4380 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z988,(R (R Z5424 u90 90) u106 106),Z988,Z988⟩,⟨Z2122,(R Z6887 u88 88),Z2122,Z2122⟩,⟨(R Z3226 u94 94),(R Z7664 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z344 79),Z4760,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1287 u81 81),Z5707,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u102 Z2382 102),(R Z7107 u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3500,(R Z7771 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4923 u76 76) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R Z6482 u116 116),Z1452,Z1452⟩,⟨(R u56 Z2755 56),(R (R Z7380 u40 40) u116 116),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3733⟩,⟨⟨(R u15 Z728 15),(R Z5107 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R Z6794 u88 88),Z1765,Z1765⟩,⟨(R u63 Z3031 63),(R Z7542 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4044⟩⟩,⟨⟨⟨Z179,(R Z4444 u106 106),Z179,Z179⟩,⟨(R u86 Z1052 86),Z5463,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2158 u44 44),Z6972,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3257 127),(R (R Z7692 u44 44) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z394,Z4801,Z394,Z394⟩,⟨Z1350,Z5994,Z1350,Z1350⟩,⟨(R u49 Z2518 49),(R Z7132 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3555,(R Z7822 u40 40),Z3555,Z3555⟩⟩,⟨⟨(R Z589 u44 44),(R Z4965 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1497 u94 94),(R (R Z6678 u44 44) u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u56 Z2863 56),(R Z7450 u116 116),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3810⟩,⟨⟨Z758,Z5143,Z758,Z758⟩,⟨(R u36 Z1834 36),(R Z6815 u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z3094 u44 44) u64 64),(R (R Z7561 u88 88) u116 116),(R (R Z3094 u44 44) u64 64),(R (R Z3094 u44 44) u64 64)⟩,(R Z4077 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4092 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R Z5176 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1885,(R Z6826 u116 116),Z1885,Z1885⟩,⟨Z3107,(R (R Z7566 u88 88) u118 118),Z3107,Z3107⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4484,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1063,Z5508,Z1063,Z1063⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z6985 u40 40) u94 94),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3291 127),(R (R Z7698 u40 40) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4808,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1369,(R Z6094 u118 118),Z1369,Z1369⟩,⟨(R u113 Z2528 113),(R Z7138 u40 40),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3572,(R Z7829 u40 40),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4972 u76 76) u90 90) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1506,(R (R Z6702 u116 116) u118 118),Z1506,Z1506⟩,⟨(R (R u56 (R Z2885 u40 40) 56) u64 64),(R (R Z7490 u88 88) u94 94),(R (R u56 (R Z2885 u40 40) 56) u64 64),(R (R u56 (R Z2885 u40 40) 56) u64 64)⟩,Z3823⟩⟩,⟨⟨⟨Z35,(R Z4161 u106 106),Z35,Z35⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5230 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6845 u116 116),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u127 Z3151 127),(R Z7618 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4628,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R Z5536 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,Z7026,Z2295,Z2295⟩,⟨Z3376,(R (R Z7731 u94 94) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z455,Z4837,Z455,Z455⟩,⟨Z1399,Z6310,Z1399,Z1399⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7163 u44 44),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3617,(R Z7851 u118 118),Z3617,Z3617⟩⟩,⟨⟨Z671,(R Z5010 u76 76),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6736,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2961,(R (R Z7510 u88 88) u118 118),Z2961,Z2961⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R Z4313 u90 90),Z88,Z88⟩,⟨(R Z966 u81 81),(R Z5292 u106 106),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6873,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3196,Z7646,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4744 u76 76) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1248,(R Z5591 u106 106),Z1248,Z1248⟩,⟨Z2348,(R (R Z7090 u44 44) u88 88),Z2348,Z2348⟩,⟨Z3439,Z7758,Z3439,Z3439⟩⟩,⟨⟨Z484,(R (R Z4907 u76 76) u90 90),Z484,Z484⟩,⟨Z1418,(R (R Z6390 u88 88) u116 116),Z1418,Z1418⟩,⟨(R u36 Z2667 36),(R Z7314 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3670⟩,⟨⟨Z708,Z5072,Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6773,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2992,(R (R Z7528 u88 88) u116 116),Z2992,Z2992⟩,Z3984⟩⟩,⟨⟨⟨Z147,(R Z4400 u90 90),Z147,Z147⟩,⟨(R Z996 u18 18),Z5441,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R Z2134 u106 106),(R Z6927 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3238 63),(R (R Z7679 u44 44) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z359,(R Z4770 u90 90),Z359,Z359⟩,⟨Z1295,(R Z5736 u106 106),Z1295,Z1295⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7117,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3510,(R (R Z7789 u44 44) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4930 u76 76) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1469,(R Z6518 u94 94),Z1469,Z1469⟩,⟨(R u63 (R u56 Z2811 56) 63),(R (R Z7390 u44 44) u118 118),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,Z3758⟩,⟨⟨(R u79 Z742 79),(R Z5114 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,(R (R Z6799 u40 40) u88 88),Z1791,Z1791⟩,⟨(R u127 Z3050 127),(R (R (R Z7549 u40 40) u88 88) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4053 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4100 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5208 u90 90),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u102 Z1900 102),(R (R Z6832 u40 40) u94 94),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3116,(R Z7578 u94 94),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z201 1),Z4512,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,(R (R Z5514 u90 90) u106 106),Z1129,Z1129⟩,⟨Z2224,(R Z6996 u44 44),Z2224,Z2224⟩,⟨Z3317,(R (R (R Z7713 u40 40) u44 44) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z414 1),(R Z4814 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,Z6122,Z1376,Z1376⟩,⟨(R u113 Z2534 113),(R Z7147 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3582,(R (R Z7834 u44 44) u116 116),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z631 15),(R Z4979 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1513,(R Z6717 u88 88),Z1513,Z1513⟩,⟨(R u49 Z2927 49),(R Z7495 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4188,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,Z5239,Z940,Z940⟩,⟨Z1977,(R Z6851 u44 44),Z1977,Z1977⟩,⟨(R u127 Z3162 127),(R Z7626 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4668 u106 106),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1190,(R (R Z5559 u90 90) u106 106),Z1190,Z1190⟩,⟨(R Z2316 u47 47),(R Z7035 u116 116),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3393,Z7737,Z3393,Z3393⟩⟩,⟨⟨Z463,Z4848,Z463,Z463⟩,⟨Z1403,Z6346,Z1403,Z1403⟩,⟨(R u113 Z2633 113),(R Z7167 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩,⟨⟨Z688,(R (R Z5040 u76 76) u106 106),Z688,Z688⟩,⟨Z1617,Z6740,Z1617,Z1617⟩,⟨Z2976,(R (R (R Z7515 u40 40) u88 88) u94 94),Z2976,Z2976⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4324,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z975,Z5305,Z975,Z975⟩,⟨Z2089,(R Z6877 u44 44),Z2089,Z2089⟩,⟨(R Z3200 u64 64),(R Z7650 u118 118),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4750 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1274,Z5607,Z1274,Z1274⟩,⟨Z2355,Z7095,Z2355,Z2355⟩,⟨Z3456,(R Z7762 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4913 u76 76),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1429,(R Z6406 u94 94),Z1429,Z1429⟩,⟨(R u49 Z2719 49),Z7326,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3686⟩,⟨⟨Z719,Z5091,Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6777 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7534 u44 44) u88 88),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z4004⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4416 u90 90),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u82 Z1010 82),Z5452,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2144,(R Z6949 u88 88),Z2144,Z2144⟩,⟨(R u127 Z3249 127),(R (R Z7685 u116 116) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z376 u40 40),Z4776,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1304,(R Z5846 u106 106),Z1304,Z1304⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R Z7124 u94 94),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3524,(R (R Z7809 u44 44) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4952 u76 76) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,(R Z6530 u94 94),Z1490,Z1490⟩,⟨(R u127 Z2846 127),(R (R Z7400 u88 88) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3762⟩,⟨⟨(R u79 Z747 79),Z5126,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),(R (R Z6803 u88 88) u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z3061 127),(R Z7553 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4065 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4124,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z792 79),Z5214,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1952 102),(R (R Z6836 u94 94) u116 116),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z3121 u116 116),(R (R Z7585 u94 94) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4528 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1153,(R Z5524 u90 90),Z1153,Z1153⟩,⟨Z2238,Z7000,Z2238,Z2238⟩,⟨Z3323,(R (R Z7717 u40 40) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z437 65),(R Z4820 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,Z6166,Z1390,Z1390⟩,⟨(R u49 Z2542 49),(R Z7154 u40 40),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3595,Z7839,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z646 79),(R Z4990 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1525 u22 22),Z6722,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2943 113),(R Z7500 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4200 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z949,(R Z5251 u106 106),Z949,Z949⟩,⟨Z2009,(R Z6863 u40 40),Z2009,Z2009⟩,⟨(R u127 Z3166 127),(R (R Z7636 u40 40) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4733 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u56 Z1200 56),(R (R Z5567 u90 90) u106 106),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2328,(R Z7082 u88 88),Z2328,Z2328⟩,⟨Z3399,(R (R Z7749 u40 40) u44 44),Z3399,Z3399⟩⟩,⟨⟨Z471,Z4854,Z471,Z471⟩,⟨Z1407,(R Z6362 u88 88),Z1407,Z1407⟩,⟨(R Z2645 u116 116),(R Z7171 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3641⟩,⟨⟨Z692,(R Z5059 u90 90),Z692,Z692⟩,⟨(R Z1631 u64 64),Z6744,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2981,(R (R (R Z7520 u88 88) u94 94) u118 118),Z2981,Z2981⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4376 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,(R Z5419 u90 90),Z979,Z979⟩,⟨Z2108,(R (R Z6881 u116 116) u118 118),Z2108,Z2108⟩,⟨Z3215,(R Z7658 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z340 79),Z4755,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5691 u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u48 Z2364 48),(R Z7102 u44 44),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3465,(R (R Z7766 u116 116) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z512,(R Z4919 u76 76),Z512,Z512⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6438 u116 116),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2744 113),(R Z7359 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3710⟩,⟨⟨(R Z723 u94 94),(R Z5102 u90 90),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u36 Z1727 36),Z6784,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z3018,(R Z7538 u88 88),Z3018,Z3018⟩,Z4020⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4424,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1046 u22 22),Z5458,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2154,(R Z6955 u88 88),Z2154,Z2154⟩,⟨(R u127 Z3253 127),(R Z7689 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z383,Z4783,Z383,Z383⟩,⟨Z1341,(R Z5974 u88 88),Z1341,Z1341⟩,⟨(R u49 Z2511 49),Z7128,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3542,(R Z7819 u40 40),Z3542,Z3542⟩⟩,⟨⟨Z586,(R Z4958 u76 76),Z586,Z586⟩,⟨(R Z1494 u94 94),(R Z6590 u116 116),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 Z2852 127),(R Z7431 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3769⟩,⟨⟨(R u79 Z751 79),Z5137,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1821 36),Z6809,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z3080,(R (R (R Z7558 u44 44) u88 88) u116 116),Z3080,Z3080⟩,(R Z4071 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4136 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5222 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1961 102),(R Z6841 u40 40),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u63 Z3127 63),(R Z7594 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z247,Z4536,Z247,Z247⟩,⟨Z1174,(R Z5530 u90 90),Z1174,Z1174⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z7019 u40 40) u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3328,(R (R Z7726 u44 44) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z447 65),Z4826,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,(R Z6294 u88 88),Z1395,Z1395⟩,⟨(R u49 Z2547 49),(R Z7158 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3613,(R (R (R Z7846 u44 44) u116 116) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z657 79),(R Z5001 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6732,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2953 113),(R (R Z7505 u40 40) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4225 u106 106),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z960,Z5262,Z960,Z960⟩,⟨Z2027,(R Z6868 u40 40),Z2027,Z2027⟩,⟨Z3185,(R (R Z7641 u94 94) u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u86 Z290 86),(R Z4738 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1236,(R Z5579 u90 90),Z1236,Z1236⟩,⟨Z2343,(R Z7086 u88 88),Z2343,Z2343⟩,⟨Z3418,(R Z7754 u44 44),Z3418,Z3418⟩⟩,⟨⟨Z480,(R Z4888 u106 106),Z480,Z480⟩,⟨Z1411,(R Z6378 u88 88),Z1411,Z1411⟩,⟨(R u56 Z2660 56),(R (R Z7309 u88 88) u94 94),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3661⟩,⟨⟨Z696,(R Z5066 u106 106),Z696,Z696⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6765 u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2988,(R (R Z7524 u40 40) u88 88),Z2988,Z2988⟩,(R Z3918 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4392 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,(R Z5429 u90 90),Z989,Z989⟩,⟨Z2125,Z6889,Z2125,Z2125⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7668 u40 40) u44 44),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4761 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1289,(R Z5725 u106 106),Z1289,Z1289⟩,⟨(R u102 Z2383 102),(R Z7111 u40 40),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3501,(R (R Z7777 u40 40) u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z519 15),(R Z4924 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1454,(R Z6486 u118 118),Z1454,Z1454⟩,⟨(R u56 Z2764 56),(R Z7383 u44 44),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3735⟩,⟨⟨(R u15 Z731 15),(R (R Z5108 u90 90) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1770 36),(R (R Z6795 u88 88) u94 94),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z3036 63),(R (R Z7543 u88 88) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4048⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4448,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u86 Z1053 86),(R Z5488 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2159 u44 44),(R Z6975 u40 40),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3259 127),(R Z7693 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z397,Z4802,Z397,Z397⟩,⟨Z1351,(R Z6018 u116 116),Z1351,Z1351⟩,⟨(R u49 Z2524 49),Z7133,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3559,(R (R (R Z7824 u40 40) u44 44) u116 116),Z3559,Z3559⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4966 u76 76) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1499,(R (R Z6680 u44 44) u116 116),Z1499,Z1499⟩,⟨(R u56 Z2872 56),(R Z7451 u118 118),(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z3811⟩,⟨⟨(R u15 Z759 15),Z5146,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z6818 u94 94),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R (R Z3096 u44 44) u64 64),(R (R Z7562 u88 88) u118 118),(R (R Z3096 u44 44) u64 64),(R (R Z3096 u44 44) u64 64)⟩,(R Z4079 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4093 u76 76) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R Z5177 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1894 u38 38),(R Z6827 u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3109,(R Z7567 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z195 1),(R Z4488 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1075 u81 81),(R Z5509 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2217,(R (R Z6989 u94 94) u116 116),Z2217,Z2217⟩,⟨(R u127 Z3294 127),(R (R Z7700 u44 44) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4811,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1370,Z6110,Z1370,Z1370⟩,⟨(R u113 Z2530 113),(R Z7140 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3575,(R (R Z7831 u40 40) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4974 u76 76) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1507,(R Z6706 u116 116),Z1507,Z1507⟩,⟨Z2912,(R Z7491 u88 88),Z2912,Z2912⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4163 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5233 u90 90),Z917,Z917⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6846 u118 118),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u127 Z3152 127),(R Z7620 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4632,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1187,(R Z5537 u90 90),Z1187,Z1187⟩,⟨Z2300,(R (R Z7028 u44 44) u116 116),Z2300,Z2300⟩,⟨Z3378,(R (R Z7732 u94 94) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z459,Z4838,Z459,Z459⟩,⟨Z1400,Z6326,Z1400,Z1400⟩,⟨Z2594,(R (R Z7164 u44 44) u116 116),Z2594,Z2594⟩,⟨Z3618,(R (R Z7852 u116 116) u118 118),Z3618,Z3618⟩⟩,⟨⟨Z676,(R Z5011 u76 76),Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6737 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2965,(R Z7511 u88 88),Z2965,Z2965⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4315 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z967 u81 81),(R Z5293 u106 106),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2083,(R Z6874 u44 44),Z2083,Z2083⟩,⟨Z3197,(R Z7647 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z308 15),(R Z4745 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1259,(R Z5601 u106 106),Z1259,Z1259⟩,⟨(R u48 Z2349 48),(R Z7091 u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3451,(R Z7759 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z485,(R Z4908 u76 76),Z485,Z485⟩,⟨Z1420,(R (R Z6394 u88 88) u118 118),Z1420,Z1420⟩,⟨(R u49 Z2701 49),(R (R Z7315 u44 44) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3680⟩,⟨⟨Z710,(R Z5088 u90 90),Z710,Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6774 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z3002,(R (R Z7529 u88 88) u118 118),Z3002,Z3002⟩,Z3992⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4404 u90 90),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u82 Z998 82),Z5442,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2141,(R Z6929 u116 116),Z2141,Z2141⟩,⟨(R u63 Z3241 63),(R (R Z7680 u44 44) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z364,Z4771,Z364,Z364⟩,⟨Z1298,(R Z5737 u106 106),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7118 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3517,(R Z7791 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z551 79),(R Z4931 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R (R Z6521 u94 94) u116 116),Z1470,Z1470⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z7392 u116 116),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,Z3759⟩,⟨⟨(R u79 Z743 79),Z5115,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R Z6800 u88 88),Z1808,Z1808⟩,⟨(R u127 Z3051 127),(R (R (R Z7550 u40 40) u88 88) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4055 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4104 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z5209,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z1901 102),(R Z6833 u94 94),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z3118 u116 116),(R (R Z7581 u40 40) u94 94),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z211 1),Z4524,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1130,(R Z5519 u90 90),Z1130,Z1130⟩,⟨Z2230,Z6997,Z2230,Z2230⟩,⟨Z3318,(R (R Z7714 u40 40) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z415 1),(R Z4815 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R Z6126 u94 94),Z1382,Z1382⟩,⟨(R u113 Z2535 113),(R Z7149 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3587,(R (R Z7835 u44 44) u118 118),Z3587,Z3587⟩⟩,⟨⟨(R u15 Z633 15),(R Z4980 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1516,Z6719,Z1516,Z1516⟩,⟨(R u49 Z2930 49),(R (R Z7496 u44 44) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4196,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R Z5240 u106 106),Z941,Z941⟩,⟨(R (R Z2001 u40 40) u47 47),Z6852,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u127 Z3163 127),(R Z7631 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4672 u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u56 Z1191 56),(R Z5564 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2318 u47 47),(R Z7054 u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3394,(R Z7739 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z465,Z4851,Z465,Z465⟩,⟨Z1404,(R Z6350 u88 88),Z1404,Z1404⟩,⟨(R u113 Z2634 113),(R Z7168 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3635⟩,⟨⟨Z689,(R (R Z5041 u76 76) u106 106),Z689,Z689⟩,⟨Z1623,(R Z6741 u40 40),Z1623,Z1623⟩,⟨Z2977,(R (R (R Z7517 u44 44) u88 88) u94 94),Z2977,Z2977⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4328,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z976,Z5306,Z976,Z976⟩,⟨Z2090,(R Z6878 u116 116),Z2090,Z2090⟩,⟨(R Z3201 u64 64),(R Z7653 u40 40),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u79 Z331 79),Z4751,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1277,(R Z5656 u106 106),Z1277,Z1277⟩,⟨Z2358,(R Z7096 u94 94),Z2358,Z2358⟩,⟨Z3458,(R Z7763 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4914 u76 76) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1438,Z6410,Z1438,Z1438⟩,⟨(R u113 Z2738 113),(R Z7340 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3697⟩,⟨⟨(R Z720 u94 94),(R Z5095 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6778,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7535 u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4005⟩⟩,⟨⟨⟨Z158,(R Z4417 u90 90),Z158,Z158⟩,⟨(R (R Z1021 u88 88) u116 116),Z5453,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2145,(R Z6950 u88 88),Z2145,Z2145⟩,⟨(R u127 Z3250 127),(R Z7686 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4777 u106 106),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1307,(R Z5852 u106 106),Z1307,Z1307⟩,⟨(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),(R (R Z7125 u94 94) u116 116),(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64)⟩,⟨Z3525,(R Z7811 u44 44),Z3525,Z3525⟩⟩,⟨⟨Z573,(R Z4953 u76 76),Z573,Z573⟩,⟨Z1491,(R Z6558 u116 116),Z1491,Z1491⟩,⟨(R u127 Z2847 127),(R (R Z7404 u40 40) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3763⟩,⟨⟨(R u79 Z748 79),Z5127,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),(R (R Z6804 u88 88) u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z3062 127),(R (R Z7554 u88 88) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4067 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4132,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5215 u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1954 102),(R (R Z6837 u94 94) u118 118),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z3122 u116 116),(R Z7587 u94 94),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z4532,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1154,(R (R Z5525 u90 90) u106 106),Z1154,Z1154⟩,⟨Z2240,(R Z7004 u44 44),Z2240,Z2240⟩,⟨Z3324,(R (R Z7720 u94 94) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z440 65),(R Z4821 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,(R Z6238 u88 88),Z1392,Z1392⟩,⟨(R u49 Z2543 49),(R (R Z7155 u40 40) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3596,(R Z7841 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z647 79),(R Z4991 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1526 u22 22),(R Z6726 u44 44),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2946 113),(R (R Z7501 u88 88) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4209,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z950,Z5256,Z950,Z950⟩,⟨Z2010,(R (R Z6864 u40 40) u44 44),Z2010,Z2010⟩,⟨Z3175,(R (R Z7638 u44 44) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u86 Z287 86),(R Z4734 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u56 Z1201 56),(R (R Z5570 u90 90) u106 106),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2330,(R Z7083 u88 88),Z2330,Z2330⟩,⟨Z3412,(R (R Z7751 u40 40) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z472,Z4857,Z472,Z472⟩,⟨Z1408,(R Z6366 u88 88),Z1408,Z1408⟩,⟨(R u56 Z2652 56),(R Z7172 u118 118),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3642⟩,⟨⟨Z693,Z5061,Z693,Z693⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z6745 u116 116),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2984,(R (R Z7521 u88 88) u94 94),Z2984,Z2984⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4377 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,(R Z5420 u90 90),Z980,Z980⟩,⟨Z2109,(R Z6882 u116 116),Z2109,Z2109⟩,⟨(R Z3224 u118 118),Z7661,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4756,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5692 u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2367,(R Z7104 u116 116),Z2367,Z2367⟩,⟨Z3467,(R Z7767 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z513 15),(R Z4920 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6442 u118 118),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2745 113),(R Z7360 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩,⟨⟨(R u15 Z726 15),(R Z5103 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1737 u38 38),(R Z6790 u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z3024 63),(R (R Z7539 u40 40) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4028⟩⟩,⟨⟨⟨Z162,Z4428,Z162,Z162⟩,⟨(R Z1048 u22 22),Z5459,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2155,(R (R Z6956 u88 88) u116 116),Z2155,Z2155⟩,⟨(R u127 Z3254 127),(R (R Z7690 u40 40) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z386,(R Z4799 u90 90),Z386,Z386⟩,⟨Z1343,Z5978,Z1343,Z1343⟩,⟨(R u49 Z2514 49),(R Z7130 u40 40),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3543,(R (R Z7820 u40 40) u116 116),Z3543,Z3543⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4959 u76 76) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1495 u94 94),(R Z6594 u118 118),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2855 u120 120),(R (R Z7441 u94 94) u116 116),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3773⟩,⟨⟨(R u79 Z754 79),Z5140,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1822 36),Z6812,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z3086,(R (R (R Z7559 u44 44) u88 88) u118 118),Z3086,Z3086⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4140,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z5223 u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z1963 102),Z6842,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z3128 63),(R Z7595 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z249,Z4548,Z249,Z249⟩,⟨(R Z1176 u88 88),(R Z5531 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R Z7020 u40 40) u118 118),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3359,(R (R Z7727 u94 94) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z449 65),Z4827,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1396,Z6298,Z1396,Z1396⟩,⟨(R u49 Z2549 49),Z7159,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3614,(R (R Z7847 u44 44) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z658 79),(R Z5004 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6733,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2955 113),(R Z7506 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4227 u106 106),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z961,Z5263,Z961,Z961⟩,⟨Z2028,(R Z6869 u44 44),Z2028,Z2028⟩,⟨Z3186,(R Z7642 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4739 u76 76),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1241,(R Z5580 u90 90),Z1241,Z1241⟩,⟨Z2344,(R Z7087 u88 88),Z2344,Z2344⟩,⟨Z3420,Z7755,Z3420,Z3420⟩⟩,⟨⟨Z481,Z4903,Z481,Z481⟩,⟨Z1412,(R (R Z6382 u44 44) u88 88),Z1412,Z1412⟩,⟨(R u56 (R u36 Z2664 36) 56),(R Z7310 u88 88),(R u56 (R u36 Z2664 36) 56),(R u56 (R u36 Z2664 36) 56)⟩,Z3665⟩,⟨⟨Z697,Z5067,Z697,Z697⟩,⟨(R Z1657 u88 88),Z6767,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2989,(R Z7525 u88 88),Z2989,Z2989⟩,Z3922⟩⟩,⟨⟨⟨Z139,(R (R Z4393 u90 90) u106 106),Z139,Z139⟩,⟨Z990,(R Z5430 u90 90),Z990,Z990⟩,⟨(R Z2130 u106 106),Z6891,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7670 u40 40) u116 116),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z353,Z4766,Z353,Z353⟩,⟨Z1291,Z5731,Z1291,Z1291⟩,⟨Z2384,Z7114,Z2384,Z2384⟩,⟨Z3503,(R (R Z7779 u40 40) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z524 15),(R Z4925 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1455,Z6490,Z1455,Z1455⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7385 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3745⟩,⟨⟨(R u15 Z732 15),(R Z5109 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1771 36),(R Z6796 u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u63 Z3037 63),(R (R Z7546 u40 40) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4049 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4464,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1057 86),(R Z5492 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2162 u44 44),Z6978,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3260 127),(R (R Z7694 u94 94) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4805,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1362,(R Z6022 u118 118),Z1362,Z1362⟩,⟨(R u113 Z2525 113),(R Z7134 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3561,(R (R (R Z7825 u40 40) u44 44) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4967 u76 76) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1501,(R (R Z6682 u44 44) u118 118),Z1501,Z1501⟩,⟨(R (R u56 (R Z2880 u40 40) 56) u64 64),(R Z7458 u116 116),(R (R u56 (R Z2880 u40 40) 56) u64 64),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩,Z3813⟩,⟨⟨(R u15 Z760 15),Z5147,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z6819,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R (R Z3097 u44 44) u64 64),(R Z7563 u88 88),(R (R Z3097 u44 44) u64 64),(R (R Z3097 u44 44) u64 64)⟩,(R Z4080 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4095 u76 76) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z5186,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1896 u38 38),(R Z6829 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3110,Z7572,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z199 1),Z4492,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5510 u90 90),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2219,Z6992,Z2219,Z2219⟩,⟨(R u127 Z3297 127),(R (R Z7702 u94 94) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z406,Z4812,Z406,Z406⟩,⟨Z1371,(R Z6114 u88 88),Z1371,Z1371⟩,⟨(R u113 Z2531 113),Z7141,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3578,(R (R Z7832 u40 40) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4977 u76 76) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,(R Z6710 u118 118),Z1510,Z1510⟩,⟨(R u49 Z2920 49),(R Z7492 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4168,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,(R Z5234 u90 90),Z922,Z922⟩,⟨(R (R u102 Z1975 102) u118 118),Z6847,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z3153 127),(R Z7621 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4648,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1188,(R Z5540 u90 90),Z1188,Z1188⟩,⟨Z2312,(R Z7030 u44 44),Z2312,Z2312⟩,⟨Z3380,(R Z7734 u40 40),Z3380,Z3380⟩⟩,⟨⟨Z460,Z4841,Z460,Z460⟩,⟨Z1401,(R Z6338 u116 116),Z1401,Z1401⟩,⟨(R u49 Z2598 49),(R (R Z7165 u44 44) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3619⟩,⟨⟨Z679,(R (R Z5029 u76 76) u106 106),Z679,Z679⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6738,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2968,(R (R Z7512 u88 88) u94 94),Z2968,Z2968⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4316 u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z969 u81 81),(R Z5296 u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2084,(R (R Z6875 u44 44) u116 116),Z2084,Z2084⟩,⟨(R Z3198 u64 64),Z7648,(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4746 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1260,Z5602,Z1260,Z1260⟩,⟨(R u48 Z2351 48),(R (R Z7092 u88 88) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3452,(R (R Z7760 u44 44) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4909 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1425,(R Z6398 u88 88),Z1425,Z1425⟩,⟨(R u49 Z2706 49),(R (R Z7317 u88 88) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3683⟩,⟨⟨Z715,Z5089,Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6775,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z3012 u106 106),(R Z7530 u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z3996 u90 90)⟩⟩,⟨⟨⟨Z152,(R Z4413 u90 90),Z152,Z152⟩,⟨(R u82 Z999 82),Z5443,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2142,(R Z6947 u88 88),Z2142,Z2142⟩,⟨(R (R u63 (R Z3247 u47 47) 63) u64 64),(R Z7683 u118 118),(R (R u63 (R Z3247 u47 47) 63) u64 64),(R (R u63 (R Z3247 u47 47) 63) u64 64)⟩⟩,⟨⟨Z365,Z4772,Z365,Z365⟩,⟨Z1300,Z5746,Z1300,Z1300⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7121 u40 40) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3521,(R (R Z7794 u116 116) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z555 79),(R Z4935 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R (R Z6522 u94 94) u116 116),Z1471,Z1471⟩,⟨(R u63 (R u56 Z2815 56) 63),(R (R Z7395 u116 116) u118 118),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,Z3760⟩,⟨⟨(R u79 Z744 79),Z5116,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,(R (R Z6801 u44 44) u88 88),Z1809,Z1809⟩,⟨(R u127 Z3056 127),(R (R Z7551 u40 40) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4056 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4116 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),Z5210,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R (R Z6834 u44 44) u94 94),Z1923,Z1923⟩,⟨(R Z3119 u116 116),(R Z7582 u94 94),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4525 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1136,(R Z5520 u90 90),Z1136,Z1136⟩,⟨Z2236,(R Z6998 u116 116),Z2236,Z2236⟩,⟨Z3319,(R (R (R Z7715 u40 40) u94 94) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z426 1),(R Z4818 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,(R Z6158 u116 116),Z1388,Z1388⟩,⟨(R u113 Z2537 113),(R Z7152 u40 40),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3589,(R Z7836 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4984 u76 76) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1519,(R Z6720 u94 94),Z1519,Z1519⟩,⟨(R u49 Z2932 49),(R Z7497 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4197 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,Z5245,Z943,Z943⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6854 u118 118),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u127 Z3164 127),(R Z7632 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4708,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u56 Z1192 56),(R Z5565 u90 90),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R Z2319 u47 47),(R Z7063 u44 44),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3395,Z7740,Z3395,Z3395⟩⟩,⟨⟨Z466,(R Z4852 u106 106),Z466,Z466⟩,⟨Z1405,(R Z6354 u88 88),Z1405,Z1405⟩,⟨(R u113 Z2635 113),Z7169,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3637⟩,⟨⟨Z690,(R Z5046 u76 76),Z690,Z690⟩,⟨(R Z1629 u64 64),Z6742,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2978,(R (R Z7518 u88 88) u94 94),Z2978,Z2978⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4368,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z977,Z5312,Z977,Z977⟩,⟨Z2102,(R Z6879 u118 118),Z2102,Z2102⟩,⟨(R Z3203 u64 64),(R Z7655 u44 44),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R u79 Z334 79),Z4753,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,Z5662,Z1280,Z1280⟩,⟨(R u48 Z2360 48),Z7097,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3460,(R Z7764 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4915 u76 76),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6425,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2739 113),(R (R Z7348 u44 44) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩,⟨⟨(R Z721 u94 94),Z5100,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6779 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7536 u88 88) u116 116),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4007⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4419 u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1023,Z5456,Z1023,Z1023⟩,⟨Z2146,(R (R Z6952 u40 40) u88 88),Z2146,Z2146⟩,⟨(R u127 Z3251 127),(R Z7687 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z378 u40 40),Z4778,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1310 u18 18),Z5954,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R Z7126 u94 94) u118 118),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64)⟩,⟨Z3536,(R Z7816 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z577,(R Z4954 u76 76),Z577,Z577⟩,⟨Z1492,(R Z6562 u118 118),Z1492,Z1492⟩,⟨(R u127 Z2849 127),(R Z7407 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3764⟩,⟨⟨(R u79 Z749 79),(R Z5131 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R Z6805 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z3063 127),(R Z7556 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4068 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4133 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5220,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1957 102),(R Z6838 u94 94),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3123 u116 116),Z7588,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4533,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R Z5526 u90 90),Z1167,Z1167⟩,⟨Z2241,(R Z7006 u116 116),Z2241,Z2241⟩,⟨Z3325,(R Z7722 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z441 65),(R Z4824 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R Z6282 u116 116),Z1393,Z1393⟩,⟨(R u49 Z2544 49),(R (R Z7156 u40 40) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3602,(R (R Z7843 u44 44) u116 116),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z648 79),(R Z4994 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1553,Z6727,Z1553,Z1553⟩,⟨(R u113 Z2947 113),(R Z7502 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4211,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z951,Z5260,Z951,Z951⟩,⟨Z2015,(R (R Z6866 u40 40) u116 116),Z2015,Z2015⟩,⟨Z3177,(R Z7639 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u102 Z288 102),(R Z4736 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u56 Z1202 56),(R (R Z5571 u90 90) u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2338,(R (R Z7084 u88 88) u94 94),Z2338,Z2338⟩,⟨Z3415,(R (R Z7752 u40 40) u118 118),Z3415,Z3415⟩⟩,⟨⟨Z475,Z4858,Z475,Z475⟩,⟨Z1409,(R (R Z6374 u40 40) u88 88),Z1409,Z1409⟩,⟨(R u56 (R u36 Z2653 36) 56),(R Z7304 u116 116),(R u56 (R u36 Z2653 36) 56),(R u56 (R u36 Z2653 36) 56)⟩,Z3654⟩,⟨⟨Z694,Z5062,Z694,Z694⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6746 u118 118),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2986,(R Z7522 u88 88),Z2986,Z2986⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4379 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z987,(R Z5423 u90 90),Z987,Z987⟩,⟨Z2121,(R Z6883 u118 118),Z2121,Z2121⟩,⟨(R (R Z3225 u94 94) u118 118),Z7663,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z4757,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5700,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2373 u38 38),Z7106,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3498,(R Z7768 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z517 15),(R Z4922 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,(R Z6450 u94 94),Z1447,Z1447⟩,⟨(R Z2750 u118 118),(R Z7374 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3722⟩,⟨⟨(R u15 Z727 15),(R Z5104 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6793 u88 88),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u63 Z3025 63),(R (R Z7541 u44 44) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4032⟩⟩,⟨⟨⟨Z173,Z4440,Z173,Z173⟩,⟨(R u86 Z1051 86),Z5462,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2156,(R Z6971 u94 94),Z2156,Z2156⟩,⟨(R u127 Z3256 127),(R Z7691 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z392,Z4800,Z392,Z392⟩,⟨Z1349,(R Z5986 u94 94),Z1349,Z1349⟩,⟨(R u49 Z2515 49),Z7131,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3553,(R (R Z7821 u40 40) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R Z588 u44 44),(R Z4964 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1496 u94 94),(R Z6618 u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u56 Z2860 56),Z7444,(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3774⟩,⟨⟨(R u79 Z757 79),(R Z5141 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1828 36),(R Z6813 u44 44),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7560 u44 44) u88 88),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4144,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 (R u82 Z903 82) 86),(R Z5224 u90 90),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z1965 102),(R Z6843 u44 44),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z3136 63),(R Z7602 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z258,Z4552,Z258,Z258⟩,⟨(R Z1177 u88 88),(R Z5534 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z7021 u40 40),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3372,(R Z7729 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z450 65),(R Z4831 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1397,Z6302,Z1397,Z1397⟩,⟨(R u113 Z2575 113),(R Z7160 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3615,(R (R Z7848 u44 44) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5005 u76 76) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6734 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2956 113),(R (R Z7507 u44 44) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4245,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u81 81),Z5266,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2029,(R Z6871 u116 116),Z2029,Z2029⟩,⟨Z3194,Z7643,Z3194,Z3194⟩⟩,⟨⟨Z300,(R Z4740 u76 76),Z300,Z300⟩,⟨Z1242,(R Z5586 u90 90),Z1242,Z1242⟩,⟨Z2345,(R (R Z7088 u40 40) u88 88),Z2345,Z2345⟩,⟨Z3434,(R Z7756 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z482,(R Z4904 u76 76),Z482,Z482⟩,⟨Z1413,(R (R Z6384 u44 44) u88 88),Z1413,Z1413⟩,⟨(R u56 Z2665 56),(R Z7311 u88 88),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3666⟩,⟨⟨Z702,Z5068,Z702,Z702⟩,⟨Z1659,(R Z6768 u94 94),Z1659,Z1659⟩,⟨Z2990,(R (R Z7526 u44 44) u88 88),Z2990,Z2990⟩,Z3930⟩⟩,⟨⟨⟨Z141,(R (R Z4395 u90 90) u106 106),Z141,Z141⟩,⟨(R Z994 u18 18),Z5432,(R Z994 u18 18),(R Z994 u18 18)⟩,⟨(R Z2131 u106 106),(R Z6898 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7671 u40 40) u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z354,Z4767,Z354,Z354⟩,⟨Z1292,(R Z5732 u106 106),Z1292,Z1292⟩,⟨(R u102 Z2394 102),(R Z7115 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3505,Z7786,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z525 15),(R Z4926 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1456,(R Z6494 u94 94),Z1456,Z1456⟩,⟨Z2806,Z7387,Z2806,Z2806⟩,Z3746⟩,⟨⟨(R u15 Z735 15),(R Z5110 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1772 36),(R Z6797 u88 88),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u127 Z3045 127),(R (R (R Z7547 u40 40) u44 44) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4051 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4468,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),(R Z5493 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2189,(R Z6979 u116 116),Z2189,Z2189⟩,⟨(R u127 Z3261 127),(R (R Z7695 u94 94) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z401,(R Z4806 u106 106),Z401,Z401⟩,⟨Z1364,Z6026,Z1364,Z1364⟩,⟨(R u113 Z2526 113),(R Z7135 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3563,(R (R Z7826 u40 40) u44 44),Z3563,Z3563⟩⟩,⟨⟨Z618,(R (R Z4968 u76 76) u90 90),Z618,Z618⟩,⟨Z1503,(R (R Z6684 u44 44) u118 118),Z1503,Z1503⟩,⟨(R (R u56 (R Z2883 u40 40) 56) u64 64),Z7478,(R (R u56 (R Z2883 u40 40) 56) u64 64),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩,Z3816⟩,⟨⟨(R u15 Z761 15),(R Z5172 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z6820,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z3100,(R (R (R Z7564 u88 88) u116 116) u118 118),Z3100,Z3100⟩,(R Z4089 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29122 ok29122)
